import Canon.Lemmas.GarsideBaxter.QChar.DegreeOneShape
import Canon.Lemmas.QuantumAffine.TensorTriangular

/-!
# The Cartan series on tensor products over the Borel algebra are triangular

For an action of the Borel algebra on `V ⊗ W` with `Δe = e ⊗ k + 1 ⊗ e` on all affine nodes, each
`φ⁺_{i,n}` differs from the mode of the product of the two series by maps that raise the first
factor.

## Main statements

* `GarsideBaxter.QChar.IsBorelTensor.x_succ_sub_mem`, `phi_sub_mem`.
-/

open Module TensorProduct QuantumGroup QuantumGroup.QuantumAffine
open QuantumAffine (endTensor endTensor_mul endTensor_mem tensorMaps tensorMaps_mono
  bracket_left_mem)

namespace GarsideBaxter.QChar

open Borel (toLoop_cHalf)

variable {I : Type} {C : CartanDatum I} {q : ℂˣ}

/-- `h_{i,r}` commutes with `φ⁺_{j,n}` in the loop algebra. -/
theorem commute_toLoop_h_phi (i j : I) (r : {r : ℤ // r ≠ 0}) (n : ℤ) :
    Commute (toLoop C q (h C q i r)) (toLoop C q (phi C q 1 j n)) := by
  let _ : Module (QuantumAffine C q) (QuantumLoop C q) :=
    Module.compHom _ (toLoop C q).toRingHom
  have : IsScalarTower ℂ (QuantumAffine C q) (QuantumLoop C q) :=
    ⟨fun c u v => (congrArg (· * v) (map_smul (toLoop C q) c u)).trans (smul_mul_assoc _ _ _)⟩
  have hc : ∀ v : QuantumLoop C q, cHalf C q 1 • v = v := fun v =>
    (congrArg (· * v) toLoop_cHalf).trans (one_mul v)
  have hcomm := LinearMap.congr_fun (commute_lsmul_of_mem_adjoin (C := C) (q := q) hc
    (Algebra.subset_adjoin (.inr ⟨(i, r), rfl⟩)) (freePhi_mem_adjoin (C := C) (q := q) 1 j n)).eq 1
  change toLoop C q _ * toLoop C q _ = toLoop C q _ * toLoop C q _
  have h' : toLoop C q (h C q i r) * (toLoop C q (phi C q 1 j n) * 1) =
      toLoop C q (phi C q 1 j n) * (toLoop C q (QuantumAffine.h C q i r) * 1) := hcomm
  rwa [mul_one, mul_one] at h'

/-- `k_j` commutes with `φ⁺_{i,n}` in the loop algebra. -/
theorem k_mul_phi (i j : I) (n : ℤ) :
    k C q 1 j * phi C q 1 i n = phi C q 1 i n * k C q 1 j := by
  have hS : freePhi C q 1 i n ∈ Algebra.adjoin ℂ
      (Set.range (fun p : ℤˣ × I => freeK p.1 p.2) ∪
        Set.range (fun p : I × {r : ℤ // r ≠ 0} => freeH p.1 p.2)) := freePhi_mem_adjoin 1 i n
  have hmem : phi C q 1 i n ∈ Algebra.adjoin ℂ (QuantumAffine.mk C q ''
      (Set.range (fun p : ℤˣ × I => freeK p.1 p.2) ∪
        Set.range (fun p : I × {r : ℤ // r ≠ 0} => freeH p.1 p.2))) := by
    rw [← AlgHom.map_adjoin]
    exact ⟨_, hS, rfl⟩
  refine (Algebra.commute_of_mem_adjoin_of_forall_mem_commute hmem ?_).eq
  rintro _ ⟨_, (⟨⟨s, a⟩, rfl⟩ | ⟨⟨a, r⟩, rfl⟩), rfl⟩
  · exact (commute_k_of_commute (k_mul_k_comm a j) s).symm
  · exact k_mul_h_comm j a r

variable [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
/-- The Cartan modes have weight zero. -/
theorem phi_mem_loopWeight (i : I) (n : ℤ) :
    toLoop C q (phi C q 1 i n) ∈ loopWeight C q 0 :=
  mem_loopWeight_zero fun a => k_mul_phi i a n

/-- `[e_i, x⁻_{i,n+1}]` in a representation of the Borel algebra. -/
theorem extendBorel_bracket_raise {A : Type*} [Ring A] [Algebra ℂ A] (f : borel C q →ₐ[ℂ] A)
    (i : I) (n : ℕ) (hx : toLoop C q (x C q (-1) i ((n + 1 : ℕ) : ℤ)) ∈ borel C q) :
    bracketMap A (extendBorel f (toLoop C q (x C q 1 i 0)))
        (extendBorel f (toLoop C q (x C q (-1) i ((n + 1 : ℕ) : ℤ)))) =
      ((qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ))⁻¹ •
        extendBorel f (toLoop C q (phi C q 1 i ((n + 1 : ℕ) : ℤ))) := by
  rw [← map_smul, bracketMap_apply, ← extendBorel_mul _ (Borel.toLoop_x_zero_mem_borel i) hx,
    ← extendBorel_mul _ hx (Borel.toLoop_x_zero_mem_borel i), ← map_sub]
  congr 1
  exact (bracketMap_apply _ _).symm.trans
    (bracketMap_raise_lowering (toLoop C q) toLoop_cHalf i n)

namespace IsBorelTensor

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [Module (borel C q) V]
  [IsScalarTower ℂ (borel C q) V] [AddCommGroup W] [Module ℂ W]
  [Module (borel C q) W] [IsScalarTower ℂ (borel C q) W]
  {ρ : borel C q →ₐ[ℂ] End ℂ (V ⊗[ℂ] W)} {l : List I} {j : I}
  (H : IsBorelTensor C q ρ l j) {F : ℤ → Submodule ℂ (End ℂ V)} (hF : IsRootFiltration C q F)
  (hC : C.IsFiniteType) (hq : ∀ i, ¬ IsOfFinOrder (qPow C q i))
  (hlow : ∀ a, Borel.adF C q a (Borel.lowerWord C q l j) = 0)
  (hgen : ∀ S : Submodule ℂ (QuantumLoop C q), (∀ i, ∀ y ∈ S, Borel.adE C q i y ∈ S) →
    Borel.lowerWord C q l j ∈ S → ∀ m, toLoop C q (x C q (-1) m 1) ∈ S)
include H hF hC hq hlow hgen

/-- The currents `x⁻_{i,r}`, `r ≥ 1`, lie in the Borel algebra. -/
theorem x_succ_mem_borel (i : I) (r : ℕ) :
    toLoop C q (x C q (-1) i ((r + 1 : ℕ) : ℤ)) ∈ borel C q := by
  induction r with
  | zero => simpa using H.x_one_mem_borel hF hC hq hlow hgen i
  | succ r ih =>
    have hh := (mem_shapeSpace.1 (H.h_one_mem_shapeSpace hF hC hq hlow hgen i)).2.1
    have h := bracketMap_h_lowering (toLoop C q) toLoop_cHalf i (r + 1)
    rw [bracketMap_apply] at h
    rw [← one_smul ℂ (toLoop C q _), ← inv_mul_cancel₀ (neg_ne_zero.2 (qInt_two_ne_zero (hq i))),
      mul_smul, ← h]
    exact Subalgebra.smul_mem _ (sub_mem (mul_mem hh ih) (mul_mem ih hh)) _

/-- The modes `φ⁺_{i,n}` lie in the Borel algebra. -/
theorem phi_mem_borel (i : I) (n : ℕ) : toLoop C q (phi C q 1 i (n : ℤ)) ∈ borel C q := by
  rcases n with _ | r
  · simpa [phi_zero] using Borel.toLoop_k_mem_borel (C := C) (q := q) 1 i
  have hε : (qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ) ≠ 0 := by
    rw [Units.val_inv_eq_inv_val]; exact QuantumAffine.sub_inv_ne_zero_of_not_isOfFinOrder (hq i)
  have h := bracketMap_raise_lowering (toLoop C q) toLoop_cHalf i r
  rw [bracketMap_apply] at h
  rw [← one_smul ℂ (toLoop C q _), ← mul_inv_cancel₀ hε, mul_smul, ← h]
  exact Subalgebra.smul_mem _ (sub_mem (mul_mem (Borel.toLoop_x_zero_mem_borel i)
    (H.x_succ_mem_borel hF hC hq hlow hgen i r))
    (mul_mem (H.x_succ_mem_borel hF hC hq hlow hgen i r) (Borel.toLoop_x_zero_mem_borel i))) _

/-- The currents `x⁻_{i,r}`, `r ≥ 1`, modulo raising. -/
theorem x_succ_sub_mem (i : I) (r : ℕ) :
    extendBorel ρ (toLoop C q (x C q (-1) i ((r + 1 : ℕ) : ℤ))) -
        (endTensor ℂ V W (loopAct C q V (toLoop C q (x C q (-1) i ((r + 1 : ℕ) : ℤ)))) 1 +
          ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal r,
            endTensor ℂ V W (loopAct C q V (toLoop C q (phi C q 1 i (ab.1 : ℤ))))
              (loopAct C q W (toLoop C q (x C q (-1) i ((ab.2 + 1 : ℕ) : ℤ))))) ∈
      tensorMaps (F 1) ⊤ := by
  induction r with
  | zero => simpa [phi_zero] using H.x_one_sub_mem hF hC hq hlow hgen i
  | succ r ih =>
    set J := tensorMaps (F 1) (⊤ : Submodule ℂ (End ℂ W))
    set B := bracketMap (End ℂ (V ⊗[ℂ] W))
    set d : ℂ := -qInt (qPow C q i) 2 with hddef
    have hd : d ≠ 0 := neg_ne_zero.2 (qInt_two_ne_zero (hq i))
    set h₁ := toLoop C q (QuantumAffine.h C q i ⟨1, one_ne_zero⟩)
    have hhb : h₁ ∈ borel C q :=
      (mem_shapeSpace.1 (H.h_one_mem_shapeSpace hF hC hq hlow hgen i)).2.1
    have hxb := H.x_succ_mem_borel hF hC hq hlow hgen i
    have hφb := H.phi_mem_borel hF hC hq hlow hgen i
    set xs := fun n : ℕ => toLoop C q (x C q (-1) i ((n + 1 : ℕ) : ℤ))
    set φs := fun n : ℕ => toLoop C q (phi C q 1 i (n : ℤ))
    set c : I → ℂ := fun a =>
      -(((qPow C q a : ℂ) - ((qPow C q a)⁻¹ : ℂˣ)) * qInt (qPow C q i) (C.cartan i a))
    set ea := fun a => loopAct C q V (toLoop C q (x C q 1 a 0))
    set xa := fun a => loopAct C q W (toLoop C q (x C q (-1) a 1))
    set R := extendBorel ρ h₁ - (endTensor ℂ V W (loopAct C q V h₁) 1 +
      endTensor ℂ V W 1 (loopAct C q W h₁) + ∑ a, c a • endTensor ℂ V W (ea a) (xa a)) with hRdef
    have hR : R ∈ tensorMaps (F 2) ⊤ := H.h_one_sub_mem hF hC hq hlow hgen i
    have hh0 : loopAct C q V h₁ ∈ F 0 := by
      simpa using hF.weight_mem 0 _ hhb (mem_loopWeight_zero fun m => k_mul_h_comm m i _)
    have hx' : loopAct C q V (xs r) ∈ F (-1) := by
      simpa [xs] using hF.weight_mem _ _ (hxb r) (x_mem_loopWeight (-1) i ((r + 1 : ℕ) : ℤ))
    have hφ : ∀ m, loopAct C q V (φs m) ∈ F 0 := fun m => by
      simpa using hF.weight_mem 0 _ (hφb m) (phi_mem_loopWeight i m)
    have hE : ∀ a, endTensor ℂ V W (ea a) (xa a) ∈ J := fun a =>
      endTensor_mem (hF.e_mem a) Submodule.mem_top
    have hex : ∀ a, bracketMap _ (ea a) (loopAct C q V (xs r)) =
        if a = i then ((qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ))⁻¹ • loopAct C q V (φs (r + 1))
        else 0 := fun a => by
      have heb := Borel.toLoop_x_zero_mem_borel (C := C) (q := q) a
      rw [bracketMap_apply]
      simp only [ea, loopAct]
      rw [← extendBorel_mul _ heb (hxb r), ← extendBorel_mul _ (hxb r) heb, ← map_sub]
      split_ifs with ha
      · subst ha
        rw [← map_smul]
        congr 1
        exact (bracketMap_apply _ _).symm.trans
          (bracketMap_raise_lowering (toLoop C q) toLoop_cHalf a r)
      · rw [← map_mul (toLoop C q), ← map_mul (toLoop C q), x_mul_x_of_ne ha, sub_self, map_zero]
    have hhx : ∀ (n : ℕ), bracketMap _ h₁ (xs n) = d • xs (n + 1) := fun n =>
      bracketMap_h_lowering (toLoop C q) toLoop_cHalf i (n + 1)
    have hbV : ∀ n, bracketMap _ (loopAct C q V h₁) (loopAct C q V (xs n)) =
        d • loopAct C q V (xs (n + 1)) := fun n => by
      rw [← map_smul, ← hhx, bracketMap_apply, bracketMap_apply, map_sub, loopAct,
        extendBorel_mul _ hhb (hxb n), extendBorel_mul _ (hxb n) hhb]
    have hbW : ∀ n, bracketMap _ (loopAct C q W h₁) (loopAct C q W (xs n)) =
        d • loopAct C q W (xs (n + 1)) := fun n => by
      rw [← map_smul, ← hhx, bracketMap_apply, bracketMap_apply, map_sub, loopAct,
        extendBorel_mul _ hhb (hxb n), extendBorel_mul _ (hxb n) hhb]
    have hhφ : ∀ m, bracketMap _ (loopAct C q V h₁) (loopAct C q V (φs m)) = 0 := fun m => by
      rw [bracketMap_apply, loopAct, ← extendBorel_mul _ hhb (hφb m),
        ← extendBorel_mul _ (hφb m) hhb, (commute_toLoop_h_phi i i _ _).eq, sub_self]
    set D := extendBorel ρ (xs r) - (endTensor ℂ V W (loopAct C q V (xs r)) 1 +
      ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal r,
        endTensor ℂ V W (loopAct C q V (φs ab.1)) (loopAct C q W (xs ab.2))) with hD
    have hDJ : D ∈ J := ih
    have hb : B (extendBorel ρ h₁) (extendBorel ρ (xs r)) = d • extendBorel ρ (xs (r + 1)) := by
      rw [← map_smul, ← hhx, bracketMap_apply, bracketMap_apply, map_sub,
        extendBorel_mul _ hhb (hxb r), extendBorel_mul _ (hxb r) hhb]
    rw [show extendBorel ρ (xs r) = endTensor ℂ V W (loopAct C q V (xs r)) 1 +
          (∑ ab ∈ Finset.HasAntidiagonal.antidiagonal r,
            endTensor ℂ V W (loopAct C q V (φs ab.1)) (loopAct C q W (xs ab.2))) + D by
          rw [hD]; abel,
      show extendBorel ρ h₁ = endTensor ℂ V W (loopAct C q V h₁) 1 +
          endTensor ℂ V W 1 (loopAct C q W h₁) +
          (∑ a, c a • endTensor ℂ V W (ea a) (xa a)) + R by rw [hRdef]; abel] at hb
    have hex' : ∀ a, endTensor ℂ V W (bracketMap _ (ea a) (loopAct C q V (xs r))) (xa a) =
        if a = i then ((qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ))⁻¹ •
          endTensor ℂ V W (loopAct C q V (φs (r + 1))) (xa a) else 0 := fun a => by
      rw [hex]
      split_ifs
      · rw [map_smul, LinearMap.smul_apply]
      · rw [map_zero, LinearMap.zero_apply]
    simp only [B, map_add, LinearMap.add_apply, map_sum, LinearMap.sum_apply, map_smul,
      LinearMap.smul_apply, bracketMap_endTensor_one', bracketMap_endTensor_one,
      bracketMap_one_endTensor, hbV, hbW, hhφ, hex', map_zero, LinearMap.zero_apply,
      bracketMap_one_left, smul_ite, smul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, add_zero, zero_add] at hb
    have e1 : B (endTensor ℂ V W (loopAct C q V h₁) 1) D ∈ J :=
      hF.bracket_mem (by norm_num) (endTensor_mem hh0 Submodule.mem_top) hDJ
    have e2 : B (endTensor ℂ V W 1 (loopAct C q W h₁)) D ∈ J :=
      hF.bracket_mem (by norm_num) (hF.one_endTensor_mem _) hDJ
    have e3 : (∑ a, c a • B (endTensor ℂ V W (ea a) (xa a)) D) ∈ J :=
      sum_mem fun a _ => J.smul_mem _ (hF.bracket_mem (m := 1) (n := 1) (by norm_num) (hE a) hDJ)
    have e4 : B R D ∈ J := hF.bracket_mem (by norm_num) hR hDJ
    have e5 : B R (endTensor ℂ V W (loopAct C q V (xs r)) 1) ∈ J :=
      hF.bracket_mem (by norm_num) hR (endTensor_mem hx' Submodule.mem_top)
    have e6 : (∑ ab ∈ Finset.HasAntidiagonal.antidiagonal r, B R (endTensor ℂ V W
        (loopAct C q V (φs ab.1)) (loopAct C q W (xs ab.2)))) ∈ J :=
      sum_mem fun ab _ => hF.bracket_mem (by norm_num) hR
        (endTensor_mem (hφ _) Submodule.mem_top)
    have e7 : (∑ ab ∈ Finset.HasAntidiagonal.antidiagonal r, ∑ a,
        c a • B (endTensor ℂ V W (ea a) (xa a))
          (endTensor ℂ V W (loopAct C q V (φs ab.1)) (loopAct C q W (xs ab.2)))) ∈ J :=
      sum_mem fun ab _ => sum_mem fun a _ => J.smul_mem _ (hF.bracket_mem (by norm_num) (hE a)
        (endTensor_mem (hφ _) Submodule.mem_top))
    have hci : c i * ((qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ))⁻¹ = d := by
      have hε : (qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ) ≠ 0 := by
        rw [Units.val_inv_eq_inv_val]
        exact QuantumAffine.sub_inv_ne_zero_of_not_isOfFinOrder (hq i)
      simp only [c, hddef, C.cartan_diag]
      field_simp
    change extendBorel ρ (xs (r + 1)) - (endTensor ℂ V W (loopAct C q V (xs (r + 1))) 1 +
      ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal (r + 1),
        endTensor ℂ V W (loopAct C q V (φs ab.1)) (loopAct C q W (xs ab.2))) ∈ J
    rw [Finset.Nat.sum_antidiagonal_succ', ← Submodule.smul_mem_iff _ hd, smul_sub, ← hb]
    convert add_mem (add_mem (add_mem e1 e2) (add_mem e3 e4)) (add_mem (add_mem e5 e6) e7) using 1
    simp only [smul_add, Finset.smul_sum, Finset.sum_add_distrib, smul_smul, hci,
      xa, xs, Nat.cast_one, zero_add, B]
    module

/-- **Triangularity of the Cartan series.** -/
theorem phi_sub_mem (i : I) (n : ℕ) :
    extendBorel ρ (toLoop C q (phi C q 1 i (n : ℤ))) -
        ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal n,
          endTensor ℂ V W (loopAct C q V (toLoop C q (phi C q 1 i (ab.1 : ℤ))))
            (loopAct C q W (toLoop C q (phi C q 1 i (ab.2 : ℤ)))) ∈
      tensorMaps (F 1) ⊤ := by
  have hk := Borel.toLoop_k_mem_borel (C := C) (q := q) 1 i
  rcases n with _ | r
  · simp only [Finset.Nat.antidiagonal_zero, Finset.sum_singleton, Nat.cast_zero, phi_zero,
      loopAct, extendBorel_apply _ hk]
    rw [show (⟨_, hk⟩ : borel C q) = Borel.k C q 1 i from rfl, H.kk, sub_self]
    exact zero_mem _
  set J := tensorMaps (F 1) (⊤ : Submodule ℂ (End ℂ W))
  set ε : ℂ := (qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ) with hεdef
  have hε : ε ≠ 0 := by
    rw [hεdef, Units.val_inv_eq_inv_val]
    exact QuantumAffine.sub_inv_ne_zero_of_not_isOfFinOrder (hq i)
  set e := toLoop C q (x C q 1 i 0)
  have he : e ∈ borel C q := Borel.toLoop_x_zero_mem_borel i
  have hxb := H.x_succ_mem_borel hF hC hq hlow hgen i
  have hφb := H.phi_mem_borel hF hC hq hlow hgen i
  set xs := fun n : ℕ => toLoop C q (x C q (-1) i ((n + 1 : ℕ) : ℤ))
  set φs := fun n : ℕ => toLoop C q (phi C q 1 i (n : ℤ))
  set D := extendBorel ρ (xs r) - (endTensor ℂ V W (loopAct C q V (xs r)) 1 +
    ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal r,
      endTensor ℂ V W (loopAct C q V (φs ab.1)) (loopAct C q W (xs ab.2))) with hD
  have hDJ : D ∈ J := H.x_succ_sub_mem hF hC hq hlow hgen i r
  have hΔe : extendBorel ρ e = endTensor ℂ V W (loopAct C q V e)
      (loopAct C q W (toLoop C q (k C q 1 i))) + endTensor ℂ V W 1 (loopAct C q W e) := by
    rw [loopAct, loopAct, extendBorel_apply _ he, extendBorel_apply _ he, extendBorel_apply _ he,
      extendBorel_apply _ hk]
    exact H.ee i
  have hVe : ∀ n, bracketMap _ (loopAct C q V e) (loopAct C q V (xs n)) =
      ε⁻¹ • loopAct C q V (φs (n + 1)) := fun n =>
    extendBorel_bracket_raise _ i n (hxb n)
  have hWe : ∀ n, bracketMap _ (loopAct C q W e) (loopAct C q W (xs n)) =
      ε⁻¹ • loopAct C q W (φs (n + 1)) := fun n =>
    extendBorel_bracket_raise _ i n (hxb n)
  have hb : bracketMap _ (extendBorel ρ e) (extendBorel ρ (xs r)) =
      ε⁻¹ • extendBorel ρ (φs (r + 1)) :=
    extendBorel_bracket_raise _ i r (hxb r)
  rw [show extendBorel ρ (xs r) = endTensor ℂ V W (loopAct C q V (xs r)) 1 +
    (∑ ab ∈ Finset.HasAntidiagonal.antidiagonal r,
      endTensor ℂ V W (loopAct C q V (φs ab.1)) (loopAct C q W (xs ab.2))) + D
    by rw [hD]; abel, hΔe] at hb
  simp only [map_add, LinearMap.add_apply, map_sum, map_smul, LinearMap.smul_apply,
    bracketMap_endTensor_one', bracketMap_one_endTensor, hVe, hWe, bracketMap_one_left, map_zero,
    LinearMap.zero_apply, add_zero] at hb
  change extendBorel ρ (φs (r + 1)) - ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal (r + 1),
    endTensor ℂ V W (loopAct C q V (φs ab.1)) (loopAct C q W (φs ab.2)) ∈ J
  rw [Finset.Nat.sum_antidiagonal_succ', ← Submodule.smul_mem_iff _ (inv_ne_zero hε), smul_sub,
    ← hb]
  have he1 : loopAct C q V e ∈ F 1 := hF.e_mem i
  convert add_mem (add_mem
      (hF.bracket_mem (by norm_num)
        (endTensor_mem he1 (Submodule.mem_top (x := loopAct C q W (toLoop C q (k C q 1 i))))) hDJ)
      (hF.bracket_mem (by norm_num) (hF.one_endTensor_mem (W := W) (loopAct C q W e)) hDJ))
    (sum_mem (t := Finset.HasAntidiagonal.antidiagonal r) fun ab _ =>
      hF.bracket_mem (p := 1) (m := 1) (n := 0) (by norm_num)
        (endTensor_mem he1 (Submodule.mem_top (x := loopAct C q W (toLoop C q (k C q 1 i)))))
        (endTensor_mem (by simpa using hF.weight_mem 0 _ (hφb ab.1) (phi_mem_loopWeight i ab.1) :
            loopAct C q V (φs ab.1) ∈ F 0)
          (Submodule.mem_top (x := loopAct C q W (xs ab.2))))) using 1
  rw [show φs 0 = toLoop C q (k C q 1 i) by simp [φs, phi_zero]]
  simp only [smul_add, Finset.smul_sum, Finset.sum_add_distrib, ← bracketMap_apply]
  module

end IsBorelTensor

end GarsideBaxter.QChar
