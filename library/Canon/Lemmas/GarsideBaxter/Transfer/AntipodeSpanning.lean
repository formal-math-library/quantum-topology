/-
A simple module is spanned from its top by the antipodes of lowering modes.
-/
import Canon.Lemmas.GarsideBaxter.Baxter.Restrict
import Canon.Lemmas.GarsideBaxter.Transfer.DualModule
import Canon.Lemmas.GarsideBaxter.Transfer.ModeSpan
import Canon.Lemmas.QuantumAffine.HighestVectorMonomial
import Canon.Lemmas.QuantumGroup.QuantumAffine.CartanAction
import Mathlib.RingTheory.SimpleModule.Basic

/-!
# Spanning a simple module by antipodes of lowering modes

Let `W` be a simple type one module with a one-dimensional top weight space.  The images of the
words in the `S(x⁻_{j,r})` applied to the top vector span `W`: their span is stable under the
antipode of everything, hence under the Borel algebra and the `f_i`, hence under all modes.

## Main statements

* `GarsideBaxter.Transfer.antipode_mem_weightSpace`.
* `GarsideBaxter.Transfer.eq_zero_of_comp_antipode_xMinus`.
-/

open Module QuantumGroup QuantumGroup.QuantumAffine _root_.QuantumAffine
open GarsideBaxter.Borel (loopK toLoop_cHalf)

namespace GarsideBaxter.Transfer

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}
  {W : TypeOneModule C q}

/-- A subspace of a type one module stable under the Borel algebra is stable under everything:
the modes of positive degree span all modes. -/
theorem smul_mem_of_borel_mem (hq : ¬ IsOfFinOrder q) (hC : C.IsFiniteType)
    (hind : C.IsIndecomposable) {T : Submodule ℂ W}
    (hT : ∀ u ∈ borel C q, ∀ t ∈ T, W.loopEnd u t ∈ T) (a : QuantumAffine C q) {t : W}
    (ht : t ∈ T) : a • t ∈ T := by
  have hq' : ∀ i, (qPow C q i : ℂ) - (qPow C q i : ℂ)⁻¹ ≠ 0 := fun i =>
    sub_inv_ne_zero_of_not_isOfFinOrder (Borel.not_isOfFinOrder_qPow hq i)
  set π : QuantumAffine C q →ₐ[ℂ] End ℂ W := W.loopEnd.comp (toLoop C q)
  have hπ : π (cHalf C q 1) = 1 := by rw [AlgHom.comp_apply, toLoop_cHalf, map_one]
  have hact : ∀ u t, π u t = u • t := fun u t => Baxter.loopEnd_toLoop_apply W u t
  have hX : ∀ (s : ℤˣ) i r, ∀ t ∈ T, π (x C q s i r) t ∈ T := by
    intro s i r t ht
    have h := map_x_eq_zero (s := s) (i := i) (R := 1) (f := T.mkQ.comp (LinearMap.applyₗ t))
      hπ hq (fun m hm => ?_) r
    · exact (Submodule.Quotient.mk_eq_zero T).1 h
    · refine (Submodule.Quotient.mk_eq_zero T).2 (hT _ ?_ t ht)
      rcases Int.units_eq_one_or s with rfl | rfl
      · exact Borel.xPlus_mem_borel hC hind hq i (le_trans zero_le_one hm)
      · exact Borel.xMinus_mem_borel hC hind hq i hm
  refine smul_mem_of_isStable W.typeOne.1 hq' (N := T) ⟨fun i r t ht => ?_, fun i r t ht => ?_,
    fun y t ht => ?_⟩ a t ht
  · have h := hX 1 i r t ht
    rw [hact] at h
    exact h
  · have h := hX (-1) i r t ht
    rw [hact] at h
    exact h
  obtain ⟨s, i, m, hy⟩ : ∃ (s : ℤˣ) (i : I) (m : ℕ),
      (loopAction C q W W.typeOne.1 hq').cartan y = phiMode C q W s i m := by
    rcases y with ⟨i, m⟩ | ⟨i, m⟩
    exacts [⟨1, i, m, rfl⟩, ⟨-1, i, m, rfl⟩]
  rw [hy]
  change phi C q s i ((s : ℤ) * m) • t ∈ T
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [Nat.cast_zero, mul_zero, phi_zero, ← hact]
    exact hT _ (QuantumAffine.Borel.k C q s i).2 t ht
  have hzero : phi C q (-s) i ((s : ℤ) * m) = 0 := phi_eq_zero i (by
    rw [Units.val_neg, neg_mul, ← mul_assoc, ← Units.val_mul, Int.units_mul_self]
    simpa using hm)
  have e := LinearMap.congr_fun (map_x_commutator hπ i ((s : ℤ) * m) 0) t
  simp only [LinearMap.sub_apply, End.mul_apply, LinearMap.smul_apply, add_zero] at e
  have hmem := sub_mem (hX 1 i ((s : ℤ) * m) _ (hX (-1) i 0 t ht))
    (hX (-1) i 0 _ (hX 1 i ((s : ℤ) * m) t ht))
  rw [e] at hmem
  have hmem' := T.smul_mem ((qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ)) hmem
  rw [smul_smul, mul_inv_cancel₀ (by simpa using hq' i), one_smul] at hmem'
  rcases Int.units_eq_one_or s with rfl | rfl
  · rw [hzero, map_zero, LinearMap.zero_apply, sub_zero, hact] at hmem'
    exact hmem'
  · rw [neg_neg] at hzero
    rw [hzero, map_zero, LinearMap.zero_apply, zero_sub, neg_mem_iff, hact] at hmem'
    exact hmem'

variable {S : QuantumLoop C q →ₐ[ℂ] (End ℂ W)ᵐᵒᵖ} (hS : IsAntipodeAction S)

/-- The words of length `n` in the antipodes of the lowering modes, applied to a vector. -/
noncomputable def antipodeLayer (S : QuantumLoop C q →ₐ[ℂ] (End ℂ W)ᵐᵒᵖ) (w₀ : W) :
    ℕ → Submodule ℂ W
  | 0 => ℂ ∙ w₀
  | n + 1 => ⨆ a : I × ℤ,
    (antipodeLayer S w₀ n).map (S (toLoop C q (x C q (-1) a.1 a.2))).unop

include hS

/-- The antipode moves the weight spaces as the element does. -/
theorem antipode_mem_weightSpace {μ : I → ℤ} {u : QuantumLoop C q}
    (hu : u ∈ adWeight C (qPow C q) (loopK C q) μ) {y : I → ℤ} {w : W}
    (hw : w ∈ QuantumAffine.weightSpace C q W y) :
    (S u).unop w ∈ QuantumAffine.weightSpace C q W (y + C.toWeight μ) := fun i => by
  set c : ℂˣ := qPow C q i ^ C.toWeight μ i
  have hact : ∀ (s : ℤˣ) (t : W),
      W.loopEnd (toLoop C q (k C q s i)) t = k C q s i • t :=
    fun s t => Baxter.loopEnd_toLoop_apply W _ t
  have hinv : k C q 1 i * k C q (-1) i = 1 := k_mul_k_neg 1 i
  have hinv' : k C q (-1) i * k C q 1 i = 1 := by simpa using k_mul_k_neg (-1) i
  have hkw : k C q (-1) i • w = (((qPow C q i ^ y i)⁻¹ : ℂˣ) : ℂ) • w := by
    have h1 := congrArg (k C q (-1) i • ·) (hw i)
    simp only [← mul_smul, hinv', one_smul] at h1
    rw [smul_comm] at h1
    conv_rhs => rw [h1]
    rw [smul_smul, Units.inv_mul, one_smul]
  have hrel := congrArg MulOpposite.unop (congrArg S (mem_adWeight.1 hu i))
  rw [map_mul, map_smul, map_mul, loopK, kImage_val, hS.k_eq, MulOpposite.unop_mul,
    MulOpposite.unop_smul, MulOpposite.unop_mul, MulOpposite.unop_op] at hrel
  have h := congrArg (k C q 1 i • ·) (LinearMap.congr_fun hrel w)
  simp only [End.mul_apply, LinearMap.smul_apply, hact, hkw, map_smul] at h
  rw [smul_comm (k C q 1 i) (c : ℂ), smul_comm (k C q 1 i), ← mul_smul, hinv, one_smul] at h
  rw [← one_smul ℂ (k C q 1 i • (S u).unop w), ← Units.mul_inv (qPow C q i ^ y i), mul_smul, h,
    smul_smul, ← Units.val_mul, Pi.add_apply, zpow_add]

variable {y₀ : I → ℤ} {w₀ : W} (hw₀ : w₀ ∈ QuantumAffine.weightSpace C q W y₀)
  (hline : QuantumAffine.weightSpace C q W y₀ ≤ ℂ ∙ w₀)
include hw₀ hline

/-- The layers are stable under the antipodes of the Cartan generators. -/
theorem antipode_cartan_mem_layer (n : ℕ) :
    (∀ s i, ∀ t ∈ antipodeLayer S w₀ n,
        (S (toLoop C q (k C q s i))).unop t ∈ antipodeLayer S w₀ n) ∧
      ∀ i r, ∀ t ∈ antipodeLayer S w₀ n,
        (S (toLoop C q (h C q i r))).unop t ∈ antipodeLayer S w₀ n := by
  set S' : QuantumAffine C q →ₐ[ℂ] (End ℂ W)ᵐᵒᵖ := S.comp (toLoop C q)
  have hS' : S' (cHalf C q 1) = 1 := by rw [AlgHom.comp_apply, toLoop_cHalf, map_one]
  induction n with
  | zero =>
    have key : ∀ u : QuantumAffine C q, toLoop C q u ∈ adWeight C (qPow C q) (loopK C q) 0 →
        ∀ t ∈ antipodeLayer S w₀ 0, (S' u).unop t ∈ antipodeLayer S w₀ 0 := by
      intro u hu t ht
      refine hline ?_
      have hty : t ∈ QuantumAffine.weightSpace C q W y₀ :=
        (Submodule.span_singleton_le_iff_mem _ _).2 hw₀ ht
      have := antipode_mem_weightSpace hS hu hty
      rwa [C.toWeight_zero, add_zero] at this
    refine ⟨fun s i => key _ (mem_adWeight.2 fun a => ?_),
      fun i r => key _ (mem_adWeight.2 fun a => ?_)⟩
    · rw [loopK, kImage_val, ← map_mul, ← map_mul,
        (commute_k_of_commute (k_mul_k_comm i a) s).eq.symm, C.toWeight_zero, Pi.zero_apply,
        zpow_zero, Units.val_one, one_smul]
    · rw [loopK, kImage_val, ← map_mul, ← map_mul, k_mul_h_comm, C.toWeight_zero, Pi.zero_apply,
        zpow_zero, Units.val_one, one_smul]
  | succ n ih =>
    have hstep : ∀ a : I × ℤ, ∀ t ∈ antipodeLayer S w₀ n,
        (S' (x C q (-1) a.1 a.2)).unop t ∈ antipodeLayer S w₀ (n + 1) := fun a t ht =>
      (le_iSup (fun a : I × ℤ => (antipodeLayer S w₀ n).map
        (S (toLoop C q (x C q (-1) a.1 a.2))).unop) a) ⟨t, ht, rfl⟩
    obtain ⟨ihk, ihh⟩ := ih
    refine ⟨fun s i => ?_, fun i r => ?_⟩
    · change antipodeLayer S w₀ (n + 1) ≤ (antipodeLayer S w₀ (n + 1)).comap
        (S' (k C q s i)).unop
      refine iSup_le fun a => ?_
      rintro _ ⟨t, ht, rfl⟩
      have hk : (kMonomial C q (Finsupp.single i (s : ℤ)) : QuantumAffine C q) = k C q s i := by
        rw [kMonomial_single]
        rcases Int.units_eq_one_or s with rfl | rfl
        · rw [Units.val_one, zpow_one]; rfl
        · rw [Units.val_neg, Units.val_one, zpow_neg_one]; rfl
      have h := congrArg (fun u => (S' u).unop t)
        (kMonomial_mul_x (C := C) (q := q) (Finsupp.single i (s : ℤ)) (-1) a.1 a.2)
      simp only [hk, map_mul, map_smul, MulOpposite.unop_mul, MulOpposite.unop_smul,
        End.mul_apply, LinearMap.smul_apply] at h
      have hmem := hstep a _ (ihk s i t ht)
      rw [show (S (toLoop C q (k C q s i))).unop t = (S' (k C q s i)).unop t from rfl, h] at hmem
      change (S' (k C q s i)).unop ((S' (x C q (-1) a.1 a.2)).unop t) ∈ antipodeLayer S w₀ (n + 1)
      exact (Submodule.smul_mem_iff _ (Units.ne_zero _)).1 hmem
    · change antipodeLayer S w₀ (n + 1) ≤ (antipodeLayer S w₀ (n + 1)).comap
        (S' (h C q i r)).unop
      refine iSup_le fun a => ?_
      rintro _ ⟨t, ht, rfl⟩
      have e := LinearMap.congr_fun
        (congrArg MulOpposite.unop (map_h_commutator_x hS' (-1) i a.1 r a.2)) t
      simp only [MulOpposite.unop_sub, MulOpposite.unop_mul, MulOpposite.unop_smul,
        LinearMap.sub_apply, End.mul_apply, LinearMap.smul_apply] at e
      change (S' (h C q i r)).unop ((S' (x C q (-1) a.1 a.2)).unop t) ∈ antipodeLayer S w₀ (n + 1)
      rw [← sub_sub_cancel ((S' (x C q (-1) a.1 a.2)).unop ((S' (h C q i r)).unop t))
        ((S' (h C q i r)).unop ((S' (x C q (-1) a.1 a.2)).unop t)), e]
      exact sub_mem (hstep a _ (ihh i r t ht))
        (Submodule.smul_mem _ _ (hstep (a.1, (r : ℤ) + a.2) t ht))

/-- The span of the layers is stable under the antipode of everything. -/
theorem antipode_mem_iSup_layer
    (hraise : ∀ i, QuantumAffine.weightSpace C q W (y₀ + C.toWeight (Pi.single i 1)) = ⊥)
    (u : QuantumLoop C q) {t : W} (ht : t ∈ ⨆ n, antipodeLayer S w₀ n) :
    (S u).unop t ∈ ⨆ n, antipodeLayer S w₀ n := by
  set S' : QuantumAffine C q →ₐ[ℂ] (End ℂ W)ᵐᵒᵖ := S.comp (toLoop C q)
  have hS' : S' (cHalf C q 1) = 1 := by rw [AlgHom.comp_apply, toLoop_cHalf, map_one]
  set L := antipodeLayer S w₀
  set T := ⨆ n, L n
  have hLT : ∀ n, L n ≤ T := le_iSup L
  have hTminus : ∀ j r, T ≤ T.comap (S' (x C q (-1) j r)).unop := fun j r =>
    iSup_le fun n t ht => hLT (n + 1)
      ((le_iSup (fun a : I × ℤ => (L n).map (S (toLoop C q (x C q (-1) a.1 a.2))).unop) (j, r))
        ⟨t, ht, rfl⟩)
  have hphi : ∀ n s i m, L n ≤ (L n).comap (S' (phi C q s i m)).unop := by
    intro n s i m
    let U : Subalgebra ℂ (FreeAlgebra ℂ (Gen I)) :=
      { carrier := {u | L n ≤ (L n).comap (S' (mk C q u)).unop}
        mul_mem' := fun {u v} hu hv t ht => by
          simp only [Submodule.mem_comap, map_mul, MulOpposite.unop_mul, End.mul_apply]
          exact hv (hu ht)
        add_mem' := fun {u v} hu hv t ht => by
          simp only [Submodule.mem_comap, map_add, MulOpposite.unop_add, LinearMap.add_apply]
          exact add_mem (hu ht) (hv ht)
        algebraMap_mem' := fun c t ht => by
          simp only [Submodule.mem_comap, AlgHom.commutes, MulOpposite.algebraMap_apply,
            MulOpposite.unop_op, Module.algebraMap_end_apply]
          exact Submodule.smul_mem _ c ht }
    exact Algebra.adjoin_le (S := U) (by
      rintro _ (⟨⟨s, i⟩, rfl⟩ | ⟨⟨i, r⟩, rfl⟩)
      exacts [(antipode_cartan_mem_layer hS hw₀ hline n).1 s i,
        (antipode_cartan_mem_layer hS hw₀ hline n).2 i r]) (freePhi_mem_adjoin s i m)
  have hplus : ∀ n i r, L n ≤ T.comap (S' (x C q 1 i r)).unop := by
    intro n
    induction n with
    | zero =>
      intro i r
      refine (Submodule.span_singleton_le_iff_mem _ _).2 ?_
      have := antipode_mem_weightSpace hS (map_x_mem_adWeight (toLoop C q) 1 i r) hw₀
      rw [Units.val_one, one_smul, hraise i, Submodule.mem_bot] at this
      rw [Submodule.mem_comap, show (S' (x C q 1 i r)).unop w₀ = 0 from this]
      exact zero_mem _
    | succ n ih =>
      intro i r
      refine iSup_le fun a => ?_
      rintro _ ⟨t, ht, rfl⟩
      obtain ⟨b, l⟩ := a
      rcases eq_or_ne i b with rfl | hib
      · have e := LinearMap.congr_fun
          (congrArg MulOpposite.unop (map_x_commutator hS' i r l)) t
        simp only [MulOpposite.unop_sub, MulOpposite.unop_mul, MulOpposite.unop_smul,
          LinearMap.sub_apply, End.mul_apply, LinearMap.smul_apply] at e
        have hp : ∀ s, (S' (phi C q s i (r + l))).unop t ∈ T := fun s =>
          hLT n (Submodule.mem_comap.1 (hphi n s i (r + l) ht))
        have hm : (S' (x C q (-1) i l)).unop ((S' (x C q 1 i r)).unop t) ∈ T :=
          Submodule.mem_comap.1 (hTminus i l (Submodule.mem_comap.1 (ih i r ht)))
        change (S' (x C q 1 i r)).unop ((S' (x C q (-1) i l)).unop t) ∈ T
        rw [← sub_sub_cancel ((S' (x C q (-1) i l)).unop ((S' (x C q 1 i r)).unop t))
          ((S' (x C q 1 i r)).unop ((S' (x C q (-1) i l)).unop t)), e]
        exact sub_mem hm (Submodule.smul_mem _ _ (sub_mem (hp 1) (hp (-1))))
      · have e := congrArg (fun u => (S' u).unop t) (x_mul_x_of_ne (q := q) hib r l)
        simp only [map_mul, MulOpposite.unop_mul, End.mul_apply] at e
        change (S' (x C q 1 i r)).unop ((S' (x C q (-1) b l)).unop t) ∈ T
        rw [← e]
        exact hTminus b l (ih i r ht)
  obtain ⟨u, rfl⟩ := RingQuot.mkAlgHom_surjective ℂ (LoopRel C q) u
  obtain ⟨u, rfl⟩ := mk_surjective (C := C) (q := q) u
  change (S' (mk C q u)).unop t ∈ T
  induction u using FreeAlgebra.induction generalizing t with
  | grade0 c =>
    rw [AlgHom.commutes, AlgHom.commutes, MulOpposite.algebraMap_apply, MulOpposite.unop_op,
      Module.algebraMap_end_apply]
    exact Submodule.smul_mem _ c ht
  | grade1 g =>
    rcases g with ⟨s, i, r⟩ | ⟨i, r⟩ | ⟨s, i⟩ | s
    · rcases Int.units_eq_one_or s with rfl | rfl
      exacts [(iSup_le fun n => hplus n i r : T ≤ _) ht, hTminus i r ht]
    · exact (iSup_le fun n t ht => hLT n ((antipode_cartan_mem_layer hS hw₀ hline n).2 i r t ht) :
        T ≤ T.comap (S' (h C q i r)).unop) ht
    · exact (iSup_le fun n t ht => hLT n ((antipode_cartan_mem_layer hS hw₀ hline n).1 s i t ht) :
        T ≤ T.comap (S' (k C q s i)).unop) ht
    · have hc : S' (cHalf C q s) = 1 := by
        rcases Int.units_eq_one_or s with rfl | rfl
        · exact hS'
        · have := congrArg S' (mk_eq_of_rel (C := C) (q := q) (u := freeC 1 * freeC (-1))
            (v := 1) (.inl ⟨1, rfl, rfl⟩))
          rwa [map_mul, map_mul, show S' (mk C q (freeC 1)) = 1 from hS', one_mul, map_one,
            map_one] at this
      change (S' (cHalf C q s)).unop t ∈ T
      rwa [hc, MulOpposite.unop_one, End.one_apply]
  | mul a b ha hb =>
    rw [map_mul, map_mul, MulOpposite.unop_mul, End.mul_apply]
    exact hb (ha ht)
  | add a b ha hb =>
    rw [map_add, map_add, MulOpposite.unop_add, LinearMap.add_apply]
    exact add_mem (ha ht) (hb ht)

/-- **Spanning from the top.** A linear map on a simple module with top vector `w₀` that kills
`w₀` and the images of all `S(x⁻_{j,r})` vanishes. -/
theorem eq_zero_of_comp_antipode_xMinus [IsSimpleModule (QuantumAffine C q) W]
    (hq : ¬ IsOfFinOrder q) (hC : C.IsFiniteType) (hind : C.IsIndecomposable) (hw0 : w₀ ≠ 0)
    (hraise : ∀ i, QuantumAffine.weightSpace C q W (y₀ + C.toWeight (Pi.single i 1)) = ⊥)
    {X : Type*} [AddCommGroup X] [Module ℂ X] {f : W →ₗ[ℂ] X} (hf0 : f w₀ = 0)
    (hf : ∀ j r w, f ((S (toLoop C q (x C q (-1) j r))).unop w) = 0) : f = 0 := by
  set T := ⨆ n, antipodeLayer S w₀ n
  have hall : ∀ u, ∀ t ∈ T, (S u).unop t ∈ T := fun u t ht =>
    antipode_mem_iSup_layer hS hw₀ hline hraise u ht
  have hk : ∀ (s : ℤˣ) (i : I), ∀ t ∈ T,
      W.loopEnd (toLoop C q (k C q s i)) t ∈ T := fun s i t ht => by
    have := hall (toLoop C q (k C q (-s) i)) t ht
    rwa [hS.k_eq, MulOpposite.unop_op, neg_neg] at this
  let U : Subalgebra ℂ (QuantumLoop C q) :=
    { carrier := {u | ∀ t ∈ T, W.loopEnd u t ∈ T}
      mul_mem' := fun {u v} hu hv t ht => by
        rw [map_mul, End.mul_apply]
        exact hu _ (hv t ht)
      add_mem' := fun {u v} hu hv t ht => by
        rw [map_add, LinearMap.add_apply]
        exact add_mem (hu t ht) (hv t ht)
      algebraMap_mem' := fun c t ht => by
        rw [AlgHom.commutes, Module.algebraMap_end_apply]
        exact Submodule.smul_mem _ c ht }
  have hUmono : ∀ μ : I →₀ ℤ, toLoop C q (kMonomial C q μ : (QuantumAffine C q)ˣ) ∈ U := by
    intro μ
    induction μ using Finsupp.induction with
    | zero => simp [one_mem]
    | single_add i n ν _ _ ih =>
      rw [kMonomial_add, Units.val_mul, map_mul, kMonomial_single]
      refine mul_mem ?_ ih
      rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
      · rw [zpow_natCast, Units.val_pow_eq_pow_val, map_pow]
        exact pow_mem (show toLoop C q (k C q 1 i) ∈ U from hk 1 i) m
      · rw [zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val, map_pow]
        exact pow_mem (show toLoop C q (k C q (-1) i) ∈ U from hk (-1) i) m
  have hnode : ∀ (p : {p : List I × I // IsHighestRootPath C p.1 p.2}) (o : Option I),
      ((Borel.nodeLetter (C := C) (q := q) p o : borel C q) : QuantumLoop C q) ∈ U := by
    intro p o t ht
    have hK : (nodeK C q 1 o : QuantumLoop C q) ∈ U := by
      cases o with
      | some i => exact (show toLoop C q (k C q 1 i) ∈ U from hk 1 i)
      | none => exact hUmono _
    have hKK : W.loopEnd (nodeK C q 1 o : QuantumLoop C q) *
        W.loopEnd (nodeK C q (-1) o : QuantumLoop C q) = 1 := by
      rw [← map_mul, ← Subalgebra.coe_mul, nodeK_eq_torus, nodeK_eq_torus, torus_mul_torus,
        Units.val_one, one_smul, Units.val_neg, Units.val_one, neg_one_smul, add_neg_cancel,
        torus_zero, Subalgebra.coe_one, map_one]
    have hmem := neg_mem (hK _ (hall (Borel.nodeLetter (q := q) p o : QuantumLoop C q) t ht))
    rwa [hS.e_eq, MulOpposite.unop_op, LinearMap.neg_apply, map_neg, neg_neg, End.mul_apply,
      ← End.mul_apply, hKK, End.one_apply] at hmem
  have hborel : borel C q ≤ U := Algebra.adjoin_le <| by
    rintro _ (⟨s, i, rfl⟩ | ⟨i, rfl⟩ | ⟨l, j, hp, rfl⟩)
    · exact hk s i
    · obtain ⟨l, j, hp⟩ := Borel.exists_isHighestRootPath (q := q) hC hind hq
      exact hnode ⟨(l, j), hp⟩ (some i)
    · exact hnode ⟨(l, j), hp⟩ none
  let T' : Submodule (QuantumAffine C q) W :=
    { T with smul_mem' := fun a _ hv =>
        smul_mem_of_borel_mem hq hC hind (T := T) (fun u hu => hborel hu) a hv }
  have htop : T = ⊤ := by
    rcases eq_bot_or_eq_top T' with h | h
    · have hm : w₀ ∈ T' := le_iSup (antipodeLayer S w₀) 0 (Submodule.mem_span_singleton_self w₀)
      rw [h, Submodule.mem_bot] at hm
      exact absurd hm hw0
    · exact eq_top_iff.2 fun w _ => (h.symm ▸ Submodule.mem_top : w ∈ T')
  have hker : T ≤ LinearMap.ker f := iSup_le fun n => by
    cases n with
    | zero => exact (Submodule.span_singleton_le_iff_mem _ _).2 (LinearMap.mem_ker.2 hf0)
    | succ n =>
      refine iSup_le fun a => ?_
      rintro _ ⟨t, -, rfl⟩
      exact LinearMap.mem_ker.2 (hf a.1 a.2 t)
  rw [htop] at hker
  exact LinearMap.ext fun w => hker Submodule.mem_top

end GarsideBaxter.Transfer
