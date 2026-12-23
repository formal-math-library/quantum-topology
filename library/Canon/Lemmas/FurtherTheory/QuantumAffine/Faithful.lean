/-
Type 1 modules separate the elements of the two Borel algebras.
-/
import Canon.Lemmas.GarsideBaxter.Baxter.Restrict
import Canon.Lemmas.GarsideBaxter.Loop.NodeZeroPair
import Canon.Lemmas.QuantumAffine.Borel.RMatrix

/-!
# The Borel algebras act faithfully on type 1 modules

For `C` indecomposable of finite type and `q` no root of unity an element of `U_q(𝔟)` or of
`U_q(𝔟⁻)` that acts by zero on every finite-dimensional type 1 module is zero.  The same holds for
combinations of points of the torus with such elements as coefficients, as long as no two points
differ by a monomial in the `k_i`.  The automorphism `x^±_{i,r} ↦ x^∓_{i,-r}`, `k_i ↦ k_i⁻¹`
exchanges the two algebras.

## Main statements

* `FurtherTheory.eq_zero_of_sum_torus_smul_borel`: the case of `U_q(𝔟)`.
* `FurtherTheory.eq_zero_of_sum_torus_smul_adjoin_nodeF`: the case of `U_q(𝔟⁻)`, which is generated
  by the `f_i` and `k_i^{±1}`.
* `FurtherTheory.eq_zero_of_sum_torus_smul`: a finite sum `∑ u^y T_y` that vanishes on the torus has
  no terms.
-/

open Module QuantumGroup QuantumGroup.QuantumAffine QuantumGroup.QuantumAffine.Loop
open _root_.QuantumAffine GarsideBaxter.Loop

namespace FurtherTheory

/-- A finite sum `∑ u^y T_y` over weights `y` that vanishes at every point `u` of the torus has no
terms. -/
theorem eq_zero_of_sum_torus_smul {I M : Type*} [Fintype I] [AddCommGroup M] [Module ℂ M]
    {S : Finset (I → ℤ)} {T : (I → ℤ) → M}
    (h : ∀ u : I → ℂˣ, ∑ y ∈ S, ((∏ i, u i ^ y i : ℂˣ) : ℂ) • T y = 0) {y : I → ℤ} (hy : y ∈ S) :
    T y = 0 := by
  classical
  let χ : (I → ℤ) → (I → ℂˣ) →* ℂ := fun y => (Units.coeHom ℂ).comp
    { toFun u := ∏ i, u i ^ y i
      map_one' := by simp
      map_mul' u v := by simp [mul_zpow, Finset.prod_mul_distrib] }
  have hχ : Function.Injective χ := fun y z e => funext fun i => by
    have h2 := congrArg norm (DFunLike.congr_fun e (Pi.mulSingle i (Units.mk0 2 two_ne_zero)))
    simp only [χ, MonoidHom.comp_apply, MonoidHom.coe_mk, OneHom.coe_mk, Units.coeHom_apply] at h2
    rw [Finset.prod_eq_single i (fun j _ hj => by simp [hj]) (by simp),
      Finset.prod_eq_single i (fun j _ hj => by simp [hj]) (by simp), Pi.mulSingle_eq_same] at h2
    exact zpow_right_injective₀ (a := (2 : ℝ)) two_pos (by norm_num) (by simpa using h2)
  refine (Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun φ => ?_
  refine linearIndependent_iff'.1 ((linearIndependent_monoidHom (I → ℂˣ) ℂ).comp χ hχ) S
    (fun y => φ (T y)) (funext fun u => ?_) y hy
  simpa [χ, mul_comm] using congrArg φ (h u)

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}

omit [Fintype I] [DecidableEq I] in
/-- The twist of a type 1 module by the exchange of the two halves of the loop algebra. -/
theorem exists_twist_swap (W : TypeOneModule C q) :
    ∃ (W' : TypeOneModule C q) (e : W ≃ₗ[ℂ] W'),
      (∀ (X : QuantumLoop C q) (w : W),
        W'.loopEnd X (e w) = e (W.loopEnd (GarsideBaxter.Loop.swap C q X) w)) ∧
      ∀ ν, ∀ w ∈ QuantumAffine.weightSpace C q W ν,
        e w ∈ QuantumAffine.weightSpace C q W' (-ν) := by
  let ρ : QuantumAffine C q →ₐ[ℂ] End ℂ W :=
    (W.loopEnd.comp (GarsideBaxter.Loop.swap C q)).comp (toLoop C q)
  have hρ : ∀ u w, ρ u w = W.loopEnd (GarsideBaxter.Loop.swap C q (toLoop C q u)) w :=
    fun _ _ => rfl
  have hwt : ∀ ν, ∀ w ∈ QuantumAffine.weightSpace C q W ν,
      RepModule.of ρ w ∈ QuantumAffine.weightSpace C q (RepModule ρ) (-ν) := fun ν v hv i => by
    show RepModule.of ρ (ρ (k C q 1 i) v) = _
    have hk : k C q (-1) i * k C q 1 i = 1 := by
      simpa using k_mul_k_neg (C := C) (q := q) (-1) i
    have e := congrArg (k C q (-1) i • ·)
      (show k C q 1 i • v = ((qPow C q i ^ ν i : ℂˣ) : ℂ) • v from hv i)
    simp only [← mul_smul, hk, one_smul, smul_comm (k C q (-1) i)] at e
    have h : k C q (-1) i • v = (((qPow C q i ^ ν i)⁻¹ : ℂˣ) : ℂ) • v := by
      conv_rhs => rw [e]
      rw [smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
    rw [hρ, swap_k, GarsideBaxter.Baxter.loopEnd_toLoop_apply, h, Pi.neg_apply, zpow_neg]
    exact (RepModule.of ρ).map_smul _ v
  have htype : IsTypeOne C q (RepModule ρ) := by
    refine ⟨fun t => ?_, Submodule.eq_top_iff'.2 fun t => ?_⟩
    · show RepModule.of ρ (ρ (cHalf C q 1) ((RepModule.of ρ).symm t)) = t
      rw [hρ, show toLoop C q (cHalf C q 1) = 1 from
        (RingQuot.mkAlgHom_rel ℂ ⟨rfl, rfl⟩).trans (map_one _), map_one, map_one]
      exact (RepModule.of ρ).apply_symm_apply t
    · obtain ⟨w, rfl⟩ := (RepModule.of ρ).surjective t
      have hw : w ∈ ⨆ y, weightSpace C q W y := W.typeOne.2 ▸ Submodule.mem_top
      induction hw using Submodule.iSup_induction' with
      | mem y v hv => exact Submodule.mem_iSup_of_mem (-y) (hwt y v hv)
      | zero => rw [map_zero]; exact zero_mem _
      | add u v _ _ hu hv => rw [map_add]; exact add_mem hu hv
  have hfin : Module.Finite ℂ (RepModule ρ) := inferInstanceAs (Module.Finite ℂ W)
  let W' : TypeOneModule C q := ⟨RepModule ρ, htype⟩
  refine ⟨W', RepModule.of ρ, fun X w => ?_, hwt⟩
  obtain ⟨u, rfl⟩ : ∃ u, toLoop C q u = X := RingQuot.mkAlgHom_surjective ℂ _ X
  exact GarsideBaxter.Baxter.loopEnd_toLoop_apply W' u (RepModule.of ρ w)

variable (hC : C.IsFiniteType) (hind : C.IsIndecomposable) (hq : ¬ IsOfFinOrder q)
include hC hind hq

/-- **The Borel algebra and the torus are independent on type 1 modules**, up to the `k_i`: let the
point `t` of the torus act on the vectors of weight `ν` as `∏ t_i^{ν_i}`.  If `∑ X_a t_a` is zero on
every type 1 module, where the `X_a` are elements of `U_q(𝔟)` and no two of the `t_a` differ by a
monomial in the `k_i`, then the `X_a` are zero. -/
theorem eq_zero_of_sum_torus_smul_borel {ι : Type*} {S : Finset ι} {t : ι → I → ℂˣ}
    (ht : ∀ a ∈ S, ∀ b ∈ S, ∀ μ : I → ℤ, (∀ i, t a i = qPow C q i ^ μ i * t b i) → a = b)
    {X : ι → QuantumLoop C q} (hX : ∀ a, X a ∈ QuantumAffine.borel C q)
    (h0 : ∀ (W : TypeOneModule C q) (ν : I → ℤ), ∀ w ∈ QuantumAffine.weightSpace C q W ν,
      ∑ a ∈ S, ((∏ i, t a i ^ ν i : ℂˣ) : ℂ) • W.loopEnd (X a) w = 0) {a : ι} (ha : a ∈ S) :
    X a = 0 := by
  classical
  obtain ⟨e₀, f₀, hpair⟩ := exists_isNodeZeroPair (C := C) hC hind hq
  obtain ⟨l, j, d, hpath, -, he⟩ := exists_path_nodeE hpair
  let L : ((I → ℤ) →₀ (List (Option I) →₀ ℂ)) →ₗ[ℂ] QuantumAffine C q :=
    Finsupp.lsum ℂ fun ν => (LinearMap.mulRight ℂ (kWeight C q ν : QuantumAffine C q)).comp
      (Words.eval (affineE C q l j))
  have hL (a : ι) : ∃ p, toLoop C q (L p) = X a := by
    obtain ⟨_, ⟨p, rfl⟩, h⟩ : X a ∈ L.range.map (toLoop C q).toLinearMap := by
      refine (Submodule.span_le.2 ?_ : wordSpan C q e₀ ≤ _) (borel_le_wordSpan hpair hC hq (hX a))
      rintro _ ⟨⟨w, μ⟩, rfl⟩
      refine ⟨_, ⟨Finsupp.single μ (Finsupp.single w (w.map d).prod), rfl⟩, ?_⟩
      have hw : ∀ w : List (Option I), ((w.map (nodeE C q e₀)).prod : QuantumLoop C q) =
          (w.map d).prod • toLoop C q (w.map (affineE C q l j)).prod := fun w => by
        induction w with
        | nil => simp
        | cons o w ih => simp [he, ih, smul_smul, mul_comm]
      simp [L, Words.eval_single, hw, kmono, kWeight]
    exact ⟨p, h⟩
  choose p hp using hL
  rw [← hp a]
  refine (congrArg _ (Finsupp.lsum_apply ..)).trans ?_
  rw [Finsupp.sum, map_sum]
  refine Finset.sum_eq_zero fun μ hμ => ?_
  show toLoop C q (Words.eval (affineE C q l j) (p a μ) * (kWeight C q μ : QuantumAffine C q)) = 0
  rw [map_mul, toLoop_eval_affineE_eq_zero hC hind hq hpath (mem_radical_of_mem_moduleKernel hC hind
    hq hpath (mem_moduleKernel_of_torus_sum hC hind hq hpath (S := S.sigma fun a => (p a).support)
      (t := fun b i => qPow C q i ^ b.2 i * t b.1 i) ?_ (fun b => p b.1 b.2) (fun M ν m hm => ?_)
      (a := ⟨a, μ⟩) (Finset.mem_sigma.2 ⟨ha, hμ⟩))), zero_mul]
  · rintro ⟨b, β⟩ hb ⟨c, γ⟩ hc e
    replace e (i : I) : qPow C q i ^ β i * t b i = qPow C q i ^ γ i * t c i := congrFun e i
    obtain rfl := ht b (Finset.mem_sigma.1 hb).1 c (Finset.mem_sigma.1 hc).1 (γ - β) fun i => by
      rw [Pi.sub_apply, zpow_sub, mul_right_comm, ← e, mul_right_comm, mul_inv_cancel, one_mul]
    exact congrArg _ (injective_qPow_zpow C q hq (funext fun i => mul_right_cancel (e i)))
  · refine Eq.trans ?_ (h0 M ν m hm)
    refine (Finset.sum_sigma ..).trans (Finset.sum_congr rfl fun b _ => ?_)
    rw [← hp b, GarsideBaxter.Baxter.loopEnd_toLoop_apply, Finsupp.lsum_apply, Finsupp.sum,
      Finset.sum_smul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [LinearMap.comp_apply, LinearMap.mulRight_apply, mul_smul,
      kWeight_smul_of_eigenvector C q hm]
    rw [smul_comm (Words.eval _ _), smul_smul, ← Units.val_mul, ← Finset.prod_mul_distrib]
    simp only [mul_zpow, mul_comm, zpow_comm _ (μ _)]

/-- **The opposite Borel algebra and the torus are independent on type 1 modules**, up to the
`k_i`. -/
theorem eq_zero_of_sum_torus_smul_adjoin_nodeF {e₀ : borel C q} {f₀ : QuantumLoop C q}
    (hp : IsNodeZeroPair C q e₀ f₀) {ι : Type*} {S : Finset ι} {t : ι → I → ℂˣ}
    (ht : ∀ a ∈ S, ∀ b ∈ S, ∀ μ : I → ℤ, (∀ i, t a i = qPow C q i ^ μ i * t b i) → a = b)
    {X : ι → QuantumLoop C q} (hX : ∀ a, X a ∈ Algebra.adjoin ℂ (Set.range (nodeF C q f₀) ∪
      Set.range fun p : ℤˣ × I => toLoop C q (k C q p.1 p.2)))
    (h0 : ∀ (W : TypeOneModule C q) (ν : I → ℤ), ∀ w ∈ QuantumAffine.weightSpace C q W ν,
      ∑ a ∈ S, ((∏ i, t a i ^ ν i : ℂˣ) : ℂ) • W.loopEnd (X a) w = 0) {a : ι} (ha : a ∈ S) :
    X a = 0 := by
  have hmem (a : ι) : GarsideBaxter.Loop.swap C q (X a) ∈ QuantumAffine.borel C q := by
    refine (Algebra.adjoin_le (S := (QuantumAffine.borel C q).comap (swap C q)) ?_) (hX a)
    rintro _ (⟨_ | i, rfl⟩ | ⟨⟨s, i⟩, rfl⟩)
    · obtain ⟨l, j, hl, -, ⟨c, rfl⟩, -⟩ := hp
      obtain ⟨d, hd⟩ := exists_swap_fZero_eq (q := q) hC hq l j
      show swap C q ((c : ℂ) • toLoop C q (fZero C q l j)) ∈ QuantumAffine.borel C q
      rw [map_smul, hd]
      exact Subalgebra.smul_mem _ (Subalgebra.smul_mem _
        (Algebra.subset_adjoin (.inr (.inr ⟨l, j, hl, rfl⟩))) _) _
    · show swap C q (toLoop C q (x C q (-1) i 0)) ∈ QuantumAffine.borel C q
      rw [swap_x, neg_neg, neg_zero]
      exact (Borel.e C q i).2
    · show swap C q (toLoop C q (k C q s i)) ∈ QuantumAffine.borel C q
      rw [swap_k]
      exact (Borel.k C q (-s) i).2
  rw [← swap_swap (C := C) (q := q) (X a), eq_zero_of_sum_torus_smul_borel hC hind hq
    (t := fun a i => (t a i)⁻¹) (fun b hb c hc μ h => ht b hb c hc (-μ) fun i => ?_) hmem
    (fun W ν w hw => ?_) ha, map_zero]
  · rw [← inv_inj, h, Pi.neg_apply, zpow_neg, mul_inv, inv_inv]
  · obtain ⟨W', e, he, hwt⟩ := exists_twist_swap W
    refine e.map_eq_zero_iff.1 (Eq.trans ?_ (h0 W' (-ν) (e w) (hwt ν w hw)))
    simp [he]

end FurtherTheory
