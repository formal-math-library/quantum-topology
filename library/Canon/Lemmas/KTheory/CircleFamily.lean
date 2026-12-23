/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FamilyRep
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
# A family of representations of the circle that turns round a circle

On `ℓ²(ℤ)` the circle acts by `e_m ↦ z^m e_m`, and the shift `e_m ↦ e_(m+c)` carries this
representation to itself times the character `z ↦ z^(-c)`.  The shift is a product of two
reflections, each joined to the identity by a norm continuous path of unitary operators; the
representation moved along the path gives, over any space with a map to the circle that the
group fixes, a family of representations.

## Main definitions

* `KTheory.Winding.diagRep`: the representation of the circle.
* `KTheory.Winding.path`: the path from the identity to the shift.
* `KTheory.Winding.familyRep`: the family of representations.
-/

noncomputable section

open Topology
open scoped lp

namespace KTheory.Winding

/-- The Hilbert space `ℓ²(ℤ)`. -/
abbrev Space : Type := ℓ²(ℤ, ℂ)

instance : Nontrivial Space :=
  ⟨⟨lp.single 2 0 (1 : ℂ), 0, fun h => by
    simpa using congrArg (fun f : Space => f 0) h⟩⟩

/-- A permutation of the coordinates with phases, `f ↦ (m ↦ d m * f (σ m))`. -/
def phasePerm (σ : Equiv.Perm ℤ) (d : ℤ → Circle) : Space →L[ℂ] Space :=
  have hp : 0 < (2 : ENNReal).toReal := by norm_num
  LinearMap.mkContinuous
    { toFun := fun f => ⟨fun x => (d x : ℂ) * f (σ x), (memℓp_gen_iff hp).2 (by
        simpa only [Complex.norm_mul, Circle.norm_coe, one_mul, Function.comp_def] using
          (σ.summable_iff (f := fun y => ‖f y‖ ^ (2 : ENNReal).toReal)).2
            ((memℓp_gen_iff hp).1 (lp.memℓp f)))⟩
      map_add' := fun f g => lp.ext <| funext fun x => by
        simp only [AddSubgroup.coe_add, PreLp.add_apply, mul_add]; rfl
      map_smul' := fun c f => lp.ext <| funext fun x => by
        simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_left_comm, RingHom.id_apply] }
    1 fun f => le_of_eq <| by
      rw [one_mul, lp.norm_eq_tsum_rpow hp, lp.norm_eq_tsum_rpow hp]
      congr 1
      simpa only [LinearMap.coe_mk, AddHom.coe_mk, Complex.norm_mul, Circle.norm_coe, one_mul]
        using σ.tsum_eq fun y => ‖f y‖ ^ (2 : ENNReal).toReal

/-- The coordinates of a permuted vector. -/
theorem phasePerm_apply (σ : Equiv.Perm ℤ) (d : ℤ → Circle) (f : Space) (x : ℤ) :
    phasePerm σ d f x = (d x : ℂ) * f (σ x) :=
  rfl

/-- Composition of phased permutations. -/
theorem phasePerm_mul (σ σ' : Equiv.Perm ℤ) (d d' : ℤ → Circle) :
    phasePerm σ d * phasePerm σ' d' = phasePerm (σ.trans σ') (fun x => d x * d' (σ x)) := by
  refine ContinuousLinearMap.ext fun f => lp.ext (funext fun x => ?_)
  simp only [mul_apply_eq_comp, phasePerm_apply, Equiv.trans_apply, Circle.coe_mul, mul_assoc]

/-- The identity. -/
theorem phasePerm_one : phasePerm (Equiv.refl ℤ) (fun _ => 1) = 1 := by
  refine ContinuousLinearMap.ext fun f => lp.ext (funext fun x => ?_)
  simp [phasePerm_apply]

/-- A phased permutation preserves the inner product. -/
theorem inner_phasePerm (σ : Equiv.Perm ℤ) (d : ℤ → Circle) (f g : Space) :
    inner ℂ (phasePerm σ d f) (phasePerm σ d g) = inner ℂ f g := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum, ← σ.tsum_eq fun y => inner ℂ (f y) (g y)]
  refine tsum_congr fun x => ?_
  simp only [phasePerm_apply, RCLike.inner_apply, map_mul, ← Circle.coe_inv_eq_conj,
    Circle.coe_inv]
  field_simp

/-- The adjoint is the inverse phased permutation. -/
theorem star_phasePerm (σ : Equiv.Perm ℤ) (d : ℤ → Circle) :
    star (phasePerm σ d) = phasePerm σ.symm (fun x => (d (σ.symm x))⁻¹) := by
  rw [ContinuousLinearMap.star_eq_adjoint]
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun f g => ?_).symm
  have hinv : phasePerm σ d (phasePerm σ.symm (fun x => (d (σ.symm x))⁻¹) f) = f := by
    rw [← mul_apply_eq_comp, phasePerm_mul]
    refine lp.ext (funext fun x => ?_)
    simp [phasePerm_apply]
  conv_rhs => rw [← hinv]
  rw [inner_phasePerm]

/-- A phased permutation is unitary. -/
theorem phasePerm_mem_unitary (σ : Equiv.Perm ℤ) (d : ℤ → Circle) :
    phasePerm σ d ∈ unitary (Space →L[ℂ] Space) := by
  rw [Unitary.mem_iff, star_phasePerm, phasePerm_mul, phasePerm_mul]
  constructor <;>
    refine ContinuousLinearMap.ext fun f => lp.ext (funext fun x => ?_) <;>
    simp [phasePerm_apply]

/-- The representation `e_m ↦ z^m e_m` of the circle. -/
def diagRep : Circle →* unitary (Space →L[ℂ] Space) where
  toFun z := ⟨phasePerm (Equiv.refl ℤ) (fun m => z ^ m), phasePerm_mem_unitary _ _⟩
  map_one' := Subtype.ext <| by simpa using phasePerm_one
  map_mul' z z' := Subtype.ext <| by
    show phasePerm _ _ = phasePerm _ _ * phasePerm _ _
    rw [phasePerm_mul]
    simp [mul_zpow]

/-- Its coordinates. -/
theorem diagRep_apply (z : Circle) (f : Space) (m : ℤ) :
    (diagRep z : Space →L[ℂ] Space) f m = ((z ^ m : Circle) : ℂ) * f m :=
  rfl

/-- The representation is strongly continuous. -/
theorem continuous_diagRep (v : Space) :
    Continuous fun z : Circle => (diagRep z : Space →L[ℂ] Space) v := by
  have hs := lp.hasSum_single (E := fun _ : ℤ => ℂ) (by norm_num : (2 : ENNReal) ≠ ⊤) v
  let F : Finset ℤ → Circle → Space := fun s z =>
    (diagRep z : Space →L[ℂ] Space) (∑ i ∈ s, lp.single 2 i (v i))
  have hF : ∀ s, Continuous (F s) := by
    intro s
    simp only [F, map_sum]
    refine continuous_finsetSum _ fun i _ => ?_
    have he : (fun z : Circle => (diagRep z : Space →L[ℂ] Space) (lp.single 2 i (v i))) =
        fun z : Circle => ((z ^ i : Circle) : ℂ) • (lp.single 2 i (v i) : Space) :=
      funext fun z => lp.ext (funext fun m => by
        rw [diagRep_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
        rcases eq_or_ne m i with rfl | hm
        · rfl
        · rw [lp.single_apply_ne (E := fun _ : ℤ => ℂ) 2 i (v i) hm, mul_zero, mul_zero])
    rw [he]
    exact Continuous.smul (continuous_subtype_val.comp
      (continuous_zpow i : Continuous fun z : Circle => z ^ i)) continuous_const
  refine (Metric.tendstoUniformly_iff.2 fun ε hε => ?_ : TendstoUniformly F
    (fun z => (diagRep z : Space →L[ℂ] Space) v) Filter.atTop).continuous
      (Filter.Frequently.of_forall hF)
  refine (Metric.tendsto_nhds.1 hs ε hε).mono fun s hs' z => ?_
  rw [dist_eq_norm, ← map_sub, Unitary.norm_map, ← dist_eq_norm, dist_comm]
  exact hs'

/-- The reflection `e_m ↦ e_(c-m)`. -/
def reflection (c : ℤ) : Space →L[ℂ] Space :=
  phasePerm (Equiv.subLeft c) fun _ => 1

/-- A reflection is an involution. -/
theorem reflection_mul_self (c : ℤ) : reflection c * reflection c = 1 := by
  rw [reflection, phasePerm_mul, ← phasePerm_one]
  refine ContinuousLinearMap.ext fun f => lp.ext (funext fun x => ?_)
  simp [phasePerm_apply]

/-- A reflection is self-adjoint. -/
theorem star_reflection (c : ℤ) : star (reflection c) = reflection c := by
  rw [reflection, star_phasePerm]
  refine ContinuousLinearMap.ext fun f => lp.ext (funext fun x => ?_)
  simp [phasePerm_apply, sub_eq_neg_add]

/-- The weight `(1 + e^(π i t)) / 2` of the identity in the path to a reflection. -/
def fixWeight (t : ℝ) : ℂ :=
  (1 + Complex.exp (Real.pi * t * Complex.I)) / 2

/-- The weight `(1 - e^(π i t)) / 2` of the reflection. -/
def turnWeight (t : ℝ) : ℂ :=
  (1 - Complex.exp (Real.pi * t * Complex.I)) / 2

/-- The path from the identity to a reflection. -/
def halfPath (c : ℤ) (t : ℝ) : Space →L[ℂ] Space :=
  fixWeight t • 1 + turnWeight t • reflection c

/-- The path consists of unitary operators. -/
theorem halfPath_mem_unitary (c : ℤ) (t : ℝ) : halfPath c t ∈ unitary (Space →L[ℂ] Space) := by
  set e := Complex.exp (Real.pi * t * Complex.I) with he
  have hc : starRingEnd ℂ e * e = 1 := by
    rw [Complex.conj_mul', he, Complex.norm_exp]
    simp
  have h1 : starRingEnd ℂ (fixWeight t) * fixWeight t +
      starRingEnd ℂ (turnWeight t) * turnWeight t = 1 := by
    simp only [fixWeight, turnWeight, ← he, map_div₀, map_add, map_sub, map_one, map_ofNat]
    linear_combination hc / 2
  have h2 : starRingEnd ℂ (fixWeight t) * turnWeight t +
      starRingEnd ℂ (turnWeight t) * fixWeight t = 0 := by
    simp only [fixWeight, turnWeight, ← he, map_div₀, map_add, map_sub, map_one, map_ofNat]
    linear_combination -hc / 2
  have key : ∀ a b a' b' : ℂ, (a • (1 : Space →L[ℂ] Space) + b • reflection c) *
      (a' • 1 + b' • reflection c) =
        (a * a' + b * b') • 1 + (a * b' + b * a') • reflection c := fun a b a' b' => by
    simp only [add_mul, mul_add, smul_mul_smul_comm, one_mul, mul_one, reflection_mul_self,
      add_smul]
    abel
  rw [Unitary.mem_iff, halfPath, star_add, star_smul, star_smul, star_one, star_reflection, key,
    key]
  simp only [Complex.star_def]
  constructor
  · rw [h1, h2, one_smul, zero_smul, add_zero]
  · rw [show fixWeight t * starRingEnd ℂ (fixWeight t) +
        turnWeight t * starRingEnd ℂ (turnWeight t) = 1 by rw [← h1]; ring,
      show fixWeight t * starRingEnd ℂ (turnWeight t) +
        turnWeight t * starRingEnd ℂ (fixWeight t) = 0 by rw [← h2]; ring,
      one_smul, zero_smul, add_zero]

/-- The path from the identity to the shift by `c`, through two reflections. -/
def path (c : ℤ) (t : ℝ) : unitary (Space →L[ℂ] Space) :=
  ⟨halfPath c t, halfPath_mem_unitary c t⟩ * ⟨halfPath 0 t, halfPath_mem_unitary 0 t⟩

/-- The path is norm continuous. -/
theorem continuous_path (c : ℤ) : Continuous fun t => (path c t : Space →L[ℂ] Space) := by
  have h : ∀ d, Continuous fun t => halfPath d t := fun d => by
    unfold halfPath fixWeight turnWeight
    fun_prop
  exact (h c).mul (h 0)

/-- The path starts at the identity. -/
theorem path_zero (c : ℤ) : path c 0 = 1 := by
  refine Subtype.ext ?_
  show halfPath c 0 * halfPath 0 0 = 1
  simp [halfPath, fixWeight, turnWeight]

/-- The path ends at the shift `f ↦ (m ↦ f (m - c))`. -/
theorem path_one (c : ℤ) : (path c 1 : Space →L[ℂ] Space) =
    phasePerm (Equiv.subRight c) fun _ => 1 := by
  show halfPath c 1 * halfPath 0 1 = _
  simp only [halfPath, fixWeight, turnWeight, Complex.ofReal_one, mul_one, Complex.exp_pi_mul_I]
  norm_num [reflection, phasePerm_mul]
  refine ContinuousLinearMap.ext fun f => lp.ext (funext fun x => ?_)
  simp [phasePerm_apply]

/-- The representation moved along the path. -/
def moved (c : ℤ) (t : ℝ) : Circle →* unitary (Space →L[ℂ] Space) where
  toFun z := path c t * diagRep z * star (path c t)
  map_one' := by rw [map_one, mul_one, Unitary.mul_star_self]
  map_mul' z z' := by
    simp only [map_mul, mul_assoc]
    rw [← mul_assoc (star (path c t)) (path c t), Unitary.star_mul_self, one_mul]

/-- At the start it is the representation. -/
theorem moved_zero (c : ℤ) (z : Circle) : moved c 0 z = diagRep z := by
  show path c 0 * diagRep z * star (path c 0) = _
  rw [path_zero, star_one, one_mul, mul_one]

/-- At the end it has changed by the character `z ↦ z^(-c)`. -/
theorem moved_one (c : ℤ) (z : Circle) : (moved c 1 z : Space →L[ℂ] Space) =
    ((z ^ (-c) : Circle) : ℂ) • (diagRep z : Space →L[ℂ] Space) := by
  show (path c 1 : Space →L[ℂ] Space) * (diagRep z : Space →L[ℂ] Space) *
    star (path c 1 : Space →L[ℂ] Space) = _
  rw [path_one, star_phasePerm]
  refine ContinuousLinearMap.ext fun f => lp.ext (funext fun x => ?_)
  simp only [mul_apply_eq_comp, phasePerm_apply, diagRep_apply, smul_apply, lp.coeFn_smul,
    Pi.smul_apply, smul_eq_mul, Circle.coe_one, one_mul, inv_one, Equiv.subRight_apply,
    Equiv.subRight_symm_apply, sub_add_cancel]
  rw [← mul_assoc, ← Circle.coe_mul, ← zpow_add, neg_add_eq_sub]

/-- The moved representation is strongly continuous in both variables. -/
theorem continuous_moved (c : ℤ) (v : Space) :
    Continuous fun q : ℝ × Circle => (moved c q.1 q.2 : Space →L[ℂ] Space) v := by
  have hV : Continuous fun q : ℝ × Circle => (path c q.1 : Space →L[ℂ] Space) :=
    (continuous_path c).comp continuous_fst
  refine hV.clm_apply ?_
  refine continuous_iff_continuousAt.2 fun q₀ => tendsto_iff_norm_sub_tendsto_zero.2 ?_
  have hA : Continuous fun q : ℝ × Circle => star (path c q.1 : Space →L[ℂ] Space) v :=
    hV.star.clm_apply continuous_const
  have h1 := tendsto_iff_norm_sub_tendsto_zero.1 (hA.tendsto q₀)
  have h2 := tendsto_iff_norm_sub_tendsto_zero.1
    (((continuous_diagRep (star (path c q₀.1 : Space →L[ℂ] Space) v)).comp
      continuous_snd).tendsto q₀)
  refine squeeze_zero (fun _ => norm_nonneg _) (fun q => ?_)
    (((h1.add h2).congr fun _ => rfl).trans (by rw [add_zero]))
  simp only [Function.comp_apply]
  refine (norm_sub_le_norm_sub_add_norm_sub _
    ((diagRep q.2 : Space →L[ℂ] Space) (star (path c q₀.1 : Space →L[ℂ] Space) v)) _).trans ?_
  exact add_le_add (((congrArg norm (map_sub (diagRep q.2 : Space →L[ℂ] Space) _ _)).symm.trans
    (Unitary.norm_map (diagRep q.2) _)).le) le_rfl

/-- The inverses are strongly continuous too. -/
theorem continuous_star_moved (c : ℤ) (v : Space) :
    Continuous fun q : ℝ × Circle => star (moved c q.1 q.2 : Space →L[ℂ] Space) v := by
  refine ((continuous_moved c v).comp (continuous_fst.prodMk continuous_snd.inv)).congr fun q => ?_
  show (moved c q.1 q.2⁻¹ : Space →L[ℂ] Space) v = _
  rw [map_inv, ← Unitary.coe_star, Unitary.star_eq_inv]

/-- The phase of a point of the circle, in `[0, 1)`. -/
def phase (z : Circle) : ℝ :=
  Int.fract (Complex.arg z / (2 * Real.pi))

/-- The phase of `exp (2 π i t)` is the fractional part of `t`. -/
theorem phase_exp (t : ℝ) : phase (Circle.exp (2 * Real.pi * t)) = Int.fract t := by
  set z := Circle.exp (2 * Real.pi * t) with hz
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 ((Circle.exp_arg z).trans hz)
  rw [phase, hm]
  refine (congrArg Int.fract ?_).trans (Int.fract_add_intCast t m)
  field_simp

variable {G X : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]

/-- The covering `t ↦ exp (2 π i t)` of the circle is open, continuous and surjective. -/
theorem isOpenQuotientMap_exp : IsOpenQuotientMap fun t : ℝ => Circle.exp (2 * Real.pi * t) := by
  have h2 : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  exact (IsOpenQuotientMap.mk Circle.exp_surjective Circle.exp.continuous
    Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap).comp
      (Homeomorph.mulLeft₀ _ h2).isOpenQuotientMap

/-- The family of representations of a group over a space that it fixes, moved along the path by
the phase of a point, for a character `χ` of the group and a map `p` to the circle. -/
def familyRep (c : ℤ) (χ : G →* Circle) (hχ : Continuous χ) (p : X → Circle) (hp : Continuous p)
    (hfix : ∀ (g : G) (x : X), g • x = x) : FamilyRep G X Space where
  op x := (moved c (phase (p x))).comp χ
  smul_eq := hfix
  continuous_conj := by
    let F : (G × Frame Space) → ℝ → Frame Space := fun q t => q.2.conj (moved c t (χ q.1))
    have hF : Continuous (Function.uncurry F) := by
      have h := Frame.continuous_conj_of_strong (Y := ℝ × Circle)
        (U := fun y => moved c y.1 y.2) (continuous_star_moved c)
      exact h.comp ((continuous_snd.prodMk (hχ.comp (continuous_fst.comp continuous_fst))).prodMk
        (continuous_snd.comp continuous_fst))
    have hends : ∀ q, F q 0 = F q 1 := fun q => by
      refine Subtype.ext (funext fun T => congrArg q.2.1 ?_)
      exact (star_mul_mul_eq_of_eq_smul ((moved_one c (χ q.1)).trans
        (by rw [moved_zero])) T).symm
    have hper : Continuous fun r : (G × Frame Space) × ℝ => F r.1 (Int.fract r.2) :=
      ContinuousOn.comp_fract (f := fun (r : (G × Frame Space) × ℝ) t => F r.1 t)
        ((hF.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).continuousOn)
        continuous_snd fun r => hends r.1
    have hdesc : Continuous fun r : (G × Frame Space) × Circle => F r.1 (phase r.2) := by
      refine ((IsOpenQuotientMap.id (X := G × Frame Space)).prodMap
        isOpenQuotientMap_exp).continuous_comp_iff.1 ?_
      exact hper.congr fun r => (congrArg (F r.1) (phase_exp r.2)).symm
    exact hdesc.comp ((continuous_fst.prodMk (continuous_snd.comp continuous_snd)).prodMk
      (hp.comp (continuous_fst.comp continuous_snd)))

end KTheory.Winding

end
