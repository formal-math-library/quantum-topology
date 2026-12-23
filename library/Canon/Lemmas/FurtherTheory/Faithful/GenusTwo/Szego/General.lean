/-
Points in general position for the Szegő kernel.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Szego.Injective
import Mathlib.Analysis.Meromorphic.IsolatedZeros

/-!
# Points in general position for the Szegő kernel

The zeros of the determinant of the Szegő kernel are isolated.  Hence there are two points in
general position, and two representations of the group of a surface of genus two whose Szegő kernels
have one determinant are conjugate.

## Main results

* `FurtherTheory.Faithful.Szego.exists_conj_of_det_eq`.
-/

open Complex Set Filter Topology
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open LowDimensionalTopology.TwistedHodge QuantumRep.SUn
open scoped ComplexConjugate MatrixGroups

noncomputable section

namespace FurtherTheory.Faithful.Szego

variable {Γ : Type*} [Group Γ] {ι : Γ →* SL(2, ℝ)}
  {ρ ρ' : Γ →* Matrix.specialUnitaryGroup (Fin 2) ℂ}
  {S S' : ℂ → ℂ → Matrix (Fin 2) (Fin 2) ℂ} {p q r z : ℂ}

/-- Isolated zeros are countable. -/
theorem countable_zeros {f : ℂ → ℂ} {U : Set ℂ} (hf : ∀ z ∈ U, ∀ᶠ w in 𝓝[≠] z, f w ≠ 0) :
    {z ∈ U | f z = 0}.Countable := by
  refine (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete
    (isDiscrete_iff_nhdsNE.2 fun z hz => ?_)
  rw [inf_principal_eq_bot]
  filter_upwards [hf z hz.1] with w hw hwS
  exact hw hwS.2

/-- The factor of the determinant of the Szegő kernel under a transformation. -/
theorem det_moebius (hS : IsSzegoKernel ι ρ S) (hz : z ∈ upperHalfPlaneSet)
    (hq : q ∈ upperHalfPlaneSet) (γ : Γ) :
    (S z (moebius (ι γ) q)).det = automorphyFactor (ι γ) q ^ 2 * (S z q).det := by
  have hdρ : (star (ρ γ).1).det = 1 := by
    rw [Matrix.star_eq_conjTranspose, Matrix.det_conjTranspose,
      (Matrix.mem_specialUnitaryGroup_iff.1 (ρ γ).2).2, star_one]
  rw [hS.right γ z hz q hq, Matrix.det_smul, Fintype.card_fin, Matrix.det_mul, hdρ, mul_one]

/-- The determinant of the Szegő kernel has a double pole on the diagonal. -/
theorem exists_pole_det (hS : IsSzegoKernel ι ρ S) (hz : z ∈ upperHalfPlaneSet) :
    ∃ g, AnalyticAt ℂ g z ∧ g z = 1 ∧ ∀ᶠ q in 𝓝[≠] z, (S z q).det = ((q - z) ^ 2)⁻¹ * g q := by
  obtain ⟨B, hB, hBS⟩ := hS.exists_pole_right hz
  refine ⟨fun q => (1 - (q - z) * B q 0 0) * (1 - (q - z) * B q 1 1) -
    (q - z) ^ 2 * (B q 0 1 * B q 1 0), ?_, by simp, ?_⟩
  · have h0 := hB 0 0
    have h1 := hB 0 1
    have h2 := hB 1 0
    have h3 := hB 1 1
    fun_prop
  · filter_upwards [hBS, self_mem_nhdsWithin] with q hq hne
    have h1 : q - z ≠ 0 := sub_ne_zero.2 hne
    have h2 : z - q ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
    rw [hq, Matrix.det_fin_two]
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
      ne_eq, zero_ne_one, not_false_eq_true, Matrix.one_apply_ne, mul_zero, zero_add, one_ne_zero]
    rw [← neg_sub q z, inv_neg]
    field_simp
    ring

/-- **The zeros of the determinant of the Szegő kernel are isolated.** -/
theorem eventually_det_ne_zero (hS : IsSzegoKernel ι ρ S) (h : IsProperCocompact ι)
    (hz : z ∈ upperHalfPlaneSet) (hq : q ∈ upperHalfPlaneSet) :
    ∀ᶠ v in 𝓝[≠] q, (S z v).det ≠ 0 := by
  obtain ⟨g, hg, hg1, hgS⟩ := exists_pole_det hS hz
  have hmz : MeromorphicAt (fun v => (S z v).det) z := by
    have h1 : MeromorphicAt (fun v => ((v - z) ^ 2)⁻¹ * g v) z := by
      have := hg.meromorphicAt
      fun_prop
    exact h1.congr (hgS.mono fun _ hv => hv.symm)
  have hne : ∀ᶠ v in 𝓝[≠] z, (S z v).det ≠ 0 := by
    filter_upwards [hgS, self_mem_nhdsWithin, nhdsWithin_le_nhds
      (hg.continuousAt.eventually_ne (by rw [hg1]; exact one_ne_zero))] with v hv hvz hv0
    rw [hv]
    exact mul_ne_zero (inv_ne_zero (pow_ne_zero 2 (sub_ne_zero.2 hvz))) hv0
  have hm : MeromorphicOn (fun v => (S z v).det) upperHalfPlaneSet := fun v hv => by
    by_cases hn : ∀ γ, moebius (ι γ) v ≠ z
    · exact (analyticAt_det (hS.analyticAt_right h hz hv hn)).meromorphicAt
    push Not at hn
    obtain ⟨γ, hγ⟩ := hn
    have h1 : AnalyticAt ℂ (moebius (ι γ)) v :=
      (differentiableOn_halfPlane_moebius (ι γ)).analyticAt (isOpen_upperHalfPlaneSet.mem_nhds hv)
    have h2 : MeromorphicAt (fun v => (automorphyFactor (ι γ) v ^ 2)⁻¹ *
        (S z (moebius (ι γ) v)).det) v := by
      refine MeromorphicAt.mul ?_ (MeromorphicAt.comp_analyticAt (f := fun v => (S z v).det)
        (by rwa [hγ]) h1)
      exact (((analyticAt_automorphyFactor (ι γ) v).pow 2).meromorphicAt).inv
    refine h2.congr ?_
    filter_upwards [nhdsWithin_le_nhds (isOpen_upperHalfPlaneSet.mem_nhds hv)] with u hu
    rw [det_moebius hS hz hu, inv_mul_cancel_left₀ (pow_ne_zero 2 (automorphyFactor_ne_zero _ hu))]
  exact (meromorphicOrderAt_ne_top_iff_eventually_ne_zero (hm q hq)).1
    (hm.meromorphicOrderAt_ne_top_of_isPreconnected convex_upperHalfPlaneSet.isPreconnected hz hq
      ((meromorphicOrderAt_ne_top_iff_eventually_ne_zero hmz).2 hne))

/-- The zeros of a differential are countable. -/
theorem countable_zeros_of_mem {w : ℂ → ℂ} (hw : w ∈ differentials ι) (h0 : w ≠ 0) :
    {v ∈ upperHalfPlaneSet | w v = 0}.Countable := countable_zeros fun v hv => by
  by_contra hn
  have h1 := (analyticOnNhd_of_mem hw).eqOn_zero_of_preconnected_of_frequently_eq_zero
    convex_upperHalfPlaneSet.isPreconnected hv ((not_eventually.1 hn).mono fun _ => not_not.1)
  refine h0 (funext fun v => ?_)
  by_cases hv : v ∈ upperHalfPlaneSet
  exacts [h1 hv, hw.2.2 v hv]

/-- Two points are in general position unless the second one lies in a countable set. -/
theorem exists_countable_base (hdim : Module.finrank ℂ (differentials ι) = 2) {p : ℂ}
    (hp : ∃ w ∈ differentials ι, w p ≠ 0) : ∃ N : Set ℂ, N.Countable ∧ ∀ r ∈ upperHalfPlaneSet,
      r ∉ N → ∀ w ∈ differentials ι, w p = 0 → w r = 0 → w = 0 := by
  have : Module.Finite ℂ (differentials ι) := Module.finite_of_finrank_pos (by omega)
  obtain ⟨w₀, hw₀, hwp⟩ := hp
  set ev : differentials ι →ₗ[ℂ] ℂ :=
    { toFun := fun w => w.1 p, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hker : Module.finrank ℂ (LinearMap.ker ev) = 1 := by
    have h1 := LinearMap.finrank_range_add_finrank_ker ev
    have h2 : LinearMap.range ev = ⊤ := LinearMap.range_eq_top.2
      (LinearMap.surjective (fun h0 => hwp (LinearMap.congr_fun h0 ⟨w₀, hw₀⟩)))
    rw [h2, finrank_top, Module.finrank_self, hdim] at h1
    omega
  have hfree : Module.Free ℂ (LinearMap.ker ev) := by
    have := Module.Free.of_divisionRing ℂ (LinearMap.ker ev)
    exact this
  obtain ⟨w₁, hw₁, hspan⟩ := (finrank_eq_one_iff' (K := ℂ) (V := LinearMap.ker ev)).1 hker
  refine ⟨{v ∈ upperHalfPlaneSet | w₁.1.1 v = 0}, countable_zeros_of_mem w₁.1.2 fun h0 =>
    hw₁ (Subtype.ext (Subtype.ext h0)), fun r hr hrn w hw hwp' hwr => ?_⟩
  obtain ⟨c, hc⟩ := hspan ⟨⟨w, hw⟩, hwp'⟩
  have hcw : c • w₁.1.1 = w := congrArg (fun x => x.1.1) hc
  have h1 : c * w₁.1.1 r = 0 := (congrFun hcw r).trans hwr
  rw [← hcw, (mul_eq_zero.1 h1).resolve_right fun h2 => hrn ⟨hr, h2⟩, zero_smul]

/-- Two points in general position. -/
theorem exists_pair (hS : IsSzegoKernel ι ρ S) (h : IsProperCocompact ι)
    (hdim : Module.finrank ℂ (differentials ι) = 2) :
    ∃ p ∈ upperHalfPlaneSet, ∃ r ∈ upperHalfPlaneSet,
      (∀ q ∈ upperHalfPlaneSet, (S p q).det ≠ 0 ∨ (S q r).det ≠ 0) ∧
        ∀ w ∈ differentials ι, w p = 0 → w r = 0 → w = 0 := by
  have : Nontrivial (differentials ι) := Module.nontrivial_of_finrank_pos (R := ℂ) (by omega)
  obtain ⟨w₀, hw₀⟩ := exists_ne (0 : differentials ι)
  obtain ⟨p, hwp⟩ : ∃ p, w₀.1 p ≠ 0 := by
    by_contra! hn
    exact hw₀ (Subtype.ext (funext hn))
  have hp : p ∈ upperHalfPlaneSet := by_contra fun hn => hwp (w₀.2.2.2 p hn)
  obtain ⟨N, hN, hbase⟩ := exists_countable_base hdim ⟨w₀.1, w₀.2, hwp⟩
  have hc : (⋃ q ∈ {q ∈ upperHalfPlaneSet | (S p q).det = 0},
      {v ∈ upperHalfPlaneSet | (S q v).det = 0}).Countable :=
    (countable_zeros fun v hv => eventually_det_ne_zero hS h hp hv).biUnion fun q hq =>
      countable_zeros fun v hv => eventually_det_ne_zero hS h hq.1 hv
  obtain ⟨r, hr, hrU⟩ := ((hN.union hc).dense_compl ℝ).exists_mem_open isOpen_upperHalfPlaneSet
    ⟨p, hp⟩
  rw [mem_compl_iff, mem_union, not_or] at hr
  refine ⟨p, hp, r, hrU, fun q hq => ?_, hbase r hrU hr.1⟩
  by_contra! hn
  exact hr.2 (mem_biUnion ⟨hq, hn.1⟩ ⟨hrU, hn.2⟩)

/-- **The determinant of the Szegő kernel determines the representation**: on a surface of genus
two, two representations whose Szegő kernels have one determinant are conjugate. -/
theorem exists_conj_of_det_eq (hS : IsSzegoKernel ι ρ S) (hS' : IsSzegoKernel ι ρ' S')
    (h : IsProperCocompact ι) (hfree : ∀ γ, ∀ z ∈ upperHalfPlaneSet, moebius (ι γ) z = z → γ = 1)
    (hdim : Module.finrank ℂ (differentials ι) = 2)
    (hdet : ∀ z ∈ upperHalfPlaneSet, ∀ w ∈ upperHalfPlaneSet, (S z w).det = (S' z w).det) :
    ∃ u, ∀ γ, ρ' γ = u * ρ γ * u⁻¹ := by
  obtain ⟨p, hp, r, hr, hcov, hbase⟩ := exists_pair hS h hdim
  exact exists_conj_of_pair hS hS' h hfree hdim hdet hp hr hcov hbase

end FurtherTheory.Faithful.Szego
