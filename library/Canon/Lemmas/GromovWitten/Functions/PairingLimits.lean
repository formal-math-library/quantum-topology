/-
The pairing of polar parts with regular differentials depends continuously on the curve.
-/
import Canon.Lemmas.GromovWitten.Functions.Pairing
import Canon.Lemmas.GromovWitten.Functions.ResidueLimits
import Canon.Lemmas.GromovWitten.Hodge.Coefficient
import Canon.Lemmas.StableMappingClass.Moduli.Charts.Model.Coordinates
import Canon.Lemmas.StableMappingClass.Moduli.Covers.Deformation.Patches

/-!
# Polar parts on the curves of a model family

The residue at a mark of the product of a polar part with a regular differential may be computed in
any coordinate, on the curves of a model family in that of the disc at the mark.  So the pairing of
polar parts with differentials is continuous in the curve as soon as the differentials are so on an
annulus about each mark and the coordinates at the marks are so to finite order.

## Main definitions

* `GromovWitten.discCoord`: the coordinate of the disc at a mark.

## Main results

* `GromovWitten.residueAt_mul_eq_residue`: the residue of a product in any coordinate.
* `GromovWitten.polarPairing_polarPart`: the pairing as a sum of residues.
* `GromovWitten.continuousOn_residueAt_mark`, `GromovWitten.continuousOn_polarPairing`: continuity.
-/

open Set Filter Topology Metric RiemannSurface TopologicalRecursion StableMappingClass.Moduli
open scoped Manifold ContDiff

noncomputable section

namespace GromovWitten

section

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- A change of coordinates is analytic. -/
theorem analyticAt_coordinate {φ ψ : OpenPartialHomeomorph X ℂ}
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X) (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X) {x : X}
    (hx : x ∈ φ.source) (hx' : x ∈ ψ.source) : AnalyticAt ℂ (ψ ∘ φ.symm) (φ x) := by
  refine Complex.analyticAt_iff_eventually_differentiableAt.2 ?_
  filter_upwards [φ.open_target.eventually_mem (φ.map_source hx),
    (φ.continuousAt_symm (φ.map_source hx)).eventually_mem
      (by rw [φ.left_inv hx]; exact ψ.open_source.mem_nhds hx')] with ζ h1 h2
  have := differentiableAt_coordinate hφ hψ (φ.map_target h1) h2
  rwa [φ.right_inv h1] at this

/-- A function analytic in one coordinate is so in any other. -/
theorem analyticAt_comp_symm_of_coordinate {φ ψ : OpenPartialHomeomorph X ℂ}
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X) (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X) {x : X}
    (hx : x ∈ φ.source) (hx' : x ∈ ψ.source) {f : X → ℂ} (hf : AnalyticAt ℂ (f ∘ φ.symm) (φ x)) :
    AnalyticAt ℂ (f ∘ ψ.symm) (ψ x) := by
  have h := hf.comp_of_eq (analyticAt_coordinate hψ hφ hx' hx) (congrArg φ (ψ.left_inv hx'))
  refine h.congr ?_
  filter_upwards [(ψ.continuousAt_symm (ψ.map_source hx')).eventually_mem
    (by rw [ψ.left_inv hx']; exact φ.open_source.mem_nhds hx)] with v hv
  simp only [Function.comp_apply, φ.left_inv hv]

variable [RiemannSurface X]

/-- The coefficient of a differential in a coordinate, by any chart. -/
theorem coefficient_eq_of_law {θ : atlas ℂ X → ℂ → ℂ}
    (hθ : ∀ e e' : atlas ℂ X, ∀ z ∈ (e'.1.symm.trans e.1).source,
      θ e' z = θ e ((e'.1.symm.trans e.1) z) * deriv (e'.1.symm.trans e.1) z)
    {φ : OpenPartialHomeomorph X ℂ} (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X) (e : atlas ℂ X)
    {x : X} (hx : x ∈ φ.source) (hxe : x ∈ e.1.source) :
    coefficient φ x θ = θ e (e.1 x) * deriv (e.1 ∘ φ.symm) (φ x) := by
  have he : e.1 ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X := IsManifold.subset_maximalAtlas e.2
  have hs : e.1 x ∈ (e.1.symm.trans (chartAt ℂ x)).source :=
    ⟨e.1.map_source hxe, by
      change e.1.symm (e.1 x) ∈ (chartAt ℂ x).source
      rw [e.1.left_inv hxe]
      exact mem_chart_source ℂ x⟩
  have h := hθ ⟨chartAt ℂ x, chart_mem_atlas ℂ x⟩ e (e.1 x) hs
  rw [coefficient_apply, deriv_coordinate_mul hφ he (IsManifold.chart_mem_maximalAtlas x) hx hxe
    (mem_chart_source ℂ x), h, OpenPartialHomeomorph.trans_apply, e.1.left_inv hxe, mul_assoc]
  rfl

/-- The coefficient of a differential in a coordinate is analytic where the differential is. -/
theorem analyticAt_coefficient {θ : atlas ℂ X → ℂ → ℂ}
    (hθ : ∀ e e' : atlas ℂ X, ∀ z ∈ (e'.1.symm.trans e.1).source,
      θ e' z = θ e ((e'.1.symm.trans e.1) z) * deriv (e'.1.symm.trans e.1) z)
    {φ : OpenPartialHomeomorph X ℂ} (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X) {x : X}
    (hx : x ∈ φ.source) (ha : AnalyticAt ℂ (θ ⟨chartAt ℂ x, chart_mem_atlas ℂ x⟩) (chartAt ℂ x x)) :
    AnalyticAt ℂ (fun ζ => coefficient φ (φ.symm ζ) θ) (φ x) := by
  have hc := analyticAt_coordinate hφ (IsManifold.chart_mem_maximalAtlas x) hx
    (mem_chart_source ℂ x)
  refine ((ha.comp_of_eq hc (congrArg (chartAt ℂ x) (φ.left_inv hx))).mul hc.deriv).congr ?_
  filter_upwards [φ.open_target.eventually_mem (φ.map_source hx),
    (φ.continuousAt_symm (φ.map_source hx)).eventually_mem
      (by rw [φ.left_inv hx]; exact (chartAt ℂ x).open_source.mem_nhds (mem_chart_source ℂ x))]
    with ζ h1 h2
  rw [coefficient_eq_of_law hθ hφ ⟨chartAt ℂ x, chart_mem_atlas ℂ x⟩ (φ.map_target h1) h2,
    φ.right_inv h1]
  rfl

/-- The residue of a product with a differential in any coordinate. -/
theorem residueAt_mul_eq_residue {θ : atlas ℂ X → ℂ → ℂ}
    (hθ : ∀ e e' : atlas ℂ X, ∀ z ∈ (e'.1.symm.trans e.1).source,
      θ e' z = θ e ((e'.1.symm.trans e.1) z) * deriv (e'.1.symm.trans e.1) z)
    {φ : OpenPartialHomeomorph X ℂ} (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X)
    {x : X} (hx : x ∈ φ.source) {R : X → ℂ} (hR : _root_.MeromorphicAt (fun w =>
      R ((chartAt ℂ x).symm w) * θ ⟨chartAt ℂ x, chart_mem_atlas ℂ x⟩ w) (chartAt ℂ x x)) :
    residueAt (fun e w => R (e.1.symm w) * θ e w) x =
      residue (fun ζ => R (φ.symm ζ) * coefficient φ (φ.symm ζ) θ) (φ x) := by
  have hχ : chartAt ℂ x ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X := IsManifold.chart_mem_maximalAtlas x
  refine Eq.trans (residue_comp_mul_deriv (analyticAt_coordinate hφ hχ hx (mem_chart_source ℂ x))
    (congrArg (chartAt ℂ x) (φ.left_inv hx))
    (deriv_coordinate_ne_zero hφ hχ hx (mem_chart_source ℂ x)) hR).symm (residue_congr ?_)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (φ.open_target.eventually_mem (φ.map_source hx)),
    mem_nhdsWithin_of_mem_nhds ((φ.continuousAt_symm (φ.map_source hx)).eventually_mem
      (by rw [φ.left_inv hx]; exact (chartAt ℂ x).open_source.mem_nhds (mem_chart_source ℂ x)))]
    with ζ h1 h2
  rw [coefficient_eq_of_law hθ hφ ⟨chartAt ℂ x, chart_mem_atlas ℂ x⟩ (φ.map_target h1) h2,
    φ.right_inv h1, Function.comp_apply, (chartAt ℂ x).left_inv h2, mul_assoc]

end

variable {g n : ℕ}

/-- The pairing of polynomials in inverse coordinates as a sum of residues. -/
theorem polarPairing_polarPart {C : StableNodalCurve g n} {θ : atlas ℂ C.carrier → ℂ → ℂ}
    (hθ : θ ∈ regularOneForms C.node) {Q : Fin n → Polynomial ℂ} {d : Fin n → ℕ}
    (hQ : ∀ i, (Q i).natDegree ≤ d i) (u : Fin n → ℂ) {z : Fin n → C.carrier → ℂ}
    (hz : ∀ i, RiemannSurface.MeromorphicAt (z i) (C.mark i)) :
    polarPairing C (fun i => polarPart (Q i) (u i) (z i)) θ =
      ∑ i, ∑ j ∈ Finset.range (d i + 1), (Q i).coeff j * u i ^ j *
        residueAt (fun e w => (z i (e.1.symm w) ^ j)⁻¹ * θ e w) (C.mark i) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  set φ := chartAt ℂ (C.mark i)
  have hci : φ.symm (φ (C.mark i)) = C.mark i := φ.left_inv (mem_chart_source ℂ (C.mark i))
  have ha : AnalyticAt ℂ (θ ⟨φ, chart_mem_atlas ℂ (C.mark i)⟩) (φ (C.mark i)) :=
    analyticAt_of_mem_regularOneForms hθ ⟨φ, chart_mem_atlas ℂ (C.mark i)⟩
      (mem_chart_target ℂ (C.mark i)) fun k => by
        change (C.node k).1 ≠ φ.symm _ ∧ (C.node k).2 ≠ φ.symm _
        rw [hci]
        exact ⟨(C.mark_ne_branch i (k, false)).symm, (C.mark_ne_branch i (k, true)).symm⟩
  have hm : ∀ j, _root_.MeromorphicAt (fun w => (z i (φ.symm w) ^ j)⁻¹ *
      θ ⟨φ, chart_mem_atlas ℂ (C.mark i)⟩ w) (φ (C.mark i)) := fun j =>
    (((hz i).pow j).inv).mul ha.meromorphicAt
  refine Eq.trans (residue_congr (Eventually.of_forall fun w => ?_)) ((residue_sum _ fun j _ =>
    (MeromorphicAt.const ((Q i).coeff j * u i ^ j) _).mul (hm j)).trans
      (Finset.sum_congr rfl fun j _ => residue_const_mul (hm j) _))
  simp only [polarPart, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (hQ i)), Finset.sum_mul,
    Pi.mul_apply, div_pow]
  exact Finset.sum_congr rfl fun j _ => by ring

variable {C : StableNodalCurve g n} (F : CoverDiscs C)

/-- The coordinate of the disc at a mark on a curve of the model family. -/
def discCoord (hN : ∃ f P r, F.Normalises f P r) (a : Fin F.paramDim → ℂ) (i : Fin n) :
    OpenPartialHomeomorph (F.curveFamily hN a).carrier ℂ :=
  (F.corePatch (F.familyParam a) (F.norm_familyParam_lt a)).symm.trans (F.coord (.inr i))

variable {F} (hN : ∃ f P r, F.Normalises f P r)

/-- The coordinate of the disc at a mark is holomorphic. -/
theorem discCoord_mem_maximalAtlas (a : Fin F.paramDim → ℂ) (i : Fin n) :
    discCoord F hN a i ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω (F.curveFamily hN a).carrier := by
  set π := (discCoord F hN a i).symm with hπ
  have h : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) π π.source :=
    (F.mdifferentiableOn_patches (F.familyParam a) (F.norm_familyParam_lt a)).2.comp
      (f := (F.coord (.inr i)).symm) (((F.contMDiffOn_coord_symm (.inr i)).mdifferentiableOn
        (by simp)).mono fun _ h => h.1) fun _ h => h.2
  rw [← (discCoord F hN a i).symm_symm, ← hπ]
  exact OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _
    (contMDiffOn_omega_of_mdifferentiableOn π.open_target (mdifferentiableOn_symm_of_holomorphic h))
    (contMDiffOn_omega_of_mdifferentiableOn π.open_source h)

/-- The disc of radius `2` at a mark is in the curve. -/
theorem mem_target_discCoord (a : Fin F.paramDim → ℂ) (i : Fin n) {ζ : ℂ} (hζ : ‖ζ‖ ≤ 2) :
    ζ ∈ (discCoord F hN a i).target := by
  refine ⟨F.closedBall_subset _ (mem_closedBall_zero_iff.2 hζ), ?_⟩
  change (F.coord (.inr i)).symm ζ ∈ (F.corePatch _ _).source
  rw [F.source_corePatch]
  exact (F.symm_mem_core_iff hζ).2 fun h => absurd h (by simp)

/-- The mark in the coordinate of its disc. -/
theorem discCoord_symm_mark (a : Fin F.paramDim → ℂ) (i : Fin n) :
    (discCoord F hN a i).symm ((F.familyParam a).2.2 i) = (F.curveFamily hN a).mark i :=
  ((F.specialPoint_markPoint_eq _ _).2 i).symm

/-- The mark lies in its disc. -/
theorem mark_mem_discCoord (a : Fin F.paramDim → ℂ) (i : Fin n) :
    (F.curveFamily hN a).mark i ∈ (discCoord F hN a i).source ∧
      discCoord F hN a i ((F.curveFamily hN a).mark i) = (F.familyParam a).2.2 i := by
  have h := mem_target_discCoord hN a i
    ((Param.norm_mark_lt (F.norm_familyParam_lt a) i).le.trans (by norm_num))
  rw [← discCoord_symm_mark]
  exact ⟨(discCoord F hN a i).map_target h, (discCoord F hN a i).right_inv h⟩

/-- The disc at a mark contains no branches. -/
theorem node_ne_discCoord_symm (a : Fin F.paramDim → ℂ) (i : Fin n) {ζ : ℂ} (hζ : ‖ζ‖ ≤ 2)
    (k : Fin (F.curveFamily hN a).nodes) :
    ((F.curveFamily hN a).node k).1 ≠ (discCoord F hN a i).symm ζ ∧
      ((F.curveFamily hN a).node k).2 ≠ (discCoord F hN a i).symm ζ := by
  have h : (F.coord (.inr i)).symm ζ ∈ F.core :=
    (F.symm_mem_core_iff hζ).2 fun h => absurd h (by simp)
  have h' : (discCoord F hN a i).symm ζ = F.ofCore _ (F.norm_familyParam_lt a) ⟨_, h⟩ :=
    F.corePatch_apply _ _ h
  rw [h']
  exact ⟨(F.specialPoint_ne_ofCore _ _ _ _).symm, (F.specialPoint_ne_ofCore _ _ _ _).symm⟩

/-- **The residues at a mark** of regular differentials divided by powers of coordinates depend
continuously on the curve, if the differentials do on an annulus about the mark and the coordinates
do at the mark to finite order. -/
theorem continuousOn_residueAt_mark {i : Fin n} {U : Set (Fin F.paramDim → ℂ)}
    (hU : ∀ a ∈ U, ‖F.paramEquiv a‖ < 1 / 8)
    {θ : ∀ a, atlas ℂ (F.curveFamily hN a).carrier → ℂ → ℂ}
    (hθ : ∀ a ∈ U, θ a ∈ regularOneForms (F.curveFamily hN a).node)
    (hθc : ContinuousOn (fun q : (Fin F.paramDim → ℂ) × ℂ => coefficient (discCoord F hN q.1 i)
      ((discCoord F hN q.1 i).symm q.2) (θ q.1)) (U ×ˢ {ζ | 3 / 2 < ‖ζ‖ ∧ ‖ζ‖ < 2}))
    {z : ∀ a, (F.curveFamily hN a).carrier → ℂ} (j : ℕ)
    (hz : ∀ a ∈ U, AnalyticAt ℂ (z a ∘ (discCoord F hN a i).symm) ((F.familyParam a).2.2 i) ∧
      z a ((F.curveFamily hN a).mark i) = 0 ∧
      deriv (z a ∘ (discCoord F hN a i).symm) ((F.familyParam a).2.2 i) ≠ 0)
    (hzc : ∀ m ≤ j, ContinuousOn (fun a => iteratedDeriv m (z a ∘ (discCoord F hN a i).symm)
      ((F.familyParam a).2.2 i)) U) :
    ContinuousOn (fun a => residueAt (fun e v => (z a (e.1.symm v) ^ j)⁻¹ * θ a e v)
      ((F.curveFamily hN a).mark i)) U := by
  have hw : ∀ a, ‖(F.familyParam a).2.2 i‖ ≤ 3 / 2 := fun a =>
    (Param.norm_mark_lt (F.norm_familyParam_lt a) i).le.trans (by norm_num)
  have hm := fun a => mark_mem_discCoord hN a i
  refine (continuousOn_residue_div_pow (t := fun a ζ => coefficient (discCoord F hN a i)
    ((discCoord F hN a i).symm ζ) (θ a)) (z := fun a => z a ∘ (discCoord F hN a i).symm)
    (w := fun a => (F.familyParam a).2.2 i) j (by norm_num : (3 / 2 : ℝ) < 2) (fun a ha ζ hζ => ?_)
    hθc ?_ (fun a _ => hw a) (fun a ha => ⟨(hz a ha).1, ?_, (hz a ha).2.2⟩) hzc).congr
    fun a ha => ?_
  · have hζ2 := (mem_ball_zero_iff.1 hζ).le
    have ht := mem_target_discCoord hN a i hζ2
    have := analyticAt_coefficient (fun e e' => ((hθ a ha).1 e e').2.2)
      (discCoord_mem_maximalAtlas hN a i) ((discCoord F hN a i).map_target ht)
      (analyticAt_of_mem_regularOneForms (hθ a ha) ⟨chartAt ℂ _, chart_mem_atlas ℂ _⟩
        (mem_chart_target ℂ _) fun k => by
          change _ ≠ (chartAt ℂ _).symm (chartAt ℂ _ _) ∧ _ ≠ (chartAt ℂ _).symm (chartAt ℂ _ _)
          rw [(chartAt ℂ _).left_inv (mem_chart_source ℂ _)]
          exact node_ne_discCoord_symm hN a i hζ2 k)
    rw [(discCoord F hN a i).right_inv ht] at this
    exact this.differentiableAt.differentiableWithinAt
  · refine ContinuousOn.congr (f := fun a => (F.paramEquiv a).2.2 i)
      (Continuous.continuousOn (by fun_prop)) fun a ha => ?_
    rw [F.familyParam_eq (hU a ha)]
  · rw [Function.comp_apply, discCoord_symm_mark]
    exact (hz a ha).2.1
  · have hx := mem_chart_source ℂ ((F.curveFamily hN a).mark i)
    have hza := analyticAt_comp_symm_of_coordinate (discCoord_mem_maximalAtlas hN a i)
      (IsManifold.chart_mem_maximalAtlas _) (hm a).1 hx ((hm a).2.symm ▸ (hz a ha).1)
    have hθa := analyticAt_of_mem_regularOneForms (hθ a ha) ⟨chartAt ℂ _, chart_mem_atlas ℂ _⟩
      (mem_chart_target ℂ ((F.curveFamily hN a).mark i)) fun k => by
        change _ ≠ (chartAt ℂ _).symm (chartAt ℂ _ _) ∧ _ ≠ (chartAt ℂ _).symm (chartAt ℂ _ _)
        rw [(chartAt ℂ _).left_inv hx]
        exact ⟨((F.curveFamily hN a).mark_ne_branch i (k, false)).symm,
          ((F.curveFamily hN a).mark_ne_branch i (k, true)).symm⟩
    refine (residueAt_mul_eq_residue (R := fun y => (z a y ^ j)⁻¹)
      (fun e e' => ((hθ a ha).1 e e').2.2) (discCoord_mem_maximalAtlas hN a i) (hm a).1
      ((hza.meromorphicAt.pow j).inv.mul hθa.meromorphicAt)).trans ?_
    rw [(hm a).2]
    simp only [Function.comp_apply, div_eq_mul_inv, mul_comm]

/-- **The pairing of polar parts with a regular differential** is continuous in the curve, the
polynomials and the numbers `u`. -/
theorem continuousOn_polarPairing {U : Set (Fin F.paramDim → ℂ)}
    (hU : ∀ a ∈ U, ‖F.paramEquiv a‖ < 1 / 8)
    {θ : ∀ a, atlas ℂ (F.curveFamily hN a).carrier → ℂ → ℂ}
    (hθ : ∀ a ∈ U, θ a ∈ regularOneForms (F.curveFamily hN a).node)
    (hθc : ∀ i, ContinuousOn (fun q : (Fin F.paramDim → ℂ) × ℂ => coefficient
      (discCoord F hN q.1 i) ((discCoord F hN q.1 i).symm q.2) (θ q.1))
        (U ×ˢ {ζ | 3 / 2 < ‖ζ‖ ∧ ‖ζ‖ < 2}))
    {z : ∀ a, Fin n → (F.curveFamily hN a).carrier → ℂ} {d : Fin n → ℕ}
    (hz : ∀ i, ∀ a ∈ U,
      AnalyticAt ℂ (z a i ∘ (discCoord F hN a i).symm) ((F.familyParam a).2.2 i) ∧
      z a i ((F.curveFamily hN a).mark i) = 0 ∧
      deriv (z a i ∘ (discCoord F hN a i).symm) ((F.familyParam a).2.2 i) ≠ 0)
    (hzc : ∀ i, ∀ m ≤ d i, ContinuousOn (fun a =>
      iteratedDeriv m (z a i ∘ (discCoord F hN a i).symm) ((F.familyParam a).2.2 i)) U)
    {T : Type*} [TopologicalSpace T] {S : Set T} {p : T → Fin F.paramDim → ℂ}
    (hp : ContinuousOn p S) (hpU : MapsTo p S U) {Q : T → Fin n → Polynomial ℂ}
    (hQd : ∀ t ∈ S, ∀ i, (Q t i).natDegree ≤ d i)
    (hQ : ∀ i j, ContinuousOn (fun t => (Q t i).coeff j) S) {u : T → Fin n → ℂ}
    (hu : ContinuousOn u S) :
    ContinuousOn (fun t => polarPairing (F.curveFamily hN (p t))
      (fun i => polarPart (Q t i) (u t i) (z (p t) i)) (θ (p t))) S := by
  refine (continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j hj =>
    ((hQ i j).mul ((continuousOn_pi.1 hu i).pow j)).mul ((continuousOn_residueAt_mark hN hU hθ
      (hθc i) (z := fun a => z a i) j (hz i) fun m hm => hzc i m
        (hm.trans (Finset.mem_range_succ_iff.1 hj))).comp hp hpU)).congr fun t ht =>
    polarPairing_polarPart (hθ _ (hpU ht)) (hQd t ht) (u t) fun i => ?_
  exact (analyticAt_comp_symm_of_coordinate (discCoord_mem_maximalAtlas hN (p t) i)
    (IsManifold.chart_mem_maximalAtlas _) (mark_mem_discCoord hN (p t) i).1 (mem_chart_source ℂ _)
    ((mark_mem_discCoord hN (p t) i).2.symm ▸ (hz i _ (hpU ht)).1)).meromorphicAt

end GromovWitten
