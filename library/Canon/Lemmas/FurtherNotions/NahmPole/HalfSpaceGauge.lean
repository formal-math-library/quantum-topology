/-
Gauge transformations of fields on the half space.
-/
import Canon.Lemmas.Gauge.NahmPole.HalfSpaceModel
import Canon.Lemmas.FurtherNotions.NahmPole.GaugeSize

/-!
# Gauge transformations on the half space

Fields on the half space are functions of the coordinates, and so are their gauge transformations.

## Main definitions

* `FurtherNotions.NahmPole.halfFields f h`: the fields with connection `f` and one-form `h`.

## Main results

* `FurtherNotions.NahmPole.exists_carries_halfFields`: the gauge transformation of a function.
* `FurtherNotions.NahmPole.isTrivialAt_halfSpace_iff`: those that are the identity at the boundary.
-/

open Set Filter Gauge KapustinWitten KapustinWitten.HalfSpace
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherNotions.NahmPole

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]

/-- Every element lies in the Lie algebra of the monoid of all elements. -/
theorem mem_lieAlgebra_univ (X : 𝔸) : X ∈ Gauge.lieAlgebra (⊤ : Submonoid 𝔸) := fun _ => trivial

/-- The fields on the half space with connection `f` and one-form `h`. -/
def halfFields (f h : Coord → Fin 4 → 𝔸) (hf : ContDiffOn ℝ ∞ f {z | 0 < z 3})
    (hh : ContDiffOn ℝ ∞ h {z | 0 < z 3}) : Fields (bundle (⊤ : Submonoid 𝔸)) where
  connection :=
    { form := fun _ => oneForm f
      smoothOn := fun _ x₀ => (contDiffOn_formInChartB_oneForm hf x₀).mono inter_subset_left
      mem_lieAlgebra := fun _ _ _ _ => mem_lieAlgebra_univ _
      form_eq_zero := fun _ _ h => (h trivial).elim
      compatible := fun _ _ x _ v => by
        simp only [interiorBundle, bundle, mfderiv_const, one_mul, mul_one]
        exact (add_zero _).symm }
  higgs := (fields (G := (⊤ : Submonoid 𝔸)) h hh
    fun _ _ => Submodule.subset_span (mem_lieAlgebra_univ _)).higgs

variable {f h f' h' : Coord → Fin 4 → 𝔸} {hf : ContDiffOn ℝ ∞ f {z | 0 < z 3}}
  {hh : ContDiffOn ℝ ∞ h {z | 0 < z 3}} {hf' : ContDiffOn ℝ ∞ f' {z | 0 < z 3}}
  {hh' : ContDiffOn ℝ ∞ h' {z | 0 < z 3}}

/-- Their components in the standard chart. -/
theorem connectionIn_halfFields {z : Coord} (hz : 0 < z 3) :
    (halfFields f h hf hh).connectionIn chart PUnit.unit z = f z ∧
      (halfFields f h hf hh).higgsIn chart PUnit.unit z = h z :=
  ⟨higgsIn_fields (G := (⊤ : Submonoid 𝔸)) (hf := hf)
      (hmem := fun _ _ => Submodule.subset_span (mem_lieAlgebra_univ _)) hz,
    higgsIn_fields (G := (⊤ : Submonoid 𝔸)) (hf := hh)
      (hmem := fun _ _ => Submodule.subset_span (mem_lieAlgebra_univ _)) hz⟩

/-- A smooth function of `y > 0` times `dy`. -/
theorem contDiffOn_single {g : ℝ → ℝ} (hg : ContDiffOn ℝ ∞ g (Ioi 0)) :
    ContDiffOn ℝ ∞ (fun z : Coord => (Pi.single 3 (g (z 3)) : Fin 4 → ℝ)) {z | 0 < z 3} := by
  have h1 : ContDiffOn ℝ ∞ (fun z : Coord => g (z 3)) {z | 0 < z 3} :=
    hg.comp (contDiff_apply ℝ ℝ (3 : Fin 4)).contDiffOn fun _ hz => hz
  refine contDiffOn_pi.2 fun μ => ?_
  by_cases hμ : μ = 3
  · subst hμ; simpa using h1
  · simpa [Pi.single_eq_of_ne hμ] using contDiffOn_const

/-- The derivative of `y cos y⁻¹` is smooth for `y > 0`. -/
theorem contDiffOn_cos_inv_add :
    ContDiffOn ℝ ∞ (fun y : ℝ => Real.cos y⁻¹ + y⁻¹ * Real.sin y⁻¹) (Ioi 0) := by
  have h1 : ContDiffOn ℝ ∞ (fun y : ℝ => y⁻¹) (Ioi 0) := contDiffOn_id.inv fun _ hy => ne_of_gt hy
  exact h1.cos.add (h1.mul h1.sin)

/-- The coordinates of the interior points are smooth. -/
theorem contMDiff_position : ContMDiff (𝓡∂ 4) 𝓘(ℝ, Coord) ∞ position :=
  reorder.symm.contDiff.contMDiff.comp
    (ContMDiff.comp (I' := 𝓡∂ 4) (𝓡∂ 4).contMDiff contMDiff_subtype_val)

/-- The point with the coordinates of an interior point. -/
theorem param_position (x : interiorOpens Half) : param chart (position x) = x := by
  have h : reorder (position x) = (𝓡∂ 4) x.1 := reorder.apply_symm_apply _
  refine Subtype.ext ?_
  have h1 := coe_param_chart (position_pos x).le
  rw [h] at h1
  exact h1

/-- The derivative of a function of the coordinates. -/
theorem mvfderiv_comp_position {u : Coord → 𝔸} (hu : ContDiffOn ℝ ∞ u {z | 0 < z 3})
    (x : interiorOpens Half) (v : EuclideanSpace ℝ (Fin 4)) :
    mvfderiv (𝓡∂ 4) (fun y => u (position y)) x v =
      ∑ μ, reorder.symm v μ • fderiv ℝ u (position x) (Pi.single μ 1) := by
  have hpos := position_pos x
  have hz : position x ∈ domain chart := mem_domain_chart.2 hpos.le
  have hx : (⟨param chart (position x), (param_mem_interior_iff chart_mem_maximalAtlas hz).2 hpos⟩ :
      interiorOpens Half) = x := Subtype.ext (param_position x)
  have hu' : ∀ y : interiorOpens Half, ContDiffAt ℝ ∞ u (position y) := fun y =>
    hu.contDiffAt ((isOpen_lt continuous_const (continuous_apply 3)).mem_nhds (position_pos y))
  have hd : ∀ μ, fderiv ℝ u (position x) (Pi.single μ 1) =
      mvfderiv (𝓡∂ 4) (fun y => u (position y)) x (reorder (Pi.single μ 1)) := fun μ => by
    have h1 := fderiv_readIn chart_mem_maximalAtlas hz hpos (f := fun y => u (position y))
      (((hu' _).contMDiffAt.comp _ (contMDiff_position _)).mdifferentiableAt (by simp)) μ
    rw [frame_chart hpos.le, hx] at h1
    rw [← h1]
    congr 1
    refine Filter.EventuallyEq.fderiv_eq ?_
    filter_upwards [(isOpen_lt continuous_const (continuous_apply 3)).mem_nhds hpos] with w hw
    rw [readIn_apply chart_mem_maximalAtlas (mem_domain_chart.2 (le_of_lt hw)) hw]
    show u w = u (position _)
    rw [position, coe_param_chart (le_of_lt hw), ContinuousLinearEquiv.symm_apply_apply]
  let L : EuclideanSpace ℝ (Fin 4) →L[ℝ] 𝔸 := mvfderiv (𝓡∂ 4) (fun y => u (position y)) x
  have hL : ∀ w : Coord, L (reorder w) = ∑ μ, w μ • L (reorder (Pi.single μ 1)) := fun w => by
    conv_lhs => rw [← Finset.univ_sum_single w, map_sum, map_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [← map_smul, ← map_smul, ← Pi.single_smul, smul_eq_mul, mul_one]
  simp only [hd]
  refine Eq.trans ?_ (hL (reorder.symm v))
  rw [ContinuousLinearEquiv.apply_symm_apply]
  rfl

/-- A function of the coordinates with invertible values gives a gauge transformation. -/
theorem exists_carries_halfFields {u v : Coord → 𝔸} (hu : ContDiffOn ℝ ∞ u {z | 0 < z 3})
    (huv : ∀ z, 0 < z 3 → u z * v z = 1 ∧ v z * u z = 1)
    (hA : ∀ z, 0 < z 3 → ∀ μ, f' z μ = v z * f z μ * u z + v z * fderiv ℝ u z (Pi.single μ 1))
    (hΦ : ∀ z, 0 < z 3 → ∀ μ, h' z μ = v z * h z μ * u z) :
    ∃ k : (interiorBundle (bundle (⊤ : Submonoid 𝔸))).IsomorphismOn (interiorBundle (bundle ⊤)) univ,
      Carries k (halfFields f h hf hh) (halfFields f' h' hf' hh') ∧
        ∀ x, k.toFun PUnit.unit PUnit.unit x = u (position x) := by
  have hu' : ContMDiff (𝓡∂ 4) 𝓘(ℝ, 𝔸) ∞ fun x : interiorOpens Half => u (position x) := fun x =>
    (hu.contDiffAt ((isOpen_lt continuous_const (continuous_apply 3)).mem_nhds
      (position_pos x))).contMDiffAt.comp x (contMDiff_position x)
  have huv' : ∀ x : interiorOpens Half, u (position x) * v (position x) = 1 ∧
    v (position x) * u (position x) = 1 := fun x => huv _ (position_pos x)
  set k := ofLocal (Q := interiorBundle (bundle (⊤ : Submonoid 𝔸))) (fun _ x => u (position x))
    (fun _ x => v (position x)) (fun _ => hu'.contMDiffOn)
    (fun _ x _ => ⟨trivial, trivial, huv' x⟩) fun i j x hx => by
      show u (position x) = 1 * u (position x) * 1
      rw [one_mul, mul_one]
  have hk : ∀ x, k.toFun PUnit.unit PUnit.unit x = u (position x) := fun x => ofLocal_toFun trivial
  have hinv : ∀ x, Ring.inverse (k.toFun PUnit.unit PUnit.unit x) = v (position x) := fun x => by
    rw [hk]
    exact Ring.inverse_unit ⟨_, _, (huv' x).1, (huv' x).2⟩
  refine ⟨k, carries_iff.2 fun i x _ w => ?_, hk⟩
  obtain rfl : i = PUnit.unit := rfl
  have h1 : ∀ f : Coord → Fin 4 → 𝔸, oneForm f x ![w] = ∑ μ, reorder.symm w μ • f (position x) μ :=
    fun f => oneForm_apply f x ![w]
  rw [hinv]
  constructor
  · refine (h1 f').trans ?_
    show _ = v (position x) * oneForm f x ![w] * k.toFun PUnit.unit PUnit.unit x + v (position x) *
      mvfderiv (𝓡∂ 4) (k.toFun PUnit.unit PUnit.unit) x w
    have h2 : mvfderiv (𝓡∂ 4) (k.toFun PUnit.unit PUnit.unit) x w =
        ∑ μ, reorder.symm w μ • fderiv ℝ u (position x) (Pi.single μ 1) := by
      rw [show k.toFun PUnit.unit PUnit.unit = fun x => u (position x) from funext hk]
      exact mvfderiv_comp_position hu x w
    rw [h1, hk, h2, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [hA _ (position_pos x), smul_add, mul_smul_comm, smul_mul_assoc, mul_smul_comm]
  · refine (h1 h').trans ?_
    show _ = v (position x) * oneForm h x ![w] * k.toFun PUnit.unit PUnit.unit x
    rw [h1, hk, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [hΦ _ (position_pos x), mul_smul_comm, smul_mul_assoc]

/-- The neighbourhoods of a boundary point in the coordinates. -/
theorem map_position_comap (x : Half) :
    map position (comap Subtype.val (𝓝 x)) = 𝓝[{w | 0 < w 3}] (reorder.symm ((𝓡∂ 4) x)) := by
  have hi : Topology.IsInducing fun y : Half => reorder.symm ((𝓡∂ 4) y) :=
    reorder.symm.toHomeomorph.isInducing.comp (𝓡∂ 4).isClosedEmbedding.isInducing
  have hr : range position = {w : Coord | 0 < w 3} := by
    refine Subset.antisymm (range_subset_iff.2 position_pos) fun w hw => ?_
    have hm := (param_mem_interior_iff chart_mem_maximalAtlas
      (mem_domain_chart.2 (le_of_lt hw))).2 hw
    refine ⟨⟨param chart w, hm⟩, ?_⟩
    rw [position, coe_param_chart (le_of_lt hw), ContinuousLinearEquiv.symm_apply_apply]
  rw [hi.nhds_eq_comap, comap_comap, ← hr]
  exact Filter.map_comap _ _

variable [CompleteSpace 𝔸]

/-- A gauge transformation between fields on the half space is a function of the coordinates. -/
theorem Carries.exists_halfFields
    {k : (interiorBundle (bundle (⊤ : Submonoid 𝔸))).IsomorphismOn (interiorBundle (bundle ⊤)) univ}
    (hk : Carries k (halfFields f h hf hh) (halfFields f' h' hf' hh')) :
    ∃ u v : Coord → 𝔸, (∀ x, k.toFun PUnit.unit PUnit.unit x = u (position x)) ∧
      ContDiffOn ℝ ∞ u {z | 0 < z 3} ∧ ∀ z, 0 < z 3 → (u z * v z = 1 ∧ v z * u z = 1) ∧ ∀ μ,
        f' z μ = v z * f z μ * u z + v z * fderiv ℝ u z (Pi.single μ 1) ∧
          h' z μ = v z * h z μ * u z := by
  refine ⟨readIn chart (k.toFun PUnit.unit PUnit.unit),
    fun z => Ring.inverse (readIn chart (k.toFun PUnit.unit PUnit.unit) z), fun x => ?_,
    fun z hz => ?_, fun z hz => ?_⟩
  · rw [readIn_apply chart_mem_maximalAtlas (mem_domain_chart.2 (position_pos x).le)
      (position_pos x)]
    exact congrArg _ (Subtype.ext (param_position x).symm)
  · exact (readIn_toFun k chart_mem_maximalAtlas (mem_domain_chart.2 (le_of_lt hz)) hz
      trivial).1.1.contDiffWithinAt
  · obtain ⟨-, -, -, h1, h2⟩ := readIn_toFun k chart_mem_maximalAtlas
      (mem_domain_chart.2 hz.le) hz (i := PUnit.unit) trivial
    refine ⟨⟨h1, h2⟩, fun μ => ?_⟩
    have h3 := hk.connectionIn_higgsIn chart_mem_maximalAtlas (mem_domain_chart.2 hz.le) hz
      (i := PUnit.unit) trivial μ
    rwa [(connectionIn_halfFields hz).1, (connectionIn_halfFields hz).2,
      (connectionIn_halfFields hz).1, (connectionIn_halfFields hz).2] at h3

/-- **The condition at the boundary of the half space** is read in the coordinates. -/
theorem isTrivialAt_halfSpace_iff {G : Submonoid 𝔸}
    {k : (interiorBundle (bundle G)).IsomorphismOn (interiorBundle (bundle G)) univ} {x : Half} :
    IsTrivialAt k x ↔ Tendsto (k.toFun PUnit.unit PUnit.unit) (comap Subtype.val (𝓝 x)) (𝓝 1) ∧
      ∀ μ, Tendsto (fun y => position y 3 • mvfderiv (𝓡∂ 4) (k.toFun PUnit.unit PUnit.unit) y
        (reorder (Pi.single μ 1))) (comap Subtype.val (𝓝 x)) (𝓝 0) := by
  have hf (y : interiorOpens Half) μ : frame chart (coords chart y) μ = reorder (Pi.single μ 1) :=
    frame_chart (position_pos y).le μ
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := isTrivialAt_iff.1 h PUnit.unit trivial
    refine ⟨h1, fun μ => (h2 chart chart_mem_maximalAtlas (mem_univ x) μ).congr fun y => ?_⟩
    rw [hf]
    rfl
  · rintro ⟨h1, h2⟩
    have h3 := (tendsto_sub_nhds_zero_iff.2 h1).norm.add
      (tendsto_finsetSum Finset.univ fun μ _ => (h2 μ).norm)
    simp only [norm_zero, Finset.sum_const_zero, add_zero] at h3
    refine isTrivialAt_of_chart chart_mem_maximalAtlas (mem_univ x) (j := PUnit.unit) trivial
      (h3.congr fun y => ?_)
    obtain ⟨hpos, h4, h5⟩ :=
      readIn_coords chart_mem_maximalAtlas k (mem_univ y.1) (i := PUnit.unit) trivial
    simp only [gaugeSize, edgeSize, h4, h5, hf, norm_smul, Real.norm_eq_abs, Finset.mul_sum]
    rw [abs_of_pos (position_pos y)]
    rfl

/-- For a function of the coordinates: it tends to one, and `y` times its derivative to zero. -/
theorem isTrivialAt_iff_of_position {u : Coord → 𝔸} (hu : ContDiffOn ℝ ∞ u {z | 0 < z 3})
    {k : (interiorBundle (bundle (⊤ : Submonoid 𝔸))).IsomorphismOn (interiorBundle (bundle ⊤)) univ}
    (hk : ∀ x, k.toFun PUnit.unit PUnit.unit x = u (position x)) {x : Half} :
    IsTrivialAt k x ↔ Tendsto u (𝓝[{w | 0 < w 3}] reorder.symm ((𝓡∂ 4) x)) (𝓝 1) ∧
      ∀ μ, Tendsto (fun w => w 3 • fderiv ℝ u w (Pi.single μ 1))
        (𝓝[{w | 0 < w 3}] reorder.symm ((𝓡∂ 4) x)) (𝓝 0) := by
  rw [isTrivialAt_halfSpace_iff, ← map_position_comap]
  simp only [tendsto_map'_iff, show k.toFun PUnit.unit PUnit.unit = fun x => u (position x) from
    funext hk, mvfderiv_comp_position hu, ContinuousLinearEquiv.symm_apply_apply, Pi.single_apply,
    ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rfl

end FurtherNotions.NahmPole

end
