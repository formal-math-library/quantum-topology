/-
Fields on the interior changed in a chart by a cut-off function.
-/
import Canon.Lemmas.Gauge.NahmPole.Blending
import Canon.Lemmas.Gauge.NahmPole.EdgeElliptic
import Canon.Lemmas.Gauge.NahmPole.IteratedEdge.GluedForms
import Canon.Lemmas.Gauge.Stabilizer
import Canon.Lemmas.FurtherNotions.NahmPole.MovedForms

/-!
# Blending fields in a chart

Let `χ` be a smooth function on a four-manifold with boundary whose support lies in a chart inside a
member of the trivialising cover.  Then the fields `(A, Φ)` on the interior can be replaced by
`(1 - χ) (A, Φ) + χ (A₀, Φ₀)`, for any components `A₀` and `Φ₀` in the chart that are smooth where
`y > 0` and have values in the Lie algebra.

## Main results

* `KapustinWitten.exists_adjointForm_cutoff`: adjoint one-forms with support in a chart.
* `KapustinWitten.exists_isBlend`: the new fields.
-/

open Set Filter ComparisonTheorems.IteratedEdge
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

universe w

namespace KapustinWitten

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {ψ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)}
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}
  {P : Gauge.MatrixBundle.{w} (𝓡∂ 4) W G} {j : P.ι} {χ : W → ℝ}

/-- The one-form with the components `f` in the coordinates. -/
def ofComponents (f : Coord → Fin 4 → 𝔸) (z : Coord) : Coord [⋀^Fin 1]→L[ℝ] 𝔸 :=
  ContinuousAlternatingMap.ofSubsingleton ℝ Coord 𝔸 0
    (∑ μ, (ContinuousLinearMap.proj μ : Coord →L[ℝ] ℝ).smulRight (f z μ))

/-- Its values. -/
theorem ofComponents_apply (f : Coord → Fin 4 → 𝔸) (z : Coord) (v : Fin 1 → Coord) :
    ofComponents f z v = ∑ μ, v 0 μ • f z μ := by
  show (∑ μ, (ContinuousLinearMap.proj μ : Coord →L[ℝ] ℝ).smulRight (f z μ)) (v 0) = _
  simp

/-- It is as smooth as its components. -/
theorem contDiffOn_ofComponents {f : Coord → Fin 4 → 𝔸} {S : Set Coord} (hf : ContDiffOn ℝ ∞ f S) :
    ContDiffOn ℝ ∞ (ofComponents f) S := by
  let K : (Fin 4 → 𝔸) →L[ℝ] (Coord [⋀^Fin 1]→L[ℝ] 𝔸) :=
    ∑ μ, ((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := Coord) (F := 𝔸)
        (0 : Fin 1)).toContinuousLinearEquiv.toContinuousLinearMap.comp
      (ContinuousLinearMap.smulRightL ℝ Coord 𝔸 (ContinuousLinearMap.proj μ : Coord →L[ℝ] ℝ))).comp
      (ContinuousLinearMap.proj μ)
  refine (K.contDiff.comp_contDiffOn hf).congr fun z _ => ?_
  ext v
  rw [ofComponents_apply]
  simp [K, sum_apply]

/-- The components of the form of a function with values in one-forms are that function. -/
theorem formOfCoords_ofComponents (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W)
    (f : Coord → Fin 4 → 𝔸) {z : Coord} (hz : z ∈ domain ψ) (h : param ψ z ∈ interiorOpens W)
    (μ : Fin 4) : formOfCoords ψ (ofComponents f) ⟨param ψ z, h⟩ ![frame ψ z μ] = f z μ := by
  refine (formOfCoords_apply (ofComponents f) _ _).trans ((ofComponents_apply f _ _).trans ?_)
  have h2 : interiorCoords ψ ⟨param ψ z, h⟩ = z := coords_param hz
  rw [h2]
  exact (Finset.sum_congr rfl fun ν _ => congrArg (· • f z ν)
    (congrFun (mfderiv_interiorCoords_frame hψ hz h μ) ν)).trans (by simp [Pi.single_apply])

/-- **An adjoint one-form with support in a chart**, given by its components there. -/
theorem exists_adjointForm_cutoff [CompleteSpace 𝔸]
    (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W) (hj : ψ.source ⊆ P.baseSet j)
    {f : Coord → Fin 4 → 𝔸} (hf : ContDiffOn ℝ ∞ f (domain ψ ∩ {z | 0 < z 3}))
    (hm : ∀ z ∈ domain ψ, 0 < z 3 → ∀ μ, f z μ ∈ Submodule.span ℝ (Gauge.lieAlgebra G))
    (hχ : ContMDiff (𝓡∂ 4) 𝓘(ℝ, ℝ) ∞ χ) (hs : tsupport χ ⊆ ψ.source) :
    ∃ η : (interiorBundle P).adjointForms 1,
      (∀ z ∈ domain ψ, 0 < z 3 → ∀ μ,
        component ψ (η.1 j) z μ = χ (param ψ z) • f z μ) ∧
      ∀ (i : P.ι) (x : interiorOpens W), (x : W) ∉ tsupport χ → η.1 i x = 0 := by
  classical
  let L : P.ι → interiorOpens W → 𝔸 →L[ℝ] 𝔸 := fun i x =>
    χ x • (ContinuousLinearMap.mul ℝ 𝔸 (P.transition i j x)).comp
      ((ContinuousLinearMap.mul ℝ 𝔸).flip (P.transition j i x))
  have hL : ∀ i x X, L i x X = χ x • (P.transition i j x * X * P.transition j i x) :=
    fun i x X => by simp [L, mul_assoc]
  let η : P.ι → (x : interiorOpens W) → TangentSpace (𝓡∂ 4) x [⋀^Fin 1]→L[ℝ] 𝔸 := fun i x =>
    if (x : W) ∈ P.baseSet i ∩ ψ.source then
      (L i x).compContinuousAlternatingMap (formOfCoords ψ (ofComponents f) x) else 0
  have hη : ∀ i (x : interiorOpens W), (x : W) ∈ P.baseSet i ∩ ψ.source → ∀ v,
      η i x v = χ x • (P.transition i j x * formOfCoords ψ (ofComponents f) x v *
        P.transition j i x) := fun i x hx v => by
    simp only [η, if_pos hx]
    exact hL i x _
  have hzero : ∀ i (x : interiorOpens W), (x : W) ∉ tsupport χ → η i x = 0 := fun i x hx => by
    by_cases h : (x : W) ∈ P.baseSet i ∩ ψ.source
    · ext v
      rw [hη i x h, image_eq_zero_of_notMem_tsupport hx, zero_smul]
      rfl
    · exact if_neg h
  have hmem : ∀ x : interiorOpens W, (x : W) ∈ ψ.source → ∀ v,
      formOfCoords ψ (ofComponents f) x v ∈ Submodule.span ℝ (Gauge.lieAlgebra G) := by
    intro x hx v
    have hz := interiorCoords_mem hψ hx
    rw [(formOfCoords_apply (ofComponents f) x v).trans (ofComponents_apply f _ _)]
    exact Submodule.sum_mem _ fun μ _ => Submodule.smul_mem _ _ (hm _ hz.1 hz.2 μ)
  refine ⟨⟨η, fun i => Gauge.MatrixBundle.contDiffOn_chartDomain_iff.2 fun x hx => ?_,
    fun i x v => ?_, fun i x hx => if_neg fun h => hx h.1, fun i i' x hx v => ?_⟩,
    fun z hz hz3 μ => ?_, hzero⟩
  · by_cases hxψ : (x : W) ∈ ψ.source
    · have hn : {y : interiorOpens W | (y : W) ∈ P.baseSet i ∩ ψ.source} ∈ 𝓝 x :=
        (((P.isOpen_baseSet i).inter ψ.open_source).preimage continuous_subtype_val).mem_nhds
          ⟨hx, hxψ⟩
      have hg : ∀ a b : P.ι, (x : W) ∈ P.baseSet a ∩ P.baseSet b →
          ContMDiffAt (𝓡∂ 4) 𝓘(ℝ, 𝔸) ∞ (fun y : interiorOpens W => P.transition a b y) x :=
        fun a b hab => ((P.contMDiffOn_transition a b).contMDiffAt
          (((P.isOpen_baseSet a).inter (P.isOpen_baseSet b)).mem_nhds hab)).comp x
            contMDiff_subtype_val.contMDiffAt
      have hLs : ContMDiffAt (𝓡∂ 4) 𝓘(ℝ, 𝔸 →L[ℝ] 𝔸) ∞ (L i) x :=
        ((hχ.comp contMDiff_subtype_val).contMDiffAt).smul
          (((ContinuousLinearMap.mul ℝ 𝔸).contDiff.contMDiff.contMDiffAt.comp x
            (hg i j ⟨hx, hj hxψ⟩)).clm_comp
          ((ContinuousLinearMap.mul ℝ 𝔸).flip.contDiff.contMDiff.contMDiffAt.comp x
            (hg j i ⟨hj hxψ, hx⟩)))
      have he := Manifold.formInChart_eventuallyEq_of_eventuallyEq x (mem_extChartAt_target x)
        (η := η i) (η' := fun y => (L i y).compContinuousAlternatingMap
          (formOfCoords ψ (ofComponents f) y)) (by
            rw [extChartAt_to_inv]
            exact mem_of_superset hn fun y hy => if_pos hy)
      refine (FurtherNotions.NahmPole.contDiffWithinAt_formInChartB_comp hLs ?_).congr_of_eventuallyEq
        he (he.self_of_nhdsWithin (mem_range_self _))
      exact contDiffWithinAt_formOfCoords hψ (contDiffOn_ofComponents hf) hxψ
    · have hn : {y : interiorOpens W | (y : W) ∈ (tsupport χ)ᶜ} ∈ 𝓝 x :=
        ((isClosed_tsupport χ).isOpen_compl.preimage continuous_subtype_val).mem_nhds
          fun h => hxψ (hs h)
      have he := Manifold.formInChart_eventuallyEq_of_eventuallyEq x (mem_extChartAt_target x)
        (η := η i) (η' := 0) (by
            rw [extChartAt_to_inv]
            exact mem_of_superset hn fun y hy => hzero i y hy)
      refine ContDiffWithinAt.congr_of_eventuallyEq ?_ he (he.self_of_nhdsWithin (mem_range_self _))
      rw [Manifold.formInChart_zero]
      exact contDiffWithinAt_const
  · by_cases h : (x : W) ∈ P.baseSet i ∩ ψ.source
    · rw [hη i x h]
      have h1 := P.transition_mul i j i x ⟨⟨h.1, hj h.2⟩, h.1⟩
      have h2 := P.transition_mul j i j x ⟨⟨hj h.2, h.1⟩, hj h.2⟩
      rw [P.transition_self i x h.1] at h1
      rw [P.transition_self j x (hj h.2)] at h2
      exact Submodule.smul_mem _ _ (Gauge.units_conj_mem_span_lieAlgebra ⟨_, _, h1, h2⟩
        (P.transition_mem i j x ⟨h.1, hj h.2⟩) (P.transition_mem j i x ⟨hj h.2, h.1⟩)
        (hmem x h.2 v))
    · simp only [η, if_neg h]
      exact zero_mem _
  · show η i' x v = P.transition i' i x * η i x v * P.transition i i' x
    by_cases h : (x : W) ∈ ψ.source
    · rw [hη i x ⟨hx.1, h⟩, hη i' x ⟨hx.2, h⟩, mul_smul_comm, smul_mul_assoc]
      have h1 := P.transition_mul i' i j x ⟨⟨hx.2, hx.1⟩, hj h⟩
      have h2 := P.transition_mul j i i' x ⟨⟨hj h, hx.1⟩, hx.2⟩
      rw [← h1, ← h2]
      simp only [mul_assoc]
    · rw [hzero i x fun h' => h (hs h'), hzero i' x fun h' => h (hs h')]
      simp
  · have h : param ψ z ∈ interiorOpens W := (param_mem_interior_iff hψ hz).2 hz3
    have hx : param ψ z ∈ P.baseSet j ∩ ψ.source := ⟨hj (param_mem_source hz), param_mem_source hz⟩
    rw [component, dif_pos h]
    show η j ⟨param ψ z, h⟩ ![frame ψ z μ] = _
    rw [hη j ⟨param ψ z, h⟩ hx, formOfCoords_ofComponents hψ f hz h μ,
      P.transition_self j _ hx.1, one_mul, mul_one]

/-- A connection plus an adjoint one-form, for a group whose Lie algebra is a vector space. -/
def Fields.add (hspan : ∀ X ∈ Submodule.span ℝ (Gauge.lieAlgebra G), X ∈ Gauge.lieAlgebra G)
    (F : Fields P) (α η : (interiorBundle P).adjointForms 1) : Fields P where
  connection :=
    { form := fun i x => F.connection.form i x + α.1 i x
      smoothOn := fun i x₀ => by
        show ContDiffOn ℝ ∞ (Manifold.formInChartB (𝓡∂ 4) x₀ (F.connection.form i + α.1 i)) _
        rw [Manifold.formInChart_add]
        exact (F.connection.smoothOn i x₀).add (α.2.1 i x₀)
      mem_lieAlgebra := fun i x hx v => hspan _ (add_mem
        (Submodule.subset_span (F.connection.mem_lieAlgebra i x hx v)) (α.2.2.1 i x v))
      form_eq_zero := fun i x hx => by
        rw [F.connection.form_eq_zero i x hx, α.2.2.2.1 i x hx, add_zero]
      compatible := fun i j x hx v => by
        have h1 := F.connection.compatible i j x hx v
        have h2 := α.2.2.2.2 i j x hx ![v]
        show F.connection.form j x ![v] + α.1 j x ![v] =
          _ * (F.connection.form i x ![v] + α.1 i x ![v]) * _ + _
        rw [h1, h2, mul_add, add_mul]
        abel }
  higgs := F.higgs + η

/-- **Blending fields in a chart.**  Let the smooth function `χ` have its support in the chart `ψ`.
There are fields with the components `(1 - χ) A + χ A₀` and `(1 - χ) Φ + χ Φ₀` in this chart, equal
to the given ones off the support of `χ`. -/
theorem exists_isBlend [CompleteSpace 𝔸]
    (hspan : ∀ X ∈ Submodule.span ℝ (Gauge.lieAlgebra G), X ∈ Gauge.lieAlgebra G) (F : Fields P)
    (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W) (hj : ψ.source ⊆ P.baseSet j)
    {A₀ Φ₀ : Coord → Fin 4 → 𝔸} (hA₀ : ContDiffOn ℝ ∞ A₀ (domain ψ ∩ {z | 0 < z 3}))
    (hΦ₀ : ContDiffOn ℝ ∞ Φ₀ (domain ψ ∩ {z | 0 < z 3}))
    (hm : ∀ z ∈ domain ψ, 0 < z 3 → ∀ μ, A₀ z μ ∈ Submodule.span ℝ (Gauge.lieAlgebra G) ∧
      Φ₀ z μ ∈ Submodule.span ℝ (Gauge.lieAlgebra G))
    (hχ : ContMDiff (𝓡∂ 4) 𝓘(ℝ, ℝ) ∞ χ) (hs : tsupport χ ⊆ ψ.source) :
    ∃ F' : Fields P, IsBlend F F' ψ j A₀ Φ₀ χ := by
  have hsm : ContDiffOn ℝ ∞ (F.connectionIn ψ j) (domain ψ ∩ {z | 0 < z 3}) ∧
      ContDiffOn ℝ ∞ (F.higgsIn ψ j) (domain ψ ∩ {z | 0 < z 3}) :=
    ⟨contDiffOn_pi.2 fun μ z hz =>
        (contDiffAt_connectionIn_higgsIn F hψ hj hz.1 hz.2 μ).1.contDiffWithinAt,
      contDiffOn_pi.2 fun μ z hz =>
        (contDiffAt_connectionIn_higgsIn F hψ hj hz.1 hz.2 μ).2.contDiffWithinAt⟩
  obtain ⟨α, hα, hα'⟩ := exists_adjointForm_cutoff hψ hj (hA₀.sub hsm.1)
    (fun z hz h3 μ => sub_mem (hm z hz h3 μ).1 (connectionIn_higgsIn_mem F ψ j z μ).1) hχ hs
  obtain ⟨η, hη, hη'⟩ := exists_adjointForm_cutoff hψ hj (hΦ₀.sub hsm.2)
    (fun z hz h3 μ => sub_mem (hm z hz h3 μ).2 (connectionIn_higgsIn_mem F ψ j z μ).2) hχ hs
  have hadd : ∀ (φ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)) (i : P.ι) (z : Coord)
      (μ : Fin 4), (F.add hspan α η).connectionIn φ i z μ =
          F.connectionIn φ i z μ + component φ (α.1 i) z μ ∧
        (F.add hspan α η).higgsIn φ i z μ = F.higgsIn φ i z μ + component φ (η.1 i) z μ := by
    intro φ i z μ
    simp only [Fields.connectionIn, Fields.higgsIn, component]
    split_ifs
    · exact ⟨rfl, rfl⟩
    · simp
  refine ⟨F.add hspan α η, fun z hz h3 => ⟨funext fun μ => ?_, funext fun μ => ?_⟩,
    fun φ _ i z _ hz => ⟨funext fun μ => ?_, funext fun μ => ?_⟩⟩
  · rw [(hadd ψ j z μ).1, hα z hz h3 μ]
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply]
    module
  · rw [(hadd ψ j z μ).2, hη z hz h3 μ]
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply]
    module
  · rw [(hadd φ i z μ).1, add_eq_left, component]
    split_ifs with h
    · rw [hα' i ⟨param φ z, h⟩ hz]
      rfl
    · rfl
  · rw [(hadd φ i z μ).2, add_eq_left, component]
    split_ifs with h
    · rw [hη' i ⟨param φ z, h⟩ hz]
      rfl
    · rfl

end KapustinWitten
