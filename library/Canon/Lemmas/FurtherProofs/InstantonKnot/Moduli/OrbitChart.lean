/-
The volume of a space of orbits.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.DensityAtlas
import Canon.Lemmas.FurtherProofs.PropertyP.Invariance.OrbitSpace
import Mathlib.Analysis.InnerProductSpace.NormDet
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# The volume of a space of orbits

Let a group act by isometries on a space of solutions, and let each solution `z` have a function
which, to first order at `z`, is a coordinate system of the orbits near `z`.  If these functions are
carried to each other by the group up to rotations, then the space of orbits has a volume.

## Main definitions

* `FurtherProofs.InstantonKnot.IsOrbitChart`: a parametrisation of orbits.
* `FurtherProofs.InstantonKnot.orbitDensity`: the density of the volume in a parametrisation.

## Main result

* `FurtherProofs.InstantonKnot.exists_measure_orbitSpace`: the volume.
-/

open MeasureTheory Set Filter Asymptotics Topology
open scoped NNReal ENNReal
open FurtherProofs.PropertyP.Invariance (OrbitSpace)

namespace FurtherProofs.InstantonKnot

section Derivative

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- A map whose values are determined to first order is differentiable. -/
theorem hasFDerivAt_of_isLittleO {θ : E → F} {s : E} (L : F ≃L[ℝ] F) (M : E →L[ℝ] F)
    (h : (fun u => L (θ u - θ s) - M (u - s)) =o[𝓝 s] fun u => ‖θ u - θ s‖ + ‖u - s‖) :
    HasFDerivAt θ ((L.symm : F →L[ℝ] F) ∘L M) s := by
  set N := (L.symm : F →L[ℝ] F) ∘L M
  have h1 : (fun u => θ u - θ s - N (u - s)) =o[𝓝 s] fun u => ‖θ u - θ s‖ + ‖u - s‖ := by
    refine (((L.symm : F →L[ℝ] F).isBigO_comp _ _).trans_isLittleO h).congr_left fun u => ?_
    simp [N]
  refine hasFDerivAt_iff_isLittleO.2 (h1.trans_isBigO (.of_bound (2 * ‖N‖ + 2) ?_))
  filter_upwards [h1.def one_half_pos] with u hu
  have h2 := norm_sub_norm_le (θ u - θ s) (N (u - s))
  have h3 := N.le_opNorm (u - s)
  rw [Real.norm_of_nonneg (by positivity)] at hu ⊢
  linarith

end Derivative

variable {E G S : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Group G] [MulAction G S]
  [PseudoEMetricSpace S]

/-- The density in the parametrisation `γ` of the volume that the functions `ω z` give to first
order at `z`. -/
noncomputable def orbitDensity (ω : S → S → E) (γ : E → S) (s : E) : ℝ :=
  |(fderiv ℝ (fun u => ω (γ s) (γ u)) s).det|

/-- **A parametrisation of orbits** by the open set `V`: it meets each orbit at most once, and near
each of its points the orbits are those that it meets near it.  Speeds are measured by `σ`, and to
first order at `z` the function `ω z` is a coordinate system of the orbits. -/
structure IsOrbitChart (G : Type*) [Group G] [MulAction G S] (σ : S → S → ℝ≥0∞) (ω : S → S → E)
    (V : Set E) (γ : E → S) : Prop where
  isOpen : IsOpen V
  continuousOn : ContinuousOn γ V
  injective : ∀ s ∈ V, ∀ t ∈ V, (∃ g : G, g • γ s = γ t) → s = t
  absorbing : ∀ s ∈ V, ∀ N ∈ 𝓝 s, ∀ᶠ y in 𝓝 (γ s), ∃ t ∈ N, ∃ g : G, g • γ t = y
  speed : ∀ s ∈ V, ∃ C : ℝ≥0, ∀ᶠ u in 𝓝 s, σ (γ u) (γ s) ≤ C * edist u s
  velocity : ∀ s ∈ V, ∃ L : E ≃L[ℝ] E, HasFDerivAt (fun u => ω (γ s) (γ u)) (L : E →L[ℝ] E) s
  continuousOn_density : ContinuousOn (orbitDensity ω γ) V

variable {σ : S → S → ℝ≥0∞} {ω : S → S → E}

/-- Parametrisations of smaller parts. -/
theorem IsOrbitChart.mono {V V' : Set E} {γ : E → S} (h : IsOrbitChart G σ ω V γ) (hV' : IsOpen V')
    (hV : V' ⊆ V) : IsOrbitChart G σ ω V' γ where
  isOpen := hV'
  continuousOn := h.continuousOn.mono hV
  injective s hs t ht := h.injective s (hV hs) t (hV ht)
  absorbing s hs := h.absorbing s (hV hs)
  speed s hs := h.speed s (hV hs)
  velocity s hs := h.velocity s (hV hs)
  continuousOn_density := h.continuousOn_density.mono hV

variable [IsIsometricSMul G S]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
/-- A family of points on an open set is an open embedding in the space of orbits if it meets each
orbit at most once, and near each of its points all orbits. -/
theorem isOpenEmbedding_mk [TopologicalSpace E] {V : Set E} {γ : E → S} (hV : IsOpen V)
    (hγ : ContinuousOn γ V) (hinj : ∀ s ∈ V, ∀ t ∈ V, (∃ g : G, g • γ s = γ t) → s = t)
    (habs : ∀ s ∈ V, ∀ N ∈ 𝓝 s, ∀ᶠ y in 𝓝 (γ s), ∃ t ∈ N, ∃ g : G, g • γ t = y) :
    IsOpenEmbedding (V.domRestrict fun s => (OrbitSpace.mk (γ s) : OrbitSpace G S)) := by
  refine .of_continuous_injective_isOpenMap (continuousOn_iff_continuous_domRestrict.1
    (OrbitSpace.continuous_mk.comp_continuousOn hγ)) (injOn_iff_injective.1
      fun s hs t ht hst => hinj s hs t ht (OrbitSpace.mk_eq_iff.1 hst))
    (isOpenMap_iff_nhds_le.2 fun ⟨s, hs⟩ A hA => ?_)
  rw [mem_map, nhds_subtype_eq_comap] at hA
  obtain ⟨N, hN, hNA⟩ := hA
  show A ∈ 𝓝 (OrbitSpace.mk (γ s) : OrbitSpace G S)
  rw [← OrbitSpace.map_mk_nhds, mem_map]
  filter_upwards [habs s hs _ (inter_mem hN (hV.mem_nhds hs))] with y ⟨t, ht, hg⟩
  rw [mem_preimage, ← OrbitSpace.mk_eq_iff.2 hg]
  exact hNA (show (⟨t, ht.2⟩ : V) ∈ Subtype.val ⁻¹' N from ht.1)

/-- A parametrisation is an open embedding in the space of orbits. -/
theorem IsOrbitChart.isOpenEmbedding {V : Set E} {γ : E → S} (h : IsOrbitChart G σ ω V γ) :
    IsOpenEmbedding (V.domRestrict fun s => (OrbitSpace.mk (γ s) : OrbitSpace G S)) :=
  isOpenEmbedding_mk h.isOpen h.continuousOn h.injective h.absorbing

variable (hσ : ∀ (g : G) (y y' : S), σ (g • y) (g • y') = σ y y')
  (hω : ∀ (g : G) (y : S), ∃ R : E ≃ₗᵢ[ℝ] E, ∀ᶠ y' in 𝓝 y, ω (g • y) (g • y') = R (ω y y'))
  (hfirst : ∀ z : S, ∀ c : ℝ≥0, 0 < c → ∀ᶠ p in 𝓝 (z, z), (∃ g : G, g • p.1 = p.2) →
    ENNReal.ofReal ‖ω z p.1 - ω z p.2‖ ≤ c * (σ p.1 z + σ p.2 z))

include hσ hfirst in
/-- **Changes of parameters are differentiable**, if the gauge transformation `g` changes the
coordinates by the rotation `R`. -/
theorem IsOrbitChart.exists_change {V V' : Set E} {γ γ' : E → S} (h : IsOrbitChart G σ ω V γ)
    (h' : IsOrbitChart G σ ω V' γ') {s t : E} (hs : s ∈ V) (ht : t ∈ V') {g : G}
    (hg : g • γ s = γ' t) {R : E ≃ₗᵢ[ℝ] E}
    (hR : ∀ᶠ y in 𝓝 (γ s), ω (g • γ s) (g • y) = R (ω (γ s) y)) :
    ∃ (θ : E → E) (θ' : E →L[ℝ] E), θ s = t ∧ HasFDerivAt θ θ' s ∧
      (∀ᶠ u in 𝓝 s, θ u ∈ V' ∧ ∃ a : G, a • γ' (θ u) = γ u) ∧
        fderiv ℝ (fun u => ω (γ' t) (γ' u)) t ∘L θ' =
          (R : E →L[ℝ] E) ∘L fderiv ℝ (fun u => ω (γ s) (γ u)) s := by
  classical
  obtain ⟨L, hL⟩ := h.velocity s hs
  obtain ⟨L', hL'⟩ := h'.velocity t ht
  obtain ⟨C, hC⟩ := h.speed s hs
  obtain ⟨C', hC'⟩ := h'.speed t ht
  rw [hg] at hR
  have hRs := hR.self_of_nhds
  -- the point of the other parametrisation on the same orbit
  let P (u t' : E) : Prop := t' ∈ V' ∧ ∃ a : G, a • γ' t' = g • γ u
  let θ (u : E) : E := if h1 : ∃ t', P u t' then h1.choose else t
  have hθ {u t' : E} (h1 : P u t') : θ u = t' := by
    have h2 : ∃ t', P u t' := ⟨t', h1⟩
    obtain ⟨h3, a, h4⟩ := h2.choose_spec
    obtain ⟨h5, b, h6⟩ := h1
    rw [show θ u = h2.choose from dif_pos h2]
    exact h'.injective _ h3 _ h5 ⟨b⁻¹ * a, by rw [mul_smul, h4, ← h6, inv_smul_smul]⟩
  have hθs : θ s = t := hθ ⟨ht, 1, by rw [one_smul, hg]⟩
  have h1 : Tendsto (fun u => g • γ u) (𝓝 s) (𝓝 (γ' t)) := by
    rw [← hg]
    exact ((isometry_smul S g).continuous.tendsto _).comp
      (h.continuousOn.continuousAt (h.isOpen.mem_nhds hs)).tendsto
  have h2 {N : Set E} (hN : N ∈ 𝓝 t) : ∀ᶠ u in 𝓝 s, θ u ∈ N ∧ P u (θ u) := by
    filter_upwards [h1.eventually (h'.absorbing t ht _ (inter_mem hN (h'.isOpen.mem_nhds ht)))]
      with u ⟨t', ht', ha⟩
    rw [hθ ⟨ht'.2, ha⟩]
    exact ⟨ht'.1, ht'.2, ha⟩
  have h3 : Tendsto θ (𝓝 s) (𝓝 t) := fun N hN => (h2 hN).mono fun u hu => hu.1
  have h4 : Tendsto (fun u => γ' (θ u)) (𝓝 s) (𝓝 (γ' t)) :=
    (h'.continuousOn.continuousAt (h'.isOpen.mem_nhds ht)).tendsto.comp h3
  -- the first order
  have hD : (fun u => ω (γ' t) (γ' (θ u)) - ω (γ' t) (g • γ u)) =o[𝓝 s]
      fun u => ‖θ u - t‖ + ‖u - s‖ := by
    refine isLittleO_iff.2 fun c hc => ?_
    have hc' : 0 < c / (C' + C + 1) := by positivity
    filter_upwards [(h4.prodMk_nhds h1).eventually (hfirst (γ' t) ⟨_, hc'.le⟩ hc'),
      h3.eventually hC', hC, h2 univ_mem] with u h5 h6 h7 h8
    have h9 : σ (g • γ u) (γ' t) ≤ C * edist u s := by rwa [← hg, hσ]
    have h10 : ‖ω (γ' t) (γ' (θ u)) - ω (γ' t) (g • γ u)‖ ≤
        c / (C' + C + 1) * (C' * ‖θ u - t‖ + C * ‖u - s‖) := by
      refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).1
        (((h5 h8.2.2).trans (mul_le_mul_right (add_le_add h6 h9) _)).trans_eq ?_)
      rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm, ENNReal.ofReal_mul hc'.le,
        ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul C'.coe_nonneg,
        ENNReal.ofReal_mul C.coe_nonneg, ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal,
        ENNReal.ofReal_eq_coe_nnreal hc'.le]
      rfl
    refine h10.trans ?_
    rw [Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div, div_le_iff₀ (by positivity),
      mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hc.le
    nlinarith [norm_nonneg (θ u - t), norm_nonneg (u - s),
      mul_nonneg C.coe_nonneg (norm_nonneg (θ u - t)),
      mul_nonneg C'.coe_nonneg (norm_nonneg (u - s))]
  have hA := (hasFDerivAt_iff_isLittleO.1 hL').comp_tendsto h3
  have hB := ((R : E →L[ℝ] E).isBigO_comp _ _).trans_isLittleO (hasFDerivAt_iff_isLittleO.1 hL)
  have h5 : (fun u => L' (θ u - θ s) - ((R : E →L[ℝ] E) ∘L L) (u - s)) =o[𝓝 s]
      fun u => ‖θ u - θ s‖ + ‖u - s‖ := by
    rw [hθs]
    have h6 : (fun u => θ u - t) =O[𝓝 s] fun u => ‖θ u - t‖ + ‖u - s‖ :=
      .of_bound 1 (.of_forall fun u => by
        rw [one_mul, Real.norm_of_nonneg (by positivity)]
        exact le_add_of_nonneg_right (norm_nonneg _))
    have h7 : (fun u => u - s) =O[𝓝 s] fun u => ‖θ u - t‖ + ‖u - s‖ :=
      .of_bound 1 (.of_forall fun u => by
        rw [one_mul, Real.norm_of_nonneg (by positivity)]
        exact le_add_of_nonneg_left (norm_nonneg _))
    refine ((hD.sub (hA.trans_isBigO h6)).add (hB.trans_isBigO h7)).congr' ?_ .rfl
    filter_upwards [(h.continuousOn.continuousAt (h.isOpen.mem_nhds hs)).eventually hR] with u hu
    have h8 : R (ω (γ s) (γ u) - ω (γ s) (γ s) - L (u - s)) =
        ω (γ' t) (g • γ u) - ω (γ' t) (γ' t) - R (L (u - s)) := by
      rw [map_sub, map_sub, ← hu, ← hRs, hg]
    show ω (γ' t) (γ' (θ u)) - ω (γ' t) (g • γ u) -
      (ω (γ' t) (γ' (θ u)) - ω (γ' t) (γ' t) - L' (θ u - t)) +
        R (ω (γ s) (γ u) - ω (γ s) (γ s) - L (u - s)) = L' (θ u - t) - R (L (u - s))
    rw [h8]
    abel
  refine ⟨θ, _, hθs, hasFDerivAt_of_isLittleO L' _ h5, (h2 univ_mem).mono fun u hu => ?_, ?_⟩
  · obtain ⟨-, hu, a, ha⟩ := hu
    exact ⟨hu, g⁻¹ * a, by rw [mul_smul, ha, inv_smul_smul]⟩
  · rw [hL.fderiv, hL'.fderiv, ← ContinuousLinearMap.comp_assoc, L'.coe_comp_coe_symm,
      ContinuousLinearMap.id_comp]

variable [FiniteDimensional ℝ E]

omit [IsIsometricSMul G S] [MulAction G S] [Group G] [PseudoEMetricSpace S] in
/-- The densities in two parametrisations whose first derivatives fit. -/
theorem orbitDensity_eq {γ γ' : E → S} {s t : E} {θ' : E →L[ℝ] E} {R : E ≃ₗᵢ[ℝ] E}
    (h : fderiv ℝ (fun u => ω (γ' t) (γ' u)) t ∘L θ' =
      (R : E →L[ℝ] E) ∘L fderiv ℝ (fun u => ω (γ s) (γ u)) s) :
    orbitDensity ω γ s = |θ'.det| * orbitDensity ω γ' t := by
  have h1 (A B : E →L[ℝ] E) : (A ∘L B).det = A.det * B.det := LinearMap.det_comp _ _
  have h2 : |(R : E →L[ℝ] E).det| = 1 :=
    (LinearMap.normDet_eq_abs_det _).symm.trans R.toLinearIsometry.normDet_eq_one
  have h3 := congrArg (|·.det|) h
  rw [h1, h1, abs_mul, abs_mul, h2, one_mul] at h3
  rw [orbitDensity, orbitDensity, ← h3, mul_comm]

include hσ hω hfirst in
/-- Parametrisations of orbits have densities that fit. -/
theorem isDensityAtlas_of_isOrbitChart {ι : Type*} {V : ι → Set E} {γ : ι → E → S}
    (h : ∀ i, IsOrbitChart G σ ω (V i) (γ i)) :
    IsDensityAtlas V (fun i s => (OrbitSpace.mk (γ i s) : OrbitSpace G S)) fun i =>
      orbitDensity ω (γ i) where
  isOpen i := (h i).isOpen
  injOn i s hs t ht hst := (h i).injective s hs t ht (OrbitSpace.mk_eq_iff.1 hst)
  nonneg _ _ _ := abs_nonneg _
  continuousOn i := (h i).continuousOn_density
  change i j s t hs ht hst := by
    obtain ⟨g, hg⟩ := OrbitSpace.mk_eq_iff.1 hst
    obtain ⟨R, hR⟩ := hω g (γ i s)
    obtain ⟨θ, θ', h1, h2, h3, h4⟩ := (h i).exists_change hσ hfirst (h j) hs ht hg hR
    exact ⟨θ, θ', h1, h2, h3.mono fun u hu => hu.imp_right OrbitSpace.mk_eq_iff.2,
      orbitDensity_eq h4⟩

noncomputable instance : MeasurableSpace (OrbitSpace G S) := borel _

instance : BorelSpace (OrbitSpace G S) := ⟨rfl⟩

variable [MeasurableSpace E] [BorelSpace E]

include hσ hω hfirst in
/-- **The volume of a space of orbits.** -/
theorem exists_measure_orbitSpace [LindelofSpace (OrbitSpace G S)]
    (h : ∀ z : S, ∃ (V : Set E) (γ : E → S), IsOrbitChart G σ ω V γ ∧ ∃ s ∈ V, γ s = z) :
    ∃ μ : Measure (OrbitSpace G S), SFinite μ ∧ ∀ (V : Set E) (γ : E → S),
      IsOrbitChart G σ ω V γ →
        IsDensityChart μ volume V (fun s => OrbitSpace.mk (γ s)) (orbitDensity ω γ) := by
  let ι := {p : Set E × (E → S) // IsOrbitChart G σ ω p.1 p.2}
  have hD := isDensityAtlas_of_isOrbitChart hσ hω hfirst fun i : ι => i.2
  choose V γ hc s hs hz using h
  choose r hr using fun q : OrbitSpace G S => q.exists_mk_eq
  obtain ⟨T, hT, hTS⟩ := LindelofSpace.elim_nhds_subcover
    (fun q => (fun t => OrbitSpace.mk (γ (r q) t)) '' V (r q)) fun q => by
      have h1 := (hc _).absorbing _ (hs (r q)) _ ((hc _).isOpen.mem_nhds (hs _))
      have h2 : 𝓝 q = map OrbitSpace.mk (𝓝 (r q)) := by rw [OrbitSpace.map_mk_nhds, hr]
      rw [hz] at h1
      rw [h2, mem_map]
      filter_upwards [h1] with y ⟨t, ht, hg⟩
      exact ⟨t, ht, OrbitSpace.mk_eq_iff.2 hg⟩
  have hcov (x : OrbitSpace G S) : ∃ i ∈ (fun q => (⟨(V (r q), γ (r q)), hc _⟩ : ι)) '' T,
      ∃ t ∈ i.1.1, OrbitSpace.mk (i.1.2 t) = x := by
    obtain ⟨q, hq, t, ht, hx⟩ := mem_iUnion₂.1 (hTS.superset (mem_univ x))
    exact ⟨_, mem_image_of_mem _ hq, t, ht, hx⟩
  have hC := hT.image fun q => (⟨(V (r q), γ (r q)), hc _⟩ : ι)
  have hμ := hD.exists_measure volume hC hcov
  have heq : chartSpace (fun i : ι => i.1.1)
      (fun i s => (OrbitSpace.mk (i.1.2 s) : OrbitSpace G S)) hD.isOpen = borel _ := by
    refine le_antisymm (fun A hA => ?_) (MeasurableSpace.generateFrom_le fun U hU i =>
      ((OrbitSpace.continuous_mk.comp_continuousOn i.2.continuousOn).isOpen_inter_preimage
        i.2.isOpen hU).measurableSet)
    have h1 (i : ι) : MeasurableSet ((fun s => (OrbitSpace.mk (i.1.2 s) : OrbitSpace G S)) ''
        (i.1.1 ∩ (fun s => OrbitSpace.mk (i.1.2 s)) ⁻¹' A)) := by
      have h2 := i.2.isOpenEmbedding.measurableEmbedding.measurableSet_image.2
        (measurable_subtype_coe (hA i))
      rwa [domRestrict_eq, image_comp, Subtype.image_preimage_coe, ← inter_assoc, inter_self] at h2
    have h2 : A = ⋃ i ∈ (fun q => (⟨(V (r q), γ (r q)), hc _⟩ : ι)) '' T,
        (fun s => (OrbitSpace.mk (i.1.2 s) : OrbitSpace G S)) ''
          (i.1.1 ∩ (fun s => OrbitSpace.mk (i.1.2 s)) ⁻¹' A) := by
      refine Subset.antisymm (fun x hx => ?_) (iUnion₂_subset fun i _ => ?_)
      · obtain ⟨i, hi, t, ht, rfl⟩ := hcov x
        exact mem_iUnion₂.2 ⟨i, hi, t, ⟨ht, hx⟩, rfl⟩
      · rintro _ ⟨t, ⟨-, ht⟩, rfl⟩
        exact ht
    rw [h2]
    exact .biUnion hC fun i _ => h1 i
  rw [heq] at hμ
  obtain ⟨μ, h1, h2⟩ := hμ
  exact ⟨μ, h1, fun V γ h => h2 ⟨(V, γ), h⟩⟩

end FurtherProofs.InstantonKnot
