import Canon.Geometry.Manifold.Symplectic.EmbeddedKahler.Floer
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Regular level sets of holomorphic maps are complex manifolds

Let `G : E → F` be a holomorphic map of complex vector spaces of finite dimension whose derivative
is onto along its zero set `S`, and `dim E = d + dim F`.  The restrictions to `S` of suitable
complex linear maps `E → ℂᵈ` are the charts of a holomorphic atlas, and the inclusion of `S` is a
closed smooth embedding with complex linear differential.

## Main results

* `SeidelSmith.RegularZeros.chartedSpace`, `SeidelSmith.RegularZeros.isManifold`.
* `SeidelSmith.RegularZeros.isKahlerEmbedding`.
* `SeidelSmith.RegularZeros.contMDiff_iff`: maps into `S`.
-/

open Set Module Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace SeidelSmith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- The set `S` is the zero set of the holomorphic map `G`, whose derivative is onto along it. -/
structure RegularZeros (S : Set E) (G : E → F) : Prop where
  mem_iff : ∀ q, q ∈ S ↔ G q = 0
  contDiff : ContDiff ℂ ω G
  surjective_fderiv : ∀ q ∈ S, Function.Surjective (fderiv ℂ G q)

/-- A holomorphic chart `q ↦ (π q, G q)` of the ambient space at a point of the set `S`, for a
linear map `π` to `ℂᵈ`. -/
structure SliceChart (S : Set E) (G : E → F) (d : ℕ) (p : S) where
  toFlat : OpenPartialHomeomorph E ((Fin d → ℂ) × F)
  proj : E →L[ℂ] (Fin d → ℂ)
  mem_source : (p : E) ∈ toFlat.source
  apply_eq : ∀ q ∈ toFlat.source, toFlat q = (proj q, G q)
  contDiffOn : ContDiffOn ℂ ω toFlat toFlat.source
  contDiffOn_symm : ContDiffOn ℂ ω toFlat.symm toFlat.target

namespace SliceChart

variable {S : Set E} {G : E → F} {d : ℕ} {p : S}

/-- The inverse of a slice chart maps the slice `ℂᵈ × {0}` into the zero set of `G`. -/
theorem apply_symm_zero (c : SliceChart S G d p) {u : Fin d → ℂ}
    (hu : (u, (0 : F)) ∈ c.toFlat.target) :
    c.proj (c.toFlat.symm (u, 0)) = u ∧ G (c.toFlat.symm (u, 0)) = 0 := by
  have h1 := c.apply_eq _ (c.toFlat.map_target hu)
  rw [c.toFlat.right_inv hu] at h1
  exact ⟨(congrArg Prod.fst h1).symm, (congrArg Prod.snd h1).symm⟩

open Classical in
/-- The inverse of the chart of the zero set, with the value `p` off its domain. -/
def chartInv (hS : ∀ q, q ∈ S ↔ G q = 0) (c : SliceChart S G d p) (u : Fin d → ℂ) : S :=
  if hu : (u, (0 : F)) ∈ c.toFlat.target then
    ⟨c.toFlat.symm (u, 0), (hS _).2 (c.apply_symm_zero hu).2⟩ else p

theorem chartInv_val (hS : ∀ q, q ∈ S ↔ G q = 0) (c : SliceChart S G d p) {u : Fin d → ℂ}
    (hu : (u, (0 : F)) ∈ c.toFlat.target) : (c.chartInv hS u : E) = c.toFlat.symm (u, 0) := by
  rw [chartInv, dif_pos hu]

/-- A point of the zero set in the domain of the ambient chart has the second coordinate `0`. -/
theorem toFlat_apply (hS : ∀ q, q ∈ S ↔ G q = 0) (c : SliceChart S G d p) {z : S}
    (hz : (z : E) ∈ c.toFlat.source) : c.toFlat z = (c.proj z, 0) := by
  rw [c.apply_eq _ hz, (hS _).1 z.2]

/-- The chart of the zero set: the restriction of the linear map `π`. -/
def chart (hS : ∀ q, q ∈ S ↔ G q = 0) (c : SliceChart S G d p) :
    OpenPartialHomeomorph S (Fin d → ℂ) where
  toFun z := c.proj z
  invFun := c.chartInv hS
  source := {z | (z : E) ∈ c.toFlat.source}
  target := {u | (u, (0 : F)) ∈ c.toFlat.target}
  map_source' z hz := by
    show (c.proj z, (0 : F)) ∈ c.toFlat.target
    rw [← c.toFlat_apply hS hz]
    exact c.toFlat.map_source hz
  map_target' u hu := by
    show (c.chartInv hS u : E) ∈ c.toFlat.source
    rw [c.chartInv_val hS hu]
    exact c.toFlat.map_target hu
  left_inv' z hz := by
    have h2 : (c.proj z, (0 : F)) ∈ c.toFlat.target := by
      rw [← c.toFlat_apply hS hz]
      exact c.toFlat.map_source hz
    apply Subtype.ext
    rw [c.chartInv_val hS h2, ← c.toFlat_apply hS hz]
    exact c.toFlat.left_inv hz
  right_inv' u hu := by
    show c.proj (c.chartInv hS u : E) = u
    rw [c.chartInv_val hS hu]
    exact (c.apply_symm_zero hu).1
  open_source := c.toFlat.open_source.preimage continuous_subtype_val
  open_target := c.toFlat.open_target.preimage (by fun_prop)
  continuousOn_toFun := (c.proj.continuous.comp continuous_subtype_val).continuousOn
  continuousOn_invFun := by
    rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
    have h1 : ContinuousOn (fun u : Fin d → ℂ => c.toFlat.symm (u, (0 : F)))
        {u | (u, (0 : F)) ∈ c.toFlat.target} :=
      c.toFlat.continuousOn_symm.comp (Continuous.continuousOn (by fun_prop)) (fun u hu => hu)
    exact h1.congr fun u hu => c.chartInv_val hS hu

theorem chart_symm_apply (hS : ∀ q, q ∈ S ↔ G q = 0) (c : SliceChart S G d p)
    {u : Fin d → ℂ} (hu : u ∈ (c.chart hS).target) :
    (((c.chart hS).symm u : S) : E) = c.toFlat.symm (u, 0) :=
  c.chartInv_val hS hu

/-- The inverse of the chart is holomorphic as a map into the ambient space. -/
theorem contDiffOn_chart_symm (hS : ∀ q, q ∈ S ↔ G q = 0) (c : SliceChart S G d p) :
    ContDiffOn ℂ ω (fun u => (((c.chart hS).symm u : S) : E)) (c.chart hS).target := by
  have h1 : ContDiffOn ℂ ω (fun u : Fin d → ℂ => c.toFlat.symm (u, (0 : F)))
      (c.chart hS).target :=
    c.contDiffOn_symm.comp (contDiff_prodMk_left (0 : F)).contDiffOn (fun u hu => hu)
  exact h1.congr fun u hu => c.chart_symm_apply hS hu

end SliceChart

variable [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] {S : Set E} {G : E → F} {d : ℕ}

/-- A linear map from a space of dimension `d + dim F` onto `F` is completed by a linear map to
`ℂᵈ` to an isomorphism with `ℂᵈ × F`. -/
theorem exists_prod_equiv_of_surjective (hE : finrank ℂ E = d + finrank ℂ F)
    {G' : E →L[ℂ] F} (hG' : Function.Surjective G') :
    ∃ (π : E →L[ℂ] (Fin d → ℂ)) (T : E ≃L[ℂ] (Fin d → ℂ) × F),
      (T : E →L[ℂ] (Fin d → ℂ) × F) = π.prod G' := by
  set K : Submodule ℂ E := LinearMap.ker (G' : E →ₗ[ℂ] F) with hK
  have hKn : finrank ℂ K = d := by
    have h1 := LinearMap.finrank_range_add_finrank_ker (G' : E →ₗ[ℂ] F)
    rw [LinearMap.range_eq_top.2 hG', finrank_top, ← hK, hE] at h1
    omega
  let ψ : K ≃ₗ[ℂ] (Fin d → ℂ) :=
    LinearEquiv.ofFinrankEq K (Fin d → ℂ) (by rw [hKn, finrank_fin_fun])
  obtain ⟨P, hP⟩ := LinearMap.exists_leftInverse_of_injective K.subtype K.ker_subtype
  let π₀ : E →ₗ[ℂ] (Fin d → ℂ) := (ψ : K →ₗ[ℂ] (Fin d → ℂ)) ∘ₗ P
  let T₀ : E →ₗ[ℂ] (Fin d → ℂ) × F := π₀.prod (G' : E →ₗ[ℂ] F)
  have hinj : Function.Injective T₀ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    have hvK : v ∈ K := congrArg Prod.snd hv
    have h3 : P v = ⟨v, hvK⟩ := congrArg (fun f : K →ₗ[ℂ] K => f ⟨v, hvK⟩) hP
    have h4 : ψ (P v) = 0 := congrArg Prod.fst hv
    rw [h3] at h4
    exact congrArg Subtype.val (ψ.map_eq_zero_iff.1 h4)
  have hfin : finrank ℂ E = finrank ℂ ((Fin d → ℂ) × F) := by
    rw [hE, finrank_prod, finrank_fin_fun]
  exact ⟨LinearMap.toContinuousLinearMap π₀,
    (LinearMap.linearEquivOfInjective T₀ hinj hfin).toContinuousLinearEquiv, by ext v <;> rfl⟩

namespace RegularZeros

/-- Every point of a regular zero set has a slice chart. -/
theorem nonempty_sliceChart (h : RegularZeros S G) (hE : finrank ℂ E = d + finrank ℂ F) (p : S) :
    Nonempty (SliceChart S G d p) := by
  have : CompleteSpace E := FiniteDimensional.complete ℂ E
  obtain ⟨π, T, hT⟩ := exists_prod_equiv_of_surjective hE (h.surjective_fderiv p p.2)
  set f : E → (Fin d → ℂ) × F := fun q => (π q, G q) with hf
  have hfc : ContDiff ℂ ω f := π.contDiff.prodMk h.contDiff
  have hGd : ∀ q, HasFDerivAt G (fderiv ℂ G q) q := fun q =>
    ((h.contDiff.differentiable (by simp)) q).hasFDerivAt
  have hfd : ∀ q, HasFDerivAt f (π.prod (fderiv ℂ G q)) q := fun q =>
    π.hasFDerivAt.prodMk (hGd q)
  have hfp : HasFDerivAt f (T : E →L[ℂ] (Fin d → ℂ) × F) p := by
    rw [hT]
    exact hfd p
  set Φ₀ : OpenPartialHomeomorph E ((Fin d → ℂ) × F) :=
    ContDiffAt.toOpenPartialHomeomorph f hfc.contDiffAt hfp (by simp) with hΦ₀
  have hΦ₀f : ∀ q, Φ₀ q = f q := fun q =>
    congrFun (ContDiffAt.toOpenPartialHomeomorph_coe hfc.contDiffAt hfp (by simp)) q
  set U : Set E := fderiv ℂ f ⁻¹' Set.range
    (ContinuousLinearEquiv.toContinuousLinearMap :
      (E ≃L[ℂ] (Fin d → ℂ) × F) → E →L[ℂ] (Fin d → ℂ) × F) with hU
  have hUo : IsOpen U :=
    ContinuousLinearEquiv.isOpen.preimage (hfc.continuous_fderiv (by simp))
  have hpU : (p : E) ∈ U := ⟨T, hfp.fderiv.symm⟩
  set Φ : OpenPartialHomeomorph E ((Fin d → ℂ) × F) := Φ₀.restrOpen U hUo with hΦ
  have hsrc : Φ.source = Φ₀.source ∩ U := Φ₀.restrOpen_source U hUo
  refine ⟨⟨Φ, π, ?_, fun q _ => hΦ₀f q, hfc.contDiffOn.congr fun q _ => hΦ₀f q, ?_⟩⟩
  · rw [hsrc]
    exact ⟨ContDiffAt.mem_toOpenPartialHomeomorph_source hfc.contDiffAt hfp (by simp), hpU⟩
  · intro a ha
    have h1 : Φ.symm a ∈ Φ.source := Φ.map_target ha
    rw [hsrc] at h1
    obtain ⟨A, hA⟩ := h1.2
    have h2 : HasFDerivAt Φ (A : E →L[ℂ] (Fin d → ℂ) × F) (Φ.symm a) := by
      have h3 : HasFDerivAt f (fderiv ℂ f (Φ.symm a)) (Φ.symm a) :=
        (hfd (Φ.symm a)).differentiableAt.hasFDerivAt
      rw [← hA] at h3
      exact h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q => hΦ₀f q)
    have h4 : ContDiffAt ℂ ω Φ (Φ.symm a) :=
      hfc.contDiffAt.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q => hΦ₀f q)
    exact (Φ.contDiffAt_symm ha h2 h4).contDiffWithinAt

/-- The atlas of slice charts. -/
@[reducible]
def chartedSpace (h : RegularZeros S G) (hE : finrank ℂ E = d + finrank ℂ F) :
    ChartedSpace (Fin d → ℂ) S where
  atlas := {e | ∃ (p : S) (c : SliceChart S G d p), e = c.chart h.mem_iff}
  chartAt p := (Classical.choice (h.nonempty_sliceChart hE p)).chart h.mem_iff
  mem_chart_source p := (Classical.choice (h.nonempty_sliceChart hE p)).mem_source
  chart_mem_atlas p := ⟨p, _, rfl⟩

/-- The atlas is holomorphic. -/
theorem isManifold_complex (h : RegularZeros S G) (hE : finrank ℂ E = d + finrank ℂ F) :
    letI := h.chartedSpace hE
    IsManifold 𝓘(ℂ, Fin d → ℂ) ω S := by
  let _ := h.chartedSpace hE
  refine isManifold_of_contDiffOn 𝓘(ℂ, Fin d → ℂ) ω S ?_
  rintro e e' ⟨p, c, rfl⟩ ⟨p', c', rfl⟩
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.id_comp,
    Function.comp_id, preimage_id, range_id, inter_univ]
  have h1 : ContDiffOn ℂ ω (fun u => c'.proj (((c.chart h.mem_iff).symm u : S) : E))
      (c.chart h.mem_iff).target :=
    c'.proj.contDiff.comp_contDiffOn (c.contDiffOn_chart_symm h.mem_iff)
  exact (h1.mono fun u hu => hu.1).congr fun u _ => rfl

/-- The atlas is smooth. -/
theorem isManifold (h : RegularZeros S G) (hE : finrank ℂ E = d + finrank ℂ F) :
    letI := h.chartedSpace hE
    IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ S := by
  let _ := h.chartedSpace hE
  refine isManifold_of_contDiffOn 𝓘(ℝ, Fin d → ℂ) ∞ S ?_
  rintro e e' ⟨p, c, rfl⟩ ⟨p', c', rfl⟩
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.id_comp,
    Function.comp_id, preimage_id, range_id, inter_univ]
  have h1 : ContDiffOn ℂ ω (fun u => c'.proj (((c.chart h.mem_iff).symm u : S) : E))
      (c.chart h.mem_iff).target :=
    c'.proj.contDiff.comp_contDiffOn (c.contDiffOn_chart_symm h.mem_iff)
  exact (((h1.restrict_scalars ℝ).of_le le_top).mono fun u hu => hu.1).congr fun u _ => rfl

/-- The inclusion is a smooth immersion. -/
theorem isImmersion (h : RegularZeros S G) (hE : finrank ℂ E = d + finrank ℂ F) :
    letI := h.chartedSpace hE
    IsImmersion 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, E) ∞ (Subtype.val : S → E) := by
  let _ := h.chartedSpace hE
  have hm := h.isManifold hE
  refine IsImmersionOfComplement.isImmersion (F := F) fun x => ?_
  let c := Classical.choice (h.nonempty_sliceChart hE x)
  obtain ⟨π, T, -⟩ := exists_prod_equiv_of_surjective hE (h.surjective_fderiv x x.2)
  let T' : ((Fin d → ℂ) × F) ≃L[ℝ] E :=
    { toLinearEquiv := T.symm.toLinearEquiv.restrictScalars ℝ
      continuous_toFun := T.symm.continuous
      continuous_invFun := T.continuous }
  let e : OpenPartialHomeomorph E E :=
    c.toFlat.trans T'.toHomeomorph.toOpenPartialHomeomorph
  have es : e.source = c.toFlat.source := by simp [e]
  refine IsImmersionAtOfComplement.mk_of_charts T' (c.chart h.mem_iff) e c.mem_source ?_
    (IsManifold.chart_mem_maximalAtlas x) ?_ ?_ ?_
  · rw [es]
    exact c.mem_source
  · refine StructureGroupoid.mem_maximalAtlas_of_mem_groupoid _ ?_
    rw [contDiffGroupoid, mem_groupoid_of_pregroupoid, contDiffPregroupoid]
    simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.id_comp,
      Function.comp_id, preimage_id, range_id, inter_univ]
    refine ⟨?_, ?_⟩
    · rw [es]
      exact T'.contDiff.comp_contDiffOn ((c.contDiffOn.restrict_scalars ℝ).of_le le_top)
    · refine ((c.contDiffOn_symm.restrict_scalars ℝ).of_le le_top).comp
        T'.symm.contDiff.contDiffOn fun v hv => ?_
      simpa [e] using hv
  · rw [es]
    exact fun z hz => hz
  · intro u hu
    have hu' : u ∈ (c.chart h.mem_iff).target := by simpa using hu
    have h1 : (((c.chart h.mem_iff).symm u : S) : E) = c.toFlat.symm (u, 0) :=
      c.chart_symm_apply h.mem_iff hu'
    have h2 : c.toFlat (c.toFlat.symm (u, 0)) = (u, 0) := c.toFlat.right_inv hu'
    show T' (c.toFlat (((c.chart h.mem_iff).symm u : S) : E)) = T' (u, 0)
    rw [h1, h2]

/-- A map into the zero set is smooth when it is smooth as a map into the ambient space. -/
theorem contMDiff_iff (h : RegularZeros S G) (hE : finrank ℂ E = d + finrank ℂ F)
    {V H N : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace H]
    {I : ModelWithCorners ℝ V H} [TopologicalSpace N] [ChartedSpace H N] {f : N → S} :
    letI := h.chartedSpace hE
    ContMDiff I 𝓘(ℝ, Fin d → ℂ) ∞ f ↔ ContMDiff I 𝓘(ℝ, E) ∞ fun x => (f x : E) := by
  let _ := h.chartedSpace hE
  have hm := h.isManifold hE
  rw [ContMDiff.iff_comp_isImmersion (h.isImmersion hE)]
  exact ⟨fun hf => hf.2, fun hf => ⟨continuous_induced_rng.2 hf.continuous, hf⟩⟩

/-- The differential of the inclusion is the derivative of the inverse of a holomorphic chart. -/
theorem mfderiv_val (h : RegularZeros S G) (hE : finrank ℂ E = d + finrank ℂ F) (x : S) :
    letI := h.chartedSpace hE
    ∃ D : (Fin d → ℂ) →L[ℂ] E,
      mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, E) (Subtype.val : S → E) x = D.restrictScalars ℝ := by
  let _ := h.chartedSpace hE
  have hm := h.isManifold hE
  let c := Classical.choice (h.nonempty_sliceChart hE x)
  have hx : c.chart h.mem_iff x ∈ (c.chart h.mem_iff).target :=
    (c.chart h.mem_iff).map_source c.mem_source
  have h1 : DifferentiableAt ℂ (fun u => (((c.chart h.mem_iff).symm u : S) : E))
      (c.chart h.mem_iff x) :=
    ((c.contDiffOn_chart_symm h.mem_iff).contDiffAt
      ((c.chart h.mem_iff).open_target.mem_nhds hx)).differentiableAt (by simp)
  have hs := ((h.isImmersion hE).contMDiff x).mdifferentiableAt (by simp)
  refine ⟨fderiv ℂ (fun u => (((c.chart h.mem_iff).symm u : S) : E)) (c.chart h.mem_iff x), ?_⟩
  rw [hs.mfderiv, ← h1.fderiv_restrictScalars ℝ]
  simp only [modelWithCornersSelf_coe, range_id, fderivWithin_univ]
  rfl

end RegularZeros

open EmbeddedKahler in
/-- The inclusion of a regular zero set in a Hermitian space exhibits it as a closed Kähler
submanifold. -/
theorem RegularZeros.isKahlerEmbedding {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {S : Set E} {G : E → F} (h : RegularZeros S G)
    (hE : finrank ℂ E = d + finrank ℂ F) :
    letI := h.chartedSpace hE
    IsKahlerEmbedding (d := d) (Subtype.val : S → E) := by
  let _ := h.chartedSpace hE
  refine ⟨⟨h.isImmersion hE, Topology.IsEmbedding.subtypeVal⟩, ?_, fun x v => ?_⟩
  · rw [Subtype.range_val, show S = G ⁻¹' {0} from Set.ext h.mem_iff]
    exact isClosed_singleton.preimage h.contDiff.continuous
  · obtain ⟨D, hD⟩ := h.mfderiv_val hE x
    have e : differentialAt (d := d) (Subtype.val : S → E) x = D.restrictScalars ℝ := hD
    rw [e]
    exact map_smul D Complex.I v

end SeidelSmith
