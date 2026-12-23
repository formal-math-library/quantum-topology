/-
First properties of smooth families of complex structures.
-/
import Canon.Published2.ComplexStructure.Family
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Smooth families of complex structures

Lemmas on `Published2.ComplexStructure.IsSmoothFamily`.

* `Published2.ComplexStructure.slice`: the complex chart of `X` that a chart of the family gives at
  one parameter.
* `IsSmoothFamily.chartedSpace`, `IsSmoothFamily.isManifold`: at every parameter a family of
  complex structures on a surface makes it a complex manifold.
* `IsSmoothFamily.setOf_isCompatibleChart`: the compatible charts of a family are a family.
-/

open Set Topology

open scoped Manifold ContDiff

namespace Published2.ComplexStructure

variable {P Q E H V : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [TopologicalSpace Q]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup V] [NormedSpace ℂ V]
  {J : ModelWithCorners ℝ P Q} {I : ModelWithCorners ℝ E H}
  {B X : Type*} [TopologicalSpace B] [ChartedSpace Q B] [TopologicalSpace X] [ChartedSpace H X]
  {𝒜 : Set (OpenPartialHomeomorph (B × X) (B × V))}

omit [NormedSpace ℂ V] in
/-- The inverse of a chart that keeps the parameter keeps the parameter. -/
theorem fst_symm_apply {φ : OpenPartialHomeomorph (B × X) (B × V)}
    (hφ : ∀ p ∈ φ.source, (φ p).1 = p.1) {q : B × V} (hq : q ∈ φ.target) : (φ.symm q).1 = q.1 := by
  rw [← hφ _ (φ.map_target hq), φ.right_inv hq]

omit [NormedSpace ℂ V] in
/-- A point of `B × X` over the parameter `b`, from its second component. -/
theorem mk_snd_symm_apply {φ : OpenPartialHomeomorph (B × X) (B × V)}
    (hφ : ∀ p ∈ φ.source, (φ p).1 = p.1) {b : B} {z : V} (hz : (b, z) ∈ φ.target) :
    (b, (φ.symm (b, z)).2) = φ.symm (b, z) :=
  Prod.ext (fst_symm_apply hφ hz).symm rfl

/-- The chart of `X` with values in `V` that a chart depending on a parameter gives at the
parameter `b`: the coordinates `x ↦ z` with `φ (b, x) = (b, z)`. -/
@[simps -isSimp apply symm_apply source target]
def slice (φ : OpenPartialHomeomorph (B × X) (B × V)) (hφ : ∀ p ∈ φ.source, (φ p).1 = p.1) (b : B) :
    OpenPartialHomeomorph X V where
  toFun x := (φ (b, x)).2
  invFun z := (φ.symm (b, z)).2
  source := {x | (b, x) ∈ φ.source}
  target := {z | (b, z) ∈ φ.target}
  map_source' x hx := by
    have h : ((b, (φ (b, x)).2) : B × V) = φ (b, x) := Prod.ext (hφ _ hx).symm rfl
    change (b, (φ (b, x)).2) ∈ φ.target
    rw [h]
    exact φ.map_source hx
  map_target' z hz := by
    have h : ((b, (φ.symm (b, z)).2) : B × X) = φ.symm (b, z) :=
      Prod.ext (fst_symm_apply hφ hz).symm rfl
    change (b, (φ.symm (b, z)).2) ∈ φ.source
    rw [h]
    exact φ.map_target hz
  left_inv' x hx := by
    have h : ((b, (φ (b, x)).2) : B × V) = φ (b, x) := Prod.ext (hφ _ hx).symm rfl
    rw [h, φ.left_inv hx]
  right_inv' z hz := by
    have h : ((b, (φ.symm (b, z)).2) : B × X) = φ.symm (b, z) :=
      Prod.ext (fst_symm_apply hφ hz).symm rfl
    rw [h, φ.right_inv hz]
  open_source := φ.open_source.preimage (by fun_prop)
  open_target := φ.open_target.preimage (by fun_prop)
  continuousOn_toFun := continuous_snd.comp_continuousOn
    (φ.continuousOn.comp (by fun_prop) fun _ h => h)
  continuousOn_invFun := continuous_snd.comp_continuousOn
    (φ.continuousOn_symm.comp (by fun_prop) fun _ h => h)

namespace IsSmoothFamily

/-- At every parameter the change of coordinates between two charts of a family is differentiable
over the complex numbers at every point of the overlap. -/
theorem differentiableAt (h𝒜 : IsSmoothFamily J I 𝒜) {φ ψ : OpenPartialHomeomorph (B × X) (B × V)}
    (hφ : φ ∈ 𝒜) (hψ : ψ ∈ 𝒜) {b : B} {z : V} (hz : (b, z) ∈ φ.target)
    (hz' : φ.symm (b, z) ∈ ψ.source) :
    DifferentiableAt ℂ (fun z => (ψ (φ.symm (b, z))).2) z := by
  refine (h𝒜.differentiableOn φ hφ ψ hψ b).differentiableAt (IsOpen.mem_nhds ?_ ⟨hz, hz'⟩)
  have h : IsOpen (φ.target ∩ φ.symm ⁻¹' ψ.source) :=
    φ.symm.isOpen_inter_preimage ψ.open_source
  exact h.preimage (by fun_prop : Continuous fun z : V => (b, z))

/-- The compatible charts of a smooth family of complex structures are a smooth family, the
greatest one that contains the given charts. -/
theorem setOf_isCompatibleChart (h𝒜 : IsSmoothFamily J I 𝒜) :
    IsSmoothFamily J I {φ | IsCompatibleChart J I 𝒜 φ} := by
  refine ⟨fun φ hφ => hφ.fst_apply φ (mem_insert _ _),
    fun φ hφ => hφ.contMDiffOn φ (mem_insert _ _),
    fun φ hφ => hφ.contMDiffOn_symm φ (mem_insert _ _), fun p => ?_, fun φ hφ χ hχ b z hz => ?_⟩
  · obtain ⟨φ, hφ, hp⟩ := h𝒜.exists_mem_source p
    exact ⟨φ, by rwa [mem_ofPred_eq, IsCompatibleChart, insert_eq_of_mem hφ], hp⟩
  · obtain ⟨ψ, hψ, hp⟩ := h𝒜.exists_mem_source (φ.symm (b, z))
    have hφ1 := hφ.fst_apply φ (mem_insert _ _)
    have hψ1 := h𝒜.fst_apply ψ hψ
    have key : ∀ z' : V, (b, z') ∈ φ.target → φ.symm (b, z') ∈ ψ.source →
        ψ.symm (b, (ψ (φ.symm (b, z'))).2) = φ.symm (b, z') := by
      intro z' hz' hp'
      have h : (b, (ψ (φ.symm (b, z'))).2) = ψ (φ.symm (b, z')) :=
        Prod.ext (by rw [hψ1 _ hp', fst_symm_apply hφ1 hz']) rfl
      rw [h, ψ.left_inv hp']
    have h1 : DifferentiableAt ℂ (fun z => (ψ (φ.symm (b, z))).2) z :=
      hφ.differentiableAt (mem_insert _ _) (mem_insert_of_mem _ hψ) hz.1 hp
    have h2 : DifferentiableAt ℂ (fun w => (χ (ψ.symm (b, w))).2) (ψ (φ.symm (b, z))).2 := by
      refine hχ.differentiableAt (mem_insert_of_mem _ hψ) (mem_insert _ _) ?_ ?_
      · have h : (b, (ψ (φ.symm (b, z))).2) = ψ (φ.symm (b, z)) :=
          Prod.ext (by rw [hψ1 _ hp, fst_symm_apply hφ1 hz.1]) rfl
        rw [h]
        exact ψ.map_source hp
      · rw [key z hz.1 hp]
        exact hz.2
    refine ((h2.comp z h1).congr_of_eventuallyEq ?_).differentiableWithinAt
    have ho : IsOpen {z' : V | (b, z') ∈ φ.target ∩ φ.symm ⁻¹' ψ.source} :=
      (φ.symm.isOpen_inter_preimage ψ.open_source).preimage
        (by fun_prop : Continuous fun z : V => (b, z))
    filter_upwards [ho.mem_nhds ⟨hz.1, hp⟩] with z' hz'
    simp only [Function.comp_apply]
    rw [key z' hz'.1 hz'.2]

/-- The complex charts of `X` at the parameter `b`, as a charted space. -/
@[reducible]
noncomputable def chartedSpace (h𝒜 : IsSmoothFamily J I 𝒜) (b : B) : ChartedSpace V X where
  atlas := {e | ∃ (φ : OpenPartialHomeomorph (B × X) (B × V)) (hφ : φ ∈ 𝒜),
    e = slice φ (h𝒜.fst_apply φ hφ) b}
  chartAt x := slice (h𝒜.exists_mem_source (b, x)).choose
    (h𝒜.fst_apply _ (h𝒜.exists_mem_source (b, x)).choose_spec.1) b
  mem_chart_source x := (h𝒜.exists_mem_source (b, x)).choose_spec.2
  chart_mem_atlas x := ⟨_, (h𝒜.exists_mem_source (b, x)).choose_spec.1, rfl⟩

/-- At every parameter a smooth family of complex structures on a surface makes the surface a
complex manifold of dimension one. -/
theorem isManifold {𝒜 : Set (OpenPartialHomeomorph (B × X) (B × ℂ))} (h𝒜 : IsSmoothFamily J I 𝒜)
    (b : B) : @IsManifold ℂ _ ℂ _ _ ℂ _ 𝓘(ℂ) ω X _ (h𝒜.chartedSpace b) := by
  let _ := h𝒜.chartedSpace b
  refine isManifold_of_contDiffOn _ _ _ ?_
  rintro _ _ ⟨φ, hφ, rfl⟩ ⟨ψ, hψ, rfl⟩
  have hφ1 := h𝒜.fst_apply φ hφ
  have hd : DifferentiableOn ℂ ((slice φ hφ1 b).symm.trans (slice ψ (h𝒜.fst_apply ψ hψ) b))
      ((slice φ hφ1 b).symm.trans (slice ψ (h𝒜.fst_apply ψ hψ) b)).source := by
    intro z hz
    have hz1 : (b, z) ∈ φ.target := hz.1
    have hz2 : (b, (φ.symm (b, z)).2) ∈ ψ.source := hz.2
    rw [mk_snd_symm_apply hφ1 hz1] at hz2
    refine ((h𝒜.differentiableAt hφ hψ hz1 hz2).differentiableWithinAt).congr ?_ ?_
    · intro w hw
      change (ψ (b, (φ.symm (b, w)).2)).2 = _
      rw [mk_snd_symm_apply hφ1 hw.1]
    · change (ψ (b, (φ.symm (b, z)).2)).2 = _
      rw [mk_snd_symm_apply hφ1 hz1]
  simpa using hd.contDiffOn (OpenPartialHomeomorph.open_source _)

end IsSmoothFamily

end Published2.ComplexStructure
