/-
Forms with values in an adjoint bundle from data in one parallel section.
-/
import Canon.Lemmas.Gauge.AxelrodSinger.Calculus.Forms

/-!
# The extension by zero of a form given in a parallel section

A form on the base with values in the Lie algebra, read in a parallel section over an open set,
is the reading of one equivariant family that is zero over the other points.  It is a smooth form
with values in the adjoint bundle when the given form is smooth on the open set and vanishes
outside a closed subset of it.

## Main definitions

* `Gauge.AxelrodSinger.sectionExtension`: the family.

## Main results

* `Gauge.AxelrodSinger.sectionForm_sectionExtension`: its reading in the section.
* `Gauge.AxelrodSinger.isAdjointForm_sectionExtension`: smoothness.
-/

open MulOpposite Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Gauge.AxelrodSinger

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {P : PrincipalBundle G M} [ChartedSpace H' P.E]
  [IsManifold I' ∞ P.E]
  {hP : P.IsSmooth (𝓡 3) I I'} {Θ : P.flatConnections I I' hP}
  {k : ℕ} {U : Set M} {s : M → P.E}
  {β : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin k]→L[ℝ] E}

omit [IsManifold (𝓡 3) ∞ M] in
/-- The adjoint action of the unit is the identity. -/
theorem adjointMap_one_apply (I : ModelWithCorners ℝ E H) [LieGroup I ∞ G] (w : E) :
    adjointMap (G := G) I 1 w = w := by
  have e : (fun x : G => (1 : G) * x * (1 : G)⁻¹) = id := funext fun x => by simp
  show mfderiv I I (fun x : G => (1 : G) * x * (1 : G)⁻¹) 1 w = w
  rw [e, mfderiv_id]
  rfl

/-- The value of a form on the base, as a form on three-space. -/
def baseValue (β : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin k]→L[ℝ] E) (x : M) :
    EuclideanSpace ℝ (Fin 3) [⋀^Fin k]→L[ℝ] E :=
  β x

open scoped Classical in
/-- The equivariant family that reads as `β` in the section `s` over `U` and is zero elsewhere. -/
def sectionExtension (I : ModelWithCorners ℝ E H) [LieGroup I ∞ G] (U : Set M) (s : M → P.E)
    (β : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin k]→L[ℝ] E) (p : P.E) : EuclideanSpace ℝ (Fin 3) [⋀^Fin k]→L[ℝ] E :=
  if h : ∃ a : G, P.proj p ∈ U ∧ op a • s (P.proj p) = p then
    (adjointMap I h.choose⁻¹).compContinuousAlternatingMap (baseValue β (P.proj p))
  else 0

omit [IsManifold (𝓡 3) ∞ M] in
/-- The family at a translate of a point of the section. -/
theorem sectionExtension_smul {x : M} (hsx : P.proj (s x) = x) (hx : x ∈ U) (a : G) :
    sectionExtension I U s β (op a • s x) =
      (adjointMap I a⁻¹).compContinuousAlternatingMap (baseValue β x) := by
  have hp : P.proj (op a • s x) = x := (P.proj_smul _ _).trans hsx
  have h : ∃ b : G, P.proj (op a • s x) ∈ U ∧ op b • s (P.proj (op a • s x)) = op a • s x :=
    ⟨a, by rwa [hp], by rw [hp]⟩
  refine (dif_pos h).trans ?_
  have hb := h.choose_spec.2
  generalize h.choose = c at hb ⊢
  rw [hp] at hb ⊢
  have hca : c = a := by
    refine mul_inv_eq_one.1 (P.eq_one_of_smul_eq (p := s x) (g := c * a⁻¹) ?_)
    rw [op_mul, mul_smul, hb, smul_smul, ← op_mul, mul_inv_cancel, op_one, one_smul]
  rw [hca]

omit [IsManifold (𝓡 3) ∞ M] in
/-- The family is zero over the points outside the open set. -/
theorem sectionExtension_of_not_mem {p : P.E} (hp : P.proj p ∉ U) :
    sectionExtension I U s β p = 0 :=
  dif_neg fun ⟨_, h, _⟩ => hp h

/-- In the section the family reads as the given form. -/
theorem sectionForm_sectionExtension (hs : IsParallelSection Θ U s) {x : M} (hx : x ∈ U) :
    sectionForm (sectionExtension I U s β) s x = β x := by
  refine ContinuousAlternatingMap.ext fun v => ?_
  show sectionExtension I U s β (s x) v = β x v
  have h := sectionExtension_smul (β := β) (I := I) (hs.2.2 x hx).1 hx (1 : G)
  rw [op_one, one_smul, inv_one] at h
  rw [h]
  exact adjointMap_one_apply I (β x v)

/-- The family changes by the adjoint action. -/
theorem isEquivariantFamily_sectionExtension (hs : IsParallelSection Θ U s) :
    IsEquivariantFamily I (sectionExtension I U s β) := fun a p v => by
  by_cases hp : P.proj p ∈ U
  · obtain ⟨b, hb⟩ := P.exists_smul_eq ((hs.2.2 _ hp).1 : P.proj (s (P.proj p)) = P.proj p)
    have h1 := sectionExtension_smul (β := β) (I := I) (hs.2.2 _ hp).1 hp (b * a)
    have h2 := sectionExtension_smul (β := β) (I := I) (hs.2.2 _ hp).1 hp b
    rw [op_mul, mul_smul, hb] at h1
    rw [hb] at h2
    rw [h1, h2]
    show LieGroup.adjoint I G (b * a)⁻¹ _ = LieGroup.adjoint I G a⁻¹ (LieGroup.adjoint I G b⁻¹ _)
    rw [mul_inv_rev]
    exact LieGroup.adjoint_mul_apply I a⁻¹ b⁻¹ _
  · rw [sectionExtension_of_not_mem hp, sectionExtension_of_not_mem (by rwa [P.proj_smul])]
    exact (map_zero (LieGroup.adjoint I G a⁻¹)).symm

/-- **The extension by zero of a smooth form vanishing outside a closed subset is smooth.** -/
theorem isAdjointForm_sectionExtension (hs : IsParallelSection Θ U s) {K : Set M}
    (hK : IsClosed K) (hKU : K ⊆ U) (hβ : IsSmoothFormOn β U) (h0 : ∀ x ∈ U, x ∉ K → β x = 0) :
    IsAdjointForm Θ (sectionExtension I U s β) := by
  refine isAdjointForm_of_cover (isEquivariantFamily_sectionExtension hs) fun W t ht x hx => ?_
  by_cases hxK : x ∈ K
  · refine ⟨U, s, hs, hKU hxK, ?_⟩
    have hev := Manifold.formInChart_eventuallyEq_of_eventuallyEq
      (η := sectionForm (sectionExtension I U s β) s) (η' := β) x (mem_extChartAt_target x)
      (by rw [extChartAt_to_inv]
          exact eventually_of_mem (hs.1.mem_nhds (hKU hxK))
            fun y hy => sectionForm_sectionExtension hs hy)
    exact (hβ x (hKU hxK)).congr_of_eventuallyEq hev (hev.self_of_nhdsWithin (mem_range_self _))
  · refine ⟨W, t, ht, hx, ?_⟩
    have hev := Manifold.formInChart_eventuallyEq_of_eventuallyEq
      (η := sectionForm (sectionExtension I U s β) t) (η' := 0) x (mem_extChartAt_target x)
      (by rw [extChartAt_to_inv]
          refine eventually_of_mem ((ht.1.inter hK.isOpen_compl).mem_nhds ⟨hx, hxK⟩)
            fun y hy => ?_
          show sectionExtension I U s β (t y) = (0 : EuclideanSpace ℝ (Fin 3) [⋀^Fin k]→L[ℝ] E)
          by_cases hyU : y ∈ U
          · obtain ⟨b, hb⟩ :=
              P.exists_smul_eq ((hs.2.2 y hyU).1.trans (ht.2.2 y hy.1).1.symm)
            rw [← hb, sectionExtension_smul (hs.2.2 y hyU).1 hyU b]
            refine ContinuousAlternatingMap.ext fun v => ?_
            show adjointMap I b⁻¹ (β y v) = 0
            rw [h0 y hyU hy.2]
            exact map_zero (adjointMap I b⁻¹)
          · exact sectionExtension_of_not_mem (by rwa [(ht.2.2 y hy.1).1]))
    rw [Manifold.formInChart_zero] at hev
    exact (contDiffWithinAt_const (c := (0 : EuclideanSpace ℝ (Fin 3) [⋀^Fin k]→L[ℝ] E))).congr_of_eventuallyEq hev
      (hev.self_of_nhdsWithin (mem_range_self _))

end Gauge.AxelrodSinger

end
