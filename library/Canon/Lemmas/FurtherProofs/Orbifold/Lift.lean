/-
Partial homeomorphisms of orbifolds which lift to the manifolds over them.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Space

/-!
# Lifts

A partial homeomorphism between two orbifolds is smooth if near each point it lifts to a partial
diffeomorphism of the manifolds over them.  The lift is taken at the chosen point over the given
one, and after a move it leads to a chosen point.

## Main definition

* `FurtherProofs.Orbifold.OrbifoldSpace.IsLift j x e`: the partial diffeomorphism `e` is a lift
  of `j` at `x`.
-/

open scoped Manifold ContDiff Topology
open Set Filter

namespace FurtherProofs.Orbifold.OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {X' : Type*}
  [TopologicalSpace X'] [OrbifoldSpace I' X'] {j : OpenPartialHomeomorph X' X} {x : X'}
  {e : OpenPartialHomeomorph (Cover I' X') (Cover I X)}

/-- The partial diffeomorphism `e` of the manifolds lies over `j` and carries the chosen point over
`x` to the chosen point over `j x`. -/
structure IsLift (j : OpenPartialHomeomorph X' X) (x : X')
    (e : OpenPartialHomeomorph (Cover I' X') (Cover I X)) : Prop where
  contMDiffOn : ContMDiffOn I' I ∞ e e.source
  contMDiffOn_symm : ContMDiffOn I I' ∞ e.symm e.target
  lift_mem_source : lift x ∈ e.source
  apply_lift : e (lift x) = lift (j x)
  proj_mem_source {y : Cover I' X'} : y ∈ e.source → proj y ∈ j.source
  proj_apply {y : Cover I' X'} : y ∈ e.source → proj (e y) = j (proj y)
  mem_regular_iff {y : Cover I' X'} : y ∈ e.source → (e y ∈ regular ↔ y ∈ regular)

namespace IsLift

variable (h : IsLift j x e) {y : Cover I' X'}
include h

theorem mem_source : x ∈ j.source := by
  have h1 := h.proj_mem_source h.lift_mem_source
  rwa [proj_lift] at h1

theorem contMDiffAt (hy : y ∈ e.source) : ContMDiffAt I' I ∞ e y :=
  h.contMDiffOn.contMDiffAt (e.open_source.mem_nhds hy)

/-- Lifts keep the regular points. -/
theorem map_nhdsWithin (hy : y ∈ e.source) : map e (𝓝[regular] y) = 𝓝[regular] (e y) := by
  rw [← e.map_nhdsWithin_preimage_eq hy]
  refine congrArg _ (nhdsWithin_eq_nhdsWithin hy e.open_source ?_)
  ext z
  exact ⟨fun hz => ⟨(h.mem_regular_iff hz.2).2 hz.1, hz.2⟩,
    fun hz => ⟨(h.mem_regular_iff hz.2).1 hz.1, hz.2⟩⟩

theorem tendsto_lift : Tendsto e (𝓝 (lift x)) (𝓝 (lift (j x))) := by
  have h1 := (h.contMDiffAt h.lift_mem_source).continuousAt.tendsto
  rwa [h.apply_lift] at h1

theorem tendsto_insert : Tendsto e (𝓝[insert (lift x) regular] lift x)
    (𝓝[insert (lift (j x)) regular] lift (j x)) := by
  refine tendsto_nhdsWithin_iff.2 ⟨h.tendsto_lift.mono_left nhdsWithin_le_nhds, ?_⟩
  · filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (e.open_source.mem_nhds h.lift_mem_source)] with y hy hye
    exact hy.imp (fun h1 : y = lift x => by rw [h1, h.apply_lift]) (h.mem_regular_iff hye).2

/-- Functions are carried along the lift. -/
theorem comp_eventuallyEq {Z : Type*} (f : X → Z) (hy : y ∈ e.source) :
    (f ∘ j) ∘ proj =ᶠ[𝓝 y] (f ∘ proj) ∘ e := by
  filter_upwards [e.open_source.mem_nhds hy] with z hz using congrArg f (h.proj_apply hz).symm

/-- The inverse of a lift is one. -/
theorem symm : IsLift j.symm (j x) e.symm where
  contMDiffOn := h.contMDiffOn_symm
  contMDiffOn_symm := by simpa using h.contMDiffOn
  lift_mem_source := h.apply_lift ▸ e.map_source h.lift_mem_source
  apply_lift := by rw [← h.apply_lift, e.left_inv h.lift_mem_source, j.left_inv h.mem_source]
  proj_mem_source {y} hy := by
    rw [← e.right_inv hy, h.proj_apply (e.map_target hy)]
    exact j.map_source (h.proj_mem_source (e.map_target hy))
  proj_apply {y} hy := by
    have h1 := h.proj_apply (e.map_target hy)
    rw [e.right_inv hy] at h1
    rw [h1, j.left_inv (h.proj_mem_source (e.map_target hy))]
  mem_regular_iff {y} hy := by
    have h1 := h.mem_regular_iff (e.map_target hy)
    rw [e.right_inv hy] at h1
    exact h1.symm

/-- A lift of one partial homeomorphism is one of another which agrees with it under the lift. -/
theorem congr {g : OpenPartialHomeomorph X' X}
    (hg : ∀ y ∈ e.source, proj y ∈ g.source ∧ g (proj y) = j (proj y)) : IsLift g x e where
  contMDiffOn := h.contMDiffOn
  contMDiffOn_symm := h.contMDiffOn_symm
  lift_mem_source := h.lift_mem_source
  apply_lift := by
    have h1 := (hg _ h.lift_mem_source).2
    rw [proj_lift] at h1
    rw [h1, h.apply_lift]
  proj_mem_source hy := (hg _ hy).1
  proj_apply hy := (h.proj_apply hy).trans (hg _ hy).2.symm
  mem_regular_iff := h.mem_regular_iff

/-- Part of a lift near the chosen point. -/
theorem restr {s : Set (Cover I' X')} (hs : IsOpen s) (hx : lift x ∈ s) :
    IsLift j x (e.restrOpen s hs) where
  contMDiffOn := h.contMDiffOn.mono inter_subset_left
  contMDiffOn_symm := h.contMDiffOn_symm.mono inter_subset_left
  lift_mem_source := ⟨h.lift_mem_source, hx⟩
  apply_lift := h.apply_lift
  proj_mem_source hy := h.proj_mem_source hy.1
  proj_apply hy := h.proj_apply hy.1
  mem_regular_iff hy := h.mem_regular_iff hy.1

/-- Part of a lift is one. -/
theorem restrOpen {s : Set X'} (hs : IsOpen s) (hx : x ∈ s) : IsLift (j.restrOpen s hs) x
    (e.restrOpen (proj ⁻¹' s) (hs.preimage continuous_proj)) :=
  (h.restr _ (by rwa [mem_preimage, proj_lift])).congr fun _ hy =>
    ⟨⟨h.proj_mem_source hy.1, hy.2⟩, rfl⟩

/-- A lift of a partial homeomorphism which agrees with `j` on the source. -/
theorem of_eqOnSource {i : OpenPartialHomeomorph X' X} (hi : i ≈ j) : IsLift i x e :=
  h.congr fun _ hy => ⟨hi.source_eq ▸ h.proj_mem_source hy,
    hi.eqOn (hi.source_eq ▸ h.proj_mem_source hy)⟩

end IsLift

/-- Lifts compose. -/
theorem IsLift.trans {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E'']
    [FiniteDimensional ℝ E''] {H'' : Type*} [TopologicalSpace H'']
    {I'' : ModelWithCorners ℝ E'' H''} {X'' : Type*} [TopologicalSpace X''] [OrbifoldSpace I'' X'']
    {i : OpenPartialHomeomorph X'' X'} {x : X''}
    {e' : OpenPartialHomeomorph (Cover I'' X'') (Cover I' X')} (h : IsLift i x e')
    (h' : IsLift j (i x) e) : IsLift (i.trans j) x (e'.trans e) where
  contMDiffOn := h'.contMDiffOn.comp' h.contMDiffOn
  contMDiffOn_symm := h.contMDiffOn_symm.comp' h'.contMDiffOn_symm
  lift_mem_source := ⟨h.lift_mem_source, by
    show e' (lift x) ∈ e.source
    rw [h.apply_lift]
    exact h'.lift_mem_source⟩
  apply_lift := (congrArg e h.apply_lift).trans h'.apply_lift
  proj_mem_source {y} hy := ⟨h.proj_mem_source hy.1, by
    show i (proj y) ∈ j.source
    rw [← h.proj_apply hy.1]
    exact h'.proj_mem_source hy.2⟩
  proj_apply hy := (h'.proj_apply hy.2).trans (congrArg j (h.proj_apply hy.1))
  mem_regular_iff hy := (h'.mem_regular_iff hy.2).trans (h.mem_regular_iff hy.1)

/-- The identity of an open set lifts to the identity. -/
theorem isLift_ofSet {s : Set X} (hs : IsOpen s) {x : X} (hx : x ∈ s) :
    IsLift (I := I) (I' := I) (OpenPartialHomeomorph.ofSet s hs) x
      (OpenPartialHomeomorph.ofSet (proj ⁻¹' s) (hs.preimage continuous_proj)) where
  contMDiffOn := contMDiff_id.contMDiffOn
  contMDiffOn_symm := contMDiff_id.contMDiffOn
  lift_mem_source := by
    show proj (lift x) ∈ s
    rwa [proj_lift]
  apply_lift := rfl
  proj_mem_source hy := hy
  proj_apply _ := rfl
  mem_regular_iff _ := Iff.rfl

end FurtherProofs.Orbifold.OrbifoldSpace
