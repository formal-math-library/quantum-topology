import Canon.Lemmas.Manifold.Orientation.LocallyConstant

/-!
# Coorientations

Let `ι : E → V` be an injective linear map onto the kernel of a functional `φ` on `V`.  An
orientation of `V` gives one of `E`: followed by the orientation of the line of any `N` with
`φ N > 0` it is the orientation of `V`.  In the same way a manifold mapped by an immersion into a
regular level set of a function `F` on an oriented manifold of one dimension more is oriented by
`F`.

## Main definitions and results

* `Manifold.normalExtension ι N`: the map `(v, s) ↦ ι v + s • N`.
-/

open scoped Manifold ContDiff Topology

open Module Function Set

noncomputable section

namespace FurtherProofs.DInvariant.Manifold

open _root_.Manifold

section Linear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']

/-- A continuous family of linear isomorphisms over a preconnected set carries orientations in
the same way at all parameters. -/
theorem CarriesOrientation.of_isPreconnected [FiniteDimensional ℝ E]
    {w : _root_.Orientation ℝ E (Fin (finrank ℝ E))}
    {w' : _root_.Orientation ℝ E' (Fin (finrank ℝ E'))} {X : Type*} [TopologicalSpace X]
    {s : Set X} (hs : IsPreconnected s) {L : X → E →L[ℝ] E'} (hL : ContinuousOn L s)
    (hbij : ∀ x ∈ s, Bijective (L x)) {x₀ : X} (hx₀ : x₀ ∈ s)
    (h₀ : CarriesOrientation w w' (L x₀)) {x : X} (hx : x ∈ s) :
    CarriesOrientation w w' (L x) := by
  by_contra hcon
  obtain ⟨T, -, hT1, hT2⟩ := (hs.image L hL) {T | CarriesOrientation w w' T}
    {T | CarriesOrientation w (-w') T}
    (isOpen_iff_eventually.2 fun _ h => h.eventually)
    (isOpen_iff_eventually.2 fun _ h => h.eventually)
    (by rintro _ ⟨y, hy, rfl⟩; exact carriesOrientation_or_neg w w' (hbij y hy))
    ⟨_, mem_image_of_mem L hx₀, h₀⟩
    ⟨_, mem_image_of_mem L hx, (carriesOrientation_or_neg w w' (hbij x hx)).resolve_left hcon⟩
  exact hT1.not_neg hT2

end Linear

end FurtherProofs.DInvariant.Manifold
