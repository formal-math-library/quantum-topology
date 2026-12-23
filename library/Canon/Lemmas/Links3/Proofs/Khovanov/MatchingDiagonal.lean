import Canon.Lemmas.Khovanov.ArcAlgebra.CentreCircles
import Canon.Lemmas.Khovanov.ArcAlgebra.ClosingColour
import Canon.Lemmas.Khovanov.ArcAlgebra.ToriSphere
import Canon.Published3.Khovanov.MatchingDiagonal

/-!
# Tori of matchings and diagonals of crossingless matchings

The configurations of `2 n` points of a subset `S` of `ℝᴷ` are functions of a point and a
coordinate. In this form the torus of the pairing of a crossingless matching is its diagonal in the
power of `S`, and a union of tori is a union of diagonals. For the boundary of a cube and all
crossingless matchings the union is homeomorphic to Khovanov's space, made with the round sphere.

## Main definitions

* `Published3.Links.MatchingDiagonal.configuration`: a sequence of points of `S` as a function of a
  point and a coordinate.

## Main results

* `Published3.Links.MatchingDiagonal.torus_partner_eq`: tori are diagonals.
* `Published3.Links.MatchingDiagonal.toriUnion_eq`: unions of tori are unions of diagonals.
* `Published3.Links.MatchingDiagonal.exists_homeomorph_allTori`: the union of all tori.
-/

open Function Set Topology KhovanovArc DiagonalCollapse NoncrossingMatching Khovanov.SpringerFibre

namespace Published3.Links.MatchingDiagonal

variable {n : ℕ} {K : Type} {S : Set (K → ℝ)} {X : Set (Fin (2 * n) × K → ℝ)}

/-- A sequence of points of `S` as a function of a point and a coordinate. -/
def configuration (S : Set (K → ℝ)) (y : Fin (2 * n) → S) : Fin (2 * n) × K → ℝ :=
  fun p => (y p.1 : K → ℝ) p.2

/-- The sequences of points of `S` are embedded in the space of functions. -/
theorem isEmbedding_configuration : IsEmbedding (configuration (n := n) S) := by
  let u : (Fin (2 * n) → K → ℝ) ≃ₜ (Fin (2 * n) × K → ℝ) :=
    ⟨(Equiv.curry _ _ _).symm, continuous_pi fun p => continuous_apply_apply p.1 p.2,
      continuous_pi fun i => continuous_pi fun k => continuous_apply (i, k)⟩
  exact u.isEmbedding.comp (IsEmbedding.piMap fun _ => IsEmbedding.subtypeVal)

/-- The functions in the image are those all of whose points lie in `S`. -/
theorem mem_image_configuration {T : Set (Fin (2 * n) → S)} {x : Fin (2 * n) × K → ℝ}
    (hx : ∀ i, curry x i ∈ S) :
    x ∈ configuration S '' T ↔ (fun i => (⟨curry x i, hx i⟩ : S)) ∈ T := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact hy
  · exact fun h => ⟨_, h, rfl⟩

/-- **Tori are diagonals.**  The torus of the pairing of a crossingless matching, in a set of
configurations of points of `S`, is the diagonal of the matching. -/
theorem torus_partner_eq (hX : ∀ x ∈ X, ∀ i, curry x i ∈ S) (a : Matching n) :
    torus X a.partner = X ∩ configuration S '' matchingDiagonal S a := by
  ext x
  rw [mem_torus]
  refine and_congr_right fun hx => ?_
  rw [mem_image_configuration (hX x hx)]
  exact forall_congr' fun i => by rw [Subtype.mk.injEq, funext_iff]; rfl

/-- **Unions of tori are unions of diagonals.** -/
theorem toriUnion_eq (hX : ∀ x ∈ X, ∀ i, curry x i ∈ S) {s : Set (Fin (2 * n) → Fin (2 * n))}
    (hs : ∀ g ∈ s, IsNoncrossing g) :
    toriUnion X s = X ∩ configuration S '' matchingDiagonals S {a | a.partner ∈ s} := by
  have hpart : ∀ g ∈ s, ∃ a : Matching n, a.partner = g := fun g hg =>
    ⟨Matching.ofCrossingless (ofNoncrossing g (hs g hg)), rfl⟩
  simp only [matchingDiagonals, image_iUnion, inter_iUnion, ← torus_partner_eq hX]
  ext x
  simp only [mem_iUnion, toriUnion]
  constructor
  · rintro ⟨g, hg, hx⟩
    obtain ⟨a, rfl⟩ := hpart g hg
    exact ⟨a, hg, hx⟩
  · rintro ⟨a, ha, hx⟩
    exact ⟨_, ha, hx⟩

/-- **The union of all tori.**  Any homeomorphism of the boundary of the cube with the round sphere,
applied to each point of a configuration, identifies the union of the tori of all crossingless
matchings with Khovanov's space. -/
theorem exists_homeomorph_allTori
    (e : CubeBoundary ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ h : sphereDiagonals n ≃ₜ allTori n,
      ∀ y, (h y : Fin (2 * n) × Fin 3 → ℝ) =
        configuration CubeBoundary fun i => e.symm (y.1 i) := by
  have hall : configuration CubeBoundary ''
      matchingDiagonals CubeBoundary (univ : Set (Matching n)) = allTori n := by
    have h : {a : Matching n | a.partner ∈ {g | IsNoncrossing g}} = univ :=
      eq_univ_of_forall Matching.isNoncrossing_partner
    have h' := toriUnion_eq (X := cubeConfigs n) (s := {g | IsNoncrossing g}) (fun x hx => hx)
      fun g hg => hg
    rw [h, inter_eq_right.2] at h'
    · exact h'.symm
    · rintro _ ⟨y, -, rfl⟩ i
      exact (y i).2
  let u : sphereDiagonals n ≃ₜ matchingDiagonals CubeBoundary (univ : Set (Matching n)) :=
    (Homeomorph.piCongrRight fun _ => e.symm).subtype fun y => by
      simp [sphereDiagonals, matchingDiagonals, matchingDiagonal]
  exact ⟨(u.trans (isEmbedding_configuration.homeomorphImage _)).trans (Homeomorph.setCongr hall),
    fun y => rfl⟩

end Published3.Links.MatchingDiagonal
