/-
Hyperelliptic involutions of closed surfaces: the notions of the proofs and the official one.
-/
import Canon.Bridge.Proofs.Surface.BirmanHilden.GenusTwoTop
import Canon.Lemmas.Links2.Proofs.Surface.SurfaceType
import Canon.Lemmas.Surface.PointPush.IsotopyOrientation
import Canon.Surface.Wajnryb.Proofs.Relations.HalfTurnAction

/-!
# Hyperelliptic involutions

`Canon.IsHyperellipticDiffeomorphism g φ` says of an orientation-preserving diffeomorphism `φ` what
the official `Surface.IsHyperellipticHomeomorph` says of an orientation-preserving homeomorphism:
the surface is closed of genus `g`, and `φ` is an involution with `2 g + 2` fixed points.  The half
turn `Canon.StandardSurface.halfTurn g` of the standard surface of the proofs is one, and up to a
homeomorphism of surfaces it is the only one.

## Main results

* `Published2.Links.Surface.isHyperellipticDiffeomorphism_iff`: a diffeomorphism is hyperelliptic in
  the sense of the proofs exactly when it is a hyperelliptic homeomorphism in the official sense.
* `Published2.Links.Surface.isHyperellipticHomeomorph_iff_halfTurn`,
  `Published2.Links.Surface.isHyperellipticHomeomorph_iff_halfTurnDiffeo`: the official
  hyperelliptic involutions of the closed oriented surfaces of genus `g` are the homeomorphisms
  conjugate to the half turn.
-/

open scoped Manifold ContDiff

namespace Published2.Links.Surface

section Diffeomorphisms

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I 1 S] {g : ℕ}

/-- A diffeomorphism of a closed surface that preserves orientation is one of the official group of
homeomorphisms. -/
theorem mem_homeoGroup_of_isOfType (hS : Surface.IsOfType S g 0 0)
    {o : Canon.ManifoldOrientation I S} {f : S ≃ₜ S}
    (hf : f ∈ Canon.markedDiffeomorphismGroup o ∅) :
    f ∈ Surface.homeoGroup (Manifold.Orientation.ofOther o) ∅ := by
  refine ⟨Manifold.Orientation.homeomorphPreserves_of_forall_preservesAt
    (fun x _ => hf.1.1.mdifferentiable (by simp) x)
    fun x _ => (Manifold.Orientation.preserves_ofOther_iff o o f).2 hf.2.1 x, fun x hx => ?_,
    hf.2.2⟩
  rw [(Surface.boundary_eq_empty_iff I (hS.finrank_eq_two I)).2 hS.isPlanarAt] at hx
  exact hx.elim

/-- **Hyperelliptic diffeomorphisms agree.**  An orientation-preserving diffeomorphism of a manifold
is a hyperelliptic involution of genus `g` in the sense of the proofs if and only if it is a
hyperelliptic homeomorphism of genus `g` in the official sense. -/
theorem isHyperellipticDiffeomorphism_iff {o : Canon.ManifoldOrientation I S}
    (φ : Canon.markedDiffeomorphismGroup o (∅ : Set S)) :
    Canon.IsHyperellipticDiffeomorphism g φ ↔
      ∃ h : (φ : S ≃ₜ S) ∈ Surface.homeoGroup (Manifold.Orientation.ofOther o) ∅,
        Surface.IsHyperellipticHomeomorph (Manifold.Orientation.ofOther o) g ⟨φ, h⟩ := by
  constructor
  · rintro ⟨hS, hφ, hn⟩
    have hS' := isSurfaceOfType_iff_isOfType.1 hS
    exact ⟨mem_homeoGroup_of_isOfType hS' φ.2, fun x => congrArg
      (fun ψ : Canon.markedDiffeomorphismGroup o (∅ : Set S) => (ψ : S ≃ₜ S) x) hφ, hn, hS'⟩
  · rintro ⟨_, hφ, hn, hS⟩
    exact ⟨isSurfaceOfType_iff_isOfType.2 hS, Subtype.ext (Homeomorph.ext hφ), hn⟩

end Diffeomorphisms

section HalfTurn

open Canon.StandardSurface (halfTurn halfTurnDiffeo)

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {g : ℕ}

/-- The half turn of the standard surface of the proofs is a hyperelliptic involution in the
official sense, for every orientation. -/
theorem isHyperellipticHomeomorph_halfTurn
    (o : Manifold.Orientation (𝓡 2) (Canon.HandlebodyProfile.Surface g)) :
    ∃ h : halfTurn g ∈ Surface.homeoGroup o ∅,
      Surface.IsHyperellipticHomeomorph o g ⟨halfTurn g, h⟩ :=
  (isHyperellipticDiffeomorphism_iff (o := o.toOther) ⟨halfTurn g, _⟩).1
    (Canon.StandardSurface.isHyperellipticDiffeomorphism_halfTurn o.toOther)

/-- **The half turn is the hyperelliptic involution.**  A homeomorphism of a closed oriented surface
of genus `g` that preserves orientation is a hyperelliptic involution in the official sense if and
only if a homeomorphism onto the standard surface of the proofs carries it to the half turn. -/
theorem isHyperellipticHomeomorph_iff_halfTurn (Sg : Surface.ClosedOriented S g)
    (τ : Surface.homeoGroup Sg.orientation (∅ : Set S)) :
    Surface.IsHyperellipticHomeomorph Sg.orientation g τ ↔
      ∃ e : S ≃ₜ Canon.HandlebodyProfile.Surface g, ∀ x, e ((τ : S ≃ₜ S) x) = halfTurn g (e x) := by
  let o := Manifold.Orientation.ofOther (Canon.StandardCollar.orientation g)
  obtain ⟨h, h2, hn, hT⟩ := isHyperellipticHomeomorph_halfTurn o
  constructor
  · intro hτ
    obtain ⟨q, hq, hfib⟩ := Surface.BirmanHilden.exists_isBranchedOver Sg hτ
    obtain ⟨q', hq', hfib'⟩ := Surface.BirmanHilden.exists_isBranchedOver ⟨o, hT⟩ ⟨h2, hn, hT⟩
    have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) S
    have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2))
      (Canon.HandlebodyProfile.Surface g)
    exact Surface.BirmanHilden.exists_homeomorph_intertwining (by omega) hq hfib hq' hfib'
  · rintro ⟨e, he⟩
    refine ⟨fun x => e.injective ?_, ?_, Sg.isOfType⟩
    · rw [he, he]
      exact h2 (e x)
    · rw [← hn, ← Set.ncard_image_of_injective _ e.injective]
      congr 1
      ext y
      rw [e.image_eq_preimage_symm]
      exact (e.injective.eq_iff.symm.trans (by rw [he, e.apply_symm_apply]) :
        (τ : S ≃ₜ S) (e.symm y) = e.symm y ↔ halfTurn g y = y)

/-- The half turn as a diffeomorphism is the half turn: so the diffeomorphism, too, is the official
hyperelliptic involution up to a homeomorphism of surfaces. -/
theorem isHyperellipticHomeomorph_iff_halfTurnDiffeo (Sg : Surface.ClosedOriented S g)
    (τ : Surface.homeoGroup Sg.orientation (∅ : Set S)) :
    Surface.IsHyperellipticHomeomorph Sg.orientation g τ ↔
      ∃ e : S ≃ₜ Canon.HandlebodyProfile.Surface g,
        ∀ x, e ((τ : S ≃ₜ S) x) = halfTurnDiffeo g (e x) :=
  isHyperellipticHomeomorph_iff_halfTurn Sg τ

end HalfTurn

end Published2.Links.Surface
