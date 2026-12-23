/-
The growth of conjugacy classes and of free loops under iteration.
-/
import Canon.Lemmas.Links2.ConjugacyGrowth
import Canon.Lemmas.Links2.Proofs.WordLength.ConjugacyLength

/-!
# Growth of conjugacy classes and of loops

In the proofs the bound for the growth of conjugacy classes is asked for all finite sets of
generators, so it is empty for a group without one. For finitely generated groups it is the official
bound, and the same holds for the free loops under a homeomorphism.

## Main results

* `Published2.Links.ConjugacyGrowth.conjugacyGrowthLE_iff`
* `Published2.Links.ConjugacyGrowth.loopGrowthLE_iff`
-/

namespace Published2.Links.ConjugacyGrowth

/-- **Growth of conjugacy classes.** The conjugacy classes grow at most like `r ^ n` in the official
sense exactly when the group is finitely generated and they do so in the sense of the proofs. -/
theorem conjugacyGrowthLE_iff {G : Type*} [Group G] (θ : G →* G) (r : ℝ) :
    ConjugacyGrowthLE θ r ↔ Group.FG G ∧ θ.IterateGrowthLE r := by
  constructor
  · intro h
    refine ⟨?_, fun T hT a => ?_⟩
    · obtain ⟨S, hS, hS', -⟩ := h
      exact Group.fg_iff.2 ⟨S, hS', hS⟩
    · obtain ⟨C, hC⟩ := h.exists_le hT a
      refine ⟨C, fun n => ?_⟩
      obtain ⟨m, hm, hm'⟩ := hC n
      rw [← WordLength.coe_conjLength _ _ hT, Nat.cast_le] at hm
      exact (Nat.cast_le.2 hm).trans hm'
  · rintro ⟨⟨T, hT⟩, h⟩
    refine ⟨T, T.finite_toSet, hT, fun g => (h T hT g).imp fun C hC n => ⟨_, ?_, hC n⟩⟩
    exact (WordLength.coe_conjLength _ _ hT).ge

/-- **Growth of free loops.**  Let the homeomorphism `φ` act on a path-connected space.  The free
loops grow at most like `r ^ n` in the official sense exactly when the fundamental group is finitely
generated and they do so in the sense of the proofs. -/
theorem loopGrowthLE_iff {X : Type*} [TopologicalSpace X] [PathConnectedSpace X] (φ : X ≃ₜ X)
    (r : ℝ) : LoopGrowthLE (φ : C(X, X)) r ↔
      (∀ x : X, Group.FG (FundamentalGroup X x)) ∧ φ.LoopGrowthLE r := by
  constructor
  · intro h
    have h' (x : X) (q : Path (φ x) x) := (conjugacyGrowthLE_iff _ r).1
      ((Published2.loopGrowthLE_iff (f := (φ : C(X, X))) q).1 h)
    exact ⟨fun x => (h' x (PathConnectedSpace.somePath _ _)).1, fun x q => (h' x q).2⟩
  · rintro ⟨hG, h⟩
    obtain ⟨x⟩ : Nonempty X := inferInstance
    let q : Path (φ x) x := PathConnectedSpace.somePath _ _
    exact (Published2.loopGrowthLE_iff (f := (φ : C(X, X))) q).2
      ((conjugacyGrowthLE_iff _ r).2 ⟨hG x, h x q⟩)

end Published2.Links.ConjugacyGrowth
