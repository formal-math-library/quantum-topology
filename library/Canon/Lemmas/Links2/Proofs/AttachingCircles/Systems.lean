import Canon.Lemmas.FurtherTheory.FloerNaturality.TopClass.SystemChain
import Canon.Lemmas.FloerAnalysis.HS.PairData
import Canon.Lemmas.Links2.AttachingCircles.Criteria

/-!
# Systems of circles and sets of attaching circles

The proofs speak of systems of circles off marked points and of chains of isotopies and handleslides
through systems. On a closed surface whose genus is the number of circles these are the sets of
attaching circles and the chains of Heegaard moves between them.

## Main results

* `Published2.Links.AttachingCircles.isAttachingSet_iff`: the systems are the sets of attaching
  circles.
* `Published2.Links.AttachingCircles.isAttachingSet_iff_isOfType_and_isSystem`: the same on any
  surface.
* `Published2.Links.AttachingCircles.isSystemStep_iff`: a step of systems is a Heegaard move between
  sets of attaching circles.
* `Published2.Links.AttachingCircles.systemsJoined_iff`: the systems are joined exactly when
  Heegaard moves join them.
-/

open Set Function
open scoped Manifold ContDiff
open FloerAnalysis FloerAnalysis.MOV Published2.AttachingCircles

namespace Published2.Links.AttachingCircles

section Chains

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  {n : ℕ} {avoid : Set S} {γ γ' : Fin n → Circle → S}

/-- Heegaard moves from a system lead to the circles of a system through systems. -/
theorem exists_systemsJoined (hav : IsClosed avoid) (hγ : IsSystem avoid γ)
    (h : AreJoined avoid γ γ') : ∃ δ : Fin n → Circle → S, range (range ∘ δ) = range (range ∘ γ') ∧
      IsSystem avoid δ ∧ SystemsJoined avoid γ δ := by
  have := HeegaardFloer.SmoothEmbedding.isManifold_real S
  induction h with
  | refl => exact ⟨γ, rfl, hγ, .refl _ _⟩
  | @tail ε ε' _ hm ih =>
    obtain ⟨δ, he, hδ, hj⟩ := ih
    rcases hm with ⟨F, hF, h0, h1, ht⟩ | hs
    · obtain ⟨δ', he', hδ'⟩ := FurtherTheory.FloerNaturality.exists_isSystem_of_isotopy hav hδ
        ⟨F, hF, h0.trans he.symm, h1, ht⟩
      exact ⟨δ', he', hδ', hj.tail
        ⟨hδ, hδ', .inl ⟨F, hF, h0.trans he.symm, h1.trans he'.symm, ht⟩⟩⟩
    · have hinj : Injective (range ∘ δ) := fun l l' hll => by
        by_contra hne
        have : Disjoint (range (δ l)) (range (δ l')) := hδ.disjoint hne
        rw [show range (δ l) = range (δ l') from hll, disjoint_self, bot_eq_empty] at this
        exact (range_nonempty (δ l')).ne_empty this
      choose f hf using fun l => he.subset (mem_range_self l)
      have hbij : Bijective f := Finite.injective_iff_bijective.1 fun l l' hll =>
        hinj (((hf l).symm.trans (congrArg (range ∘ ε) hll)).trans (hf l'))
      have hs' : IsSmoothHandleslide avoid δ ε' :=
        FloerTheory.BorderedMoves.isSmoothHandleslide_reindex' hs (Equiv.ofBijective f hbij)
          (Equiv.refl _) (fun l => (hf l).symm) fun _ => rfl
      obtain ⟨δ', he', hδ', hs''⟩ :=
        FurtherTheory.FloerNaturality.exists_isSystem_of_handleslide hδ hs'
      exact ⟨δ', he', hδ', hj.tail ⟨hδ, hδ', .inr hs''⟩⟩

end Chains

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {n : ℕ}
  {avoid : Set S} {γ γ' : Fin n → Circle → S}

/-- On a closed surface of genus `n` the sets of attaching circles that keep off a set are the
systems of `n` circles off this set. -/
theorem isAttachingSet_iff (hS : Surface.IsOfType S n 0 0) :
    (IsAttachingSet γ ∧ ∀ i, Disjoint (range (γ i)) avoid) ↔ IsSystem avoid γ := by
  have := hS.connectedSpace
  rw [Published2.AttachingCircles.isAttachingSet_iff, and_iff_right hS]
  refine ⟨fun h => ⟨h.1.1.1, h.1.1.2.1, h.2, h.1.2.isPreconnected⟩, fun h =>
    ⟨⟨⟨h.isSmoothEmbedding, h.disjoint, fun _ => disjoint_empty _⟩, ?_, h.isPreconnected_compl⟩,
      h.disjoint_avoid⟩⟩
  exact (dense_compl_iUnion_range
    (Diag.isCurveFamily_of_isSmoothEmbedding h.isSmoothEmbedding h.disjoint)).nonempty

/-- **Sets of attaching circles on any surface** are the systems of `n` circles for which the surface
is closed of genus `n`; the proofs use systems on such surfaces only. -/
theorem isAttachingSet_iff_isOfType_and_isSystem :
    IsAttachingSet γ ↔ Surface.IsOfType S n 0 0 ∧ IsSystem ∅ γ :=
  ⟨fun h => ⟨h.isOfType, (isAttachingSet_iff h.isOfType).1 ⟨h, fun _ => disjoint_empty _⟩⟩,
    fun h => ((isAttachingSet_iff h.1).2 h.2).1⟩

/-- On a closed surface of genus `n` a step of systems is one Heegaard move from a set of attaching
circles to a set of attaching circles, both off the marked points. -/
theorem isSystemStep_iff (hS : Surface.IsOfType S n 0 0) : IsSystemStep avoid γ γ' ↔
    (IsAttachingSet γ ∧ ∀ i, Disjoint (range (γ i)) avoid) ∧
      (IsAttachingSet γ' ∧ ∀ i, Disjoint (range (γ' i)) avoid) ∧ IsMove avoid γ γ' := by
  rw [isAttachingSet_iff hS, isAttachingSet_iff hS]
  rfl

/-- On a closed surface of genus `n`, and for a closed set of marked points, two families of `n`
circles are joined as systems exactly when they are equal or are sets of attaching circles off these
points which isotopies and handleslides join. -/
theorem systemsJoined_iff (hS : Surface.IsOfType S n 0 0) (hav : IsClosed avoid) :
    SystemsJoined avoid γ γ' ↔ γ = γ' ∨ (IsAttachingSet γ ∧ ∀ i, Disjoint (range (γ i)) avoid) ∧
      (IsAttachingSet γ' ∧ ∀ i, Disjoint (range (γ' i)) avoid) ∧ AreJoined avoid γ γ' := by
  have := hS.compactSpace
  rw [isAttachingSet_iff hS, isAttachingSet_iff hS]
  constructor
  · intro h
    have hj : AreJoined avoid γ γ' :=
      Relation.ReflTransGen.mono (fun _ _ (h : IsSystemStep avoid _ _) => h.2.2) _ _ h
    rcases Relation.ReflTransGen.cases_head h with he | ⟨_, h₁, -⟩
    · exact .inl he
    rcases Relation.ReflTransGen.cases_tail h with he | ⟨_, -, h₂⟩
    · exact .inl he.symm
    · exact .inr ⟨h₁.1, h₂.2.1, hj⟩
  · rintro (rfl | ⟨hγ, hγ', h⟩)
    · exact .refl _ _
    · obtain ⟨δ, he, hδ, hj⟩ := exists_systemsJoined hav hγ h
      exact hj.tail ⟨hδ, hγ', .inl (hδ.isSmoothCircleIsotopy he.symm)⟩

end Published2.Links.AttachingCircles
