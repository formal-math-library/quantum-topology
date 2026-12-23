import Canon.Lemmas.FoundationalLemmas.InfinityOperad.InertOrNull
import Canon.Lemmas.InfinityCat.FullSubcomplex
import Canon.Lemmas.InfinityCat.CoCartesian

/-!
# Arity two is not enough

Two ways in which the conditions on an ∞-operad for families of at most two colours fail to give
those for all families. The maps that are inert or end at a pointed set of at most two points
satisfy everything except that an object over `⟨3⟩` is not the product of its colours; the full
simplicial subset of `⟨0⟩`, `⟨1⟩` and `⟨2⟩` satisfies everything except that a family of three
colours has no product.

## Main definitions

* `FoundationalLemmas.InfinityOperad.inertOrSmallTarget`: the class of maps.
* `FoundationalLemmas.InfinityOperad.atMostTwo`: the full simplicial subset.
-/

universe u

open CategoryTheory SSet Simplicial Opposite

noncomputable section

namespace FoundationalLemmas.InfinityOperad

open InfinityCat

/-- The maps of pointed finite sets that are inert or whose target has at most two points
besides the base point. -/
def inertOrSmallTarget : MorphismProperty FinPtd.{u} :=
  fun _ b f => FinPtd.IsInert f ∨ b.card ≤ 2

/-- Identities are in the class. -/
theorem inertOrSmallTarget_id (a : FinPtd.{u}) : inertOrSmallTarget (𝟙 a) :=
  Or.inl (FinPtd.IsInert.id a)

/-- An inert map does not go to a larger set. -/
theorem card_le_of_isInert {a b : FinPtd.{u}} {f : a ⟶ b} (hf : FinPtd.IsInert f) :
    b.card ≤ a.card := by
  choose g hg _ using hf
  simpa using Fintype.card_le_of_injective g fun j k h =>
    Option.some_injective _ ((hg j).symm.trans ((congrArg f h).trans (hg k)))

/-- The class is closed under composition. -/
theorem inertOrSmallTarget_comp {a b c : FinPtd.{u}} (f : a ⟶ b) (g : b ⟶ c)
    (hf : inertOrSmallTarget f) (hg : inertOrSmallTarget g) : inertOrSmallTarget (f ≫ g) := by
  rcases hg with hg | hc
  · exact hf.imp (fun hf => hf.comp hg) fun hb => (card_le_of_isInert hg).trans hb
  · exact Or.inr hc

/-- The class can be cancelled along inert maps. -/
theorem inertOrSmallTarget_cancel {a b c : FinPtd.{u}} (f : a ⟶ b) (g : b ⟶ c)
    (hf : FinPtd.IsInert f) (hfg : inertOrSmallTarget (f ≫ g)) : inertOrSmallTarget g :=
  hfg.imp_left fun h => hf.of_comp h

/-- The map from `⟨0⟩` to `⟨3⟩` is not in the class, although its composites with the maps `ρⁱ`
are: in the class the Segal condition fails. -/
theorem exists_not_inertOrSmallTarget :
    ∃ f : FinPtd.of.{u} 0 ⟶ FinPtd.of 3,
      (∀ i, inertOrSmallTarget (f ≫ FinPtd.rho 3 i)) ∧ ¬ inertOrSmallTarget f :=
  ⟨fun _ => none, fun _ => Or.inr (show 1 ≤ 2 by omega), fun h => h.elim
    (fun h => absurd (card_le_of_isInert h) (show ¬ 3 ≤ 0 by omega))
    (show ¬ 3 ≤ 2 by omega)⟩

/-- The source is an ∞-category. -/
theorem quasicategory_arrows_inertOrSmallTarget :
    Quasicategory (NFin.arrows inertOrSmallTarget.{u} : SSet.{u}) :=
  (NFin.arrows.quasicategory_iff inertOrSmallTarget_id).2 inertOrSmallTarget_comp

/-- Every edge of the subset over an inert map is coCartesian. -/
theorem isCoCartesianEdge_inertOrSmallTarget
    (e : (NFin.arrows inertOrSmallTarget.{u} : SSet.{u}) _⦋1⦌)
    (h : FinPtd.IsInert (ComposableArrows.hom e.1)) :
    IsCoCartesianEdge (NFin.arrows inertOrSmallTarget.{u}).ι e :=
  NFin.arrows.isCoCartesianEdge_ι inertOrSmallTarget_id e fun g hg =>
    inertOrSmallTarget_cancel _ g h hg

/-- Inert maps have coCartesian lifts in the subset. -/
theorem exists_inert_lift_inertOrSmallTarget
    (x : (NFin.arrows inertOrSmallTarget.{u} : SSet.{u}) _⦋0⦌)
    (g : NFin.{u} _⦋1⦌) (hg : NFin.IsInertEdge g)
    (hx : NFin.δ 1 g = (NFin.arrows inertOrSmallTarget.{u}).ι.app _ x) :
    ∃ e : (NFin.arrows inertOrSmallTarget.{u} : SSet.{u}) _⦋1⦌,
      (NFin.arrows inertOrSmallTarget.{u} : SSet.{u}).δ 1 e = x ∧
        (NFin.arrows inertOrSmallTarget.{u}).ι.app _ e = g ∧
          IsCoCartesianEdge (NFin.arrows inertOrSmallTarget.{u}).ι e :=
  ⟨⟨g, (NFin.arrows.mem_one_iff inertOrSmallTarget_id g).2 (Or.inl hg)⟩, Subtype.ext hx, rfl,
    isCoCartesianEdge_inertOrSmallTarget _ hg⟩

/-- Every family of colours is a family of projections along coCartesian edges. -/
theorem exists_projections_inertOrSmallTarget (n : ℕ)
    (c : Fin n → (NFin.arrows inertOrSmallTarget.{u} : SSet.{u}) _⦋0⦌)
    (hc : ∀ i, (NFin.arrows inertOrSmallTarget.{u}).ι.app _ (c i) = NFin.pt 1) :
    ∃ (x : (NFin.arrows inertOrSmallTarget.{u} : SSet.{u}) _⦋0⦌)
      (e : Fin n → (NFin.arrows inertOrSmallTarget.{u} : SSet.{u}) _⦋1⦌),
      (NFin.arrows inertOrSmallTarget.{u}).ι.app _ x = NFin.pt n ∧
        ∀ i, (NFin.arrows inertOrSmallTarget.{u} : SSet.{u}).δ 1 (e i) = x ∧
          (NFin.arrows inertOrSmallTarget.{u} : SSet.{u}).δ 0 (e i) = c i ∧
          (NFin.arrows inertOrSmallTarget.{u}).ι.app _ (e i) = (NFin.rho n i).edge ∧
          IsCoCartesianEdge (NFin.arrows inertOrSmallTarget.{u}).ι (e i) :=
  ⟨⟨NFin.pt n, NFin.arrows.vertex_mem inertOrSmallTarget_id _⟩,
    fun i => ⟨(NFin.rho n i).edge,
      (NFin.arrows.mem_one_iff inertOrSmallTarget_id _).2 (Or.inl (isInert_rho n i))⟩,
    rfl, fun i => ⟨Subtype.ext (NFin.rho n i).src_eq,
      Subtype.ext ((NFin.rho n i).tgt_eq.trans (hc i).symm), rfl,
      isCoCartesianEdge_inertOrSmallTarget _ (isInert_rho n i)⟩⟩

/-- An object over `⟨n⟩` with `n ≤ 2` is the product of its colours. -/
theorem isDiscreteRelativeLimit_inertOrSmallTarget {n : ℕ} (hn : n ≤ 2)
    (x : (NFin.arrows inertOrSmallTarget.{u} : SSet.{u}) _⦋0⦌)
    (e : Fin n → (NFin.arrows inertOrSmallTarget.{u} : SSet.{u}) _⦋1⦌)
    (hx : (NFin.arrows inertOrSmallTarget.{u}).ι.app _ x = NFin.pt n)
    (he : ∀ i, (NFin.arrows inertOrSmallTarget.{u}).ι.app _ (e i) = (NFin.rho n i).edge) :
    SSet.IsDiscreteRelativeLimit (NFin.arrows inertOrSmallTarget.{u}).ι x e := by
  refine (isDiscreteRelativeLimit_iff_of_iso (NFin.arrows.iso inertOrSmallTarget) nfinIso
    (NFin.arrows.iso_hom_ι _) x e).2 fun k => ?_
  refine SSet.arrowsSubcomplex.exists_fill (NFin.arrows.inverseImage_id inertOrSmallTarget_id) k
    (fun _ {a} f _ => Or.inr hn) _ _ ?_ fun i => ?_
  · exact (congrArg (nfinIso.hom.app _) hx).trans (nfinIso_hom_pt n)
  · exact (congrArg (nfinIso.hom.app _) (he i)).trans (nfinIso_hom_rho n i)

/-! ### The full simplicial subset of `⟨0⟩`, `⟨1⟩` and `⟨2⟩` -/

/-- The full simplicial subset of `N(Fin_*)` of the pointed sets with at most two points besides
the base point. -/
abbrev atMostTwo : NFin.{u}.Subcomplex :=
  InfinityCat.fullSubcomplex NFin.{u} {v | (show ComposableArrows FinPtd.{u} 0 from v).left.card ≤ 2}

/-- Inert maps have coCartesian lifts. -/
theorem exists_inert_lift_atMostTwo (x : (atMostTwo.{u} : SSet.{u}) _⦋0⦌) (g : NFin.{u} _⦋1⦌)
    (hg : NFin.IsInertEdge g) (hx : NFin.δ 1 g = atMostTwo.ι.app _ x) :
    ∃ e : (atMostTwo.{u} : SSet.{u}) _⦋1⦌, (atMostTwo.{u} : SSet.{u}).δ 1 e = x ∧
      atMostTwo.ι.app _ e = g ∧ IsCoCartesianEdge atMostTwo.ι e := by
  obtain ⟨a, b, f, rfl⟩ := ComposableArrows.mk₁_surjective g
  have ha : a.card ≤ 2 := by
    have := (vertex_mem_fullSubcomplex_iff _).1 x.2
    rw [show x.1 = ComposableArrows.mk₀ a from hx.symm.trans (ComposableArrows.ext₀ rfl)] at this
    exact this
  have hb : b.card ≤ 2 := (card_le_of_isInert hg).trans ha
  refine ⟨⟨ComposableArrows.mk₁ f, fun v => ?_⟩, Subtype.ext hx, rfl,
    isCoCartesianEdge_fullSubcomplex_ι _ _⟩
  obtain ⟨l, rfl⟩ : ∃ l, v = SimplexCategory.const ⦋0⦌ ⦋1⦌ l :=
    ⟨_, SimplexCategory.eq_const_of_zero v⟩
  fin_cases l
  exacts [ha, hb]

/-- Objects are products of their colours. -/
theorem isDiscreteRelativeLimit_atMostTwo {n : ℕ} (x : (atMostTwo.{u} : SSet.{u}) _⦋0⦌)
    (e : Fin n → (atMostTwo.{u} : SSet.{u}) _⦋1⦌) :
    SSet.IsDiscreteRelativeLimit atMostTwo.ι x e := by
  intro k ω₀ σ τ₀ τ _ _ _ h₄ h₅ h₆
  have hω : SSet.Subcomplex.range τ₀ ≤ atMostTwo := range_le_fullSubcomplex _ fun y => by
    have hy : y ∈ (SSet.boundary (k + 1)).obj (op ⦋0⦌) := by
      rw [boundary_obj_eq_univ 0 (k + 1) (by omega)]; trivial
    rw [show τ₀.app _ y = (ω₀.app _ ⟨y, hy⟩).1 from
      congrArg (fun φ => φ.app (op ⦋0⦌) ⟨y, hy⟩) h₄]
    exact (vertex_mem_fullSubcomplex_iff _).1 (ω₀.app _ ⟨y, hy⟩).2
  have hσ : ∀ i, SSet.Subcomplex.range (τ i) ≤ atMostTwo := fun i =>
    range_le_fullSubcomplex _ fun y => by
      have hy : y ∈ (SSet.horn (k + 2) (Fin.last (k + 2))).obj (op ⦋0⦌) := by
        rw [horn_obj_zero]; trivial
      rw [show (τ i).app _ y = ((σ i).app _ ⟨y, hy⟩).1 from
        congrArg (fun φ => φ.app (op ⦋0⦌) ⟨y, hy⟩) (h₅ i)]
      exact (vertex_mem_fullSubcomplex_iff _).1 ((σ i).app _ ⟨y, hy⟩).2
  refine ⟨SSet.Subcomplex.lift τ₀ hω, ?_, SSet.Subcomplex.lift_ι _ _, fun i =>
    ⟨SSet.Subcomplex.lift (τ i) (hσ i), ?_, SSet.Subcomplex.lift_ι _ _, ?_⟩⟩
  · rw [← cancel_mono atMostTwo.ι, Category.assoc, SSet.Subcomplex.lift_ι, h₄]
  · rw [← cancel_mono atMostTwo.ι, Category.assoc, SSet.Subcomplex.lift_ι, h₅]
  · rw [← cancel_mono atMostTwo.ι, Category.assoc, SSet.Subcomplex.lift_ι,
      SSet.Subcomplex.lift_ι, h₆]

/-- Every family of at most two colours is a family of projections. -/
theorem exists_projections_atMostTwo {n : ℕ} (hn : n ≤ 2)
    (c : Fin n → (atMostTwo.{u} : SSet.{u}) _⦋0⦌)
    (hc : ∀ i, atMostTwo.ι.app _ (c i) = NFin.pt 1) :
    ∃ (x : (atMostTwo.{u} : SSet.{u}) _⦋0⦌) (e : Fin n → (atMostTwo.{u} : SSet.{u}) _⦋1⦌),
      atMostTwo.ι.app _ x = NFin.pt n ∧ ∀ i, (atMostTwo.{u} : SSet.{u}).δ 1 (e i) = x ∧
        (atMostTwo.{u} : SSet.{u}).δ 0 (e i) = c i ∧
        atMostTwo.ι.app _ (e i) = (NFin.rho n i).edge ∧
        IsCoCartesianEdge atMostTwo.ι (e i) := by
  refine ⟨⟨NFin.pt n, (vertex_mem_fullSubcomplex_iff _).2 hn⟩,
    fun i => ⟨(NFin.rho n i).edge, fun v => ?_⟩, rfl, fun i =>
      ⟨Subtype.ext (NFin.rho n i).src_eq, Subtype.ext ((NFin.rho n i).tgt_eq.trans (hc i).symm),
        rfl, isCoCartesianEdge_fullSubcomplex_ι _ _⟩⟩
  obtain ⟨l, rfl⟩ : ∃ l, v = SimplexCategory.const ⦋0⦌ ⦋1⦌ l :=
    ⟨_, SimplexCategory.eq_const_of_zero v⟩
  fin_cases l
  exacts [hn, (show 1 ≤ 2 by omega)]

/-- No object lies over `⟨3⟩`, and the colour `⟨1⟩` is there. -/
theorem not_exists_three_atMostTwo :
    ∃ c : (atMostTwo.{u} : SSet.{u}) _⦋0⦌, atMostTwo.ι.app _ c = NFin.pt 1 ∧
      ∀ x : (atMostTwo.{u} : SSet.{u}) _⦋0⦌, atMostTwo.ι.app _ x ≠ NFin.pt 3 :=
  ⟨⟨NFin.pt 1, (vertex_mem_fullSubcomplex_iff _).2 (show 1 ≤ 2 by omega)⟩, rfl, fun x hx => by
    have : x.1 ∈ {v : NFin.{u} _⦋0⦌ | (show ComposableArrows FinPtd.{u} 0 from v).left.card ≤ 2} :=
      (vertex_mem_fullSubcomplex_iff _).1 x.2
    rw [show x.1 = NFin.pt 3 from hx] at this
    exact absurd this (show ¬ 3 ≤ 2 by omega)⟩

end FoundationalLemmas.InfinityOperad
