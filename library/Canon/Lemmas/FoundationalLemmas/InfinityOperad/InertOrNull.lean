import Canon.Lemmas.InfinityCat.NFinOperad

/-!
# The pointed maps that are inert or null

The simplicial subset of `N(Fin_*)` of the maps that are inert or null is an ∞-category in which
inert maps have coCartesian lifts and every family of colours is a family of projections.
-/

universe u

open CategoryTheory SSet Simplicial Opposite

noncomputable section

namespace FoundationalLemmas.InfinityOperad

open InfinityCat

/-- The maps of pointed finite sets that are inert or send everything to the base point. -/
def inertOrNull : MorphismProperty FinPtd.{u} :=
  fun _ _ f => FinPointed.inertOrZero (FinPtd.toFinPointed.map f)

/-- Inert maps are inert or null. -/
theorem inertOrNull_of_isInert {a b : FinPtd.{u}} {f : a ⟶ b} (h : FinPtd.IsInert f) :
    inertOrNull f :=
  Or.inl ((inert_toFinPointed_map_iff f).2 h)

/-- Identities are inert or null. -/
theorem inertOrNull_id (a : FinPtd.{u}) : inertOrNull (𝟙 a) :=
  inertOrNull_of_isInert (FinPtd.IsInert.id a)

/-- The maps that are inert or null are closed under composition. -/
theorem inertOrNull_comp {a b c : FinPtd.{u}} (f : a ⟶ b) (g : b ⟶ c) (hf : inertOrNull f)
    (hg : inertOrNull g) : inertOrNull (f ≫ g) := by
  have h := FinPointed.inertOrZero_comp _ _ hf hg
  rw [← Functor.map_comp] at h
  exact h

/-- The maps that are inert or null can be cancelled along inert maps. -/
theorem inertOrNull_cancel {a b c : FinPtd.{u}} (f : a ⟶ b) (g : b ⟶ c)
    (hf : FinPtd.IsInert f) (hfg : inertOrNull (f ≫ g)) : inertOrNull g :=
  FinPointed.inertOrZero_of_comp _ _ ((inert_toFinPointed_map_iff f).2 hf)
    (by rw [← Functor.map_comp]; exact hfg)

/-- The source is an ∞-category. -/
theorem quasicategory_arrows_inertOrNull :
    Quasicategory (NFin.arrows inertOrNull.{u} : SSet.{u}) :=
  (NFin.arrows.quasicategory_iff inertOrNull_id).2 inertOrNull_comp

/-- Every edge of the subset over an inert map is coCartesian. -/
theorem isCoCartesianEdge_of_isInert (e : (NFin.arrows inertOrNull.{u} : SSet.{u}) _⦋1⦌)
    (h : FinPtd.IsInert (ComposableArrows.hom e.1)) :
    IsCoCartesianEdge (NFin.arrows inertOrNull.{u}).ι e :=
  NFin.arrows.isCoCartesianEdge_ι inertOrNull_id e fun g hg => inertOrNull_cancel _ g h hg

/-- Inert maps have coCartesian lifts in the subset. -/
theorem exists_inert_lift (x : (NFin.arrows inertOrNull.{u} : SSet.{u}) _⦋0⦌)
    (g : NFin.{u} _⦋1⦌) (hg : NFin.IsInertEdge g)
    (hx : NFin.δ 1 g = (NFin.arrows inertOrNull.{u}).ι.app _ x) :
    ∃ e : (NFin.arrows inertOrNull.{u} : SSet.{u}) _⦋1⦌,
      (NFin.arrows inertOrNull.{u} : SSet.{u}).δ 1 e = x ∧
        (NFin.arrows inertOrNull.{u}).ι.app _ e = g ∧
          IsCoCartesianEdge (NFin.arrows inertOrNull.{u}).ι e :=
  ⟨⟨g, (NFin.arrows.mem_one_iff inertOrNull_id g).2 (inertOrNull_of_isInert hg)⟩, Subtype.ext hx,
    rfl, isCoCartesianEdge_of_isInert _ hg⟩

/-- The map `ρ^i` is inert. -/
theorem isInert_rho (n : ℕ) (i : Fin n) : FinPtd.IsInert (FinPtd.rho.{u} n i) :=
  (inert_toFinPointed_map_iff _).1 (by
    have h : FinPtd.toFinPointed.map (FinPtd.rho.{u} n i) = FinPointed.proj n i :=
      InducedCategory.hom_ext (Pointed.Hom.ext (funext fun x => by cases x <;> rfl))
    rw [h]
    exact FinPointed.inert_proj n i)

/-- Every family of colours in the subset is a family of projections along coCartesian edges. -/
theorem exists_projections (n : ℕ)
    (c : Fin n → (NFin.arrows inertOrNull.{u} : SSet.{u}) _⦋0⦌)
    (hc : ∀ i, (NFin.arrows inertOrNull.{u}).ι.app _ (c i) = NFin.pt 1) :
    ∃ (x : (NFin.arrows inertOrNull.{u} : SSet.{u}) _⦋0⦌)
      (e : Fin n → (NFin.arrows inertOrNull.{u} : SSet.{u}) _⦋1⦌),
      (NFin.arrows inertOrNull.{u}).ι.app _ x = NFin.pt n ∧
        ∀ i, (NFin.arrows inertOrNull.{u} : SSet.{u}).δ 1 (e i) = x ∧
          (NFin.arrows inertOrNull.{u} : SSet.{u}).δ 0 (e i) = c i ∧
          (NFin.arrows inertOrNull.{u}).ι.app _ (e i) = (NFin.rho n i).edge ∧
          IsCoCartesianEdge (NFin.arrows inertOrNull.{u}).ι (e i) :=
  ⟨⟨NFin.pt n, NFin.arrows.vertex_mem inertOrNull_id _⟩,
    fun i => ⟨(NFin.rho n i).edge,
      (NFin.arrows.mem_one_iff inertOrNull_id _).2 (inertOrNull_of_isInert (isInert_rho n i))⟩,
    rfl, fun i => ⟨Subtype.ext (NFin.rho n i).src_eq,
      Subtype.ext ((NFin.rho n i).tgt_eq.trans (hc i).symm), rfl,
      isCoCartesianEdge_of_isInert _ (isInert_rho n i)⟩⟩

end FoundationalLemmas.InfinityOperad
