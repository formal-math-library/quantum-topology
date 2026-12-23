import Canon.Lemmas.InfinityCat.NFinOperad

/-!
# The surjections that are inert or start at three points

The simplicial subset of `N(Fin_*)` of the surjective maps that are inert or have at least three
points in the source is an ∞-category over `N(Fin_*)` in which every inert map has a lift, the
maps `ρⁱ` have coCartesian lifts, every family of colours is a family of projections and the
projections exhibit relative products. It is not an ∞-operad: the lifts of the inert map
`⟨3⟩ → ⟨2⟩` are not coCartesian, since the fold `⟨2⟩ → ⟨1⟩` is missing although its composite
with this inert map is there. So in the first condition on an ∞-operad the lifts of all inert
maps have to be coCartesian, not only those of the maps `ρⁱ`.
-/

universe u

open CategoryTheory SSet Simplicial Opposite

noncomputable section

namespace FoundationalLemmas.InfinityOperad

open InfinityCat

/-- The surjective maps of pointed finite sets that are inert or have at least three points,
besides the base point, in the source. -/
def surjectiveFromThree : MorphismProperty FinPtd.{u} :=
  fun a _ f => (∀ j, ∃ i, f i = some j) ∧ (FinPtd.IsInert f ∨ 3 ≤ a.card)

/-- Inert maps are in the class. -/
theorem surjectiveFromThree_of_isInert {a b : FinPtd.{u}} {f : a ⟶ b} (h : FinPtd.IsInert f) :
    surjectiveFromThree f :=
  ⟨fun j => (h j).exists, Or.inl h⟩

/-- Identities are in the class. -/
theorem surjectiveFromThree_id (a : FinPtd.{u}) : surjectiveFromThree (𝟙 a) :=
  surjectiveFromThree_of_isInert (FinPtd.IsInert.id a)

/-- The class is closed under composition. -/
theorem surjectiveFromThree_comp {a b c : FinPtd.{u}} (f : a ⟶ b) (g : b ⟶ c)
    (hf : surjectiveFromThree f) (hg : surjectiveFromThree g) : surjectiveFromThree (f ≫ g) := by
  refine ⟨fun k => ?_, ?_⟩
  · obtain ⟨j, hj⟩ := hg.1 k
    obtain ⟨i, hi⟩ := hf.1 j
    exact ⟨i, by change (f i).bind g = some k; rw [hi]; exact hj⟩
  · rcases hg.2 with hg' | hb
    · exact hf.2.imp_left fun hf' => hf'.comp hg'
    · choose s hs using hf.1
      exact Or.inr (hb.trans (by
        simpa using Fintype.card_le_of_injective s fun j j' h =>
          Option.some_injective _ ((hs j).symm.trans ((congrArg f h).trans (hs j')))))

/-- The class can be cancelled along the maps into `⟨1⟩`. -/
theorem surjectiveFromThree_cancel {a b c : FinPtd.{u}} (f : a ⟶ b) (hb : b.card = 1)
    (g : b ⟶ c) (hfg : surjectiveFromThree (f ≫ g)) : surjectiveFromThree g := by
  have hg : ∀ j, ∃ k, g k = some j := fun j => by
    obtain ⟨i, hi⟩ := hfg.1 j
    obtain ⟨k, -, hk⟩ := Option.bind_eq_some_iff.1 (show (f i).bind g = some j from hi)
    exact ⟨k, hk⟩
  refine surjectiveFromThree_of_isInert fun j => ?_
  obtain ⟨k, hk⟩ := hg j
  exact ⟨k, hk, fun k' _ => Fin.ext (by omega)⟩

/-- A map into `⟨n⟩` is in the class as soon as its composites with the maps `ρⁱ` are. -/
theorem surjectiveFromThree_of_comp_rho {a : FinPtd.{u}} {n : ℕ} (f : a ⟶ FinPtd.of n)
    (h : ∀ i, surjectiveFromThree (f ≫ FinPtd.rho n i)) : surjectiveFromThree f := by
  refine ⟨fun j => ?_, ?_⟩
  · obtain ⟨i, hi⟩ := (h j).1 0
    exact ⟨i, (FinPointed.bind_proj_eq _ _).1 hi⟩
  · rcases Nat.lt_or_ge a.card 3 with ha | ha
    · exact Or.inl (FinPtd.IsInert.of_comp_rho fun i => (h i).2.resolve_right (by omega))
    · exact Or.inr ha

/-- The source is an ∞-category. -/
theorem quasicategory_arrows_surjectiveFromThree :
    Quasicategory (NFin.arrows surjectiveFromThree.{u} : SSet.{u}) :=
  (NFin.arrows.quasicategory_iff surjectiveFromThree_id).2 surjectiveFromThree_comp

/-- Every inert map has a lift in the subset with a given source. -/
theorem exists_inert_lift_surjectiveFromThree
    (x : (NFin.arrows surjectiveFromThree.{u} : SSet.{u}) _⦋0⦌)
    (g : NFin.{u} _⦋1⦌) (hg : NFin.IsInertEdge g)
    (hx : NFin.δ 1 g = (NFin.arrows surjectiveFromThree.{u}).ι.app _ x) :
    ∃ e : (NFin.arrows surjectiveFromThree.{u} : SSet.{u}) _⦋1⦌,
      (NFin.arrows surjectiveFromThree.{u} : SSet.{u}).δ 1 e = x ∧
        (NFin.arrows surjectiveFromThree.{u}).ι.app _ e = g :=
  ⟨⟨g, (NFin.arrows.mem_one_iff surjectiveFromThree_id g).2 (surjectiveFromThree_of_isInert hg)⟩,
    Subtype.ext hx, rfl⟩

/-- The edges of the subset over the maps `ρⁱ` are coCartesian. -/
theorem isCoCartesianEdge_rho (e : (NFin.arrows surjectiveFromThree.{u} : SSet.{u}) _⦋1⦌)
    {n : ℕ} {i : Fin n} (he : e.1 = (NFin.rho n i).edge) :
    IsCoCartesianEdge (NFin.arrows surjectiveFromThree.{u}).ι e :=
  NFin.arrows.isCoCartesianEdge_ι surjectiveFromThree_id e fun g hg =>
    surjectiveFromThree_cancel _ (by rw [he]; rfl) g hg

/-- The map `ρⁱ` is in the class. -/
theorem surjectiveFromThree_rho (n : ℕ) (i : Fin n) :
    surjectiveFromThree (FinPtd.rho.{u} n i) :=
  surjectiveFromThree_of_isInert fun j => ⟨i, by
    obtain rfl : j = 0 := Subsingleton.elim _ _
    simp [FinPtd.rho], fun k hk => by
    by_contra hne
    simp [FinPtd.rho, hne] at hk⟩

/-- Every family of colours is a family of projections along coCartesian edges. -/
theorem exists_projections_surjectiveFromThree (n : ℕ)
    (c : Fin n → (NFin.arrows surjectiveFromThree.{u} : SSet.{u}) _⦋0⦌)
    (hc : ∀ i, (NFin.arrows surjectiveFromThree.{u}).ι.app _ (c i) = NFin.pt 1) :
    ∃ (x : (NFin.arrows surjectiveFromThree.{u} : SSet.{u}) _⦋0⦌)
      (e : Fin n → (NFin.arrows surjectiveFromThree.{u} : SSet.{u}) _⦋1⦌),
      (NFin.arrows surjectiveFromThree.{u}).ι.app _ x = NFin.pt n ∧
        ∀ i, (NFin.arrows surjectiveFromThree.{u} : SSet.{u}).δ 1 (e i) = x ∧
          (NFin.arrows surjectiveFromThree.{u} : SSet.{u}).δ 0 (e i) = c i ∧
          (NFin.arrows surjectiveFromThree.{u}).ι.app _ (e i) = (NFin.rho n i).edge ∧
          IsCoCartesianEdge (NFin.arrows surjectiveFromThree.{u}).ι (e i) :=
  ⟨⟨NFin.pt n, NFin.arrows.vertex_mem surjectiveFromThree_id _⟩,
    fun i => ⟨(NFin.rho n i).edge,
      (NFin.arrows.mem_one_iff surjectiveFromThree_id _).2 (surjectiveFromThree_rho n i)⟩,
    rfl, fun i => ⟨Subtype.ext (NFin.rho n i).src_eq,
      Subtype.ext ((NFin.rho n i).tgt_eq.trans (hc i).symm), rfl, isCoCartesianEdge_rho _ rfl⟩⟩

/-- Edges over the maps `ρⁱ` out of a vertex over `⟨n⟩` exhibit it as a relative product. -/
theorem isDiscreteRelativeLimit_surjectiveFromThree (n : ℕ)
    (x : (NFin.arrows surjectiveFromThree.{u} : SSet.{u}) _⦋0⦌)
    (e : Fin n → (NFin.arrows surjectiveFromThree.{u} : SSet.{u}) _⦋1⦌)
    (hx : (NFin.arrows surjectiveFromThree.{u}).ι.app _ x = NFin.pt n)
    (he : ∀ i, (NFin.arrows surjectiveFromThree.{u}).ι.app _ (e i) = (NFin.rho n i).edge) :
    SSet.IsDiscreteRelativeLimit (NFin.arrows surjectiveFromThree.{u}).ι x e := by
  refine (isDiscreteRelativeLimit_iff_of_iso (NFin.arrows.iso surjectiveFromThree) nfinIso
    (NFin.arrows.iso_hom_ι _) x e).2 fun k => ?_
  refine SSet.arrowsSubcomplex.exists_fill (NFin.arrows.inverseImage_id surjectiveFromThree_id) k
    (fun _ {a} f hf => surjectiveFromThree_of_comp_rho (a := FinPtd.ofFinPointed.obj a)
      (FinPtd.ofFinPointed.map f) fun i => ?_) _ _ ?_ fun i => ?_
  · have h : surjectiveFromThree (FinPtd.ofFinPointed.map (f ≫ FinPointed.proj n i)) := hf i
    rw [Functor.map_comp] at h
    exact h
  · exact (congrArg (nfinIso.hom.app _) hx).trans (nfinIso_hom_pt n)
  · exact (congrArg (nfinIso.hom.app _) (he i)).trans (nfinIso_hom_rho n i)

/-- The inert map `⟨3⟩ → ⟨2⟩` that forgets the last point. -/
def forgetLast : FinPtd.of.{u} 3 ⟶ FinPtd.of 2 :=
  fun (i : Fin 3) => if h : i.val < 2 then some ⟨i.val, h⟩ else none

/-- The map `forgetLast` is inert. -/
theorem isInert_forgetLast : FinPtd.IsInert forgetLast.{u} := fun (j : Fin 2) => by
  refine ⟨⟨j.val, Nat.lt_succ_of_lt j.isLt⟩, dif_pos j.isLt, fun (i : Fin 3) hi => ?_⟩
  by_cases h : i.val < 2
  · simp [forgetLast, h] at hi
    exact Fin.ext (by simp [← hi])
  · simp [forgetLast, h] at hi

/-- The composite of `forgetLast` with the fold is in the class and the fold is not. -/
theorem surjectiveFromThree_forgetLast_comp_fold :
    surjectiveFromThree (forgetLast.{u} ≫ FinPtd.fold 2) ∧
      ¬ surjectiveFromThree (FinPtd.fold.{u} 2) :=
  ⟨⟨fun j => ⟨0, by obtain rfl : j = 0 := Subsingleton.elim _ _; rfl⟩, Or.inr (Nat.le_refl 3)⟩,
    fun h => h.2.elim FinPtd.not_isInert_fold_two fun h' => absurd h' (by decide)⟩

/-- No edge of the subset over the inert map `forgetLast` is coCartesian. -/
theorem not_isCoCartesianEdge_forgetLast
    (e : (NFin.arrows surjectiveFromThree.{u} : SSet.{u}) _⦋1⦌)
    (he : e.1 = ComposableArrows.mk₁ forgetLast.{u}) :
    ¬ IsCoCartesianEdge (NFin.arrows surjectiveFromThree.{u}).ι e := fun hc =>
  surjectiveFromThree_forgetLast_comp_fold.2 (NFin.arrows.cancel_of_isCoCartesianEdge
    surjectiveFromThree_id forgetLast e he hc _ surjectiveFromThree_forgetLast_comp_fold.1)

/-- Some inert map out of a vertex has no coCartesian lift. -/
theorem exists_inert_without_coCartesian_lift :
    ∃ (x : (NFin.arrows surjectiveFromThree.{u} : SSet.{u}) _⦋0⦌) (g : NFin.{u} _⦋1⦌),
      NFin.IsInertEdge g ∧ NFin.δ 1 g = (NFin.arrows surjectiveFromThree.{u}).ι.app _ x ∧
        ∀ e, (NFin.arrows surjectiveFromThree.{u}).ι.app _ e = g →
          ¬ IsCoCartesianEdge (NFin.arrows surjectiveFromThree.{u}).ι e :=
  ⟨⟨NFin.pt 3, NFin.arrows.vertex_mem surjectiveFromThree_id _⟩, ComposableArrows.mk₁ forgetLast,
    isInert_forgetLast, ComposableArrows.ext₀ rfl, not_isCoCartesianEdge_forgetLast⟩

end FoundationalLemmas.InfinityOperad
