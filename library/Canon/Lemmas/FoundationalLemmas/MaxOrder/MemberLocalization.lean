/-
Inverting the weak equivalences of the underlying category alone does not invert their families.
-/
import Canon.Lemmas.CobordismGeneral.Localisation.NatEquiv
import Canon.Lemmas.FoundationalLemmas.MaxOrder.Support
import Mathlib.CategoryTheory.FintypeCat

/-!
# `W` against `W^⊗` for the natural numbers under the maximum

Inverting only the edges of `W`, over `⟨1⟩`, in the category of operators of `(ℕ, ≤, max)` leaves
the edge `(1, 1) ≤ (2, 3)` over `⟨2⟩` without an inverse, although both of its components lie in
`W`.  The invariant that sees this is the pointed set of ordered pairs of distinct positive members
the first of which is at least `2`; it is constant on families with one member.

## Main results

* `FoundationalLemmas.MaxOrder.not_isInvertibleEdge_of_isLocalizationAt_members`.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory SSet Simplicial Opposite

noncomputable section

namespace FoundationalLemmas.MaxOrder

/-- The ordered pairs of distinct positive members whose first member is at least `2`. -/
abbrev LargePair (x : Family ℕ) : Type :=
  {p : Fin x.card × Fin x.card // p.1 ≠ p.2 ∧ 2 ≤ x.val p.1 ∧ 0 < x.val p.2}

/-- The image of a large pair in a family, read off the images of its two members: the base point
unless these are two distinct members. -/
def pairOfImages (y : Family ℕ) (a b : Option (Fin y.card))
    (ha : ∀ i, a = some i → 2 ≤ y.val i) (hb : ∀ j, b = some j → 0 < y.val j) :
    Option (LargePair y) :=
  if h : a.isSome = true ∧ b.isSome = true ∧ a ≠ b then
    some ⟨(a.get h.1, b.get h.2.1),
      fun he => h.2.2 ((Option.some_get h.1).symm.trans
          ((congrArg some he).trans (Option.some_get h.2.1))),
      ha _ (Option.some_get h.1).symm, hb _ (Option.some_get h.2.1).symm⟩
  else none

/-- A morphism of families carries a large pair to the base point or to a large pair. -/
def largePairMap {x y : Family ℕ} (f : x ⟶ y) (o : Option (LargePair x)) :
    Option (LargePair y) :=
  o.bind fun p => pairOfImages y (f.1.hom.toFun (some p.1.1)) (f.1.hom.toFun (some p.1.2))
    (fun _ h => p.2.2.1.trans (f.2 _ _ h)) fun _ h => p.2.2.2.trans_le (f.2 _ _ h)

/-- The image of a large pair is decided by the images of its two members. -/
theorem largePairMap_some_eq_some_iff {x y : Family ℕ} (f : x ⟶ y) (p : LargePair x)
    (q : LargePair y) : largePairMap f (some p) = some q ↔
      f.1.hom.toFun (some p.1.1) = some q.1.1 ∧ f.1.hom.toFun (some p.1.2) = some q.1.2 := by
  simp only [largePairMap, Option.bind_some, pairOfImages]
  split
  · rename_i h
    rw [Option.some.injEq, Subtype.ext_iff, Prod.ext_iff]
    exact and_congr ⟨fun e => e ▸ (Option.some_get h.1).symm,
      fun e => Option.some_injective _ ((Option.some_get h.1).trans e)⟩
      ⟨fun e => e ▸ (Option.some_get h.2.1).symm,
      fun e => Option.some_injective _ ((Option.some_get h.2.1).trans e)⟩
  · rename_i h
    refine ⟨fun e => absurd e.symm (Option.some_ne_none _), fun ⟨a, b⟩ => absurd ?_ h⟩
    rw [a, b]
    exact ⟨rfl, rfl, fun e => q.2.1 (Option.some_injective _ e)⟩

/-- The pointed set of large pairs, as a functor to finite sets. -/
def largePairs : Family ℕ ⥤ FintypeCat.{0} where
  obj x := FintypeCat.of (Option (LargePair x))
  map f := FintypeCat.homMk (largePairMap f)
  map_id x := FintypeCat.hom_ext _ _ fun o => by
    rcases o with _ | p
    · rfl
    · exact (largePairMap_some_eq_some_iff _ p p).2 ⟨rfl, rfl⟩
  map_comp {x y z} f g := FintypeCat.hom_ext _ _ fun o => by
    rcases o with _ | p
    · rfl
    · change largePairMap (f ≫ g) (some p) = largePairMap g (largePairMap f (some p))
      refine Option.ext fun q => ?_
      rw [largePairMap_some_eq_some_iff]
      change g.1.hom.toFun (f.1.hom.toFun (some p.1.1)) = _ ∧
        g.1.hom.toFun (f.1.hom.toFun (some p.1.2)) = _ ↔ _
      cases h₁ : f.1.hom.toFun (some p.1.1) with
      | none =>
        have hn : largePairMap f (some p) = none := 
            Option.eq_none_iff_forall_ne_some.2 fun r hr => by
          rw [((largePairMap_some_eq_some_iff f p r).1 hr).1] at h₁
          exact Option.some_ne_none _ h₁
        rw [hn, show g.1.hom.toFun none = none from g.1.hom.map_point]
        simp [largePairMap]
      | some i =>
        cases h₂ : f.1.hom.toFun (some p.1.2) with
        | none =>
          have hn : largePairMap f (some p) = none :=
            Option.eq_none_iff_forall_ne_some.2 fun r hr => by
              rw [((largePairMap_some_eq_some_iff f p r).1 hr).2] at h₂
              exact Option.some_ne_none _ h₂
          rw [hn, show g.1.hom.toFun none = none from g.1.hom.map_point]
          simp [largePairMap]
        | some j =>
          by_cases hij : i = j
          · subst hij
            have hn : largePairMap f (some p) = none :=
              Option.eq_none_iff_forall_ne_some.2 fun r hr => by
                obtain ⟨a, b⟩ := (largePairMap_some_eq_some_iff f p r).1 hr
                exact r.2.1 (Option.some_injective _ ((a.symm.trans h₁).trans (h₂.symm.trans b)))
            rw [hn]
            simp only [largePairMap, Option.bind_none, reduceCtorEq, iff_false, not_and]
            exact fun a b => q.2.1 (Option.some_injective _ (Eq.trans (Eq.symm a) b))
          · have hr : largePairMap f (some p) = some ⟨(i, j), hij, p.2.2.1.trans (f.2 _ _ h₁),
                p.2.2.2.trans_le (f.2 _ _ h₂)⟩ :=
              (largePairMap_some_eq_some_iff f p _).2 ⟨h₁, h₂⟩
            rw [hr, largePairMap_some_eq_some_iff]

/-- The large pairs as a map to the nerve of a small category of finite sets. -/
def largePairsMap : total ℕ ⟶ nerve FintypeCat.Skeleton.{0} :=
  fromTotal ℕ ≫ nerveMap (largePairs ⋙ FintypeCat.Skeleton.equivalence.inverse)

/-- The large pairs of an edge of families are an edge of the nerve of the small category. -/
theorem largePairsMap_edge {x y : Family ℕ} (f : x ⟶ y) :
    largePairsMap.app _ (edge f) = ComposableArrows.mk₁
      ((largePairs ⋙ FintypeCat.Skeleton.equivalence.inverse).map f) :=
  nerveMap_app_mk₁ _ f

/-- An inequality between families with one member has isomorphic large pairs. -/
theorem isIso_largePairs_map_idHom {a b : Fin 1 → ℕ} (h : a ≤ b) :
    IsIso (largePairs.map (idHom h)) := by
  have he : ∀ x : Family ℕ, x.card = FinPointed.of 1 → ∀ o : Option (LargePair x), o = none := by
    rintro ⟨X, v⟩ hx (_ | p)
    · rfl
    · subst hx
      exact absurd (Subsingleton.elim (α := Fin 1) _ _) p.2.1
  exact ⟨⟨FintypeCat.homMk fun _ => none,
    FintypeCat.hom_ext _ _ fun o => (he _ rfl o).symm,
    FintypeCat.hom_ext _ _ fun o => (he _ rfl _).trans (he _ rfl _).symm⟩⟩

/-- Inverting the edges of `W` alone, over `⟨1⟩`, does not invert `(1, 1) ≤ (2, 3)` over `⟨2⟩`:
localizing at `W^⊗` is stronger than localizing at `W`. -/
theorem not_isInvertibleEdge_of_isLocalizationAt_members {T : SSet.{0}} {i : total ℕ ⟶ T}
    (hi : IsLocalizationAt
      (fun e => ∃ w, SameSupport w ∧ (underlyingι (proj ℕ)).app _ w = e) i) :
    ¬ T.IsInvertibleEdge (i.app _ (edge (idHom
      (show (![1, 1] : Fin 2 → ℕ) ≤ ![2, 3] from fun i => by fin_cases i <;> simp)))) := by
  intro hinv
  set e := edge (idHom (show (![1, 1] : Fin 2 → ℕ) ≤ ![2, 3] from
    fun i => by fin_cases i <;> simp)) with he
  obtain ⟨g, hg⟩ := CobordismGeneral.Localisation.exists_extension hi inferInstance largePairsMap
    (by
      rintro _ ⟨w, -, rfl⟩
      have hp : (proj ℕ).app _ ((underlyingι (proj ℕ)).app _ w) =
          finStarEdge (𝟙 (FinPointed.of 1)) :=
        (congrArg (fun (φ : underlyingCategory (proj ℕ) ⟶ finPointedNerve.{0}) =>
          φ.app (op ⦋1⦌) w) (underlyingι_comp_eq (proj ℕ))).trans
            (ULift.ext _ _ (ComposableArrows.ext₁ rfl rfl (by simp; rfl)))
      obtain ⟨a, b, f, hf, hw⟩ := exists_edge_eq _ _ hp
      have h : a ≤ b := fun i => f.2 i i (by rw [hf]; rfl)
      obtain rfl : f = idHom h := Subtype.ext hf
      rw [hw, largePairsMap_edge]
      have := isIso_largePairs_map_idHom h
      have : IsIso ((largePairs ⋙ FintypeCat.Skeleton.equivalence.inverse).map (idHom h)) :=
        inferInstanceAs (IsIso (FintypeCat.Skeleton.equivalence.inverse.map _))
      exact isInvertibleEdge_nerve_mk₁ _)
  obtain ⟨m⟩ := hg
  have key := InfinityCat.LocalizationExistence.invertsEdges_of_iso (S := fun e' => e' = e)
    (G := diagramVertex (i ≫ g)) (G' := diagramVertex largePairsMap) m
    (by
      rw [homOfVertex_diagramVertex_eq]
      rintro _ rfl
      obtain ⟨I⟩ := hinv
      exact ⟨(I.map g).ofEq rfl⟩)
  rw [homOfVertex_diagramVertex_eq] at key
  have hfin := key e rfl
  rw [he, largePairsMap_edge] at hfin
  have hiso := isIso_of_isInvertibleEdge_nerve_mk₁ _ hfin
  rw [Functor.comp_map] at hiso
  have : IsIso (largePairs.map (idHom
      (show (![1, 1] : Fin 2 → ℕ) ≤ ![2, 3] from fun i => by fin_cases i <;> simp))) :=
    isIso_of_reflects_iso _ FintypeCat.Skeleton.equivalence.inverse
  have hsurj := (ConcreteCategory.bijective_of_isIso (largePairs.map (idHom
    (show (![1, 1] : Fin 2 → ℕ) ≤ ![2, 3] from fun i => by fin_cases i <;> simp)))).2
  obtain ⟨o, ho⟩ := hsurj (some ⟨((0 : Fin 2), (1 : Fin 2)),
    show (0 : Fin 2) ≠ 1 by decide, show 2 ≤ ![2, 3] (0 : Fin 2) by simp,
    show 0 < ![2, 3] (1 : Fin 2) by simp⟩)
  rcases o with _ | ⟨⟨k, l⟩, -, hk, -⟩
  · exact absurd ho (by intro h; cases h)
  · exact absurd hk (by fin_cases k <;> simp)

end FoundationalLemmas.MaxOrder
