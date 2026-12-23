import Canon.Lemmas.InfinityCat.HochschildTrace.Unique
import Canon.Lemmas.InfinityCat.NerveElements
import Canon.Lemmas.InfinityCat.Witnesses.TraceFunctor.Subsets

/-!
# Products of subsets and the trace

The functor that exhibits the trace of the subsets of a monoid takes two subsets to the classes of
their products.

## Main results

* `InfinityCat.MonoidTrace.exists_products`
-/

open CategoryTheory SSet Simplicial Limits Opposite FurtherTheory FoundationalLemmas

noncomputable section

namespace InfinityCat.MonoidTrace

/-- The interval with one point. -/
abbrev point : (DeltaN.{0} 1)ᵒᵖ :=
  op ⟨fun _ ↦ ⦋0⦌⟩

variable (M : Type) [Monoid M]

/-- The first term of the bar construction of a monoid: its pairs of elements. -/
abbrev pairs : TypeProd :=
  (barFamily M).obj ((DeltaN.changeUniverse.{1, 0} 1).obj point)

variable {M}

/-- The circle of the interval with one point has two cells, which are not put together. -/
theorem folding_point (c : Fin 2) :
    (folding M).app ((DeltaN.changeUniverse.{1, 0} 1).obj point) c = some (⟨c, c.2⟩ : Fin 2) := by
  fin_cases c <;> rfl

/-- The elements of the members are elements of the monoid. -/
theorem exists_eq_const {i : Fin 2} (x : (pairs M).mem i) : ∃ m : M, x = fun _ _ ↦ m :=
  ⟨x i (folding_point i), funext fun c ↦ funext fun h ↦ by
    obtain rfl := Option.some.inj ((folding_point (M := M) c).symm.trans h)
    rfl⟩

/-- The family of two subsets. -/
def pairFamily (s t : Set M) (i : Fin (pairs M).card) : Set ((pairs M).mem i) :=
  {x | ∀ (c : Fin 2) hc, x c hc ∈ (![s, t] : Fin 2 → Set M) c}

theorem const_mem_pairFamily {s t : Set M} {i : Fin 2} {m : M} :
    (fun _ _ ↦ m : (pairs M).mem i) ∈ pairFamily s t i ↔ m ∈ (![s, t] : Fin 2 → Set M) i :=
  ⟨fun h ↦ h i (folding_point i), fun h c hc ↦ by
    obtain rfl := Option.some.inj ((folding_point (M := M) c).symm.trans hc)
    exact h⟩

variable (M) in
/-- Two subsets are a family of two subsets. -/
def pairFamilyEquiv : (∀ i : Fin (pairs M).card, Set ((pairs M).mem i)) ≃ Set M × Set M where
  toFun v := ({m | (fun _ _ ↦ m) ∈ v (0 : Fin 2)}, {m | (fun _ _ ↦ m) ∈ v (1 : Fin 2)})
  invFun s := pairFamily s.1 s.2
  left_inv v := funext fun (i : Fin 2) ↦ Set.ext fun x ↦ by
    obtain ⟨m, rfl⟩ := exists_eq_const x
    refine const_mem_pairFamily.trans ?_
    fin_cases i <;> rfl
  right_inv s := Prod.ext (Set.ext fun _ ↦ const_mem_pairFamily (i := 0))
    (Set.ext fun _ ↦ const_mem_pairFamily (i := 1))

/-- **The leg takes two subsets to the classes of their products.** -/
theorem image_leg (s t : Set M) :
    PowerSets.image (leg M ((DeltaN.changeUniverse.{1, 0} 1).obj point)) (0 : Fin 1)
        (fun i ↦ pairFamily s t i.1) =
      {c | ∃ a ∈ s, ∃ b ∈ t, Quot.mk _ (a * b) = c} := by
  let X := (DeltaN.changeUniverse.{1, 0} 1).obj point
  have key (y : Fin 2 → M) : (leg M X).map (0 : Fin 1) (fun i _ c _ ↦ y c) =
      Quot.mk _ (y 0 * y 1) :=
    (map_congr (toPushFamily_comp_leg M X) (0 : Fin 1) y).trans
      (congrArg (fun a ↦ Quot.mk _ (y 0 * a)) (mul_one (y 1)))
  ext c
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hi (i : Fin (pairs M).card) := congrFun (leg_index M X) i
    choose y hy using fun i : Fin 2 ↦ exists_eq_const (x i (hi i))
    have e : x = fun i _ c _ ↦ y c := funext fun i ↦ funext fun _ ↦ (hy i).trans
      (funext fun c ↦ funext fun h ↦ by
        obtain rfl := Option.some.inj ((folding_point (M := M) c).symm.trans h)
        rfl)
    subst e
    exact ⟨y 0, hx (0 : Fin 2) (hi _) 0 (folding_point 0), y 1,
      hx (1 : Fin 2) (hi _) 1 (folding_point 1), (key y).symm⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    refine ⟨fun i _ c _ ↦ (![a, b] : Fin 2 → M) c, fun i hi c hc ↦ ?_, key ![a, b]⟩
    fin_cases c
    · exact ha
    · exact hb

instance : Quiver.IsThin (Set M × Set M) := fun _ _ ↦
  ⟨fun _ _ ↦ Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)⟩

variable (M) in
/-- The first term of the bar construction of the subsets: pairs of subsets. -/
def pairsIso : piSSet (fun i : Fin (pairs M).card ↦ nerve (Set ((pairs M).mem i))) ≅
    nerve (Set M × Set M) :=
  piNerveIso (pairFamilyEquiv M)
    (fun h ↦ ((homOfLE fun _ hm ↦ h _ hm : _ ⟶ _), (homOfLE fun _ hm ↦ h _ hm : _ ⟶ _)))
    fun h _ _ hx c hc ↦ by
      have hx := hx c hc
      fin_cases c
      · exact leOfHom h.1 hx
      · exact leOfHom h.2 hx

/-- The leg on families of subsets. -/
theorem elements_barLeg
    (v : (piSSet fun i : Fin (pairs M).card ↦ (PowerSets.obj ((pairs M).mem i)).carrier) _⦋0⦌) :
    PowerSets.elements (((barLeg (nerveMap (cone M) ≫ PowerSets.map) (barLegEdge point)).app
      (op ⦋0⦌) v) (0 : Fin 1)) =
        PowerSets.image (leg M ((DeltaN.changeUniverse.{1, 0} 1).obj point)) (0 : Fin 1)
          fun i ↦ PowerSets.elements (v i.1) :=
  rfl

/-- The subsets of a pair. -/
theorem elements_pairsIso_inv (s t : Set M) (i : Fin (pairs M).card) :
    PowerSets.elements ((pairsIso M).inv.app (op ⦋0⦌) (nerveEquiv.symm (s, t)) i) =
      pairFamily s t i :=
  rfl

variable {c : nerve (Join (DeltaN.{1} 1)ᵒᵖ (Fin 1)) ⟶ nerve TypeProd} {A N N' T : SSet.{0}}
  {p : A ⟶ NDelta.{0} 1} {r : N ⟶ A} {l : N' ⟶ A} {P : pullback r l ⟶ T}

/-- **The functor that exhibits the trace of the subsets of a monoid takes two subsets to the
classes of their products.** -/
theorem exists_products
    (h : IsConeFunctor (c ≫ PowerSets.map) p r l P)
    (hc : IsHochschildTrace TypeProd.proj (monoidAlgebra M) c) :
    ∃ (j : nerve (Set M × Set M) ⟶ (fibre (barToBase p r l) (nerveEquiv.symm point) : SSet.{0}))
      (e : T ⟶ nerve (Set (Classes M))), IsEquivalence j ∧ IsEquivalence e ∧ ∀ s t : Set M,
        nerveEquiv ((j ≫ (fibre _ _).ι ≫ P ≫ e).app (op ⦋0⦌) (nerveEquiv.symm (s, t))) =
          {c | ∃ a ∈ s, ∃ b ∈ t, Quot.mk _ (a * b) = c} := by
  obtain ⟨e, he, h⟩ := h.exists_leg_of_areNaturallyEquivalent
    (((isHochschildTrace_cone M).areNaturallyEquivalent hc).comp_right _)
  obtain ⟨j, hj, h⟩ := h (nerveEquiv.symm point) (barLegEdge point)
  let π := piSSetProj (X := fun _ : Fin 1 ↦ nerve (Set (Classes M))) 0
  have : IsIso π := isIso_piSSetProj _
  have : Quasicategory (piSSet fun _ : Fin 1 ↦ nerve (Set (Classes M))) := he.2.1
  have : Quasicategory (piSSet fun i : Fin (pairs M).card ↦ nerve (Set ((pairs M).mem i))) := hj.1
  refine ⟨(pairsIso M).inv ≫ j, e ≫ π, (isEquivalence_of_isIso (pairsIso M).inv).comp hj,
    he.comp (isEquivalence_of_isIso π), fun s t ↦ ?_⟩
  have h₁ := eq_of_areNaturallyEquivalent_nerve (J := Set (Classes M)) (fun _ _ i ↦
    le_antisymm (leOfHom i.hom) (leOfHom i.inv)) ((h.comp_left (pairsIso M).inv).comp_right π)
  refine (congrArg (fun φ ↦
    PowerSets.elements (φ.app (op ⦋0⦌) (nerveEquiv.symm (s, t)))) h₁).trans ?_
  exact (elements_barLeg ((pairsIso M).inv.app (op ⦋0⦌) (nerveEquiv.symm (s, t)))).trans
    ((congrArg (PowerSets.image (leg M ((DeltaN.changeUniverse.{1, 0} 1).obj point)) (0 : Fin 1))
      (funext fun i ↦ elements_pairsIso_inv s t i.1)).trans (image_leg s t))

end InfinityCat.MonoidTrace
