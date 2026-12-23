/-
Sweeps and diagrams in slices draw the same coloured tangles.
-/
import Canon.Lemmas.CGP.Sweep.Flat
import Canon.Lemmas.FoamCategories.Webster.TangleColours
import Canon.Lemmas.FoamCategories.Webster.TangleDrawing

/-!
# Sweeps of ribbon diagrams

A sweep `RibbonDiagramB.Sweep` and a diagram in slices `FoamCat.Webster.Diagram` both list the
crossings, cups and caps of a coloured tangle from below to above.  A sweep also lists curls, and
its cups and caps are directed in one way only.

## Main results

* `Published2.Links.RibbonGraph.exists_sweep_iff`: they draw the same tangles.
-/

open CategoryTheory MonoidalCategory RibbonDiagramB
open FoamCat.Webster (rowObj rowList graphRow structHom structHom_loop)

universe v u w

namespace Published2.Links.RibbonGraph

variable {C : Type u}

/-- The flat row of a list and the row in list form differ by the empty row at the end. -/
def flatRowIso : (L : List (C × Bool)) → (flatRow L ≅ listRow L)
  | [] => Iso.refl _
  | [x] => ρ_ (FreeMonoidalCategory.of x)
  | x :: y :: L => whiskerLeftIso (FreeMonoidalCategory.of x) (flatRowIso (y :: L))

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- A diagram without coupons between two flat rows is isotopic to the diagram of a sweep. -/
theorem exists_sweep_isotopic {L L' : List (C × Bool)}
    (D : RibbonDiagramB C (flatRow L) (flatRow L')) (hD : LinkPicture.NoCoupon D) :
    ∃ S : Sweep C L L', IsotopicB D S.diagram := by
  have h (K : List (C × Bool)) : lettersOnto (flatRow K) [] = K := by
    rw [lettersOnto_eq, letters_flatRow, List.append_nil]
  obtain ⟨S, -, hS⟩ := exists_sweep_realizes D hD [] 0
  obtain ⟨a, b, ha, hb, hm⟩ := hS.cast (h L) (h L')
  have ha' : a = (ρ_ (Row.flat L)).inv := Row.IsStruct.eq ha (Row.IsStruct.rightUnitor_inv _)
  have hb' : b = (ρ_ (Row.flat L')).hom := Row.IsStruct.eq hb (Row.IsStruct.rightUnitor_hom _)
  subst ha' hb'
  exact ⟨S.cast (h L) (h L'), Row.isotopic ((eq_rightUnitor_conj (Row.mk D)).trans hm.symm)⟩

/-- A ribbon tangle is a diagram without coupons. -/
theorem noCoupon_iff_isTangle {X Y : FreeMonoidalCategory (C × Bool)} (D : RibbonDiagramB C X Y) :
    LinkPicture.NoCoupon D ↔ D.IsTangle := by
  induction D with
  | comp f g ihf ihg => exact and_congr ihf ihg
  | tensor f g ihf ihg => exact and_congr ihf ihg
  | _ => exact Iff.rfl

/-- The flat row of a list, as an object of the category of ribbon graphs. -/
abbrev flatObj (L : List (C × Bool)) : GraphCat C := flatRow L

/-- A ribbon graph between two rows in list form, read between the flat rows. -/
def flatClass {L L' : List (C × Bool)} (f : graphRow L ⟶ graphRow L') : flatObj L ⟶ flatObj L' :=
  structHom (X := flatObj L) (Y := graphRow L) (flatRowIso L).hom ≫ f ≫
    structHom (X := graphRow L') (Y := flatObj L') (flatRowIso L').inv

/-- A graph between two rows is determined by its reading between the flat rows. -/
theorem eq_of_flatClass {L L' : List (C × Bool)} (f : graphRow L ⟶ graphRow L') :
    f = structHom (X := graphRow L) (Y := flatObj L) (flatRowIso L).inv ≫ flatClass f ≫
      structHom (X := flatObj L') (Y := graphRow L') (flatRowIso L').hom := by
  have h₁ := structHom_loop (X := graphRow L) (Y := flatObj L) (flatRowIso L).inv (flatRowIso L).hom
  have h₂ := structHom_loop (X := graphRow L') (Y := flatObj L') (flatRowIso L').inv
    (flatRowIso L').hom
  rw [flatClass, Category.assoc, Category.assoc, h₂, Category.comp_id, ← Category.assoc, h₁,
    Category.id_comp]

variable {P : Type w} {obj : P → C} {n m : ℕ} {r : Fin n → P × Bool} {s : Fin m → P × Bool}

/-- **Sweeps and diagrams in slices draw the same tangles**: a class of ribbon graphs between two
rows is drawn by a sweep between the lists of their ends exactly when it is drawn by a diagram in
slices between the rows. Every object is the object of exactly one colour. -/
theorem exists_sweep_iff (hobj : Function.Bijective obj) (f : rowObj obj r ⟶ rowObj obj s) :
    (∃ S : Sweep C (rowList obj r) (rowList obj s), GraphCat.homMk S.diagram = flatClass f) ↔
      ∃ T : FoamCat.Webster.Diagram r s, T.tangleClass obj = f := by
  constructor
  · rintro ⟨S, hS⟩
    have hf : GraphCat.tangles C f := by
      rw [eq_of_flatClass f, ← hS]
      exact GraphCat.tangles_comp (GraphCat.tangles_rebracket _) (GraphCat.tangles_comp
        ⟨_, (noCoupon_iff_isTangle _).1 S.noCoupon_diagram, rfl⟩ (GraphCat.tangles_rebracket _))
    exact FoamCat.Webster.Diagram.exists_draws hobj ⟨f, hf⟩
  · rintro ⟨T, rfl⟩
    have hf := (T.recoloursTo_tangleClass (obj := obj) (g := id)).tangles
    obtain ⟨D, hD, hDf⟩ : GraphCat.tangles C (flatClass (T.tangleClass obj)) :=
      GraphCat.tangles_comp (GraphCat.tangles_rebracket _) (GraphCat.tangles_comp hf
        (GraphCat.tangles_rebracket _))
    obtain ⟨S, hS⟩ := exists_sweep_isotopic D ((noCoupon_iff_isTangle D).2 hD)
    exact ⟨S, (GraphCat.Hom.sound hS).symm.trans hDf⟩

end Published2.Links.RibbonGraph
