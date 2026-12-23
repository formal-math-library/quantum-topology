import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.CompanionPair
import Canon.Lemmas.Links2.Proofs.DoubleCategory.Calculus

/-!
# Pairs of companions of the proofs and companions in a double category

The proofs compose edges only up to isomorphism, in a calculus of squares.  When composites are
unique the calculus is a double category, where two vertical arrows with composite the identity and
companions of both of them are a pair of companions of the proofs.  Conversely, a pair of the proofs
comes from companions exactly if its squares give identity squares, below each other and side by
side.

## Main results

* `Published2.Links.DoubleCategory.companionPair`
* `Published2.Links.DoubleCategory.companionPair_iff`
-/

universe u

open CategoryTheory HigherCat.PointedMorita HigherCat.PointedMorita.SquareData

namespace Published2.Links.DoubleCategory

open Strictification

/-- In the double category of a calculus of squares with unique composites, companions of two
vertical arrows whose composite is the identity form a pair of companions of the proofs.  The
proofs ask for less: below each other their squares give the identity square only up to an
isomorphism, and nothing is asked of the two squares side by side. -/
theorem companionPair {C : SquareCalculus.{u}} (hC : HasUniqueComposites C)
    {x y : Chain C.toSquareData 0} {f : x ⟶ y} {g : y ⟶ x} (h : f ≫ g = 𝟙 x)
    (c : (doubleCategory hC).Companion f) (c' : (doubleCategory hC).Companion g) :
    C.CompanionPair x.val y.val f.val g.val c.hom.1 c'.hom.1 c.counit.1 c.unit.1 c'.counit.1
      c'.unit.1 where
  src_f := f.src_val
  tgt_f := f.tgt_val
  src_g := g.src_val
  tgt_g := g.tgt_val
  comp_eq _ := congrArg Chain.Hom.val h
  src_p := c.counit.2.1
  tgt_p := c.counit.2.2
  p₀ := congrArg Chain.Hom.val c.left_counit
  p₁ := congrArg Chain.Hom.val c.right_counit
  src_p' := c.unit.2.1
  tgt_p' := c.unit.2.2
  p'₀ := congrArg Chain.Hom.val c.left_unit
  p'₁ := congrArg Chain.Hom.val c.right_unit
  src_q := c'.counit.2.1
  tgt_q := c'.counit.2.2
  q₀ := congrArg Chain.Hom.val c'.left_counit
  q₁ := congrArg Chain.Hom.val c'.right_counit
  src_q' := c'.unit.2.1
  tgt_q' := c'.unit.2.2
  q'₀ := congrArg Chain.Hom.val c'.left_unit
  q'₁ := congrArg Chain.Hom.val c'.right_unit
  paste_p _ := ⟨C.one (C.src (C.degM 1 f.val)), C.tgt_one _, (isOne_one _).isIso,
    (congrArg Subtype.val c.unit_counit).trans (C.one_comp' _).symm⟩
  paste_q _ := ⟨C.one (C.tgt (C.degM 1 g.val)), (C.src_one _).symm, (isOne_one _).isIso,
    (congrArg Subtype.val c'.unit_counit).trans (C.comp_one' _).symm⟩

/-- An edge and two squares are a companion of the arrow `f` in the double category of a calculus of
squares exactly if their sides are as they must be and the squares give the identity square of `f`
below each other and the identity square of the edge side by side. -/
theorem exists_companion_iff {C : SquareCalculus.{u}} (hC : HasUniqueComposites C)
    {x y : Chain C.toSquareData 0} {f : x ⟶ y} {h₁ : C.Ob 1} {p p' : C.Mor 1} :
    (∃ c : (doubleCategory hC).Companion f, c.hom.1 = h₁ ∧ c.counit.1 = p ∧ c.unit.1 = p') ↔
      (C.src p = h₁ ∧ C.tgt p = C.deg 1 y.val ∧ C.resM (vtx ![0]) p = f.val ∧
          C.resM (vtx ![1]) p = C.one y.val) ∧
        (C.src p' = C.deg 1 x.val ∧ C.tgt p' = h₁ ∧ C.resM (vtx ![0]) p' = C.one x.val ∧
          C.resM (vtx ![1]) p' = f.val) ∧
        (∃ h, C.comp p' p h = C.degM 1 f.val) ∧ sqComp p' p = C.one h₁ := by
  have side {M : Edge x y} (φ : Square M (Edge.unit y)) (ψ : Square (Edge.unit x) M)
      (h : φ.left = ψ.right) : (Square.vcomp (.ofEq (Edge.comp_unit hC M).symm)
        (Square.vcomp (Square.hcomp hC φ ψ h) (.ofEq (Edge.unit_comp hC M)))).1 = sqComp ψ.1 φ.1 :=
    (Square.ofEq_vcomp _ _).trans (Square.vcomp_ofEq _ _)
  constructor
  · rintro ⟨c, rfl, rfl, rfl⟩
    exact ⟨⟨c.counit.2.1, c.counit.2.2, congrArg Chain.Hom.val c.left_counit,
        congrArg Chain.Hom.val c.right_counit⟩,
      ⟨c.unit.2.1, c.unit.2.2, congrArg Chain.Hom.val c.left_unit,
        congrArg Chain.Hom.val c.right_unit⟩,
      ⟨_, congrArg Subtype.val c.unit_counit⟩,
      (side _ _ (c.left_counit.trans c.right_unit.symm)).symm.trans
        (congrArg Subtype.val c.counit_unit)⟩
  · rintro ⟨⟨hp, hp', hp₀, hp₁⟩, ⟨hu, hu', hu₀, hu₁⟩, ⟨_, hv⟩, hh⟩
    let M : Edge x y := ⟨h₁, by rw [← hu', ← C.tgt_resM, hu₀, C.tgt_one],
      by rw [← hp, ← C.src_resM, hp₁, C.src_one]⟩
    let φ : Square M (Edge.unit y) := ⟨p, hp, hp'⟩
    let ψ : Square (Edge.unit x) M := ⟨p', hu, hu'⟩
    exact ⟨{ hom := M
             unit := ψ
             counit := φ
             left_unit := Chain.hom_ext hu₀
             right_unit := Chain.hom_ext hu₁
             left_counit := Chain.hom_ext hp₀
             right_counit := Chain.hom_ext hp₁
             unit_counit := Subtype.ext hv
             counit_unit := Subtype.ext
              ((side φ ψ (Chain.hom_ext (hp₀.trans hu₁.symm))).trans hh) }, rfl, rfl, rfl⟩

/-- **Pairs of companions.** Companions of two vertical arrows whose composite is the identity are
the pairs of companions of the proofs that satisfy four more equations: the squares of each of the
companions give the identity square of its arrow below each other, where the proofs allow an
isomorphism, and the identity square of its edge side by side, where the proofs ask nothing. -/
theorem companionPair_iff {C : SquareCalculus.{u}} (hC : HasUniqueComposites C)
    {x y : Chain C.toSquareData 0} {f : x ⟶ y} {g : y ⟶ x} {h₁ h₂ : C.Ob 1}
    {p p' q q' : C.Mor 1} :
    (f ≫ g = 𝟙 x ∧
        (∃ c : (doubleCategory hC).Companion f, c.hom.1 = h₁ ∧ c.counit.1 = p ∧ c.unit.1 = p') ∧
        ∃ c : (doubleCategory hC).Companion g, c.hom.1 = h₂ ∧ c.counit.1 = q ∧ c.unit.1 = q') ↔
      C.CompanionPair x.val y.val f.val g.val h₁ h₂ p p' q q' ∧
        ((∃ h, C.comp p' p h = C.degM 1 f.val) ∧ sqComp p' p = C.one h₁) ∧
        (∃ h, C.comp q' q h = C.degM 1 g.val) ∧ sqComp q' q = C.one h₂ := by
  constructor
  · rintro ⟨h, hc, hc'⟩
    have h1 := ((exists_companion_iff hC).1 hc).2.2
    have h2 := ((exists_companion_iff hC).1 hc').2.2
    obtain ⟨c, rfl, rfl, rfl⟩ := hc
    obtain ⟨c', rfl, rfl, rfl⟩ := hc'
    exact ⟨companionPair hC h c c', h1, h2⟩
  · rintro ⟨D, h1, h2⟩
    exact ⟨Chain.hom_ext (D.comp_eq _), (exists_companion_iff hC).2
        ⟨⟨D.src_p, D.tgt_p, D.p₀, D.p₁⟩, ⟨D.src_p', D.tgt_p', D.p'₀, D.p'₁⟩, h1⟩,
      (exists_companion_iff hC).2
        ⟨⟨D.src_q, D.tgt_q, D.q₀, D.q₁⟩, ⟨D.src_q', D.tgt_q', D.q'₀, D.q'₁⟩, h2⟩⟩

end Published2.Links.DoubleCategory
