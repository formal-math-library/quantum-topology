/-
The circle pseudomonoid through isotopies and through reflections.
-/
import Canon.Bordism.BordismBicatCells
import Canon.Lemmas.Bordism.CircleCellsExist
import Canon.Lemmas.FurtherTheory.CircleCellsIsotopy
import Canon.Lemmas.FurtherNotions.CircleIsotopy.Unique
import Canon.FurtherNotions.CirclePseudomonoid

/-!
# The circle pseudomonoid through isotopies and through reflections

The associator and the unitors of the circle pseudomonoid are induced by isotopies of the plane
(`FurtherNotions.IsCirclePseudomonoid`).  The isotopies commute with the mirror in the real axis, so
these classes commute with the reflections of the surfaces, and they are the only ones that do.

## Main results

* `FurtherNotions.isCirclePseudomonoid_iff_isCircleCells`: the isotopies and the reflections give the
  same pseudomonoids.
* `FurtherNotions.IsCirclePseudomonoid.IsAssociator.unique`,
  `FurtherNotions.IsCirclePseudomonoid.IsLeftUnitor.unique`,
  `FurtherNotions.IsCirclePseudomonoid.IsRightUnitor.unique`: a pair of pants and a disc with standard
  models have one associator, one left unitor and one right unitor.
-/

open scoped Manifold ContDiff ComplexConjugate
open CategoryTheory Bicategory Set
open BordismB FurtherTheory.AxisIsotopy

noncomputable section

namespace FurtherNotions

namespace IsCirclePseudomonoid

variable {W : BordismB (circle.sum circle) circle}
  {D : BordismB (ClosedOrientedManifold.empty 1) circle} {ι : W.carrier → ℂ} {κ : D.carrier → ℂ}
  {σ : W.carrier → W.carrier} {δ : D.carrier → D.carrier}

/-- The inclusion of the unit circle in the plane. -/
abbrev unitCircle : circle.carrier → ℂ :=
  fun x : Circle => (x : ℂ)

/-- A model of a pair of pants between circles is standard. -/
theorem isStandardPants_of_isPantsModel (h : IsPantsModel W ι) : IsStandardPants W ι := by
  obtain ⟨-, -, W₀, ι₀, h, hW, hι⟩ := h
  obtain rfl := eq_of_heq hW
  obtain rfl := eq_of_heq hι
  exact h

/-- A model of a disc over the circle is standard. -/
theorem isStandardDisc_of_isDiscModel (h : IsDiscModel D κ) : IsStandardDisc D κ := by
  obtain ⟨-, -, D₀, κ₀, h, hD, hκ⟩ := h
  obtain rfl := eq_of_heq hD
  obtain rfl := eq_of_heq hκ
  exact h

/-- An associator is a class which commutes with the reflections. -/
theorem isAssociator_iff (hW : IsStandardPants W ι) (hσ : ∀ p, ι (σ p) = conj (ι p))
    (α : TwoBordism.Class ((W.sum (tube circle)).glue W)
      ((rebracket circle).glue (((tube circle).sum W).glue W))) :
    IsAssociator unitCircle ι α ↔ TwoBordism.Class.IsAssociatorClass α σ (glueInl _ _)
      (glueInr _ _) Sum.inl (Sum.inr : (tube circle).carrier → _) (glueInl _ _) (glueInr _ _)
      (glueInl _ _) (glueInr _ _) (Sum.inl : (tube circle).carrier → _) Sum.inr := by
  have hX := isGluing_glue (W.sum (tube circle)) W
  have hY := isGluing_glue ((tube circle).sum W) W
  have hZ := isGluing_glue (rebracket circle) (((tube circle).sum W).glue W)
  have hC := isProduct_cylinderChart circle
  have hA := isProduct_ofDiffeoChart (M := (circle.sum circle).sum circle)
    (N := circle.sum (circle.sum circle))
    (Oriented.CobBicat.Tight.sumAssoc circle circle circle).1
    (Oriented.CobBicat.Tight.sumAssoc circle circle circle).2
  have h₀ : (holes 0 : ℂ) = -1 / 4 := show ((-1 / 4 : ℝ) : ℂ) = -1 / 4 by norm_num
  have h₁ : (holes 1 : ℂ) = 11 / 48 := show ((11 / 48 : ℝ) : ℂ) = 11 / 48 by norm_num
  have h₂ : (holes 2 : ℂ) = 13 / 48 := show ((13 / 48 : ℝ) : ℂ) = 13 / 48 by norm_num
  revert α
  refine iff_of_unique (fun b => ?_) ?_ fun _ _ =>
    CircleIsotopy.associatorClass_unique hW hσ ⟨id, _, HEq.rfl, hC⟩ ⟨_, _, HEq.rfl, hA⟩ hX hY hZ
  · rintro ⟨r, s, p, q, ⟨p₁, p₂, p₃⟩, ⟨q₁, q₂, q₃⟩, hs, hp, hq, Φ, Ψ, ψ, -, -, -, -, hΦ, hb, hψ⟩
    refine isAssociatorClass (G := fun z => Φ (1, z)) (ιC := roundRing unitCircle r) (gA := s) hσ
      hC hA hX hY hZ (fun u x => rfl) hp.1 p₁ p₂ p₃ hq.1 q₁ q₂ q₃ (fun u x => ?_) (hΦ 1) hb hψ
    rcases x with (x | x) | x
    · exact (hs u x).1.trans (congrArg (· + _) h₀.symm)
    · exact (hs u x).2.1.trans (congrArg (· + _) h₁.symm)
    · exact (hs u x).2.2.trans (congrArg (· + _) h₂.symm)
  · obtain ⟨o, p, q, ⟨r, hr⟩, hp, hpl, hq, hql, ⟨s, hs⟩, Φ, Ψ, b, ψ, h⟩ :=
      exists_associator hW hC hA hX hY hZ
    obtain rfl : o = roundRing unitCircle r := funext fun y => hr y.1 y.2
    exact ⟨b, r, s, p, q, hpl, hql, fun u x =>
      ⟨(hs u (Sum.inl (Sum.inl x))).trans (congrArg (· + _) h₀),
      (hs u (Sum.inl (Sum.inr x))).trans (congrArg (· + _) h₁),
      (hs u (Sum.inr x)).trans (congrArg (· + _) h₂)⟩, hp, hq, Φ, Ψ, ψ, h⟩

/-- A left unitor is a class which commutes with the reflections. -/
theorem isLeftUnitor_iff (hW : IsStandardPants W ι) (hD : IsStandardDisc D κ)
    (hσ : ∀ p, ι (σ p) = conj (ι p)) (hδ : ∀ p, κ (δ p) = conj (κ p))
    (l : TwoBordism.Class ((D.sum (tube circle)).glue W) (dropLeft circle)) :
    IsLeftUnitor unitCircle ι κ l ↔ TwoBordism.Class.IsUnitorClass l σ δ (glueInl _ _)
      (glueInr _ _) Sum.inl (Sum.inr : (tube circle).carrier → _) := by
  have hX := isGluing_glue (D.sum (tube circle)) W
  have hC := isProduct_cylinderChart circle
  have hL := isProduct_ofDiffeoChart (M := (ClosedOrientedManifold.empty 1).sum circle)
    (N := circle) (Oriented.CobBicat.Tight.emptySum circle).1
    (Oriented.CobBicat.Tight.emptySum circle).2
  revert l
  refine iff_of_unique (fun b => ?_) ?_ fun _ _ =>
    CircleIsotopy.leftUnitorClass_unique hW hD hσ hδ ⟨id, _, HEq.rfl, hC⟩ ⟨_, _, HEq.rfl, hL⟩ hX
  · rintro ⟨r, s, p, q, ⟨p₁, p₂, p₃⟩, hs, hp, hq, Φ, Ψ, ψ, -, -, -, -, hΦ, hb, hψ⟩
    refine isLeftUnitorClass (G := fun z => Φ (1, z)) (ιC := roundRing unitCircle r) (gL := s) hσ
      hδ hC hL hX (fun u x => rfl) hp.1 p₁ p₂ p₃ hq.1 (fun u x => ?_) (hΦ 1) hb hψ
    rcases x with x | x
    · exact isEmptyElim x
    · exact hs u x
  · obtain ⟨o, p, q, ⟨r, hr⟩, hp, hpl, hq, ⟨s, hs⟩, Φ, Ψ, b, ψ, h⟩ :=
      exists_leftUnitor hW hD hC hL hX
    obtain rfl : o = roundRing unitCircle r := funext fun y => hr y.1 y.2
    exact ⟨b, r, s, p, q, hpl, fun u x => hs u (Sum.inr x), hp, hq, Φ, Ψ, ψ, h⟩

/-- A right unitor is a class which commutes with the reflections. -/
theorem isRightUnitor_iff (hW : IsStandardPants W ι) (hD : IsStandardDisc D κ)
    (hσ : ∀ p, ι (σ p) = conj (ι p)) (hδ : ∀ p, κ (δ p) = conj (κ p))
    (l : TwoBordism.Class (((tube circle).sum D).glue W) (dropRight circle)) :
    IsRightUnitor unitCircle ι κ l ↔ TwoBordism.Class.IsUnitorClass l σ δ (glueInl _ _)
      (glueInr _ _) Sum.inr (Sum.inl : (tube circle).carrier → _) := by
  have hX := isGluing_glue ((tube circle).sum D) W
  have hC := isProduct_cylinderChart circle
  have hL := isProduct_ofDiffeoChart (M := circle.sum (ClosedOrientedManifold.empty 1))
    (N := circle) (Oriented.CobBicat.Tight.sumEmpty circle).1
    (Oriented.CobBicat.Tight.sumEmpty circle).2
  revert l
  refine iff_of_unique (fun b => ?_) ?_ fun _ _ =>
    CircleIsotopy.rightUnitorClass_unique hW hD hσ hδ ⟨id, _, HEq.rfl, hC⟩ ⟨_, _, HEq.rfl, hL⟩ hX
  · rintro ⟨r, s, p, q, ⟨p₁, p₂, p₃⟩, hs, hp, hq, Φ, Ψ, ψ, -, -, -, -, hΦ, hb, hψ⟩
    refine isRightUnitorClass (G := fun z => Φ (1, z)) (ιC := roundRing unitCircle r) (gR := s) hσ
      hδ hC hL hX (fun u x => rfl) hp.1 p₁ p₂ p₃ hq.1 (fun u x => ?_) (hΦ 1) hb hψ
    rcases x with x | x
    · exact hs u x
    · exact isEmptyElim x
  · obtain ⟨o, p, q, ⟨r, hr⟩, hp, hpl, hq, ⟨s, hs⟩, Φ, Ψ, b, ψ, h⟩ :=
      exists_rightUnitor hW hD hC hL hX
    obtain rfl : o = roundRing unitCircle r := funext fun y => hr y.1 y.2
    exact ⟨b, r, s, p, q, hpl, fun u x => hs u (Sum.inl x), hp, hq, Φ, Ψ, ψ, h⟩

/-- The braiding does not depend on the product structure of the cylinders which exchange the two
circles. -/
theorem isBraiding_iff (β : TwoBordism.Class W ((exchange circle).glue W)) :
    IsBraiding ι β ↔ (BordismBicat.monoidalCells 1).IsCircleBraiding W ι β := by
  have hB := isProduct_ofDiffeoChart (M := circle.sum circle) (N := circle.sum circle)
    (Oriented.CobBicat.Tight.sumComm circle circle).1
    (Oriented.CobBicat.Tight.sumComm circle circle).2
  constructor
  · rintro ⟨ψ, hψ, h⟩
    exact ⟨_, _, ψ, hB, hψ, h⟩
  · rintro ⟨f, c, ψ, hc, hψ, h⟩
    obtain rfl := hc.chart_eq hB
    obtain rfl := hc.map_eq hB
    exact ⟨ψ, hψ, h⟩

/-- A pair of pants with a standard model has one associator. -/
theorem IsAssociator.unique (hW : IsStandardPants W ι) {α β} (h : IsAssociator unitCircle ι α)
    (h' : IsAssociator unitCircle ι β) : α = β := by
  obtain ⟨σ, hσ⟩ := hW.isAxialModel.exists_reflection
  exact CircleIsotopy.associatorClass_unique hW hσ
    ⟨_, _, HEq.rfl, isProduct_cylinderChart circle⟩
    (Oriented.CobBicat.isProductOver_companion
      (Oriented.CobBicat.Tight.sumAssoc circle circle circle))
    (isGluing_glue (W.sum (tube circle)) W) (isGluing_glue ((tube circle).sum W) W)
    (isGluing_glue _ _) ((isAssociator_iff hW hσ _).1 h) ((isAssociator_iff hW hσ _).1 h')

/-- A pair of pants and a disc with standard models have one left unitor. -/
theorem IsLeftUnitor.unique (hW : IsStandardPants W ι) (hD : IsStandardDisc D κ) {l l'}
    (h : IsLeftUnitor unitCircle ι κ l) (h' : IsLeftUnitor unitCircle ι κ l') : l = l' := by
  obtain ⟨σ, hσ⟩ := hW.isAxialModel.exists_reflection
  obtain ⟨δ, hδ⟩ := (hD.isAxialModel (fun _ => 0) (fun _ => 1) 1).exists_reflection
  exact CircleIsotopy.leftUnitorClass_unique hW hD hσ hδ
    ⟨_, _, HEq.rfl, isProduct_cylinderChart circle⟩
    (Oriented.CobBicat.isProductOver_companion (Oriented.CobBicat.Tight.emptySum circle))
    (isGluing_glue (D.sum (tube circle)) W) ((isLeftUnitor_iff hW hD hσ hδ _).1 h)
    ((isLeftUnitor_iff hW hD hσ hδ _).1 h')

/-- A pair of pants and a disc with standard models have one right unitor. -/
theorem IsRightUnitor.unique (hW : IsStandardPants W ι) (hD : IsStandardDisc D κ) {l l'}
    (h : IsRightUnitor unitCircle ι κ l) (h' : IsRightUnitor unitCircle ι κ l') : l = l' := by
  obtain ⟨σ, hσ⟩ := hW.isAxialModel.exists_reflection
  obtain ⟨δ, hδ⟩ := (hD.isAxialModel (fun _ => 0) (fun _ => 1) 1).exists_reflection
  exact CircleIsotopy.rightUnitorClass_unique hW hD hσ hδ
    ⟨_, _, HEq.rfl, isProduct_cylinderChart circle⟩
    (Oriented.CobBicat.isProductOver_companion (Oriented.CobBicat.Tight.sumEmpty circle))
    (isGluing_glue ((tube circle).sum D) W) ((isRightUnitor_iff hW hD hσ hδ _).1 h)
    ((isRightUnitor_iff hW hD hσ hδ _).1 h')

end IsCirclePseudomonoid

open IsCirclePseudomonoid in
/-- **The two descriptions of the circle pseudomonoid agree**: the classes which are induced by
isotopies of the plane are the classes which commute with the reflections of the surfaces. -/
theorem isCirclePseudomonoid_iff_isCircleCells {P : BalancedPseudomonoid (BordismBicat 1)} :
    IsCirclePseudomonoid P ↔ P.carrier = circle ∧
      ∃ (ι : P.mul.carrier → ℂ) (κ : P.one.carrier → ℂ),
        (BordismBicat.monoidalCells 1).IsCircleCells P.mul ι κ P.assoc.hom P.leftUnit.hom
          P.rightUnit.hom P.braid.hom P.twist.hom := by
  obtain ⟨⟨A, m, u, α, l, r, pe, tr⟩, β, θ, hx, hy, hb, ht⟩ := P
  constructor
  · rintro ⟨e, ι, κ, ⟨hA, he⟩, hm, hu, a, b, c, d, t⟩
    obtain rfl : A = circle := hA
    obtain rfl : e = unitCircle := eq_of_heq he
    have hW : IsStandardPants m ι := isStandardPants_of_isPantsModel hm
    have hD : IsStandardDisc u κ := isStandardDisc_of_isDiscModel hu
    obtain ⟨σ, hσ⟩ := hW.isAxialModel.exists_reflection
    obtain ⟨δ, hδ⟩ := (hD.isAxialModel (fun _ => 0) (fun _ => 1) 1).exists_reflection
    exact ⟨rfl, ι, κ, hm, hu, σ, δ, hσ, hδ, (isAssociator_iff hW hσ _).1 a,
      (isLeftUnitor_iff hW hD hσ hδ _).1 b, (isRightUnitor_iff hW hD hσ hδ _).1 c,
      (isBraiding_iff _).1 d, t⟩
  · intro h
    obtain rfl : A = circle := h.1
    obtain ⟨-, ι, κ, hm, hu, σ, δ, hσ, hδ, a, b, c, d, t⟩ := h
    have hW : IsStandardPants m ι := isStandardPants_of_isPantsModel hm
    have hD : IsStandardDisc u κ := isStandardDisc_of_isDiscModel hu
    exact ⟨unitCircle, ι, κ, ⟨rfl, HEq.rfl⟩, hm, hu, (isAssociator_iff hW hσ _).2 a,
      (isLeftUnitor_iff hW hD hσ hδ _).2 b, (isRightUnitor_iff hW hD hσ hδ _).2 c,
      (isBraiding_iff _).2 d, t⟩

end FurtherNotions
