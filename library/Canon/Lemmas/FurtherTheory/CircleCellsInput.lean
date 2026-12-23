/-
Inputs of the circle over given surfaces, and circle pseudomonoids up to isomorphism.
-/
import Canon.Lemmas.Bordism.CircleCellsExist
import Canon.Lemmas.BordismPresentation.Model.CircleCellsUnique
import Canon.Lemmas.BordismPresentation.Model.StandardParts

/-!
# The circle over given pairs of pants and discs

* `FurtherTheory.CircleCellsInput.exists_isCircleInput_of_circleCells`: cells of the circle are
  part of an input of the circle.
* `FurtherTheory.CircleCellsInput.exists_isCirclePseudomonoid_of_models`: every pair of pants and
  disc with standard models carry a circle pseudomonoid, equations included.
* `FurtherTheory.CircleCellsInput.exists_isCirclePseudomonoid_of_equiv`: every bordism equivalent
  to the pair of pants and every one equivalent to the disc are isomorphic, by classes of mapping
  cylinders, to the multiplication and the unit of a circle pseudomonoid.
-/

open CategoryTheory Bicategory BordismB BordismB.TwoBordism BordismPresentation
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.CircleCellsInput

open Model (circleObj BuildInput exists_isCofoldMap_of_reverse)

/-- Cells of the circle are part of an input of the circle: the folds and the cofolds of the two
surfaces exist. -/
theorem exists_isCircleInput_of_circleCells
    {m : (BordismBicat 1).monoidal.tensorObj circleObj circleObj ⟶ circleObj}
    {u : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ circleObj}
    {α : (BordismBicat 1).monoidal.tensorHom m (𝟙 circleObj) ≫ m ≅
      (BordismBicat 1).monoidal.assocApp circleObj circleObj circleObj ≫
        (BordismBicat 1).monoidal.tensorHom (𝟙 circleObj) m ≫ m}
    {l : (BordismBicat 1).monoidal.tensorHom u (𝟙 circleObj) ≫ m ≅
      (BordismBicat 1).monoidal.tensorUnit.lApp circleObj}
    {r : (BordismBicat 1).monoidal.tensorHom (𝟙 circleObj) u ≫ m ≅
      (BordismBicat 1).monoidal.tensorUnit.rApp circleObj}
    {β : m ≅ (BordismBicat 1).symmetric.braiding.bApp circleObj circleObj ≫ m}
    {θ : 𝟙 circleObj ≅ 𝟙 circleObj}
    (h : ∃ ι κ, (BordismBicat.monoidalCells 1).IsCircleCells m ι κ α.hom l.hom r.hom β.hom θ.hom) :
    ∃ η ε ν μ, (⟨m, u, α, l, r, β, θ, η, ε, ν, μ⟩ : BuildInput).IsCircleInput := by
  have : Nonempty ((circle.sum circle).carrier ⊕ circle.carrier) := ⟨Sum.inr (1 : Circle)⟩
  have : Nonempty (circle.carrier ⊕ (circle.sum circle).carrier) := ⟨Sum.inl (1 : Circle)⟩
  have : Nonempty ((ClosedOrientedManifold.empty 1).carrier ⊕ circle.carrier) :=
    ⟨Sum.inr (1 : Circle)⟩
  have : Nonempty (circle.carrier ⊕ (ClosedOrientedManifold.empty 1).carrier) :=
    ⟨Sum.inl (1 : Circle)⟩
  let S : BordismB (circle.sum circle) circle := m
  let U : BordismB (ClosedOrientedManifold.empty 1) circle := u
  obtain ⟨A, a, ha⟩ := Fold.exists_isFoldMap S
  obtain ⟨B, b, hb⟩ := exists_isCofoldMap_of_reverse S (Fold.exists_isFoldMap _)
  obtain ⟨C, c, hc⟩ := Fold.exists_isFoldMap U
  obtain ⟨E, e, he⟩ := exists_isCofoldMap_of_reverse U (Fold.exists_isFoldMap _)
  exact ⟨Class.mk A, Class.mk B, Class.mk C, Class.mk E,
    ⟨h, ⟨A, a, rfl, ha⟩, ⟨B, b, rfl, hb⟩, ⟨C, c, rfl, hc⟩, E, e, rfl, he⟩⟩

/-- A 2-cell of the bordism bicategory whose class is that of a mapping cylinder is the class of
an invertible 2-cell. -/
theorem exists_iso_eq {a b : (BordismBicat 1).carrier} {f g : a ⟶ b} {η : f ⟶ g}
    (h : ∃ ψ, (η).IsMappingCylinder ψ) : ∃ e : f ≅ g, e.hom = η := by
  obtain ⟨ψ, hψ⟩ := h
  obtain ⟨P, -, hP⟩ := hψ.exists_eq_ofDiffeo
  exact ⟨Oriented.CobBicat.mapCyl P, hP.symm⟩

/-- **Every pair of pants and disc with standard models carry a circle pseudomonoid**, the
equations of a balanced pseudomonoid included. -/
theorem exists_isCirclePseudomonoid_of_models
    {m : (BordismBicat 1).monoidal.tensorObj circleObj circleObj ⟶ circleObj}
    {u : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ circleObj} {ι : m.carrier → ℂ}
    {κ : u.carrier → ℂ} (hm : IsPantsModel m ι) (hu : IsDiscModel u κ) :
    ∃ P : BalancedPseudomonoid (BordismBicat 1),
      (BordismBicat.monoidalCells 1).IsCirclePseudomonoid P ∧ P.carrier = circleObj ∧
        HEq P.mul m ∧ HEq P.one u := by
  obtain ⟨I, hI⟩ := Model.exists_isCircleInput
  obtain ⟨_, _, -, -, _, _, -, -, -, -, -, -, hθ⟩ := hI.circleCells
  obtain ⟨α, l, r, β, hc⟩ := BordismBicat.exists_isCircleCells hm hu (θ := I.twist.hom) hθ
  obtain ⟨-, -, σ, δ, hσ, hδ, hα, hl, hr, hβ, hθ'⟩ := hc
  obtain ⟨α', rfl⟩ := exists_iso_eq (let ⟨_, _, ⟨ψ, hψ, _⟩, _⟩ := hα; ⟨ψ, hψ⟩)
  obtain ⟨l', rfl⟩ := exists_iso_eq (let ⟨_, _, ⟨ψ, hψ, _⟩, _⟩ := hl; ⟨ψ, hψ⟩)
  obtain ⟨r', rfl⟩ := exists_iso_eq (let ⟨_, _, ⟨ψ, hψ, _⟩, _⟩ := hr; ⟨ψ, hψ⟩)
  obtain ⟨β', rfl⟩ := exists_iso_eq (let ⟨_, _, ψ, _, hψ, _⟩ := hβ; ⟨ψ, hψ⟩)
  obtain ⟨η, ε, ν, μ, hJ⟩ := exists_isCircleInput_of_circleCells (m := m) (u := u) (α := α')
    (l := l') (r := r') (β := β') (θ := I.twist)
    ⟨ι, κ, hm, hu, σ, δ, hσ, hδ, hα, hl, hr, hβ, hθ'⟩
  obtain ⟨P, hP, hc, hmul, hone, -⟩ :=
    hJ.exists_isCirclePseudomonoid hJ.pentagon hJ.triangle hJ.hexagon hJ.hexagon'
  exact ⟨P, hP, hc, hmul, hone⟩

/-- An equivalence of bordisms gives an invertible 2-cell whose class is that of a mapping
cylinder. -/
theorem exists_iso_of_equiv {a b : (BordismBicat 1).carrier} {f g : a ⟶ b}
    (h : BordismB.Equiv f g) :
    ∃ e : f ≅ g, ∃ ψ, (e.hom).IsMappingCylinder ψ := by
  obtain ⟨ψ, hψ, hin, hout⟩ := h
  let P : CollarDiffeo (M := a.as) (N := b.as) f g := ⟨ψ, hψ, hin, hout⟩
  exact ⟨Oriented.CobBicat.mapCyl P, _, Class.isMappingCylinder_ofDiffeo P⟩

/-- **Every bordism equivalent to the pair of pants represents the multiplication of a circle,
and every bordism equivalent to the disc its unit**: invertible 2-cells which are classes of
mapping cylinders take them to the multiplication and the unit of a circle pseudomonoid. -/
theorem exists_isCirclePseudomonoid_of_equiv
    {W : (BordismBicat 1).monoidal.tensorObj circleObj circleObj ⟶ circleObj}
    {D : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ circleObj}
    (hW : BordismB.Equiv (M := circle.sum circle) (N := circle) W planarPants)
    (hD : BordismB.Equiv (M := ClosedOrientedManifold.empty 1) (N := circle) D planarDisc) :
    ∃ P : BalancedPseudomonoid (BordismBicat 1),
      (BordismBicat.monoidalCells 1).IsCirclePseudomonoid P ∧ P.carrier = circleObj ∧
        ∃ (m : (BordismBicat 1).monoidal.tensorObj circleObj circleObj ⟶ circleObj)
          (u : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ circleObj) (e : W ≅ m) (d : D ≅ u),
          HEq P.mul m ∧ HEq P.one u ∧ (∃ ψ, e.hom.IsMappingCylinder ψ) ∧
            ∃ ψ, d.hom.IsMappingCylinder ψ := by
  let m : (BordismBicat 1).monoidal.tensorObj circleObj circleObj ⟶ circleObj := planarPants
  let u : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ circleObj := planarDisc
  obtain ⟨P, hP, hc, hm, hu⟩ := exists_isCirclePseudomonoid_of_models (m := m) (u := u)
    (ι := planarPantsVal) (κ := planarDiscVal)
    ⟨rfl, rfl, planarPants, planarPantsVal, ⟨⟨injective_planarPantsVal, contMDiff_planarPantsVal,
      contMDiffAt_of_planarPantsVal_comp, preserves_planarPantsVal⟩, range_planarPantsVal,
      planarPantsVal_inCollar_inl, planarPantsVal_inCollar_inr, planarPantsVal_outCollar⟩,
      HEq.rfl, HEq.rfl⟩
    ⟨rfl, rfl, planarDisc, planarDiscVal, ⟨⟨injective_planarDiscVal, contMDiff_planarDiscVal,
      contMDiffAt_of_planarDiscVal_comp, preserves_planarDiscVal⟩, range_planarDiscVal,
      planarDiscVal_outCollar⟩, HEq.rfl, HEq.rfl⟩
  obtain ⟨e, he⟩ := exists_iso_of_equiv (f := W) (g := m) hW
  obtain ⟨d, hd⟩ := exists_iso_of_equiv (f := D) (g := u) hD
  exact ⟨P, hP, hc, m, u, e, d, hm, hu, he, hd⟩

end FurtherTheory.CircleCellsInput
