/-
A datum is simple exactly when the unit of `C_A` has one-dimensional endomorphisms.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.Average.UnitEnd
import Canon.Lemmas.DefectTQFT.Orbifold.Crossing.Monoidal
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Simplicity of a datum by its unit object

The condition of `SpecialOrbifoldDatum.IsSimple` is written on endomorphisms of the algebra `A`.
These are the endomorphisms of the unit object of `C_A`, so the condition says that they form a
line.

## Main results

* `FurtherTheory.Orbifold.isSimple_iff_finrank_unitObject`: for the algebra as an object of `C_A`.
* `FurtherTheory.Orbifold.isSimple_iff_finrank_unit`: for the unit of a structure of bubble
  diagrams.
-/

universe w v u

noncomputable section

namespace FurtherTheory.Orbifold

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory DefectTQFT
  SpecialOrbifoldDatum SpecialOrbifoldDatum.CrossingObject

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} (D : SpecialOrbifoldDatum k θ)

/-- A central element that acts on `T` from the left as through a sheet passes the crossing of the
unit. -/
theorem whiskerRight_unitTau {f : D.A ⟶ D.A} (hf : IsCentralEnd f) {i : Fin 2}
    (h : actRightBy (D.actAt i) f = actLeftBy D.bimodule.actLeft f) :
    f ▷ D.T ≫ D.unitTau i = D.unitTau i ≫ D.T ◁ f := by
  have hb : actRightBy (D.actAt i) f ▷ D.A ≫ D.actAt i =
      D.actAt i ≫ actRightBy (D.actAt i) f :=
    whiskerRight_actRightBy (D.actAt_mul i) hf.mul_left hf.mul_right
  rw [unitTau_eq, ← reassoc_of% actLeft_comp_actLeftBy D.bimodule.mul_actLeft hf.mul_right,
    reassoc_of% actLeftBy_naturality (D.actLeft_unitWeight i) f, ← h, coRight_natural hb,
    coRight_actRightBy D i hf]
  simp only [Category.assoc]

/-- **A datum is simple exactly when the endomorphisms of its unit object form a line.** -/
theorem isSimple_iff_finrank_unitObject :
    D.IsSimple ↔ Module.finrank k (D.unitObject ⟶ D.unitObject) = 1 := by
  constructor
  · intro hD
    have e := LinearEquiv.ofBijective (Algebra.linearMap k (End D.unitObject))
      hD.bijective_algebraMap_unitObject
    exact e.finrank_eq.symm.trans (Module.finrank_self k)
  · intro h
    have h1 : (𝟙 D.unitObject : D.unitObject ⟶ D.unitObject) ≠ 0 := fun h0 => by
      have : Subsingleton (D.unitObject ⟶ D.unitObject) := ⟨fun f g => by
        rw [← Category.comp_id f, ← Category.comp_id g, h0, Limits.comp_zero, Limits.comp_zero]⟩
      exact one_ne_zero (h.symm.trans Module.finrank_zero_of_subsingleton)
    refine ⟨fun hz => h1 (Subtype.ext (hz.eq_of_src _ _)), fun f hl hr hT => ?_⟩
    obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one h h1
      (⟨f, hl.symm, hr.symm, fun i => whiskerRight_unitTau D ⟨hl, hr⟩ (hT i)⟩ :
        D.unitObject ⟶ D.unitObject)
    exact ⟨c, (congrArg Subtype.val hc).symm⟩

section Canonical

variable {D} [MonoidalCategory D.CrossingObject] [BraidedCategory D.CrossingObject]
  [RightRigidCategory D.CrossingObject] {θ' : 𝟭 D.CrossingObject ≅ 𝟭 D.CrossingObject}
  {L : (forget D).LaxMonoidal}

/-- The unit of a structure of bubble diagrams is the algebra with its canonical crossings. -/
theorem exists_unitObject_iso (hL : D.IsCanonicalStructure θ' L) :
    ∃ e : D.unitObject ≅ 𝟙_ D.CrossingObject, e.hom.1 = D.unitComparison L := by
  obtain ⟨e, h₁, h₂, h₃, h₄, -⟩ := hL.unit
  refine ⟨isoMk (X := D.unitObject) ⟨e.hom, h₂, h₃, h₄⟩ e.inv e.hom_inv_id e.inv_hom_id, ?_⟩
  have key : (ρ_ D.A).inv ≫ D.A ◁ (η[D.A] ≫ e.hom) ≫
      (𝟙_ D.CrossingObject).bimodule.actLeft = e.hom := by
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, h₂, MonObj.mul_one_assoc,
      Iso.inv_hom_id_assoc]
  exact key.symm.trans (congrArg (fun z : 𝟙_ C ⟶ (𝟙_ D.CrossingObject).X =>
    (ρ_ D.A).inv ≫ D.A ◁ z ≫ (𝟙_ D.CrossingObject).bimodule.actLeft) h₁)

/-- **A datum is simple exactly when the unit of its category has one-dimensional
endomorphisms.** -/
theorem isSimple_iff_finrank_unit (hL : D.IsCanonicalStructure θ' L) :
    D.IsSimple ↔ Module.finrank k (𝟙_ D.CrossingObject ⟶ 𝟙_ D.CrossingObject) = 1 := by
  obtain ⟨e, -⟩ := exists_unitObject_iso hL
  rw [isSimple_iff_finrank_unitObject, (Linear.homCongr k e e).finrank_eq]

end Canonical

end FurtherTheory.Orbifold

end
