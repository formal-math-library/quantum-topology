import Canon.Bridge.Proofs.DerivedGeometry.AnimatedEquivalence
import Canon.Lemmas.ClassicalLanglands.Picard.FibreDegree
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.Proofs.CoproductExtension
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.Proofs.DisjointPieces
import Canon.Lemmas.LanglandsStatement.RankOne.BidegreePieces
import Canon.Lemmas.LanglandsStatement.RankOne.PoincareUnique.Proofs.LocalClasses
import Canon.Lemmas.FurtherNotions.WeaklyAffine.UnionSheaves

/-!
# Classes of sheaves on the Picard stack are determined in each degree

Classes of sheaves are maps to a derived stack, and such maps see only the line bundles that have a
degree.  So on the product of any prestack with the Picard stack of a curve they are determined on
the parts of fixed degree.

## Main results

* `DerivedGeometry.Prestack.eq_of_pullbackClass_eq`: classes on a disjoint union.
* `LanglandsSpectral.RankOne.eq_of_coproductDesc`: classes on a prestack covered by parts.
* `LanglandsStatement.RankOne.isLocalAlong_fromDegreePieces`: maps from the Picard stack.
* `LanglandsStatement.RankOne.eq_of_degreePieces`: classes on products with the Picard stack.
-/

universe u

open CategoryTheory Simplicial Opposite Limits SSet InfinityCat AlgebraicGeometry DerivedGeometry
  ClassicalLanglands MonoidalCategory CartesianMonoidalCategory ClassicalLanglands.Picard

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k] {ι : Type (u + 1)} {Y : Prestack k}
  {Y' : ι → Prestack k} (f : ∀ i, Y' i ⟶ Y)
  (hf : ∀ n, Function.Bijective fun p : Σ i, (Y' i).points.obj n =>
    (Hom.points (f p.1)).app n p.2)

include hf

/-- Sheaves on a prestack whose points are a disjoint union are the families of sheaves on the
parts. -/
theorem isIso_piLift_underlyingPullback : IsIso (Pi.lift fun i => underlyingPullback (f i)) := by
  let c (Δ : SimplexCategoryᵒᵖ) : op ⦋0⦌ ⟶ Δ := (SimplexCategory.const Δ.unop ⦋0⦌ 0).op
  have hpt : ∀ (W : Prestack k) (Δ : SimplexCategoryᵒᵖ) (w : (QCoh W : SSet.{u + 1}).obj Δ),
      (qcohProj W).app Δ w.1 = NFin.{u + 1}.map (c Δ) (NFin.pt 1) := fun W Δ w =>
    FurtherNotions.qcohProj_app W w
  refine isIso_pi_lift_of_bijective _ _ (fun Δ x y h => Subtype.ext ?_) fun Δ z => ?_
  · exact pullback_jointly_injective f hf Δ ((hpt _ Δ x).trans (hpt _ Δ y).symm) fun i =>
      congrArg Subtype.val (h i)
  · obtain ⟨y, hy, hy'⟩ := exists_pullback_eq f hf Δ (NFin.{u + 1}.map (c Δ) (NFin.pt 1))
      (fun i => (z i).1) fun i => hpt _ Δ (z i)
    exact ⟨⟨y, c Δ, hy.symm⟩, fun i => Subtype.ext (hy' i)⟩

/-- Classes of sheaves on a prestack whose points are a disjoint union are determined on the
parts. -/
theorem eq_of_pullbackClass_eq {c c' : SheafClasses Y}
    (h : ∀ i, pullbackClass (f i) c = pullbackClass (f i) c') : c = c' := by
  obtain ⟨x, rfl⟩ := exists_sheafClass_eq c
  obtain ⟨y, rfl⟩ := exists_sheafClass_eq c'
  simp only [pullbackClass_sheafClass] at h
  have := isIso_piLift_underlyingPullback f hf
  have := quasicategory_qcoh Y
  have := fun i => quasicategory_qcoh (Y' i)
  exact sheafClass_eq_iff.2 (InfinityCat.nonempty_iso_of_components_of_isEquivalence
    (isEquivalence_of_isIso (Pi.lift fun i => underlyingPullback (f i)))
      fun i => sheafClass_eq_iff.1 (h i))

end DerivedGeometry.Prestack

namespace LanglandsSpectral.RankOne

open DerivedGeometry.Prestack DerivedGeometry.ClassicalPrestack

variable {k : Type u} [Field k] [CharZero k] {ι : Type (u + 1)} {X' : ι → ClassicalPrestack k}
  {X : ClassicalPrestack k} (F : ∀ i, (X' i).toBasedCategory ⥤ᵇ X.toBasedCategory)

attribute [local instance] DivisionRing.toRatAlgebra

/-- **Classes on products with a prestack are determined on parts** that have the same maps to
derived stacks together. -/
theorem eq_of_coproductDesc
    (hF : ∀ V : Over (animatedAlgebras k), IsDerivedStack V →
      IsLocalAlong (toPrestackMap (coproductDesc F)).hom V)
    (T : Prestack k) {c c' : SheafClasses (prod T X.toPrestack)}
    (h : ∀ i, pullbackClass (prod.map (𝟙 T) (toPrestackMap (F i))) c =
      pullbackClass (prod.map (𝟙 T) (toPrestackMap (F i))) c') : c = c' := by
  have hF' : ∀ V : Over (animatedAlgebras k), IsDerivedStack V →
      IsLocalAlong (fromUnion X' ≫ toPrestackMap (coproductDesc F)).hom V :=
    fun V hV => (isLocalAlong_fromUnion X' hV.1).comp (hF V hV)
  refine (bijective_pullbackClass_of_isLocalAlong fun V => isLocalAlong_prodMap T hF').1 ?_
  refine eq_of_pullbackClass_eq
    (fun i => prod.map (𝟙 T) (FurtherNotions.unionInclusion (fun i => (X' i).toPrestack) i))
    (bijective_points_prodMap _ fun _ => Function.bijective_id) fun i => ?_
  rw [pullbackClass_pullbackClass, pullbackClass_pullbackClass, Prestack.prod.map_map,
    Category.id_comp, unionInclusion_fromUnion_comp]
  exact h i

end LanglandsSpectral.RankOne

namespace LanglandsStatement.RankOne

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

section Degrees

variable [IsSmoothProjectiveCurve X.hom] [GeometricallyConnected X.hom]

/-- The spectrum of a point of the Picard stack splits into parts with distinct degrees. -/
theorem exists_distinct_degrees (a : (picardPrestack X).obj) :
    ∃ (n : ℕ) (e : ULift.{u + 1} (Fin n) → a.base) (d : ULift.{u + 1} (Fin n) → ℤ),
      Function.Injective d ∧ CompleteOrthogonalIdempotents e ∧ (∀ l, e l ≠ 0) ∧
        ∀ l (b : (picardPrestack X).obj) (φ : a ⟶ b), φ.base.hom (e l) = 1 →
          HasDegree (d l) b := by
  obtain ⟨n, e, d, hd, he, h0, h⟩ := exists_distinct_degree_idempotents a.fiber.of
  exact ⟨n, e ∘ ULift.down, d ∘ ULift.down, hd.comp ULift.down_injective,
    (CompleteOrthogonalIdempotents.equiv Equiv.ulift).2 he, fun l => h0 l.down,
    fun l b φ hφ => (h l.down b.base φ.base.hom hφ).of_iso
      ((ObjectProperty.ι _).mapIso φ.fiber.iso)⟩

end Degrees

open DerivedGeometry.Prestack DerivedGeometry.ClassicalPrestack

variable (X) in
/-- The parts of fixed degree together, over the Picard stack. -/
abbrev fromDegreePieces :
    (coproduct fun d : ULift.{u + 1} ℤ => degreePiece X d.down).toBasedCategory ⥤ᵇ
      (picardPrestack X).toBasedCategory :=
  coproductDesc fun d : ULift.{u + 1} ℤ => degreePieceι X d.down

/-- The parts of fixed degree are disjoint over non-zero algebras. -/
theorem bijective_fromDegreePieces_map
    (z z' : (coproduct fun d : ULift.{u + 1} ℤ => degreePiece X d.down).obj)
    (hn : Nontrivial ((coproduct fun d : ULift.{u + 1} ℤ => degreePiece X d.down).p.obj z')) :
    Function.Bijective ((fromDegreePieces X).map :
      (z ⟶ z') → ((fromDegreePieces X).obj z ⟶ (fromDegreePieces X).obj z')) := by
  obtain ⟨d, x⟩ := z
  obtain ⟨d', y⟩ := z'
  have hd : ((fromDegreePieces X).obj ⟨d, x⟩ ⟶ (fromDegreePieces X).obj ⟨d', y⟩) → d = d' :=
    fun φ => by
      have : Nontrivial ((fromDegreePieces X).obj ⟨d', y⟩).base := hn
      exact ULift.ext _ _
        (eq_of_hasFibreDegree (hasFibreDegree_of_hom φ x.fiber.property) y.fiber.property)
  refine ⟨?_, fun φ => ?_⟩
  · rintro ⟨h, f⟩ ⟨h', g⟩ e
    obtain rfl : d = d' := h
    exact congrArg (coproductι d).map ((bijective_degreePieceι_map d.down x y).1 e)
  · obtain rfl := hd φ
    obtain ⟨f, hf⟩ := (bijective_degreePieceι_map d.down x y).2 φ
    exact ⟨(coproductι d).map f, hf⟩

variable [CharZero k] [IsSmoothProjectiveCurve X.hom] [GeometricallyConnected X.hom]

attribute [local instance] DivisionRing.toRatAlgebra

/-- Maps from the Picard stack to a derived stack are those from its parts of fixed degree. -/
theorem isLocalAlong_fromDegreePieces {V : Over (animatedAlgebras k)} (hV : IsDerivedStack V) :
    IsLocalAlong (toPrestackMap (fromDegreePieces X)).hom V := by
  have h : IsLocalAlong (animatedPointsMap (fromDegreePieces X)) V :=
    isLocalAlong_animatedPointsMap_of_pieces (X := picardPrestack X) (ι := ℤ)
      (Q := fun d => HasDegree (X := X) d)
      (fun _ _ _ φ => hasFibreDegree_of_hom φ)
      (fun _ _ b (_ : Nontrivial b.base) => eq_of_hasFibreDegree)
      exists_distinct_degrees _ bijective_fromDegreePieces_map
      (fun z _ => ⟨z.index.down, z.point.fiber.property⟩)
      (fun b hb => ⟨⟨⟨hb.2.choose⟩, degreePieceObj b hb.2.choose_spec⟩, ⟨Iso.refl _⟩⟩)
      (SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k) hV.1 hV.2.1
  refine (isLocalAlong_toPrestackUnit _ hV.1).of_comp_left ?_
  rw [toPrestackUnit_naturality]
  exact h.comp (isLocalAlong_toPrestackUnit _ hV.1)

/-- **Classes on products with the Picard stack are determined on its parts of fixed degree.** -/
theorem eq_of_degreePieces (T : Prestack k)
    {c c' : SheafClasses (prod T (picardPrestack X).toPrestack)}
    (h : ∀ n : ℤ, pullbackClass (prod.map (𝟙 T) (toPrestackMap (degreePieceι X n))) c =
      pullbackClass (prod.map (𝟙 T) (toPrestackMap (degreePieceι X n))) c') : c = c' :=
  LanglandsSpectral.RankOne.eq_of_coproductDesc _ (fun _ => isLocalAlong_fromDegreePieces) T
    fun d => h d.down

end LanglandsStatement.RankOne

end
