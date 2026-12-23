import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.RestrictFieldProduct
import Canon.Lemmas.LanglandsStatement.RankOne.BidegreePieces
import Canon.Lemmas.LanglandsStatement.RankOne.FieldChange.DegreeFunctions

/-!
# Functions on pairs of line bundles over the algebras over a field

Let `K` be an algebraically closed field over `k`.  Functions on pairs of line bundles of given
degrees on a curve over `k`, over algebras over `K`, are constants in `K`.

## Main results

* `ClassicalLanglands.hasConstantFunctions_restrictField_degreePieces`
-/

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.ClassicalPrestack
open LanglandsTheory.BunPicard (ReachesPoints)

noncomputable section

namespace DerivedGeometry.ClassicalPrestack

/-- A lift along a fully faithful morphism reaches the points that its composite reaches. -/
theorem reachesPoints_liftFullyFaithful {k : Type u} [CommRing k] {A B W : ClassicalPrestack k}
    {ι : A.toBasedCategory ⥤ᵇ B.toBasedCategory}
    {hι : ∀ z z', Function.Bijective (ι.map : (z ⟶ z') → (ι.obj z ⟶ ι.obj z'))}
    {G : W.toBasedCategory ⥤ᵇ B.toBasedCategory} {f : W.obj → A.obj}
    {hf : ∀ z, ι.obj (f z) = G.obj z}
    (h : ∀ a, ∃ (w : W.obj) (φ : G.obj w ⟶ ι.obj a), B.p.IsHomLift (𝟙 (A.p.obj a)) φ) :
    ReachesPoints (liftFullyFaithful ι hι G f hf) := fun a => by
  obtain ⟨w, φ, hφ⟩ := h a
  obtain ⟨ψ, hψ⟩ := (hι (f w) a).2 (eqToHom (hf w) ≫ φ)
  have := IsHomLift.comp_eqToHom_lift B.p (𝟙 (A.p.obj a)) φ (hf w)
  exact ⟨w, ψ, (ι.isHomLift_iff _ _).1 (hψ ▸ this)⟩

variable {k : Type u} [CommRing k] (K : Type u) [CommRing K] [Algebra k K]
  {A B : ClassicalPrestack k} {ι : A.toBasedCategory ⥤ᵇ B.toBasedCategory}

/-- The restriction of a fully faithful morphism is fully faithful. -/
theorem bijective_restrictFieldMap_map
    (hι : ∀ z z', Function.Bijective (ι.map : (z ⟶ z') → (ι.obj z ⟶ ι.obj z')))
    (P Q : (A.restrictField K).obj) :
    Function.Bijective ((restrictFieldMap K ι).map :
      (P ⟶ Q) → ((restrictFieldMap K ι).obj P ⟶ (restrictFieldMap K ι).obj Q)) := by
  refine ⟨fun f g h => ScalarPoint.Hom.ext ((hι _ _).1 (congrArg ScalarPoint.Hom.hom h)),
    fun g => ?_⟩
  obtain ⟨f, hf⟩ := (hι _ _).2 (ScalarPoint.Hom.hom g)
  have hP := eqToHom_comp_eq ((restrictFieldMap K ι).w_obj P) (ι.w_obj (ScalarPoint.point P))
  have hQ := eqToHom_comp_eq ((restrictFieldMap K ι).w_obj Q) (ι.w_obj (ScalarPoint.point Q))
  refine ⟨ScalarPoint.Hom.mk f ?_, ScalarPoint.Hom.ext hf⟩
  exact (congrArg (A.p.map f).hom.comp hP).symm.trans ((comp_eqToHom_comp _ _
    ((Functor.congr_hom ι.w.symm f).trans (congrArg (fun x => _ ≫ B.p.map x ≫ _) hf))
      (ScalarPoint.Hom.w g)).trans hQ)

end DerivedGeometry.ClassicalPrestack

namespace ClassicalLanglands

open LanglandsStatement.RankOne

section

variable {k : Type u} [CommRing k] {K : Type u} [CommRing K] [Algebra k K]
  {X : Over (Spec (CommRingCat.of k))} {Y : Over (Spec (CommRingCat.of K))}
  {E : (picardPrestack Y).toBasedCategory ⥤ᵇ ((picardPrestack X).restrictField K).toBasedCategory}
  (hE : ReachesPoints E) (hd : ∀ b d, HasDegree d b ↔
    HasDegree d (E.obj b : ScalarPoint K (picardPrestack X)).point)

include hE hd in
/-- If line bundles on `Y` give those on `X` over `K`-algebras with their degrees, then the line
bundles of one degree on `Y` give those on `X`. -/
theorem exists_reachesPoints_degreePiece (d : ℤ) :
    ∃ F : (degreePiece Y d).toBasedCategory ⥤ᵇ ((degreePiece X d).restrictField K).toBasedCategory,
      ReachesPoints F := by
  let ι := restrictFieldMap K (degreePieceι X d)
  have hι := bijective_restrictFieldMap_map K (bijective_degreePieceι_map (X := X) d)
  let G := (degreePieceι Y d).comp E
  let f (z : (degreePiece Y d).obj) : ((degreePiece X d).restrictField K).obj :=
    ScalarPoint.mk (degreePieceObj (ScalarPoint.point (G.obj z)) ((hd _ d).1 z.fiber.property))
      (ScalarPoint.scalars (G.obj z))
  have hf (z : (degreePiece Y d).obj) : ι.obj (f z) = G.obj z :=
    ScalarPoint.eq_of_point rfl (ι.w_obj (f z))
  refine ⟨liftFullyFaithful ι hι G f hf, reachesPoints_liftFullyFaithful fun P => ?_⟩
  obtain ⟨b, φ, hφ⟩ := hE (ι.obj P)
  rw [ι.w_obj P] at hφ
  have : IsIso φ := LanglandsTheory.BunPicard.isIso_of_isHomLift_id _
    (R := ((degreePiece X d).restrictField K).p.obj P) φ
  have hb : HasDegree d b := (hd b d).2 (hasFibreDegree_of_hom (ScalarPoint.Hom.hom (inv φ))
    (ScalarPoint.point P).fiber.property)
  exact ⟨degreePieceObj b hb, φ, hφ⟩

end

/-- **Functions on pairs of line bundles of given degrees, over algebras over an algebraically
closed field `K`, are constants** if the line bundles are those on a curve over `K`. -/
theorem hasConstantFunctions_restrictField_degreePieces {k : Type u} [CommRing k] {K : Type u}
    [Field K] [IsAlgClosed K] [Algebra k K] {X : Over (Spec (CommRingCat.of k))}
    {Y : Over (Spec (CommRingCat.of K))} [IsSmoothProjectiveCurve Y.hom]
    {E : (picardPrestack Y).toBasedCategory ⥤ᵇ ((picardPrestack X).restrictField K).toBasedCategory}
    (hE : ReachesPoints E) (hd : ∀ b d, HasDegree d b ↔
      HasDegree d (E.obj b : ScalarPoint K (picardPrestack X)).point) (d e : ℤ) :
    (((degreePiece X d).prod (degreePiece X e)).restrictField K).HasConstantFunctions := by
  obtain ⟨F, hF⟩ := exists_reachesPoints_degreePiece hE hd d
  obtain ⟨G, hG⟩ := exists_reachesPoints_degreePiece hE hd e
  exact ((hasConstantFunctions_degreePieces Y d e).prod_of_reachesPoints hF hG).restrictField_prod

end ClassicalLanglands

end
