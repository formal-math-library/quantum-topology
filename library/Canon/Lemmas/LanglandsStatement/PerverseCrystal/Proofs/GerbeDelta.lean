import Canon.Lemmas.DerivedGeometry.ReducedPoints.IndexedPointsFiltered
import Canon.Lemmas.LanglandsTheory.ChartDetect.Proofs.RootGerbe
import Canon.Lemmas.LanglandsStatement.PerverseCrystal.Proofs.GerbePushForward
import Canon.Lemmas.MainEquivalence.Lines.GerbeLoci
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vacuum.LinesOnAtlas

/-!
# Delta crystals on gerbes of square roots

Let `L` be a line on an ind-scheme of ind-finite type over an algebraically closed field of
characteristic zero.  The delta crystals at a rational point of the gerbe of square roots of `L` are
the direct summands of rank one of the push-forward of the structure crystal of the point.

## Main results

* `LanglandsStatement.nonempty_iso_of_point`: lines on the point are trivial.
* `LanglandsStatement.isDeltaCrystal_squareRootGerbe_iff`: delta crystals.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory DerivedGeometry InfinityCat LanglandsTheory Opposite Simplicial
  SSet
open DerivedGeometry.ClassicalPrestack (dmodPullback ofFunctor)
open LanglandsTheory.Kashiwara (CutOut avoiding)

namespace LanglandsStatement

variable {k : Type u} [Field k] [CharZero k]

/-- **Lines on the point are trivial.** -/
theorem nonempty_iso_of_point (L : StackLine (affineSpacePrestack k 0)) :
    Nonempty (StackLine.Iso (StackLine.trivial (affineSpacePrestack k 0)) L) := by
  let P := affineSpacePrestack k 0
  let p := affineSpacePoint k 0
  obtain ⟨ε⟩ := nonempty_iso_affineSpaceRing_zero (k := k)
  have : IsLocalRing (P.p.obj p) := (CommAlgCat.algEquivOfIso ε).symm.toRingEquiv.isLocalRing
  have : Module.Free (P.p.obj p) (L.module p) := Module.free_of_flat_of_isLocalRing
  obtain ⟨g⟩ := Module.Invertible.free_iff_linearEquiv.1 this
  have hg : Submodule.span (P.p.obj p) {g.symm 1} = ⊤ := top_unique fun y _ =>
    Submodule.mem_span_singleton.2 ⟨g y, by
      rw [← map_smul, smul_eq_mul, mul_one, g.symm_apply_apply]⟩
  refine SatakeTheory.CoarseFunctor.nonempty_iso_of_generators (fun a => (1 : P.p.obj a))
    (fun a => L.map (fromAffineSpacePoint a) (g.symm 1)) (fun a => Ideal.span_singleton_one)
    (fun a => SatakeTheory.CoarseFunctor.span_singleton_map_eq_top L hg _)
    (fun φ => map_one (P.p.map φ).hom) fun {a b} φ => ?_
  rw [← L.map_comp]
  exact congrArg (L.map · (g.symm 1))
    (CategoryOfElements.ext _ _ _ ((subsingleton_affineSpaceRing_zero_hom k b.1).elim _ _))

variable [IsAlgClosed k] {F : CommAlgCat.{u} k ⥤ Type u}
  {J : Type u} [SmallCategory J] [IsFiltered J] {Z : J ⥤ Over (Spec (CommRingCat.of k))}
  {ι : ∀ j, (Scheme.schemePoints (CommRingCat.of k)).obj (Z.obj j) ⋙ uliftFunctor.{u} ⟶ F}
  (hZ : IsIndPresentation Z ι) (hft : ∀ j, LocallyOfFiniteType (Z.obj j).hom)
  (L : StackLine (ofFunctor F))
  (i : (affineSpacePrestack k 0).toBasedCategory ⥤ᵇ (squareRootGerbe L).toBasedCategory)

include hZ hft in
/-- **Delta crystals on a gerbe of square roots.**  Let `i` be a rational point of the gerbe of
square roots of a line on an ind-scheme of ind-finite type.  Pullback of crystals along `i` has a
left adjoint, and for every left adjoint a crystal is a delta crystal at the point exactly when it
is a direct summand of the value of the left adjoint at the structure crystal and its pullback to
the point is the structure crystal. -/
theorem isDeltaCrystal_squareRootGerbe_iff :
    (∃ Λ, IsLeftAdjoint Λ (dmodPullback i)) ∧ ∀ Λ, IsLeftAdjoint Λ (dmodPullback i) → ∀ G,
      IsDeltaCrystal (squareRootGerbe L) (i.obj (affineSpacePoint k 0)) G ↔
        Nonempty (Retract (hoObj G)
          (hoObj (Λ.app _ (Prestack.structureSheaf (affineSpacePrestack k 0).deRham)))) ∧
        Nonempty (hoObj ((dmodPullback i).app _ G) ≅
          hoObj (Prestack.structureSheaf (affineSpacePrestack k 0).deRham)) := by
  let P := affineSpacePrestack k 0
  let X := ofFunctor F
  let x : P.toBasedCategory ⥤ᵇ X.toBasedCategory := i.comp (squareRootGerbeProj L)
  let p := affineSpacePoint k 0
  have hb : Nonempty (X.p.obj (x.obj p) ≅ CommAlgCat.of k k) :=
    nonempty_iso_affineSpaceRing_zero.map fun e => eqToIso (x.w_obj _) ≪≫ e
  obtain ⟨e⟩ := nonempty_iso_of_point (L.pullback x)
  refine isDeltaCrystal_iff_of_gerbe e (squareRootGerbeMap x (StackLine.Iso.refl _))
    (fun Q hQ _ => ?_) ((cutOut_rationalPoint hZ hft hb).preimage (squareRootGerbeProj L))
    (fun Q _ => ?_) ((hasIsomorphismAlgebras_ofFunctor hZ hft).squareRootGerbe L)
    (fun z _ => ⟨x.map (fromAffineSpacePoint (SquareRootPoint.point z))⟩)
    (fun z z' _ => SatakeTheory.MainEquivalence.bijective_map_squareRootGerbeMap _
      (bijective_map_point x _ _)) i ⟨𝟙 _⟩
  · -- the root at a point isomorphic to an image is an image
    obtain ⟨m : x.obj p ⟶ SquareRootPoint.point Q⟩ := hQ
    obtain ⟨y, χ, j, hχ⟩ := exists_pushforward p (eqToHom (x.w_obj p).symm ≫ X.p.map m)
    have h : X.p.map (x.map χ) = eqToHom (x.w_obj p) ≫ P.p.map χ ≫ eqToHom (x.w_obj y).symm :=
      Functor.congr_hom x.w χ
    obtain ⟨ν, hν, -⟩ := X.existsUnique_factor m (x.map χ) (j.inv ≫ eqToHom (x.w_obj y).symm) <| by
      rw [h, (Iso.eq_comp_inv j).2 hχ]
      simp
    obtain ⟨R, rfl, n, hn⟩ := SatakeTheory.HeckeKernel.exists_hom_image x (StackLine.Iso.refl _) Q y ν
    rw [eqToHom_refl, x.map_id] at hn
    obtain rfl : SquareRootPoint.Hom.point n = ν := (Category.comp_id _).symm.trans hn
    have hj : (j.inv ≫ eqToHom (x.w_obj (SquareRootPoint.point R)).symm) ≫
        eqToHom (x.w_obj (SquareRootPoint.point R)) ≫ j.hom = 𝟙 _ := by simp
    obtain ⟨r, -⟩ := (squareRootGerbe L).existsUnique_factor n (𝟙 Q) _
      ((congrArg (· ≫ _) hν.1).trans (hj.trans ((squareRootGerbe L).p.map_id Q).symm))
    exact ⟨R, ⟨r⟩⟩
  · obtain ⟨a, ⟨m⟩, ha⟩ := exists_hom_ofFunctor hZ hft (SquareRootPoint.point Q)
    obtain ⟨a', m', -, ha', hm', -⟩ := ReducedPoints.exists_injective_factor _ m
    obtain ⟨R, n, hR, -⟩ := SquareRootPoint.exists_descended Q ⟨a', m', ha', hm'⟩
    exact ⟨R, hR, ⟨n⟩⟩

end LanglandsStatement

end
