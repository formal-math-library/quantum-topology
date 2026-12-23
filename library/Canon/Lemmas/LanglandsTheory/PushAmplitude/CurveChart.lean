import Canon.ClassicalLanglands.Curve
import Canon.Lemmas.ClassicalLanglands.CurveBridge.Scheme
import Canon.LanglandsStatement.SatakeFunctor.GrassmannianPoint.Gerbe
import Canon.Lemmas.RingTheory.AffineDimension.Basic
import Canon.Lemmas.RingTheory.DimensionOfTangent

/-!
# An affine open of the curve as a family of labels

A smooth projective curve has an affine open.  Its tautological point is one label over a domain of
dimension one, taking each value at one rational point and no constant value at a dominant point.

## Main result

* `LanglandsTheory.exists_labelChart`: the family.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands InfinityCat LanglandsStatement
open ClassicalLanglands.CurveBridge

namespace LanglandsTheory

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]

/-- **The tautological label over an affine open of the curve.** -/
theorem exists_labelChart :
    ∃ (O : CommAlgCat.{u} k) (x : testScheme O ⟶ X),
      IsDomain O ∧ Algebra.FiniteType k O ∧ ringKrullDim O = 1 ∧
      (∀ (S : CommAlgCat.{u} k) (f g : O ⟶ S), testHom f ≫ x = testHom g ≫ x → f = g) ∧
      ∀ (S : CommAlgCat.{u} k) (_ : IsDomain S) (ι : O ⟶ S), Function.Injective ι.hom →
        ∀ y : testScheme (CommAlgCat.of k k) ⟶ X,
          testHom ι ≫ x ≠ testHom (CommAlgCat.ofHom (Algebra.ofId k S)) ≫ y := by
  have := IsSmoothProjectiveCurve.connectedSpace (f := X.hom)
  have := isIntegral_of_connected X.hom
  obtain ⟨V, hV, hη, hsm⟩ := exists_standardSmooth_chart X.hom (genericPoint X.left)
  let O := Γ(X.left, V)
  let _ : Algebra k O := (constants X.hom V).toAlgebra
  have : Nonempty V := ⟨⟨_, hη⟩⟩
  have hj : hV.fromSpec ≫ X.hom = Spec.map (CommRingCat.ofHom (algebraMap k O)) := by
    rw [← (isAffineOpen_top (Spec (.of k))).SpecMap_appLE_fromSpec X.hom hV le_top,
      IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Spec.map_comp]
    rfl
  have : Algebra.IsStandardSmooth k O :=
    Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth 1
  have hOdim : ringKrullDim O = (1 : ℕ) :=
    Algebra.ringKrullDim_eq_of_isStandardSmoothOfRelativeDimension k 1
  let x : testScheme (CommAlgCat.of k O) ⟶ X := Over.homMk hV.fromSpec hj
  have hcancel : ∀ (S : CommAlgCat.{u} k) (f g : CommAlgCat.of k O ⟶ S),
      testHom f ≫ x = testHom g ≫ x → f = g := fun S f g h => by
    have h' := (cancel_mono hV.fromSpec).1 (congrArg (fun φ => φ.left) h)
    exact CommAlgCat.hom_ext (AlgHom.ext fun o =>
      RingHom.congr_fun (congrArg CommRingCat.Hom.hom (Spec.map_injective h')) o)
  refine ⟨CommAlgCat.of k O, x, inferInstanceAs (IsDomain O),
    inferInstanceAs (Algebra.FiniteType k O), by exact_mod_cast hOdim, hcancel,
    fun S hS ι hι y h => ?_⟩
  -- the rational point lies in the open, so `ι` would factor through `k`
  let p : PrimeSpectrum S := ⟨⊥, Ideal.isPrime_bot⟩
  let yk : Spec (CommRingCat.of k) ⟶ X.left := y.left
  have hy : Set.range yk ⊆ Set.range hV.fromSpec := by
    rintro _ ⟨z, rfl⟩
    refine ⟨(testHom ι).left p, ?_⟩
    refine (congrArg (fun φ => φ.left p) h).trans ?_
    exact congrArg yk (Subsingleton.elim (α := PrimeSpectrum k) _ _)
  let s : O ⟶ CommRingCat.of k := Spec.preimage (IsOpenImmersion.lift hV.fromSpec yk hy)
  have hs : Spec.map s ≫ hV.fromSpec = yk :=
    (congrArg (· ≫ hV.fromSpec) (Spec.map_preimage _)).trans (IsOpenImmersion.lift_fac _ _ _)
  have hker : ∀ o : O, ι.hom o = algebraMap k S (s.hom o) := fun o => by
    have h' : Spec.map (CommRingCat.ofHom ι.hom.toRingHom) ≫ hV.fromSpec =
        Spec.map (s ≫ CommRingCat.ofHom (algebraMap k S)) ≫ hV.fromSpec :=
      (congrArg (fun φ => φ.left) h).trans ((congrArg (_ ≫ ·) hs.symm).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (Spec.map_comp _ _).symm)))
    exact RingHom.congr_fun (congrArg CommRingCat.Hom.hom
      (Spec.map_injective ((cancel_mono hV.fromSpec).1 h'))) o
  have hs' : Function.Injective s.hom := fun a b e => hι (by rw [hker, hker, e])
  have hsurj : Function.Surjective (algebraMap k O) := fun o => ⟨s.hom o, hι (by
    rw [hker o]
    exact ι.hom.commutes _)⟩
  have hle := ringKrullDim_le_of_surjective (algebraMap k O) hsurj
  rw [hOdim, ringKrullDim_eq_zero_of_field] at hle
  exact absurd hle (by norm_num)

end LanglandsTheory

end
