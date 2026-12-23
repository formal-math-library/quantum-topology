import Canon.Lemmas.LanglandsTheory.PushAmplitude.LabelExtension
import Canon.Lemmas.RingTheory.DimensionOfTangent

/-!
# A point that comes from no rational point over a domain of finite type

A point of a smooth projective curve with values in a field that comes from no rational point lies
at the generic point, so in an affine open, a curve, and the functions there inject into the
field.

## Main results

* `LanglandsTheory.exists_point_of_not_constant`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands InfinityCat LanglandsStatement
open ClassicalLanglands.CurveBridge

namespace LanglandsTheory

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]

/-- **A field point that comes from no rational point comes injectively from a point over a domain
of finite type and dimension at most one.** -/
theorem exists_point_of_not_constant {L : CommAlgCat.{u} k} (hL : IsField L)
    (x : testScheme L ⟶ X)
    (hx : ∀ x₀ : testScheme (CommAlgCat.of k k) ⟶ X,
      x ≠ testHom (CommAlgCat.ofHom (Algebra.ofId k L)) ≫ x₀) :
    ∃ (O : CommAlgCat.{u} k) (y : testScheme O ⟶ X) (φ : O ⟶ L),
      IsDomain O ∧ Algebra.FiniteType k O ∧ ringKrullDim O ≤ 1 ∧ Function.Injective φ.hom ∧
        x = testHom φ ≫ y := by
  let _ : Field L := hL.toField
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
  let y : testScheme (CommAlgCat.of k O) ⟶ X := Over.homMk hV.fromSpec hj
  let xs : Spec (CommRingCat.of L) ⟶ X.left := x.left
  have hz : ∀ z, xs z = genericPoint X.left := fun z =>
    eq_genericPoint_of_not_constant (K := L) x hx z
  have hy : Set.range xs ⊆ Set.range hV.fromSpec := by
    rintro _ ⟨z, rfl⟩
    rw [hV.range_fromSpec, hz z]
    exact hη
  let s : O ⟶ CommRingCat.of L := Spec.preimage (IsOpenImmersion.lift hV.fromSpec xs hy)
  have hs : Spec.map s ≫ hV.fromSpec = xs :=
    (congrArg (· ≫ hV.fromSpec) (Spec.map_preimage _)).trans (IsOpenImmersion.lift_fac _ _ _)
  have hsk : s.hom.comp (algebraMap k O) = algebraMap k L := by
    have h : Spec.map (CommRingCat.ofHom (algebraMap k O) ≫ s) =
        Spec.map (CommRingCat.ofHom (algebraMap k L)) := by
      rw [Spec.map_comp, ← hj, ← Category.assoc, hs]
      exact Over.w x
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective h)
  let φ : CommAlgCat.of k O ⟶ L :=
    CommAlgCat.ofHom { toRingHom := s.hom, commutes' := RingHom.congr_fun hsk }
  have hinj : Function.Injective s.hom := by
    rw [RingHom.injective_iff_ker_eq_bot]
    let z : PrimeSpectrum L := ⟨⊥, Ideal.isPrime_bot⟩
    have hgen : hV.fromSpec (genericPoint (Spec O)) = genericPoint X.left :=
      genericPoint_eq_of_isOpenImmersion hV.fromSpec
    have hzO : (Spec.map s) z = genericPoint (Spec O) := by
      refine hV.fromSpec.isOpenEmbedding.injective ?_
      rw [hgen, ← hz z, ← hs]
      rfl
    rw [genericPoint_eq_bot_of_affine] at hzO
    exact congrArg PrimeSpectrum.asIdeal hzO
  refine ⟨CommAlgCat.of k O, y, φ, inferInstanceAs (IsDomain O),
    inferInstanceAs (Algebra.FiniteType k O), ?_, hinj, Over.OverMorphism.ext hs.symm⟩
  exact (Algebra.ringKrullDim_eq_of_isStandardSmoothOfRelativeDimension k 1 (B := O)).le

end LanglandsTheory

end
