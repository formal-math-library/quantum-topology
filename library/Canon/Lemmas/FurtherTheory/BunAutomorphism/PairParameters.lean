/-
Functions on a product with the spectrum of pairs of dual numbers.
-/
import Canon.StatementNotions.InfinitesimalLie
import Canon.Lemmas.ClassicalLanglands.BunG.Automorphism.DualNumbers
import Mathlib.AlgebraicGeometry.Morphisms.Affine

/-!
# The parameters of `Spec k[ε, ε']`

A map to `Spec k[ε, ε']` is given by two functions of square zero, the pullbacks of `ε` and `ε'`.
On the product of a quasi-compact quasi-separated scheme with `Spec k[ε] × Spec k[ε']` the product
`ε ε'` annihilates no function of the scheme.

## Main results

* `ClassicalLanglands.FurtherTheory.exists_map_to_dualNumberPairBase`
* `ClassicalLanglands.FurtherTheory.epsilonFunction_pairToDualNumbers`
* `ClassicalLanglands.FurtherTheory.eq_of_epsilonFunction_mul_mul_eq`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry

namespace ClassicalLanglands.FurtherTheory

variable {k : Type u} [Field k]

/-- The functions on `Spec k[ε, ε']` of the elements of `k[ε, ε']`. -/
def pairSections :
    DualNumber (DualNumber k) →ₐ[k] globalFunctions (StatementNotions.dualNumberPairBase k) :=
  toSpecSections (DualNumber (DualNumber k))

/-- The function `ε` pulls back to the element that defines the map. -/
theorem epsilonFunction_pairToDualNumbers (x : DualNumber (DualNumber k)) (hx : x * x = 0) :
    epsilonFunction (StatementNotions.pairToDualNumbers k x hx) = pairSections x := by
  let f : DualNumber k →ₐ[k] DualNumber (DualNumber k) :=
    DualNumber.lift ⟨(Algebra.ofId k _, x), hx, fun a ↦ (Algebra.commutes a x).symm⟩
  have h := congrArg (fun φ ↦ φ.hom (DualNumber.eps : DualNumber k))
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (R := DualNumber k)
      (S := DualNumber (DualNumber k)) f.toRingHom))
  refine Eq.trans ?_ (h.symm.trans ?_)
  · rw [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]
    rfl
  · exact congrArg pairSections (DualNumber.lift_apply_eps (A := k) _)

/-- Two functions of square zero are the pullbacks of `ε` and `ε'` along some map. -/
theorem exists_map_to_dualNumberPairBase {Z : Over (Spec (CommRingCat.of k))}
    {a b : globalFunctions Z} (ha : a * a = 0) (hb : b * b = 0) :
    ∃ γ : Z ⟶ StatementNotions.dualNumberPairBase k,
      globalMap γ (pairSections (StatementNotions.firstParameter k)) = a ∧
        globalMap γ (pairSections (StatementNotions.secondParameter k)) = b := by
  let f₁ : DualNumber k →ₐ[k] globalFunctions Z :=
    DualNumber.lift ⟨(Algebra.ofId k _, a), ha, fun _ ↦ Commute.all _ _⟩
  let f : DualNumber (DualNumber k) →ₐ[k] globalFunctions Z :=
    DualNumber.lift ⟨(f₁, b), hb, fun _ ↦ Commute.all _ _⟩
  let g : (Spec (.of (globalFunctions Z))).asOver (Spec (.of k)) ⟶
      StatementNotions.dualNumberPairBase k :=
    Over.homMk (Spec.map (CommRingCat.ofHom (R := DualNumber (DualNumber k))
      (S := globalFunctions Z) f.toRingHom)) (by
      show Spec.map _ ≫ Spec.map _ = Spec.map _
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp,
        show f.toRingHom.comp (algebraMap k (DualNumber (DualNumber k))) =
          algebraMap k (globalFunctions Z) from RingHom.ext f.commutes])
  have key : ∀ x, globalMap (toSpecFunctions Z ≫ g) (pairSections x) = f x := by
    intro x
    have h : (Scheme.ΓSpecIso (CommRingCat.of (DualNumber (DualNumber k)))).inv ≫
        (Z.left.toSpecΓ ≫ Spec.map (CommRingCat.ofHom f.toRingHom)).appTop =
          CommRingCat.ofHom f.toRingHom := by
      rw [Scheme.Hom.comp_appTop, Scheme.toSpecΓ_appTop, Scheme.ΓSpecIso_naturality,
        Iso.inv_hom_id_assoc]
    refine Eq.trans ?_ (congrArg (fun φ ↦ φ.hom x) h)
    rw [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]
    rfl
  refine ⟨toSpecFunctions Z ≫ g, (key _).trans ?_, (key _).trans ?_⟩
  · exact (DualNumber.lift_apply_inl _ _).trans (DualNumber.lift_apply_eps (A := k) _)
  · exact DualNumber.lift_apply_eps _

set_option backward.isDefEq.respectTransparency.types false in
/-- On `(W × Spec k[ε]) × Spec k[ε']` the function `ε ε'` annihilates no function of `W`. -/
theorem eq_of_epsilonFunction_mul_mul_eq {W : Over (Spec (CommRingCat.of k))}
    [CompactSpace W.left] [QuasiSeparatedSpace W.left] {a b : globalFunctions W}
    (h : epsilonFunction (fst (W ⊗ squareZeroBase k k) (squareZeroBase k k) ≫ snd _ _) *
        epsilonFunction (snd (W ⊗ squareZeroBase k k) (squareZeroBase k k)) *
          globalMap (fst (W ⊗ squareZeroBase k k) (squareZeroBase k k) ≫ fst _ _) a =
      epsilonFunction (fst (W ⊗ squareZeroBase k k) (squareZeroBase k k) ≫ snd _ _) *
        epsilonFunction (snd (W ⊗ squareZeroBase k k) (squareZeroBase k k)) *
          globalMap (fst (W ⊗ squareZeroBase k k) (squareZeroBase k k) ≫ fst _ _) b) : a = b := by
  have : IsAffineHom (squareZeroBase k k).hom :=
    inferInstanceAs (IsAffineHom (Spec.map (CommRingCat.ofHom (algebraMap k (TrivSqZeroExt k k)))))
  have : IsAffineHom (fst W (squareZeroBase k k)).left :=
    MorphismProperty.pullback_fst (P := @IsAffineHom) W.hom (squareZeroBase k k).hom ‹_›
  have : CompactSpace (W ⊗ squareZeroBase k k).left :=
    QuasiCompact.compactSpace_of_compactSpace (fst W (squareZeroBase k k)).left
  have : QuasiSeparatedSpace (W ⊗ squareZeroBase k k).left :=
    quasiSeparatedSpace_of_quasiSeparated (fst W (squareZeroBase k k)).left
  have key : ∀ c : globalFunctions W,
      epsilonFunction (fst (W ⊗ squareZeroBase k k) (squareZeroBase k k) ≫ snd _ _) *
          epsilonFunction (snd (W ⊗ squareZeroBase k k) (squareZeroBase k k)) *
            globalMap (fst (W ⊗ squareZeroBase k k) (squareZeroBase k k) ≫ fst _ _) c =
        epsilonFunction (snd (W ⊗ squareZeroBase k k) (squareZeroBase k k)) *
          globalMap (fst (W ⊗ squareZeroBase k k) (squareZeroBase k k))
            (epsilonFunction (snd W (squareZeroBase k k)) *
              globalMap (fst W (squareZeroBase k k)) c) := fun c ↦ by
    rw [map_mul, globalMap_epsilonFunction, globalMap_comp]
    ring
  rw [key, key] at h
  have : IsIso (lift (fst (W ⊗ squareZeroBase k k) (squareZeroBase k k))
      (snd (W ⊗ squareZeroBase k k) (squareZeroBase k k))) := by
    rw [lift_fst_snd]; infer_instance
  have : IsIso (lift (fst W (squareZeroBase k k)) (snd W (squareZeroBase k k))) := by
    rw [lift_fst_snd]; infer_instance
  exact eq_of_epsilonFunction_mul_eq _ _ (eq_of_epsilonFunction_mul_eq _ _ h)

end ClassicalLanglands.FurtherTheory

end
