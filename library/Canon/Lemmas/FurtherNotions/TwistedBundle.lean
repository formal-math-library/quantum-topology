import Canon.ClassicalLanglands.BunDeterminant
import Canon.Lemmas.ClassicalLanglands.BasicLineBundle.PointTranslate
import Canon.Lemmas.ClassicalLanglands.Picard.Autoduality.LineClass
import Canon.Lemmas.LanglandsStatement.RhoTorsor.TrivialTorsor
import Canon.Lemmas.FurtherNotions.TwistedBundle.Radical

/-!
# The bundle `n_P ⊗ θ` for `GL₂`

For `GL₂`, its diagonal torus, the upper triangular `n`, a square root `θ` of a line bundle `ω` and
the torus bundle `ρ(ω)`, the bundle `n_P ⊗ θ` is `ω ⊗ θ`; for the trivial torus bundle it is `θ`.

## Main results

* `FurtherNotions.TwistedBundle.nonempty_twistedBundle_radical_iso`
* `FurtherNotions.TwistedBundle.isEmpty_twistedBundle_radical_iso`
-/

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open AlgebraicGeometry AlgebraicGeometry.SplitTorus AlgebraicGeometry.Scheme.Modules
open AlgebraicGeometry.Scheme (LineClass)
open ClassicalLanglands LanglandsStatement HopfAlgebra.GLTwoBorelTorus

namespace FurtherNotions.TwistedBundle

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k]

/-- **The twisted bundle of `n` at the torus bundle `ρ(ω)` of `GL₂`** is `ω ⊗ θ`, for
`θ ⊗ θ ≅ ω`. -/
theorem nonempty_twistedBundle_radical_iso {C S : Over (Spec (CommRingCat.of k))}
    {θ ω : C.left.Modules} (hθ : θ.IsLocallyFreeOfRank 1) (e : tensorObj θ θ ≅ ω)
    {F : SchemeTorsor (glTwo k).torusGroup (C ⊗ S)}
    (hF : IsRhoTorsor (glTwo k) ((pullback (Limits.pullback.fst C.hom S.hom)).obj θ) F) :
    Nonempty (Bun.twistedBundle (glTwo k).radicalComodule θ ⟨S, F⟩ ≅
      (pullback (Limits.pullback.fst C.hom S.hom)).obj (tensorObj ω θ)) := by
  obtain ⟨a⟩ := nonempty_associatedBundle_radical_iso hF
  let p := Limits.pullback.fst C.hom S.hom
  have h₁ : IsIso (tensorPullback p θ θ) :=
    hθ.isVectorBundle.isIso_tensorPullback p hθ.isVectorBundle
  have h₂ : IsIso (tensorPullback p (tensorObj θ θ) θ) :=
    (hθ.isVectorBundle.tensorObj hθ.isVectorBundle).isIso_tensorPullback p hθ.isVectorBundle
  exact ⟨tensorMapIso (a ≪≫ (asIso (tensorPullback p θ θ)).symm) (Iso.refl _) ≪≫
    (asIso (tensorPullback p (tensorObj θ θ) θ)).symm ≪≫
      (pullback p).mapIso (tensorMapIso e (Iso.refl θ))⟩

/-- The twisted bundle of `n` at the trivial torus bundle is `θ`. -/
theorem nonempty_twistedBundle_trivial_iso {C : Over (Spec (CommRingCat.of k))}
    (S : Over (Spec (CommRingCat.of k))) (θ : C.left.Modules) :
    Nonempty (Bun.twistedBundle (glTwo k).radicalComodule θ
        ⟨S, SchemeTorsor.trivial (scheme k (ℤ × ℤ)) (C ⊗ S)⟩ ≅
      (pullback (Limits.pullback.fst C.hom S.hom)).obj θ) := by
  obtain ⟨e⟩ := nonempty_character_iso_radicalComodule (k := k)
  let T := SchemeTorsor.trivial (scheme k (ℤ × ℤ)) (C ⊗ S)
  obtain ⟨b⟩ := nonempty_trivial_line_iso (C ⊗ S) ((1, -1) : ℤ × ℤ)
  let b' : T.associatedBundle (glTwo k).radicalComodule ≅ structureModule (C ⊗ S).left :=
    ((associatedBundleFunctor (C ⊗ S).hom T.proj.left T.schemeAct
      T.schemeAct_proj).mapIso e).symm ≪≫ b
  exact ⟨tensorMapIso b' (Iso.refl _) ≪≫ tensorUnitIso _⟩

/-- Where `θ ⊗ θ` is not trivial, the torus bundles `ρ(ω)` and the trivial one have different
twisted bundles of `n`. -/
theorem isEmpty_twistedBundle_radical_iso {C : Over (Spec (CommRingCat.of k))}
    {θ : C.left.Modules} (hθ : θ.IsLocallyFreeOfRank 1)
    (h : IsEmpty (tensorObj θ θ ≅ structureModule C.left))
    {S : Over (Spec (CommRingCat.of k))} (j : C ⟶ C ⊗ S) (hj : j ≫ fst C S = 𝟙 C)
    {F : SchemeTorsor (glTwo k).torusGroup (C ⊗ S)}
    (hF : IsRhoTorsor (glTwo k) ((pullback (Limits.pullback.fst C.hom S.hom)).obj θ) F) :
    IsEmpty (Bun.twistedBundle (glTwo k).radicalComodule θ ⟨S, F⟩ ≅
      Bun.twistedBundle (glTwo k).radicalComodule θ
        ⟨S, SchemeTorsor.trivial (scheme k (ℤ × ℤ)) (C ⊗ S)⟩) := by
  refine ⟨fun i => not_nonempty_iff.mpr h ?_⟩
  obtain ⟨a⟩ := nonempty_twistedBundle_radical_iso hθ (Iso.refl _) hF
  obtain ⟨b⟩ := nonempty_twistedBundle_trivial_iso S θ
  have hi := hθ.isInvertible
  have hj' : j.left ≫ Limits.pullback.fst C.hom S.hom = 𝟙 _ := congrArg CommaMorphism.left hj
  have key : LineClass.pullback (Limits.pullback.fst C.hom S.hom)
      (LineClass.mk _ ((hi.tensorObj hi).tensorObj hi)) =
        LineClass.pullback (Limits.pullback.fst C.hom S.hom) (LineClass.mk _ hi) :=
    LineClass.mk_eq_mk_iff.2 ⟨a.symm ≪≫ i ≪≫ b⟩
  have key' := congrArg (LineClass.pullback j.left) key
  rw [LineClass.pullback_pullback, LineClass.pullback_pullback, hj', LineClass.pullback_id,
    LineClass.pullback_id, ← LineClass.mk_mul_mk (hi.tensorObj hi) hi, mul_eq_right] at key'
  exact LineClass.mk_eq_one_iff.1 key'

end FurtherNotions.TwistedBundle

end
