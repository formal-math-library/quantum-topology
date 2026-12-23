import Canon.ClassicalLanglands.TorsorMap
import Canon.Lemmas.ClassicalLanglands.SchemeTorsor.Points
import Canon.RingTheory.HopfAlgebra.Points
import Canon.LanglandsStatement.SatakeFunctor.DiscSections

/-!
# Points of a group and sections of its torsors

The points of an affine group on the spectrum of an algebra are its points in the algebra, and two
sections of a torsor differ by exactly one point of the group; so a torsor that is pulled back
from one with a section has exactly one section over it.

## Main definitions

* `LanglandsTheory.testPointsEquiv`: points on a test scheme as points in an isomorphic algebra.

## Main results

* `LanglandsTheory.existsUnique_lift_act`: simple transitivity on sections.
* `LanglandsTheory.existsUnique_restricted_section`: restriction of sections.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry WithConv
open LanglandsStatement (testScheme testHom hopfGroup)
open scoped MonObj

namespace LanglandsTheory

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]

/-- Multiplication of points on the spectrum is convolution. -/
theorem algHomEquivSpec_symm_mul {T : Type u} [CommRing T] [Algebra k T]
    (m m' : (Spec (.of T)).asOver (Spec (.of k)) ⟶ (Spec (.of H)).asOver (Spec (.of k))) :
    algHomEquivSpec.symm (m * m') =
      (toConv (algHomEquivSpec.symm m) * toConv (algHomEquivSpec.symm m')).ofConv := by
  apply algHomEquivSpec.injective
  rw [Equiv.apply_symm_apply, algHomEquivSpec_mul]
  simp

/-- The points of the group on a test scheme are its points in an isomorphic algebra. -/
def testPointsEquiv {R : CommAlgCat.{u} k} {L : Type u} [CommRing L] [Algebra k L]
    (φ : R ≃ₐ[k] L) : (testScheme R ⟶ hopfGroup k H) ≃* HopfAlgebra.Points k H L where
  toFun m := HopfAlgebra.Points.ofAlgHom k H (φ.toAlgHom.comp (algHomEquivSpec.symm m))
  invFun g := algHomEquivSpec (φ.symm.toAlgHom.comp g.val.ofConv)
  left_inv m := (congrArg algHomEquivSpec (AlgHom.ext fun _ => φ.symm_apply_apply _)).trans
    (algHomEquivSpec.apply_symm_apply m)
  right_inv g := Units.ext (WithConv.ext (AlgHom.ext fun a =>
    (congrArg φ (congrArg (fun f : H →ₐ[k] R => f a) (algHomEquivSpec.symm_apply_apply
      (φ.symm.toAlgHom.comp g.val.ofConv)))).trans (φ.apply_symm_apply _)))
  map_mul' m m' :=
    (congrArg (fun g => HopfAlgebra.Points.ofAlgHom k H (φ.toAlgHom.comp g))
      (algHomEquivSpec_symm_mul (T := R) m m')).trans
      (Units.ext (congrArg toConv (AlgHom.comp_convMul_distrib φ.toAlgHom
        (toConv (algHomEquivSpec.symm m)) (toConv (algHomEquivSpec.symm m')))))

/-- The point of an algebra map. -/
theorem testPointsEquiv_algHomEquivSpec {R : CommAlgCat.{u} k} {L : Type u} [CommRing L]
    [Algebra k L] (φ : R ≃ₐ[k] L) (f : H →ₐ[k] R) :
    testPointsEquiv φ (algHomEquivSpec f) =
      HopfAlgebra.Points.ofAlgHom k H (φ.toAlgHom.comp f) :=
  congrArg (fun g => HopfAlgebra.Points.ofAlgHom k H (φ.toAlgHom.comp g))
    (algHomEquivSpec.symm_apply_apply f)

/-- Restriction of points is the map of points. -/
theorem testPointsEquiv_comp {R R' : CommAlgCat.{u} k} {L L' : Type u} [CommRing L] [Algebra k L]
    [CommRing L'] [Algebra k L'] {φ : R ≃ₐ[k] L} {ψ : R' ≃ₐ[k] L'} {f : R ⟶ R'}
    {g : L →ₐ[k] L'} (h : ∀ r, ψ (f.hom r) = g (φ r)) (m : testScheme R ⟶ hopfGroup k H) :
    testPointsEquiv ψ (testHom f ≫ m) = HopfAlgebra.pointsMap k H g (testPointsEquiv φ m) := by
  let a : H →ₐ[k] R := algHomEquivSpec.symm m
  have e : algHomEquivSpec.symm (testHom f ≫ m) = f.hom.comp a :=
    algHomEquivSpec.symm_apply_eq.2 (((congrArg (testHom f ≫ ·)
      (algHomEquivSpec.apply_symm_apply m)).symm).trans (algHomEquivSpec_comp f.hom a).symm)
  exact (congrArg (fun b => HopfAlgebra.Points.ofAlgHom k H (ψ.toAlgHom.comp b)) e).trans
    (Units.ext (congrArg toConv (AlgHom.ext fun x => h (a x))))

section Sections

variable {B : Scheme.{u}} {G : Over B} [GrpObj G] {Y Y' : Over B}

/-- The group acts simply transitively on the maps into a torsor over one map to the base. -/
theorem existsUnique_lift_act (Q : SchemeTorsor G Y) {T : Over B} (x y : T ⟶ Q.tot)
    (h : x ≫ Q.proj = y ≫ Q.proj) : ∃! g : T ⟶ G, lift x g ≫ Q.act = y := by
  let z := Q.isPullback.lift y x h.symm
  have hz₁ : z ≫ Q.act = y := Q.isPullback.lift_fst _ _ _
  have hz₂ : z ≫ fst Q.tot G = x := Q.isPullback.lift_snd _ _ _
  have hz : lift x (z ≫ snd Q.tot G) = z := by
    rw [← hz₂, ← comp_lift, lift_fst_snd, Category.comp_id]
  refine ⟨z ≫ snd Q.tot G, by dsimp only; rw [hz, hz₁], fun g hg => ?_⟩
  have : lift x g = z := Q.isPullback.hom_ext (hg.trans hz₁.symm) ((lift_fst x g).trans hz₂.symm)
  rw [← this, lift_snd]

/-- A section of a torsor has exactly one restriction to an inverse image of it. -/
theorem existsUnique_restricted_section {f : Y' ⟶ Y} {Q : SchemeTorsor G Y'}
    {P : SchemeTorsor G Y} (e : SchemeTorsor.MapOver f Q P) (s : Y ⟶ P.tot)
    (hs : s ≫ P.proj = 𝟙 Y) :
    ∃! F : Y' ⟶ Q.tot, F ≫ Q.proj = 𝟙 Y' ∧ F ≫ e.hom = f ≫ s :=
  ⟨e.isPullback.lift (f ≫ s) (𝟙 Y') (by rw [Category.assoc, hs, Category.comp_id, Category.id_comp]),
    ⟨e.isPullback.lift_snd _ _ _, e.isPullback.lift_fst _ _ _⟩,
    fun F hF => e.isPullback.hom_ext (hF.2.trans (e.isPullback.lift_fst _ _ _).symm)
      (hF.1.trans (e.isPullback.lift_snd _ _ _).symm)⟩

/-- A section moved by a point restricts to the restriction moved by the restricted point. -/
theorem lift_act_restricted {f : Y' ⟶ Y} {Q : SchemeTorsor G Y'} {P : SchemeTorsor G Y}
    (e : SchemeTorsor.MapOver f Q P) {F : Y' ⟶ Q.tot} {s : Y ⟶ P.tot} (g : Y ⟶ G)
    (hF : F ≫ Q.proj = 𝟙 Y' ∧ F ≫ e.hom = f ≫ s) :
    (lift F (f ≫ g) ≫ Q.act) ≫ Q.proj = 𝟙 Y' ∧
      (lift F (f ≫ g) ≫ Q.act) ≫ e.hom = f ≫ lift s g ≫ P.act := by
  constructor
  · rw [Category.assoc, SchemeTorsor.act, Q.act_proj, lift_fst_assoc, hF.1]
  · rw [Category.assoc, e.act_hom, comp_lift_assoc, lift_fst_assoc, lift_snd, hF.2, comp_lift_assoc]

end Sections

end LanglandsTheory
