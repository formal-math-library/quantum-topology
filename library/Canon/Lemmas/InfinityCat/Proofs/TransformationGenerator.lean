import Canon.Lemmas.InfinityCat.Proofs.TransformationShift
import Canon.Lemmas.CategoryTheory.Triangulated.IsoDetection
import Canon.Lemmas.InfinityCat.Stable.Additive.ZeroObject
import Canon.Lemmas.InfinityCat.Stable.CompactGeneratorDetects
import Canon.Lemmas.InfinityCat.Stable.PretriangulatedStructure
import Canon.Lemmas.InfinityCat.Stable.SuspensionShift

/-!
# Transformations of exact functors into a compactly generated stable quasicategory

A transformation of functors between stable quasicategories that preserve pushouts and zero
objects is invertible as soon as composition with each of its components is bijective on the
morphisms out of a compact generator of the target: as the transformation commutes with the
shifts, composition is then bijective on the morphisms out of all shifts of the generator.

See more: Lurie, *Higher algebra*, Section 1.4.4.

## Main results

* `InfinityCat.isInvertibleTransformation_of_bijective_of_isCompactGenerator`
-/

universe w u

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory

/-- Composition with the image of a morphism under a fully faithful functor is bijective on the
morphisms out of an image exactly when composition with the morphism is bijective. -/
theorem bijective_comp_iff_of_fullyFaithful {A B : Type*} [Category* A] [Category* B] (S : A ⥤ B)
    [S.Full] [S.Faithful] {G M N : A} {G' M' N' : B} (a : G' ≅ S.obj G) (b : M' ≅ S.obj M)
    (b' : N' ≅ S.obj N) {t : M ⟶ N} {t' : M' ⟶ N'} (h : t' ≫ b'.hom = b.hom ≫ S.map t) :
    Function.Bijective (fun γ : G' ⟶ M' => γ ≫ t') ↔
      Function.Bijective fun γ : G ⟶ M => γ ≫ t := by
  let eM : (G ⟶ M) ≃ (G' ⟶ M') :=
    (Functor.FullyFaithful.ofFullyFaithful S).homEquiv.trans (a.symm.homCongr b.symm)
  let eN : (G ⟶ N) ≃ (G' ⟶ N') :=
    (Functor.FullyFaithful.ofFullyFaithful S).homEquiv.trans (a.symm.homCongr b'.symm)
  rw [← eM.bijective.of_comp_iff, ← eN.bijective.of_comp_iff']
  refine Iff.of_eq (congrArg Function.Bijective (funext fun γ => ?_))
  simp [eM, eN, ← cancel_mono b'.hom, h]

end CategoryTheory

open SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityFoundations
open CategoryTheory.Pretriangulated

noncomputable section

namespace InfinityCat

/-- **A transformation of exact functors is invertible if it is bijective on a compact
generator.** -/
theorem isInvertibleTransformation_of_bijective_of_isCompactGenerator [UnivLE.{w, u}]
    {C D : SSet.QCat.{u}} (hC : IsStableCategory C.obj) (hD : IsStableCategory D.obj)
    (hC' : HasColimitsOfShape (Λ[2, 0] : SSet.{u}) C.obj) {f g : C ⟶ D}
    (hf : PreservesColimitsOfShape (Λ[2, 0] : SSet.{u}) f.hom)
    (hf₀ : ∀ x, IsZeroVertex C.obj x → IsZeroVertex D.obj (f.hom.app _ x))
    (hg : PreservesColimitsOfShape (Λ[2, 0] : SSet.{u}) g.hom)
    (hg₀ : ∀ x, IsZeroVertex C.obj x → IsZeroVertex D.obj (g.hom.app _ x))
    (h : C.obj ⊗ Δ[1] ⟶ D.obj) (h₀ : ι₀ ≫ h = f.hom) (h₁ : ι₁ ≫ h = g.hom)
    {x : D.obj _⦋0⦌} (hx : IsCompactGenerator.{w} x)
    (hbij : ∀ c : C.obj _⦋0⦌, Function.Bijective fun γ :
        (Truncated.HomotopyCategory.mk (V := (truncation 2).obj D.obj) x ⟶
          Truncated.HomotopyCategory.mk (f.hom.app _ c)) =>
      γ ≫ Truncated.HomotopyCategory.homMk (MapEdge.component h h₀ h₁ c).toTruncated) :
    IsInvertibleTransformation h := by
  have := hC.quasicategory
  have := hD.quasicategory
  let := hasZeroObject_hoFunctor hC.exists_zero
  let := hasZeroObject_hoFunctor hD.exists_zero
  let := hoPreadditive hC
  let := hoPreadditive hD
  let := suspensionHasShift hC
  let := suspensionHasShift hD
  let := additive_shiftFunctor_hoFunctor hC
  let := additive_shiftFunctor_hoFunctor hD
  let := cofiberPretriangulated hD (suspensionShiftIso hD)
  obtain ⟨e, e', he⟩ := exists_shiftOneIso_natural hf hf₀ hg hg₀ (suspensionShiftIso hC)
    (suspensionShiftIso hD) hC.exists_zero hC' h h₀ h₁
  let F := (hoFunctor.map f.hom).toFunctor
  let G := (hoFunctor.map g.hom).toFunctor
  let τ : F ⟶ G := TwoCells.homotopyNatTrans h h₀ h₁
  let sC := shiftFunctor (hoFunctor.obj C.obj) (1 : ℤ)
  let sD := shiftFunctor (hoFunctor.obj D.obj) (1 : ℤ)
  let P (n : ℤ) : Prop :=
    ∀ X, Function.Bijective fun γ : (hoObj x)⟦n⟧ ⟶ F.obj X => γ ≫ τ.app X
  have hsucc : ∀ n : ℤ, P n ↔ P (n + 1) := fun n => by
    let a : (hoObj x : hoFunctor.obj D.obj)⟦n + 1⟧ ≅ sD.obj ((hoObj x)⟦n⟧) :=
      (shiftFunctorAdd' _ n (1 : ℤ) (n + 1) rfl).app (hoObj x)
    refine ⟨fun hn X => ?_, fun hn X =>
      (bijective_comp_iff_of_fullyFaithful sD a (e.app X) (e'.app X) (he X)).1 (hn _)⟩
    let i := sC.objObjPreimageIso X
    refine (bijective_comp_iff_of_fullyFaithful (𝟭 _) (Iso.refl _) (F.mapIso i) (G.mapIso i)
      (τ.naturality i.hom).symm).1 ?_
    exact (bijective_comp_iff_of_fullyFaithful sD a (e.app _) (e'.app _) (he _)).2 (hn _)
  have hzero : P 0 := fun X => by
    obtain ⟨c, rfl⟩ := Truncated.HomotopyCategory.mk_surjective (V := (truncation 2).obj C.obj) X
    exact (bijective_comp_iff_of_fullyFaithful (𝟭 _) ((shiftFunctorZero _ ℤ).app (hoObj x))
      (Iso.refl _) (Iso.refl _) (by simp; rfl)).2 (hbij c)
  have hP : ∀ n, P n := fun n => by
    induction n with
    | zero => exact hzero
    | succ m ih => exact (hsucc _).1 ih
    | pred m ih => exact (hsucc _).2 (by simpa using ih)
  refine (MapEdge.isInvertibleTransformation_iff h h₀ h₁).2 fun c => ?_
  exact CategoryTheory.Triangulated.isIso_of_bijective_of_detects
    (fun n : ℤ => (hoObj x : hoFunctor.obj D.obj)⟦n⟧)
    (fun n m => ⟨n + m, ⟨(shiftFunctorAdd (hoFunctor.obj D.obj) n m).app (hoObj x)⟩⟩)
    (fun Z hZ => isZero_of_isCompactGenerator hD (fun _ => Iff.rfl) hx hZ)
    _ fun n => hP n (Truncated.HomotopyCategory.mk c)

end InfinityCat

end
