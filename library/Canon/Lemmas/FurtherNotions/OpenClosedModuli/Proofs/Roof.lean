/-
Open surfaces that are given by cells and by families of surfaces at once.
-/
import Canon.Lemmas.CategoryTheory.Twisted.ComplexesInclusion
import Canon.Lemmas.CategoryTheory.Twisted.Powers
import Canon.Lemmas.CategoryTheory.Twisted.Pullbacks
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.Proofs.QuasiEquivalence

/-!
# A category over cells and moduli spaces

The category of cells of open surfaces and that of chains on the moduli spaces of open surfaces are
quotients of one category, whose morphisms are pairs: a chain of cells, and a chain of surfaces with
filling systems that determines the same chain of filling systems.

## Main definitions

* `FurtherNotions.OpenClosedModuli.Roof`: the category of pairs.
* `FurtherNotions.OpenClosedModuli.roofCells`, `FurtherNotions.OpenClosedModuli.roofChains`: the functors to
  the categories of open–closed surfaces.

## Main results

* `FurtherNotions.OpenClosedModuli.isQuasiFullyFaithful_roofCells`,
  `FurtherNotions.OpenClosedModuli.isQuasiFullyFaithful_roofChains`: both are quasi-isomorphisms on
  morphisms.
-/

universe u

noncomputable section

open CategoryTheory ChainFactorization ChainFactorization.DerivedExtension ChainDGCategory
  DGSymmetricMonoidalCategory

namespace StatementNotions.OpenModuli

/-- A composite of functors that are quasi-isomorphisms on morphisms is one. -/
theorem IsQuasiFullyFaithful.comp {R : Type u} [CommRing R] {A : Type u} [Category.{u} A]
    [Preadditive A] [Linear R A] [ChainDGCategory R A] [DGSymmetricMonoidalCategory R A]
    {B : Type u} [Category.{u} B] [Preadditive B] [Linear R B] [ChainDGCategory R B]
    [DGSymmetricMonoidalCategory R B] {C : Type u} [Category.{u} C] [Preadditive C] [Linear R C]
    [ChainDGCategory R C] [DGSymmetricMonoidalCategory R C]
    {f : DGSymmetricMonoidalFunctor R A B} {g : DGSymmetricMonoidalFunctor R B C}
    (hf : IsQuasiFullyFaithful f) (hg : IsQuasiFullyFaithful g) :
    IsQuasiFullyFaithful (f.comp g) :=
  fun a a' => (hf a a').comp (hg _ _)

/-- A functor that is bijective on morphisms is a quasi-isomorphism on them. -/
theorem IsQuasiFullyFaithful.of_bijective {R : Type u} [CommRing R] {A : Type u} [Category.{u} A]
    [Preadditive A] [Linear R A] [ChainDGCategory R A] [DGSymmetricMonoidalCategory R A]
    {B : Type u} [Category.{u} B] [Preadditive B] [Linear R B] [ChainDGCategory R B]
    [DGSymmetricMonoidalCategory R B] {f : DGSymmetricMonoidalFunctor R A B}
    (h : ∀ a a', Function.Bijective (f.map : (a ⟶ a') → _)) : IsQuasiFullyFaithful f :=
  fun a a' => .of_bijective (LinearMap.ext fun _ => f.map_d _) (h a a')

/-- A map that is onto on simplices is onto on chains. -/
theorem OrientedSimplicialSet.Hom.surjective_mapChains {X Y : OrientedSimplicialSet.{u}}
    {K : Type*} [Field K] {d : ℤ} (φ : X.Hom Y) (h : ∀ n, Function.Surjective (φ.toFun n)) :
    Function.Surjective (φ.mapChains K d) := fun y => by
  have key : (LinearMap.range (φ.mapChains K d)).mkQ = 0 := chains_ext fun σ => by
    obtain ⟨τ, rfl⟩ := h _ σ
    exact (Submodule.Quotient.mk_eq_zero _).2 ⟨_, φ.mapChains_chain τ⟩
  exact (Submodule.Quotient.mk_eq_zero _).1 (LinearMap.congr_fun key y)

section

variable {K : Type u} [Field K] {d : ℤ} {L : Type u} {S T : OrientedCategory L}

instance (F : S.Hom T) (X Y : S.ChainCategory K d) : IsIso ((F.chainFunctor K d).μ X Y) :=
  inferInstanceAs (IsIso (𝟙 (⟨X.boundary.union Y.boundary⟩ : T.ChainCategory K d)))

variable [CharZero K]

instance (X Y : (surfaceCategory L).ChainCategory K d) :
    IsIso ((ModuliChains.ofClasses K d L).μ X Y) :=
  inferInstanceAs (IsIso (𝟙 (⟨X.boundary.union Y.boundary⟩ : ModuliChains K d L)))

variable (D : Universal.DiscSystem T K d) (F : S.Hom T)

instance (X Y : Open K d L) : IsIso (D.functor.μ X Y) :=
  inferInstanceAs (IsIso (𝟙 (tensorObj (Universal.baseObj X) (Universal.baseObj Y))))

/-- The object of the pullback with a given boundary type. -/
abbrev pullbackObj (β : OpenBoundary L) : DGPullback D.functor (F.chainFunctor K d) where
  fst := openObj K d β
  snd := ⟨β⟩
  hom := 𝟙 (⟨β⟩ : T.ChainCategory K d)
  hom_mem := (closedDegZero _).id_mem _
  isIso := inferInstanceAs (IsIso (𝟙 (⟨β⟩ : T.ChainCategory K d)))

/-- The union of two such objects. -/
def pullbackObjUnion (α β : OpenBoundary L) :
    tensorObj (pullbackObj D F α) (pullbackObj D F β) ≅ pullbackObj D F (α.union β) :=
  let a : T.ChainCategory K d := ⟨α⟩
  let b : T.ChainCategory K d := ⟨β⟩
  let Z := pullbackObj D F (α.union β)
  have h : 𝟙 (tensorObj a b) ≫ D.functor.map (𝟙 Z.fst) ≫ 𝟙 (tensorObj a b) =
      tensorHom (𝟙 a) (𝟙 b) ≫ 𝟙 (tensorObj a b) ≫ (F.chainFunctor K d).map (𝟙 Z.snd) := by
    rw [tensorHom_id]
    exact congrArg (𝟙 (tensorObj a b) ≫ ·) ((Category.comp_id _).trans ((D.functor.map_id _).trans
      (((F.chainFunctor K d).map_id _).symm.trans (Category.id_comp _).symm)))
  DGPullback.unionIso (X := pullbackObj D F α) (Y := pullbackObj D F β) (Z := Z)
    (Iso.refl _) (Iso.refl _) h

theorem pullbackObjUnion_mem (α β : OpenBoundary L) :
    closedDegZero _ (pullbackObjUnion D F α β).hom := by
  unfold pullbackObjUnion
  exact DGPullback.closedDegZero_unionIso
    ⟨id_mem (openObj K d (α.union β)), d_id (openObj K d (α.union β))⟩
    ⟨id_mem (⟨α.union β⟩ : S.ChainCategory K d), d_id (⟨α.union β⟩ : S.ChainCategory K d)⟩

end

end StatementNotions.OpenModuli

open StatementNotions.OpenModuli
open SurfaceFamily (orientationTheory isSmooth_orientationTheory)

namespace FurtherNotions.OpenClosedModuli

open CircleCapping (IsPrecapping)

variable (K : Type u) [Field K] [CharZero K] (d : ℤ) (L : Type u)

/-- The functor from cells to chains of filling systems. -/
abbrev toFlags : DGSymmetricMonoidalFunctor K (Open K d L)
    ((fillingFlags (orientationTheory L)).ChainCategory K d) :=
  (Universal.contraction L K d).discSystem.functor

/-- The functor that forgets complex structures. -/
abbrev forgetStructures : DGSymmetricMonoidalFunctor K
    ((flaggedSurfaces (orientationTheory L)).ChainCategory K d)
    ((fillingFlags (orientationTheory L)).ChainCategory K d) :=
  (flaggedSurfacesToFlags (orientationTheory L)).chainFunctor K d

/-- The functor that forgets filling systems, with classes of families of surfaces as values. -/
def toSurfaceClasses : DGSymmetricMonoidalFunctor K
    ((flaggedSurfaces (orientationTheory L)).ChainCategory K d)
    ((StatementNotions.OpenModuli.surfaceCategory L).ChainCategory K d) :=
  ((flaggedSurfacesToSurfaces (orientationTheory L)).chainFunctor K d).comp
    ((orientedFamilyMap L).functor.chainFunctor K d)

instance (X Y : (flaggedSurfaces (orientationTheory L)).ChainCategory K d) :
    IsIso ((toSurfaceClasses K d L).μ X Y) :=
  inferInstanceAs (IsIso ((((flaggedSurfacesToSurfaces (orientationTheory L)).chainFunctor K d).comp
    ((orientedFamilyMap L).functor.chainFunctor K d)).μ X Y))

/-- The functor that forgets filling systems. -/
abbrev forgetFlags : DGSymmetricMonoidalFunctor K
    ((flaggedSurfaces (orientationTheory L)).ChainCategory K d) (ModuliChains K d L) :=
  (toSurfaceClasses K d L).comp (ModuliChains.ofClasses K d L)

instance (X Y : Open K d L) : IsIso ((toFlags K d L).μ X Y) :=
  inferInstanceAs (IsIso ((Universal.contraction L K d).discSystem.functor.μ X Y))

instance (X Y) : IsIso ((forgetStructures K d L).μ X Y) :=
  inferInstanceAs (IsIso (((flaggedSurfacesToFlags (orientationTheory L)).chainFunctor K d).μ X Y))

/-- The category of pairs of a chain of cells and a chain of surfaces with filling systems that have
the same chain of filling systems. -/
abbrev Roof : Type u := DGPullback (toFlags K d L) (forgetStructures K d L)

/-- The projection to the cellular category. -/
abbrev roofCells : DGSymmetricMonoidalFunctor K (Roof K d L) (OpenClosed K d L) :=
  (DGPullback.fstFunctor (toFlags K d L) (forgetStructures K d L)).comp
    (ChainFactorization.openInclusion K d L)

/-- The projection to the chains on moduli spaces. -/
abbrev roofChains : DGSymmetricMonoidalFunctor K (Roof K d L) (OpenClosedChains K d L) :=
  ((DGPullback.sndFunctor (toFlags K d L) (forgetStructures K d L)).comp (forgetFlags K d L)).comp
    (OpenClosedChains.openInclusion K d L)

variable {L} in
/-- A boundary type, as an object of the roof. -/
abbrev roofObj (β : OpenBoundary L) : Roof K d L := pullbackObj _ _ β

instance (X Y : Open K d L) : IsIso ((ChainFactorization.openInclusion K d L).μ X Y) :=
  let s := DerivedExtension.openSplitting K d L
  ⟨s.ν X Y, s.μ_ν X Y, s.ν_μ X Y⟩

instance (X Y : ModuliChains K d L) : IsIso ((OpenClosedChains.openInclusion K d L).μ X Y) :=
  let s := OpenClosedChains.openSplitting K d L
  ⟨s.ν X Y, s.μ_ν X Y, s.ν_μ X Y⟩

theorem isQuasiFullyFaithful_roofCells : IsQuasiFullyFaithful (roofCells K d L) :=
  IsQuasiFullyFaithful.comp (fun X Y => DGPullback.isHomologyIso_left
    (isQuasiFullyFaithful_flaggedSurfacesToFlags d X.snd Y.snd)
      (OrientedSimplicialSet.Hom.surjective_mapChains _ (surjective_flaggedSurfacesToFlags _)))
    (.of_bijective (bijective_map_openInclusion K d L))

theorem isQuasiFullyFaithful_roofChains : IsQuasiFullyFaithful (roofChains K d L) :=
  (IsQuasiFullyFaithful.comp (fun X Y => DGPullback.isHomologyIso_right
    (isQuasiFullyFaithful_discSystem X.fst Y.fst)
    (isQuasiFullyFaithful_flaggedSurfacesToFlags d X.snd Y.snd)
      (OrientedSimplicialSet.Hom.surjective_mapChains _ (surjective_flaggedSurfacesToFlags _)))
    (((isQuasiFullyFaithful_flaggedSurfacesToSurfaces (isSmooth_orientationTheory L) d).comp
      ((orientedFamilyMap L).functor.isQuasiFullyFaithful_of_bijective
        bijective_classMap_orientedFamilyMap)).comp
          (ModuliChains.isQuasiFullyFaithful_ofClasses K d L))).comp
    (.of_bijective (OpenClosedChains.bijective_map_openInclusion K d L))

variable {K d L}

/-- The chain `x` is a surface that turns open boundaries into incoming circles: annuli over the
intervals in `I` and strips. -/
def IsAnnulusChain {α : OpenClosedBoundary L} {γ : OpenBoundary L} (I : Set (Fin γ.1.numOpen))
    (x : SurfaceChains (det K d γ.1 α)) : Prop :=
  ∃ (w : OrientedFamily γ.1 α 0) (e : _) (g : _), IsPrecapping w.1 e g ∧
    Set.range (fun k => e (.inl k)) = I ∧
      classEquiv K d γ.1 α x = OrientedSimplicialSet.chain K d w.cls

end FurtherNotions.OpenClosedModuli
