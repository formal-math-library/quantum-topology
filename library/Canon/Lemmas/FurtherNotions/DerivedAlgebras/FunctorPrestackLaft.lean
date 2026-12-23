import Canon.DerivedGeometry.LocallyAlmostFiniteType
import Canon.Lemmas.CommAlgCat.FinitePresentationColimit
import Canon.Lemmas.DerivedGeometry.AnimatedDG.PiZeroAdjunction
import Canon.Lemmas.DerivedGeometry.FunctorPrestack
import Canon.Lemmas.DerivedGeometry.HomotopyGroups.DiscreteGroups
import Canon.Lemmas.DerivedGeometry.Laft.UnderPrestack
import Canon.Lemmas.DerivedGeometry.ReducedPoints.LaftPoints
import Canon.Lemmas.InfinityCat.AdjunctionComposition
import Canon.Lemmas.InfinityCat.ElementsOverCone
import Canon.Lemmas.InfinityCat.LocalTrivialFibration
import Canon.Lemmas.InfinityCat.RightAdjointAccessible.Comparison
import Canon.Lemmas.LanglandsSpectral.SL.FilteredElements
import Canon.Lemmas.SatakeTheory.IndCompletion.FilteredColimitsNerve

/-!
# Functors on commutative algebras as prestacks locally almost of finite type

A functor `F` from commutative algebras to sets gives the prestack `A ↦ F(π₀ A)`. It is convergent,
since an animated algebra and its truncations have the same `π₀`, and it preserves filtered colimits
of truncated algebras when `F` preserves filtered colimits, since `π₀` does. So maps out of an
algebra of finite presentation give a prestack locally almost of finite type, for instance the
affine line `A ↦ π₀ A`.

## Main results

* `FurtherNotions.DerivedAlgebras.isConvergent_functorPrestack`
* `FurtherNotions.DerivedAlgebras.isColimitCocone_piZero`: colimits of truncated algebras on `π₀`.
* `FurtherNotions.DerivedAlgebras.preservesFilteredColimitsOfTruncated_functorPrestack`
* `FurtherNotions.DerivedAlgebras.isLocallyAlmostOfFiniteType_functorPrestack`
* `FurtherNotions.DerivedAlgebras.preservesFilteredColimits_coyoneda`,
  `FurtherNotions.DerivedAlgebras.preservesFilteredColimits_forget`: examples of such functors.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat
open Limits DerivedGeometry DerivedGeometry.animatedAlgebras

noncomputable section

namespace FurtherNotions.DerivedAlgebras

variable {k : Type u} [CommRing k]

/-- Maps from an algebra of finite presentation preserve filtered colimits. -/
theorem preservesFilteredColimits_coyoneda (R : CommAlgCat.{u} k) [Algebra.FinitePresentation k R] :
    PreservesFilteredColimits (coyoneda.obj (op R)) := by
  refine ⟨fun J _ _ => ⟨fun {G} => ⟨fun {d} hd =>
    ⟨Types.FilteredColimit.isColimitOf' _ _ (fun f => ?_) fun i f g h => ?_⟩⟩⟩⟩
  · obtain ⟨j, g, hg⟩ := CommAlgCat.exists_stage_of_finitePresentation hd f.hom
    exact ⟨j, CommAlgCat.ofHom g, CommAlgCat.hom_ext (AlgHom.ext fun x => (hg x).symm)⟩
  · have : Algebra.FiniteType k R := inferInstance
    obtain ⟨j, e, he⟩ := CommAlgCat.exists_stage_eq_of_finiteType hd
      (a := Algebra.ofId k (G.obj i)) f.hom g.hom f.hom.commutes g.hom.commutes
      fun x => congrArg (fun φ => φ.hom x) h
    exact ⟨j, e, CommAlgCat.hom_ext (AlgHom.ext he)⟩

/-- The underlying sets of algebras preserve filtered colimits. -/
theorem preservesFilteredColimits_forget : PreservesFilteredColimits (forget (CommAlgCat.{u} k)) :=
  ⟨fun _ _ _ => ⟨⟨fun hd =>
    ⟨isColimitOfPreserves (forget CommRingCat.{u}) (CommAlgCat.isColimitRings hd)⟩⟩⟩⟩

variable (F : CommAlgCat.{u} k ⥤ Type u)

/-- The functor with values in the next universe. -/
abbrev liftValues : CommAlgCat.{u} k ⥤ Type (u + 1) :=
  F ⋙ uliftFunctor.{u + 1}

/-- The elements of a functor are those of the functor with values in the next universe. -/
def liftElementsIso :
    (nerve F.Elements : SSet.{u + 1}) ≅ nerve (liftValues F).Elements where
  hom := nerveMap
    { obj := fun x => ⟨x.1, ⟨x.2⟩⟩
      map := fun f => CategoryOfElements.homMk _ _ f.1 (ULift.ext _ _ f.2) }
  inv := nerveMap
    { obj := fun x => ⟨x.1, x.2.down⟩
      map := fun f => CategoryOfElements.homMk _ _ f.1 (congrArg ULift.down f.2) }
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- The points of the prestack of a functor are its elements along `π₀`. -/
theorem isPullback_functorPrestack :
    IsPullback (((fibreProduct (ClassicalPrestack.ofFunctor F).pointsProjection (piZero k)).ι ≫
        fst _ _) ≫ (liftElementsIso F).hom) (functorPrestack F).proj
      (nerveMap (CategoryOfElements.π (liftValues F))) (piZero k) := by
  have h : IsPullback (liftElementsIso F).hom (nerveMap (CategoryOfElements.π F))
      (nerveMap (CategoryOfElements.π (liftValues F))) (𝟙 _) :=
    IsPullback.of_horiz_isIso ⟨rfl⟩
  have h' := (isPullback_fibreProduct
    (ClassicalPrestack.ofFunctor F).pointsProjection (piZero k)).paste_horiz h
  rw [Category.comp_id] at h'
  exact h'

/-- The prestack of a functor as elements along `π₀`. -/
def functorPrestackIso : (functorPrestack F).obj ≅ nerveElements (piZero k) (liftValues F) :=
  Over.isoMk ((isPullback_functorPrestack F).flip.isoIsPullback _ _ (IsPullback.of_hasPullback _ _))
    (IsPullback.isoIsPullback_hom_fst _ _ _ _)

/-- An edge that is bijective on homotopy groups of degree zero is invertible on `π₀`. -/
theorem isIso_baseHom_piZero {A B : (animatedAlgebras k) _⦋0⦌} (e : SSet.Edge A B)
    (he : Function.Bijective (homotopyGroupMap 0 e.edge (Fin.zero_le (1 : Fin 2)))) :
    IsIso (baseHom (piZero k) e) := by
  have : IsIso (e.map (piZero k)).edge.hom :=
    (ConcreteCategory.isIso_iff_bijective _).2 (bijective_piZeroChain_map _ _ he)
  change IsIso (eqToHom _ ≫ (e.map (piZero k)).edge.hom ≫ eqToHom _)
  infer_instance

/-- The edges of the shape of a tower out of its cone point. -/
def towerEdgeTo (x : towerShape.{u} _⦋0⦌) :
    SSet.Edge (nerveEquiv.symm (AsSmall.up.obj WithInitial.star) : towerShape.{u} _⦋0⦌) x :=
  (nerve.edgeMk (AsSmall.up.map
    (WithInitial.starInitial.to (AsSmall.down.obj (nerveEquiv x))))).ofEq rfl
      (nerveEquiv.symm_apply_apply x)

/-- They commute with the edges of the shape. -/
theorem nonempty_compStruct_towerEdgeTo {x x' : towerShape.{u} _⦋0⦌} (f : SSet.Edge x x') :
    Nonempty (SSet.Edge.CompStruct (towerEdgeTo x) f (towerEdgeTo x')) := by
  obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective x
  obtain ⟨a', rfl⟩ := nerveEquiv.symm.surjective x'
  obtain ⟨g, rfl⟩ := nerve.edgeMk_surjective f
  obtain ⟨t⟩ := (nerve.nonempty_compStruct_iff
    (AsSmall.up.map (WithInitial.starInitial.to (AsSmall.down.obj a))) g
    (AsSmall.up.map (WithInitial.starInitial.to (AsSmall.down.obj a')))).2
      (ULift.ext _ _ (WithInitial.starInitial.hom_ext _ _))
  exact ⟨SSet.Edge.CompStruct.mk t.simplex t.d₂ t.d₀ t.d₁⟩

/-- **The prestack of a functor on commutative algebras is convergent.** -/
theorem isConvergent_functorPrestack : Prestack.IsConvergent (functorPrestack F) := fun T hT => by
  have : IsIso (functorPrestackIso F).hom.left :=
    inferInstanceAs (IsIso ((Over.forget _).map (functorPrestackIso F).hom))
  refine (isLocalAlong_iff_of_rlp (functorPrestackIso F).hom
    (leftFibrations_elementsOver (piZero k) _) (MorphismProperty.of_isIso _ _) _).2 ?_
  rw [isLocalAlong_iff_isEquivalence_precomp]
  refine isEquivalence_precomp_elementsOver_of_cone (piZero k) (liftValues F)
    towerInclusion T rfl _ towerEdgeTo (fun _ _ f => nonempty_compStruct_towerEdgeTo f)
    fun s hs => ?_
  let ρ := fun l => baseHom (piZero k) ((towerEdgeTo (towerInclusion.app _ l)).map T)
  have hρ : ∀ l, IsIso (ρ l) := nerveEquiv.symm.surjective.forall.2 fun ⟨⟨n⟩⟩ =>
    isIso_baseHom_piZero _ ((hT n).2 0 (Nat.zero_le n))
  let o : nerve (AsSmall.{u + 1} ℕᵒᵖ) _⦋0⦌ := nerveEquiv.symm (AsSmall.up.obj (op 0))
  have hf : ∀ l, ∃ f : SSet.Edge l o,
      ρ l ≫ baseHom (piZero k) ((f.map towerInclusion).map T) = ρ o :=
    nerveEquiv.symm.surjective.forall.2 fun ⟨⟨n⟩⟩ => by
      let f : SSet.Edge (X := nerve (AsSmall.{u + 1} ℕᵒᵖ)) (nerveEquiv.symm ⟨⟨n⟩⟩) o :=
        nerve.edgeMk (AsSmall.up.map (homOfLE (Nat.zero_le n)).op)
      obtain ⟨t⟩ := nonempty_compStruct_towerEdgeTo (f.map towerInclusion)
      exact ⟨f, nerve.homEquiv_comp ((t.map T).map (piZero k))⟩
  have hb : ∀ {A B : CommAlgCat.{u} k} (φ : A ⟶ B), IsIso φ →
      Function.Bijective ((liftValues F).map φ) := fun φ _ =>
    (isIso_iff_bijective _).1 inferInstance
  obtain ⟨a, ha⟩ := (hb (ρ o) (hρ o)).2 (s o)
  refine ⟨a, fun l => ?_, fun a' ha' => (hb (ρ o) (hρ o)).1 ((ha' o).trans ha.symm)⟩
  obtain ⟨f, hf⟩ := hf l
  let g := baseHom (piZero k) ((f.map towerInclusion).map T)
  have hg : IsIso g := by
    have := hρ l
    have : IsIso (ρ l ≫ g) := hf.symm ▸ hρ o
    exact IsIso.of_isIso_comp_left (ρ l) g
  refine (hb g hg).1 ((Functor.map_comp_apply (liftValues F) (ρ l) g a).symm.trans ?_)
  exact (congrArg (fun φ => (liftValues F).map φ a) hf).trans (ha.trans (hs l o f).symm)

/-- `π₀` takes colimits of truncated algebras to colimits. -/
theorem isColimitCocone_piZero {n : ℕ} {K : SSet.{u + 1}}
    {h : K ⊗ Δ[1] ⟶ (truncated (k := k) n : SSet.{u + 1})}
    {x : (truncated (k := k) n : SSet.{u + 1}) _⦋0⦌} (hh : InfinityCat.IsColimitCocone h x) :
    InfinityCat.IsColimitCocone (h ≫ (truncated n).ι ≫ piZero k) ((piZero k).app _ x.1) := by
  obtain ⟨adj⟩ := nonempty_adjunction_piZero k
  let adj' := adj.restrict (P := {A | IsTruncated n A}) (Q := Set.univ) (fun _ _ => trivial)
    fun y _ m hm => by
      obtain ⟨m, rfl⟩ : ∃ l, m = l + 1 := ⟨m - 1, (Nat.succ_pred_eq_of_pos (by omega)).symm⟩
      exact DiscreteValues.subsingleton_homotopyGroup m (m := op ⦋0⦌) y 0
  have h₁ := adj'.isColimitCocone_comp hh
  let Q := InfinityCat.fullSubcomplex (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) Set.univ
  let j : (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) ⟶ Q :=
    Subcomplex.lift (𝟙 _) (range_le_fullSubcomplex (𝟙 _) fun _ => Set.mem_univ _)
  have : IsIso Q.ι := ⟨j, (cancel_mono Q.ι).1 (by simp [j]), Subcomplex.lift_ι _ _⟩
  have h₂ := (isColimitCocone_comp_iso_iff Q.ι _ _).2 h₁
  exact h₂

/-- A functor that preserves filtered colimits has their elements at the stages. -/
theorem exists_stage_of_preservesFilteredColimits [PreservesFilteredColimits F] (J : Type u)
    [SmallCategory J] [IsFiltered J] (G : J ⥤ CommAlgCat.{u} k) (d : Cocone G) (hd : IsColimit d) :
    (∀ a : (liftValues F).obj d.pt, ∃ (j : J) (b : (liftValues F).obj (G.obj j)),
      (liftValues F).map (d.ι.app j) b = a) ∧
        ∀ (j : J) (b b' : (liftValues F).obj (G.obj j)),
          (liftValues F).map (d.ι.app j) b = (liftValues F).map (d.ι.app j) b' →
          ∃ (j' : J) (f : j ⟶ j'), (liftValues F).map (G.map f) b =
            (liftValues F).map (G.map f) b' := by
  have h := isColimitOfPreserves F hd
  refine ⟨fun a => ?_, fun j b b' hb => ?_⟩
  · obtain ⟨j, b, hb⟩ := Types.jointly_surjective_of_isColimit h a.down
    exact ⟨j, ⟨b⟩, ULift.ext _ _ hb⟩
  · obtain ⟨j', f, hf⟩ := (Types.FilteredColimit.isColimit_eq_iff' h b.down b'.down).1
      (congrArg ULift.down hb)
    exact ⟨j', f, ULift.ext _ _ hf⟩

/-- **The prestack of a functor that preserves filtered colimits preserves those of truncated
algebras.** -/
theorem preservesFilteredColimitsOfTruncated_functorPrestack [PreservesFilteredColimits F] (n : ℕ) :
    Prestack.PreservesFilteredColimitsOfTruncated n (functorPrestack F) := by
  intro J _ _ h x hh
  refine (SSet.Ulift.isWeakEquivalence_iff_higherCat _).2
    ((Prestack.isWeakEquivalence_fst_iff_pointsAtStart _ _ rfl).1 ?_)
  let r : (truncated (k := k) n : SSet.{u + 1}) ⟶ nerve (CommAlgCat.{u} k) :=
    (truncated n).ι ≫ piZero k
  let h₀ := snd (Δ[0] : SSet.{u + 1}) (nerve (AsSmall.{u + 1} J)) ▷ Δ[1] ≫ h
  let F' := liftValues F
  have := IsFiltered.of_equivalence (AsSmall.equiv.{u, u, u + 1} (C := J))
  have : Small.{u} (AsSmall.{u + 1} J) := inferInstanceAs (Small.{u} (ULift J))
  have : LocallySmall.{u} (AsSmall.{u + 1} J) :=
    ⟨fun a b => inferInstanceAs (Small.{u} (ULift (AsSmall.down.obj a ⟶ AsSmall.down.obj b)))⟩
  have := small_nerve_obj_of_locallySmall.{u} (AsSmall.{u + 1} J)
  have hw := (isWeakEquivalence_fst_iff_of_isPullback
    ((IsPullback.of_hasPullback (nerveElements r F').hom h₀).paste_horiz
      (IsPullback.of_hasPullback r (nerveMap (CategoryOfElements.π F'))).flip) ι₀).1
    (LanglandsSpectral.isWeakEquivalence_start_nerveElements r F' le_rfl
      SatakeTheory.IndCompletion.isCardinalFiltered_nerve.{u, u + 1, u + 1} hh.1
        (isColimitCocone_piZero hh) (exists_stage_of_preservesFilteredColimits F))
  have key : ∀ m, m ≫ piZero k = h₀ ≫ r → HigherCat.IsWeakEquivalence
      (pullback.fst (pullback.snd (functorPrestack F).proj m) ι₀) := fun m hm => by
    have sq := (IsPullback.of_hasPullback (functorPrestack F).proj m).paste_horiz
      (isPullback_functorPrestack F)
    rw [hm] at sq
    exact (isWeakEquivalence_fst_iff_of_isPullback sq ι₀).2 hw
  exact key _ rfl

/-- **The prestack of a functor that preserves filtered colimits is locally almost of finite
type.** -/
theorem isLocallyAlmostOfFiniteType_functorPrestack [PreservesFilteredColimits F] :
    Prestack.IsLocallyAlmostOfFiniteType (functorPrestack F) :=
  ⟨isConvergent_functorPrestack F, preservesFilteredColimitsOfTruncated_functorPrestack F⟩

end FurtherNotions.DerivedAlgebras
