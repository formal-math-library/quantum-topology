import Canon.Bridge.Proofs.DerivedGeometry.IndProper.Assembly
import Canon.Bridge.Proofs.DerivedGeometry.IndProper.PullbackUniversal
import Canon.InfinityCat.LinearLeftAdjoint
import Canon.Lemmas.DerivedGeometry.IndProper.StrictSquares
import Canon.Lemmas.InfinityCat.LeftAdjointableSquare
import Canon.Lemmas.InfinityCat.Operators.StrictSquareBaseChange

/-!
# Left adjoints of pullback along universally left adjointable maps

Pullback of quasi-coherent sheaves along a universally left adjointable map of prestacks has a
linear left adjoint, and in a commutative square that maps to the fibre product by paths by a
map with equivalent sheaves the left adjoints commute with the pullbacks on the other two sides.

See more: Gaitsgory and Rozenblyum, *A study in derived algebraic geometry*, I.3, 2.2;
Gaitsgory, *Contractibility of the space of rational maps*, 1.5.

## Main results

* `LanglandsSpectral.hasLinearLeftAdjoint_pullback`: existence and the projection formula.
* `LanglandsSpectral.leftAdjointsCommute_of_isEquivalence`: base change.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat MonoidalCategory CartesianMonoidalCategory
open DerivedGeometry DerivedGeometry.Prestack InfinityCat.SymmetricMonoidalInfinityCategory

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [Field k] [CharZero k] {X U V T : Prestack k}

/-- In a commutative square of functors whose constant transformation carries universal arrows
to universal arrows, the left adjoints satisfy base change. -/
theorem satisfiesLeftBaseChange_fst {C D C' D' : SSet.QCat.{u}} {F : C ⟶ D} {G : D ⟶ C}
    {F' : C' ⟶ D'} {G' : D' ⟶ C'} (adj : InfinityCat.Adjunction F G)
    (adj' : InfinityCat.Adjunction F' G') {a : C ⟶ C'} {b : D ⟶ D'} (w : G ≫ a = b ≫ G')
    (h : ∀ (M : ((truncation 2).obj C.obj).HomotopyCategory) (y : D.obj _⦋0⦌)
      (η : M ⟶ (HoCat.functor G).obj (Truncated.HomotopyCategory.mk y)),
      (HoCat.functor G).IsUniversalArrowTo η →
        Functor.IsUniversalArrowTo (HoCat.functor G')
          (N := Truncated.HomotopyCategory.mk (b.hom.app _ y))
          ((HoCat.functor a).map η ≫ eqToHom (congrArg (fun v : D ⟶ C' =>
            Truncated.HomotopyCategory.mk (V := (truncation 2).obj C'.obj) (v.hom.app _ y)) w))) :
    SatisfiesLeftBaseChange adj adj' a b (fst D.obj Δ[1] ≫ (G ≫ a).hom) := by
  refine Adjunction.satisfiesLeftBaseChange_of_isUniversalArrowTo adj adj'
    (ι₀_fst_assoc _ _) ((ι₁_fst_assoc _ _).trans (congrArg (fun v : D ⟶ C' => v.hom) w))
    fun M y η hη => ?_
  exact (congrArg (fun m => Functor.IsUniversalArrowTo (HoCat.functor G')
    (N := Truncated.HomotopyCategory.mk (b.hom.app _ y)) ((HoCat.functor a).map η ≫ m))
    (HoCat.component_fst_eqToHom w _ _ y)).mpr (h M y η hη)

/-- **A linear left adjoint of pullback** along a universally left adjointable map. -/
theorem hasLinearLeftAdjoint_pullback {φ : X ⟶ V} (hφ : IsUniversallyLeftAdjointable φ) :
    HasLinearLeftAdjoint (qcohProj V) (qcohProj X) (Prestack.pullback φ) := by
  have := quasicategory_dgAlgebra k
  have hfam := isCoCartesianFamily_moduleFamilyProj k
  have : InnerFibration (moduleFamilyProj k) := hfam.1.1
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have : Quasicategory (moduleFamily k) := quasicategory_of_innerFibration (moduleFamilyProj k)
  have hQ : ∀ W : Prestack k, Quasicategory (QCoh W : SSet.{u + 1}) := fun W =>
    (isStableCategory_qcoh W).quasicategory
  refine ⟨isSymmetricMonoidal_qcohProj hfam V, isSymmetricMonoidal_qcohProj hfam X,
    isSymMonFunctor_pullback hfam φ,
    hφ.exists_adjunction_underlyingPullback (hQ X) (hQ V), fun l adj => ?_⟩
  exact satisfiesLeftProjectionFormula_of_isLeftAdjointableAt (isEquivalence_toAnimated k)
    hfam (fun R => isSymmetricMonoidal_modProj R) exists_isPresentable_moduleCategory
    (fun R => isStableCategory_moduleCategory R)
    (fun R => ⟨unitObject R, isUnitObject_unitObject R _, isCardinalCompact_unitObject R,
      forall_of_unitObject_of_closed R (isCardinalCompact_shift_unit R)
        (detectsInvertible_unitShifts R)⟩)
    (fun R K hK => isCompatibleWithColimitsOfShape_modProj R K hK)
    exists_adjunction_baseChange
    InfinityFoundations.exists_isTriangulated_hoFunctor φ _ _ _ adj hφ
    (hφ.isLeftAdjointableAt_field (𝟙 V))

/-- **Universal arrows are kept by a square comparable with the fibre product by paths.** -/
theorem isKeptUniversal_of_isEquivalence [InnerFibration (moduleFamilyProj k)]
    [SSet.Quasicategory (moduleFamily k)] {f : X ⟶ V} (hf : IsLeftAdjointableAt f (𝟙 V))
    {g : U ⟶ V} {a : T ⟶ X} {b : T ⟶ U} (w : a ≫ f = b ≫ g)
    [(sheafPullback (fibreProduct.lift a b w)).IsEquivalence]
    {M : qcohHo.obj (op X)} {N : qcohHo.obj (op V)} {η : M ⟶ (sheafPullback f).obj N}
    (hη : (sheafPullback f).IsUniversalArrowTo η) : IsKeptUniversal w η := by
  have := isEquivalence_qcohHo_map_incl g
  have e : fibreProduct.lift a b w ≫ fibreProduct.toPathReplacement f g =
      b ≫ pathReplacement.incl g := by
    rw [show pathReplacement.incl g = fibreProduct.lift g (𝟙 U)
      ((Category.comp_id g).trans (Category.id_comp g).symm) from rfl]
    refine fibreProduct.hom_ext ?_ ?_ ?_
    · rw [Category.assoc, fibreProduct.toPathReplacement_fst, fibreProduct.lift_fst_assoc,
        Category.assoc, fibreProduct.lift_fst, w]
    · rw [Category.assoc, fibreProduct.toPathReplacement_snd, fibreProduct.lift_snd,
        Category.assoc, fibreProduct.lift_snd, Category.comp_id]
    · refine (Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (fibreProduct.toPathReplacement_path f g)).trans ?_)
      refine (fibreProduct.lift_path a b w).trans ?_
      refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
        (fibreProduct.lift_path g (𝟙 U) _))).symm
      rw [w, Category.comp_id]
      exact Category.assoc _ _ _
  have key := (isKeptUniversal_cube_iff (κ := 𝟙 X) (ι := 𝟙 V)
    (κ' := fibreProduct.lift a b w) (ι' := pathReplacement.incl g)
    (fibreProduct.toPathReplacement_proj f g).symm w (by simp) e
    (by rw [fibreProduct.lift_fst, Category.comp_id])
    ((fibreProduct.lift_fst g (𝟙 U)
      ((Category.comp_id g).trans (Category.id_comp g).symm)).trans (Category.comp_id g).symm)
      η).2
      (hf.isKeptUniversal_proj g hη)
  rw [IsKeptUniversal] at key ⊢
  have hn := CategoryTheory.Functor.congr_hom (sheafPullback_id X) η
  simp only [hn, Functor.map_comp, eqToHom_map, Functor.id_map, Category.assoc,
    eqToHom_trans] at key
  exact (Functor.IsUniversalArrowTo.precomp_iff _ _).1 key

set_option maxHeartbeats 1000000 in
/-- **Left adjoints commute with base change** along a commutative square that maps to the fibre
product by paths with equivalent sheaves. -/
theorem leftAdjointsCommute_of_isEquivalence {f : X ⟶ V}
    (hf : IsUniversallyLeftAdjointable f) {g : U ⟶ V} {a : T ⟶ X} {b : T ⟶ U}
    (hb : IsUniversallyLeftAdjointable b) (w : a ≫ f = b ≫ g)
    (hc : (sheafPullback (fibreProduct.lift a b w)).IsEquivalence) :
    LeftAdjointsCommute (underlyingPullback f) (underlyingPullback b) (underlyingPullback a)
      (underlyingPullback g) := by
  have := quasicategory_dgAlgebra k
  have : InnerFibration (moduleFamilyProj k) := (isCoCartesianFamily_moduleFamilyProj k).1.1
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have : Quasicategory (moduleFamily k) := quasicategory_of_innerFibration (moduleFamilyProj k)
  have hQ : ∀ W : Prestack k, Quasicategory (QCoh W : SSet.{u + 1}) := fun W =>
    (isStableCategory_qcoh W).quasicategory
  have hw : underlyingPullback f ≫ underlyingPullback a =
      underlyingPullback g ≫ underlyingPullback b := by
    rw [← underlyingPullback_comp a, ← underlyingPullback_comp b, w]
  obtain ⟨l, ⟨adj⟩⟩ := hf.exists_adjunction_underlyingPullback (hQ X) (hQ V)
  obtain ⟨l', ⟨adj'⟩⟩ := hb.exists_adjunction_underlyingPullback (hQ T) (hQ U)
  exact ⟨hQ X, hQ V, hQ T, hQ U, hw, (Adjunction.isLeftAdjointable_eqToIso_iff adj adj' _).2
    (satisfiesLeftBaseChange_fst adj adj' (ObjectProperty.hom_ext _ hw) fun M y η hη =>
      isKeptUniversal_of_isEquivalence (hf.isLeftAdjointableAt_field (𝟙 V)) w
        (M := M) (N := Truncated.HomotopyCategory.mk y) hη)⟩

end LanglandsSpectral
