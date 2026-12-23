import Canon.DerivedGeometry.PointPrestack
import Canon.DerivedGeometry.SimplicialMonoidalPullback
import Canon.Lemmas.DerivedGeometry.SimplicialModules.MonoidalPullback
import Canon.Lemmas.DerivedGeometry.SimplicialModules.SheafDetection
import Canon.Lemmas.DerivedGeometry.SimplicialModules.PointSheaves
import Canon.Lemmas.HigherCat.Nerve

/-!
# Two points, and sheaves that differ at them

The constant prestack with two values has two maps from the point and the automorphism that
exchanges them.  The free modules on any choice of a set at each value glue to a sheaf, which
pulls back to the free sheaves on these sets.  With a singleton at one value and nothing at the
other this is a kernel that is a unit at one point and no unit at the other.

## Main definitions and results

* `FurtherTheory.IntegralKernel.twoPoints`, with `atPoint` and `swap`.
* `FurtherTheory.IntegralKernel.qcPullback_freeSheaf`: pullback keeps free sheaves.
* `FurtherTheory.IntegralKernel.exists_twisted_kernel`.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat
open DerivedGeometry DerivedGeometry.SimplicialModuleTuple

noncomputable section

namespace FurtherTheory.IntegralKernel

/-- The projection `S × K ⟶ S` is a left fibration when `K` is a Kan complex. -/
theorem leftFibrations_fst (S K : SSet.{u}) [KanComplex K] :
    leftFibrations (fst S K) := by
  intro A B i hi
  cases hi with
  | intro j hj =>
    refine ⟨fun {a b} sq ↦ ?_⟩
    obtain ⟨c, hc⟩ := KanComplex.hornFilling (a ≫ snd S K)
    exact ⟨⟨⟨lift b c, CartesianMonoidalCategory.hom_ext _ _
      (by simp only [Category.assoc, lift_fst]; exact sq.w.symm)
      (by rw [Category.assoc, lift_snd, ← hc]), lift_fst _ _⟩⟩⟩

/-- The discrete simplicial set on two values. -/
abbrev bits : SSet.{u + 1} := nerve (Discrete (ULift.{u + 1} Bool))

/-- The value of a simplex of the discrete simplicial set. -/
def bitOf {n : SimplexCategoryᵒᵖ} (σ : bits.{u}.obj n) : Bool := (σ.obj 0).as.down

/-- All vertices of a simplex have its value. -/
theorem bitOf_map {n m : SimplexCategoryᵒᵖ} (φ : n ⟶ m) (σ : bits.{u}.obj n) :
    bitOf (bits.map φ σ) = bitOf σ := by
  have h : ∀ i, (σ.obj i).as = (σ.obj 0).as := fun i =>
    (Discrete.eq_of_hom (σ.map (homOfLE (Fin.zero_le i)))).symm
  exact congrArg ULift.down (h _)

variable (k : Type u) [CommRing k]

/-- The constant prestack with two values. -/
def twoPoints : Prestack k :=
  ⟨Over.mk (fst (animatedAlgebras k) bits),
    letI : Groupoid.{u + 1} (Discrete (ULift.{u + 1} Bool)) := Groupoid.ofIsGroupoid
    have := HigherCat.kanComplex_nerve_of_groupoid (Discrete (ULift.{u + 1} Bool))
    leftFibrations_fst _ _⟩

/-- One of the two points. -/
def atPoint (b : Bool) : Prestack.point k ⟶ twoPoints k :=
  ObjectProperty.homMk (Over.homMk
    (lift (𝟙 _) (SSet.const (nerveEquiv.symm (Discrete.mk (ULift.up b))))) (lift_fst _ _))

/-- The exchange of the two points. -/
def swap : twoPoints k ⟶ twoPoints k :=
  ObjectProperty.homMk (Over.homMk
    (animatedAlgebras k ◁ nerveMap (Discrete.functor fun b : ULift.{u + 1} Bool =>
      Discrete.mk (ULift.up.{u + 1} (!b.down)))) (whiskerLeft_fst _ _))

variable {k}

/-- The exchange is an involution. -/
theorem swap_swap : swap k ≫ swap k = 𝟙 _ := by
  refine ObjectProperty.hom_ext _ (Over.OverMorphism.ext (SSet.hom_ext fun n => ?_))
  ext ⟨a, σ⟩
  refine Prod.ext rfl (CategoryTheory.Functor.ext (fun i => Discrete.ext (ULift.ext _ _ ?_))
    fun _ _ _ => Subsingleton.elim _ _)
  exact Bool.not_not _

/-- The exchange carries each point to the other. -/
theorem atPoint_swap (b : Bool) : atPoint k b ≫ swap k = atPoint k (!b) := by
  refine ObjectProperty.hom_ext _ (Over.OverMorphism.ext (SSet.hom_ext fun n => ?_))
  ext a
  exact Prod.ext rfl (CategoryTheory.Functor.ext (fun i => rfl) fun _ _ _ => Subsingleton.elim _ _)

/-- Two sections of the family of modules, glued over the two values. -/
def glue (s : Bool → ((nerve (SimplicialObject (CommAlgCat.{u} k)) : SSet.{u + 1}) ⟶
    simplicialModuleFamily k)) :
    (Prestack.simplicialPointsOf (twoPoints k) : SSet.{u + 1}) ⟶ simplicialModuleFamily k where
  app n := ↾fun z => (s (bitOf z.1.1.2)).app n
    ((Prestack.simplicialPointsOf.algebra (twoPoints k)).app n z)
  naturality n m φ := by
    refine ConcreteCategory.hom_ext _ _ fun z => ?_
    change (s (bitOf (bits.map φ z.1.1.2))).app m _ = _
    rw [bitOf_map]
    exact (congrArg ((s _).app m) (NatTrans.naturality_apply
      (Prestack.simplicialPointsOf.algebra (twoPoints k)) φ z)).trans
        (NatTrans.naturality_apply (s _) φ _)

/-- The free modules on a set for each value lie over the algebras, in length one. -/
theorem glue_free_proj (σ : Bool → Type u) :
    glue (fun b => freeSection (k := k) fun _ : Fin 1 => σ b) ≫ simplicialModuleFamilyProj k =
      lift (Prestack.simplicialPointsOf.algebra (twoPoints k)) (SSet.const (NFin.pt.{u + 1} 1)) := by
  refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun z => ?_
  exact ConcreteCategory.congr_hom (NatTrans.congr_app
    (freeSection_proj fun _ : Fin 1 => σ (bitOf z.1.1.2)) n)
      ((Prestack.simplicialPointsOf.algebra (twoPoints k)).app n z)

/-- The free modules on a set for each value form a sheaf. -/
theorem exists_glued_sheaf (σ : Bool → Type u) :
    ∃ h : (Δ[0] : SSet.{u + 1}) ⟶ Prestack.QCTensor (twoPoints k),
      MonoidalClosed.uncurry (h ≫ (Prestack.QCTensor (twoPoints k)).ι ≫ fst _ _) =
          fst _ _ ≫ glue (fun b => freeSection fun _ : Fin 1 => σ b) ∧
        h ≫ Prestack.qcProj (twoPoints k) = SSet.const (NFin.pt.{u + 1} 1) := by
  refine exists_hom_coCartesianSections (q := simplicialModuleFamilyProj k)
    (g := Prestack.simplicialPointsOf.algebra (twoPoints k) ▷ NFin.{u + 1})
    (fst _ _ ≫ glue fun b => freeSection fun _ : Fin 1 => σ b)
    (SSet.const (NFin.pt.{u + 1} 1)) ?_ fun e y => isCoCartesianEdge_freeSection _ _
  rw [Category.assoc, glue_free_proj]
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp [SSet.comp_const]

/-- The family of a pulled back map to the sheaves is the family read at the images of the
points. -/
theorem uncurry_qcPullback {X Y : Prestack k} {L : SSet.{u + 1}} (f : X ⟶ Y)
    (h : L ⟶ (Prestack.QCTensor Y : SSet.{u + 1})) :
    MonoidalClosed.uncurry ((h ≫ Prestack.qcPullback f) ≫ (Prestack.QCTensor X).ι ≫ fst _ _) =
      Prestack.simplicialPointsMap f ▷ L ≫
        MonoidalClosed.uncurry (h ≫ (Prestack.QCTensor Y).ι ≫ fst _ _) := by
  rw [Category.assoc, reassoc_of% Prestack.qcPullback_ι f, whiskerRight_fst,
    ← Category.assoc ((Prestack.QCTensor Y).ι), ← Category.assoc h,
    MonoidalClosed.uncurry_pre_app]

/-- The pullback of a glued sheaf at a point is the free sheaf on the set at its value. -/
theorem glued_atPoint (σ : Bool → Type u) (b : Bool) :
    (exists_glued_sheaf (k := k) σ).choose ≫ Prestack.qcPullback (atPoint k b) =
      freeSheaves (fun _ : Fin 1 => σ b) (Prestack.point k) := by
  refine coCartesianFamilies_hom_ext ?_ ?_
  · refine (uncurry_qcPullback _ _).trans ?_
    rw [(exists_glued_sheaf σ).choose_spec.1]
    refine Eq.trans ?_ (exists_freeSheaves (fun _ : Fin 1 => σ b)
      (Prestack.point k)).choose_spec.1.symm
    refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun z => ?_
    rfl
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Prestack.qcPullback_proj _)).trans
      ((exists_glued_sheaf σ).choose_spec.2.trans (freeSheaves_proj _ _).symm))

/-- Pullback takes free sheaves to free sheaves. -/
theorem qcPullback_freeSheaves {X Y : Prestack k} {n : ℕ} (ι : Fin n → Type u) (f : X ⟶ Y) :
    freeSheaves ι Y ≫ Prestack.qcPullback f = freeSheaves ι X := by
  refine coCartesianFamilies_hom_ext ?_ ?_
  · refine (uncurry_qcPullback _ _).trans ((congrArg (_ ≫ ·)
      (exists_freeSheaves ι Y).choose_spec.1).trans ?_)
    refine Eq.trans ?_ (exists_freeSheaves ι X).choose_spec.1.symm
    refine (whiskerRight_fst_assoc _ _ _).trans (congrArg (fst _ _ ≫ ·) ?_)
    exact (Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ freeSection ι) (Prestack.simplicialPointsMap_algebra f))
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Prestack.qcPullback_proj _)).trans
      ((freeSheaves_proj _ _).trans (freeSheaves_proj _ _).symm))

/-- Pullback takes a free sheaf to the free sheaf. -/
theorem qcPullback_freeSheaf {X Y : Prestack k} (σ : Type u) (f : X ⟶ Y) :
    (Prestack.qcPullback f).app _ (freeSheaf σ Y).1 = (freeSheaf σ X).1 :=
  (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv (qcPullback_freeSheaves _ f))

/-- The zero sheaf on the point is no unit over a nonzero ring. -/
theorem not_isUnitVertex_zero_point [Nontrivial k] :
    ¬ IsUnitVertex (Prestack.qcProj (Prestack.point k))
      (freeSheaf PEmpty.{u + 1} (Prestack.point k)).1 := by
  obtain ⟨v, hv, -⟩ := Prestack.point.exists_evaluation_trivialFibration_at k
  exact not_isUnitVertex_zeroSheaf v hv rfl

variable (k)

/-- **A kernel on two points** that is a unit at one and no unit at the other. -/
theorem exists_twisted_kernel [Nontrivial k] :
    ∃ a : (deltaUnderlying 1 (associativeMonoidal (Prestack.qcProj (twoPoints k))) :
        SSet.{u + 1}) _⦋0⦌,
      IsUnitVertex (Prestack.qcProj (Prestack.point k))
          ((Limits.pullback.fst (Prestack.qcProj (Prestack.point k)) _).app _
            ((Prestack.qcMonoidalPullback (atPoint k true)).app _ a.1)) ∧
        ¬ IsUnitVertex (Prestack.qcProj (Prestack.point k))
          ((Limits.pullback.fst (Prestack.qcProj (Prestack.point k)) _).app _
            ((Prestack.qcMonoidalPullback (atPoint k false)).app _ a.1)) := by
  let σ : Bool → Type u := fun b => if b then PUnit.{u + 1} else PEmpty.{u + 1}
  let h := (exists_glued_sheaf (k := k) σ).choose
  obtain ⟨a, ha₁, ha₂⟩ := exists_app_of_isPullback (IsPullback.of_hasPullback
    (Prestack.qcProj (twoPoints k)) (NDelta.cut.{u + 1} 1)) (Δ := op ⦋0⦌) (SSet.yonedaEquiv h)
    (NDelta.corolla 1) (((SSet.yonedaEquiv_comp _ _).symm.trans
      ((congrArg SSet.yonedaEquiv (exists_glued_sheaf σ).choose_spec.2).trans
        (SSet.yonedaEquiv_const _))).trans (NDelta.cut_corolla 1).symm)
  have key : ∀ b, (Limits.pullback.fst (Prestack.qcProj (Prestack.point k)) _).app _
      ((Prestack.qcMonoidalPullback (atPoint k b)).app _ a) =
        (freeSheaf (σ b) (Prestack.point k)).1 := fun b => by
    rw [← NatTrans.comp_app_apply, Prestack.qcMonoidalPullback, Limits.pullback.lift_fst,
      NatTrans.comp_app_apply, ha₁, ← SSet.yonedaEquiv_comp]
    exact congrArg SSet.yonedaEquiv (glued_atPoint σ b)
  refine ⟨⟨a, (vertex_mem_fibre_iff _ _ _).2 ha₂⟩, ?_, ?_⟩
  · rw [key true]
    exact isUnitVertex_freeSheaves _
  · rw [key false]
    exact not_isUnitVertex_zero_point

end FurtherTheory.IntegralKernel

end
