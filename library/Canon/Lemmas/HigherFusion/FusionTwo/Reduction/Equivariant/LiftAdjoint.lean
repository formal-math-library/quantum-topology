/-
Adjoints of module transformations into equivariant objects.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.AdjunctionMates
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Equivariant.Adjoints
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Equivariant.Module
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Equivariant.Underlying

/-!
# Adjoints of module transformations into equivariant objects

An adjunction between the underlying module transformation of one into equivariant objects and
another underlying one lifts: with the mate squares the adjoint respects the merging cells, and
its naturality cells and comparisons, mates of compatible ones, are compatible.

* `HigherFusion.Reduction.ModuleMerge.rightAdjointLift`,
  `HigherFusion.Reduction.ModuleMerge.exists_leftAdjoint_lift`: the lifts.
* `HigherFusion.Reduction.ModuleMerge.hasAdjoints_lift`: of an ambidextrous pair.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂ w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace HigherFusion.Reduction

open ModuleTwoFunctor

namespace MergeData.Equivariant

variable {M : Type u} [Bicategory.{w, v} M] {K : Type} [Mul K] {D : MergeData K M}
  {a b a' b' : D.Equivariant} {f : a ⟶ b} {f' : b ⟶ a} {g : a' ⟶ b'} {g' : b' ⟶ a'}

/-- The mate of equivariant 2-morphisms lies over the mate of the underlying ones. -/
theorem val_mateEquiv (E₁ : f ⊣ f') (E₂ : g ⊣ g') {u₁ : f.1.hom ⊣ f'.1.hom}
    {u₂ : g.1.hom ⊣ g'.1.hom} (hu : E₂.unit.1 = u₂.unit) (hc : E₁.counit.1 = u₁.counit)
    {x : a ⟶ a'} {y : b ⟶ b'} (n : x ≫ g ⟶ f ≫ y) :
    (mateEquiv E₁ E₂ n).1 = mateEquiv u₁ u₂ n.1 := by
  rw [mateEquiv_apply' u₁ u₂, ← hu, ← hc, mateEquiv_apply']
  rfl

end MergeData.Equivariant

namespace ModuleMerge

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u} [Bicategory.{w, v} M] {A : ModuleTwoCategory MC M}
  {K : Type} [Mul K] {N : Type u₂} [Bicategory.{w₂, v₂} N] {B : ModuleTwoCategory MC N}
  {W : ModuleMerge A K} {G G' : ModuleTwoFunctor B W.equivariantModule}

/-- The adjunction of two equivariant 1-morphisms over an adjunction, with mate squares. -/
def adjunctionOfMate {a b : W.mergeData.Equivariant} (f : a ⟶ b) (f' : b ⟶ a)
    (adj : f.1.hom ⊣ f'.1.hom)
    (h : ∀ g, mateEquiv adj ((W.F g).toPseudofunctor.mapAdjunction adj) (f.1.sq g).inv =
      (f'.1.sq g).hom) : f ⊣ f' :=
  MergeData.Equivariant.adjunctionMk (Pointed.adjunction f.1 f'.1 adj h)

section Mates

variable {θ₀ : underlying G ⟶ underlying G'} {φ₀ : underlying G' ⟶ underlying G}
  (adj : θ₀ ⊣ φ₀)
  (sθ : ∀ (X : N) (i : K), θ₀.trans.app X ≫ (G'.obj X).pt i ≅
    (G.obj X).pt i ≫ (W.F i).map (θ₀.trans.app X))
  (sφ : ∀ (X : N) (i : K), φ₀.trans.app X ≫ (G.obj X).pt i ≅
    (G'.obj X).pt i ≫ (W.F i).map (φ₀.trans.app X))
  (mθ : ∀ X, MergeData.Mem (G.obj X) (G'.obj X) (liftApp θ₀ sθ X))
  (mφ : ∀ X, MergeData.Mem (G'.obj X) (G.obj X) (liftApp φ₀ sφ X))
  (h : ∀ X i, mateEquiv (appAdjunction adj X)
    ((W.F i).toPseudofunctor.mapAdjunction (appAdjunction adj X)) (sθ X i).inv = (sφ X i).hom)

/-- The lifted adjunction of components. -/
abbrev componentAdjunction (X : N) :=
  adjunctionOfMate (a := G.obj X) (b := G'.obj X) ⟨liftApp θ₀ sθ X, mθ X⟩
    ⟨liftApp φ₀ sφ X, mφ X⟩ (appAdjunction adj X) (h X)

include adj mθ mφ h in
/-- The naturality cells of one adjoint are compatible if those of the other are. -/
theorem isCompat_naturality_iff {X Y : N} (x : X ⟶ Y) :
    Pointed.IsCompat ((G.map x).1 ≫ liftApp θ₀ sθ Y) (liftApp θ₀ sθ X ≫ (G'.map x).1)
        (θ₀.trans.naturality x).hom ↔
      Pointed.IsCompat ((G'.map x).1 ≫ liftApp φ₀ sφ Y) (liftApp φ₀ sφ X ≫ (G.map x).1)
        (φ₀.trans.naturality x).hom := by
  let P := componentAdjunction adj sθ sφ mθ mφ h
  have e (n : G.map x ≫ ⟨_, mθ Y⟩ ⟶ ⟨_, mθ X⟩ ≫ G'.map x) :
      (mateEquiv (P X) (P Y) n).1 = mateEquiv (appAdjunction adj X) (appAdjunction adj Y) n.1 :=
    MergeData.Equivariant.val_mateEquiv (P X) (P Y) rfl rfl n
  have key := mateEquiv_naturality_of_adjunction adj x
  constructor <;> intro hx
  · have hm := (congrArg (Pointed.IsCompat _ _) ((e ⟨_, hx⟩).trans key)).mp
      (mateEquiv (P X) (P Y) ⟨(θ₀.trans.naturality x).hom, hx⟩).2
    exact fun i ↦ LegsComm.inv (φ₀.trans.naturality x).symm
      ((W.F i).map₂Iso (φ₀.trans.naturality x).symm) (hm i)
  · let n := (mateEquiv (P X) (P Y)).symm ⟨(φ₀.trans.naturality x).inv, fun i ↦
      LegsComm.inv (φ₀.trans.naturality x) ((W.F i).map₂Iso (φ₀.trans.naturality x)) (hx i)⟩
    have hn : n.1 = (θ₀.trans.naturality x).hom :=
      (mateEquiv (appAdjunction adj X) (appAdjunction adj Y)).injective
        ((e n).symm.trans ((congrArg Subtype.val
          (Equiv.apply_symm_apply (Bicategory.mateEquiv _ _) _)).trans key.symm))
    exact hn ▸ n.2

include adj mθ mφ h in
/-- The comparisons of one adjoint are compatible if those of the other are. -/
theorem isCompat_comparison_iff (c : C) (X : N) :
    Pointed.IsCompat ((G.χApp c X).1 ≫ liftApp θ₀ sθ (B.actObj c X))
        (W.actPointed (𝟙 c) (liftApp θ₀ sθ X) ≫ (G'.χApp c X).1) (θ₀.comparison c X).hom ↔
      Pointed.IsCompat ((G'.χApp c X).1 ≫ liftApp φ₀ sφ (B.actObj c X))
        (W.actPointed (𝟙 c) (liftApp φ₀ sφ X) ≫ (G.χApp c X).1) (φ₀.comparison c X).hom := by
  let P := componentAdjunction adj sθ sφ mθ mφ h
  let Q := (actLeft W.equivariantModule c).mapAdjunction (P X)
  let R := (actLeft A c).mapAdjunction (appAdjunction adj X)
  have e (n : G.χApp c X ≫ ⟨_, mθ (B.actObj c X)⟩ ⟶
      (actLeft W.equivariantModule c).map ⟨_, mθ X⟩ ≫ G'.χApp c X) :
      (mateEquiv Q (P (B.actObj c X)) n).1 =
        mateEquiv R (appAdjunction adj (B.actObj c X)) n.1 :=
    MergeData.Equivariant.val_mateEquiv Q (P (B.actObj c X)) rfl rfl n
  have key := mateEquiv_comparison_of_adjunction adj c X
  constructor <;> intro hx
  · have hm := (congrArg (Pointed.IsCompat _ _) ((e ⟨_, hx⟩).trans key)).mp
      (mateEquiv Q (P (B.actObj c X)) ⟨(θ₀.comparison c X).hom, hx⟩).2
    exact fun i ↦ LegsComm.inv (φ₀.comparison c X).symm
      ((W.F i).map₂Iso (φ₀.comparison c X).symm) (hm i)
  · let n := (mateEquiv Q (P (B.actObj c X))).symm ⟨(φ₀.comparison c X).inv, fun i ↦
      LegsComm.inv (φ₀.comparison c X) ((W.F i).map₂Iso (φ₀.comparison c X)) (hx i)⟩
    have hn : n.1 = (θ₀.comparison c X).hom :=
      (mateEquiv R (appAdjunction adj (B.actObj c X))).injective
        ((e n).symm.trans ((congrArg Subtype.val
          (Equiv.apply_symm_apply (Bicategory.mateEquiv _ _) _)).trans key.symm))
    exact hn ▸ n.2

end Mates

section Lift

variable {θ : G ⟶ G'} {φ : G' ⟶ G}

/-- An adjunction of underlying module transformations lifts when the squares are mates. -/
def adjunctionLift (adj : underlyingTransformation θ ⊣ underlyingTransformation φ)
    (h : ∀ X i, mateEquiv (appAdjunction adj X)
      ((W.F i).toPseudofunctor.mapAdjunction (appAdjunction adj X))
      ((θ.trans.app X).1.sq i).inv = ((φ.trans.app X).1.sq i).hom) : θ ⊣ φ where
  unit := liftModification
    (fun X ↦ (adjunctionOfMate _ _ (appAdjunction adj X) (h X)).unit)
    (fun f ↦ adj.unit.1.as.naturality f) (fun c X ↦ adj.unit.2 c X)
  counit := liftModification
    (fun X ↦ (adjunctionOfMate _ _ (appAdjunction adj X) (h X)).counit)
    (fun f ↦ adj.counit.1.as.naturality f) (fun c X ↦ adj.counit.2 c X)
  left_triangle := modification_ext fun X ↦ Pointed.hom₂_ext (appAdjunction adj X).left_triangle
  right_triangle := modification_ext fun X ↦ Pointed.hom₂_ext (appAdjunction adj X).right_triangle

section Right

variable (θ : G ⟶ G') {φ₀ : underlying G' ⟶ underlying G}
  (adj : underlyingTransformation θ ⊣ φ₀)

/-- The mate square of a component of the right adjoint. -/
def rightSq (X : N) (g : K) : φ₀.trans.app X ≫ (G.obj X).pt g ≅
    (G'.obj X).pt g ≫ (W.F g).map (φ₀.trans.app X) :=
  @asIso _ _ _ _ (mateEquiv (appAdjunction adj X)
      ((W.F g).toPseudofunctor.mapAdjunction (appAdjunction adj X)) ((θ.trans.app X).1.sq g).inv)
    (@isIso_mateEquiv _ _ _ _ _ _ _ _ _ _ _ _ (appAdjunction adj X)
      ((W.F g).toPseudofunctor.mapAdjunction (appAdjunction adj X))
      ((G.obj X).pt_isEquivalence g) ((G'.obj X).pt_isEquivalence g) _
      (inferInstanceAs (IsIso ((θ.trans.app X).1.sq g).symm.hom)))

/-- The components of the right adjoint respect the merging cells. -/
theorem mem_rightSq (X : N) :
    MergeData.Mem (G'.obj X) (G.obj X) (liftApp φ₀ (rightSq θ adj) X) :=
  (MergeData.Equivariant.mem_iff_of_mate (θ.trans.app X).1 (liftApp φ₀ (rightSq θ adj) X)
    (appAdjunction adj X) fun _ ↦ rfl).1 (θ.trans.app X).2

/-- **The lift of a right adjoint of the underlying transformation.** -/
def rightAdjointLift : G' ⟶ G :=
  liftTransformation φ₀ (rightSq θ adj) (mem_rightSq θ adj)
    (fun f ↦ (isCompat_naturality_iff adj (fun X g ↦ (θ.trans.app X).1.sq g) (rightSq θ adj)
      (fun X ↦ (θ.trans.app X).2) (mem_rightSq θ adj) (fun _ _ ↦ rfl) f).1
        (θ.trans.naturality f).hom.2)
    (fun c X ↦ (isCompat_comparison_iff adj (fun X g ↦ (θ.trans.app X).1.sq g) (rightSq θ adj)
      (fun X ↦ (θ.trans.app X).2) (mem_rightSq θ adj) (fun _ _ ↦ rfl) c X).1
        (θ.comparison c X).hom.2)

/-- It is a right adjoint. -/
def rightAdjunctionLift : θ ⊣ rightAdjointLift θ adj :=
  adjunctionLift (φ := rightAdjointLift θ adj) adj fun _ _ ↦ rfl

end Right

/-- **A left adjoint of the underlying transformation lifts.** -/
theorem exists_leftAdjoint_lift (φ : G' ⟶ G) {θ₀ : underlying G ⟶ underlying G'}
    (adj : θ₀ ⊣ underlyingTransformation φ) : ∃ θ : G ⟶ G', Nonempty (θ ⊣ φ) := by
  have j (X : N) (g : K) := @isIso_mateEquiv_symm _ _ _ _ _ _ _ _ _ _ _ _ (appAdjunction adj X)
    ((W.F g).toPseudofunctor.mapAdjunction (appAdjunction adj X))
    ((G.obj X).pt_isEquivalence g) ((G'.obj X).pt_isEquivalence g) ((φ.trans.app X).1.sq g).hom
    (Iso.isIso_hom _)
  let s (X : N) (g : K) : θ₀.trans.app X ≫ (G'.obj X).pt g ≅
      (G.obj X).pt g ≫ (W.F g).map (θ₀.trans.app X) := (@asIso _ _ _ _ _ (j X g)).symm
  have hs (X : N) (g : K) : mateEquiv (appAdjunction adj X)
      ((W.F g).toPseudofunctor.mapAdjunction (appAdjunction adj X)) (s X g).inv =
        ((φ.trans.app X).1.sq g).hom :=
    Equiv.apply_symm_apply _ _
  have hmem (X : N) : MergeData.Mem (G.obj X) (G'.obj X) (liftApp θ₀ s X) :=
    (MergeData.Equivariant.mem_iff_of_mate (liftApp θ₀ s X) (φ.trans.app X).1
      (appAdjunction adj X) (hs X)).2 (φ.trans.app X).2
  let θ := liftTransformation θ₀ s hmem
    (fun f ↦ (isCompat_naturality_iff adj s (fun X g ↦ (φ.trans.app X).1.sq g) hmem
      (fun X ↦ (φ.trans.app X).2) hs f).2 (φ.trans.naturality f).hom.2)
    (fun c X ↦ (isCompat_comparison_iff adj s (fun X g ↦ (φ.trans.app X).1.sq g) hmem
      (fun X ↦ (φ.trans.app X).2) hs c X).2 (φ.comparison c X).hom.2)
  exact ⟨θ, ⟨adjunctionLift (θ := θ) adj hs⟩⟩

/-- **An ambidextrous adjoint of the underlying transformation gives adjoints on all sides.** -/
theorem hasAdjoints_lift (θ : G ⟶ G') {φ₀ : underlying G' ⟶ underlying G}
    (adj : underlyingTransformation θ ⊣ φ₀) (adj' : φ₀ ⊣ underlyingTransformation θ) :
    HasAdjoints θ ∧ HasAdjoints (rightAdjointLift θ adj) := by
  obtain ⟨φ', ⟨a'⟩⟩ := exists_leftAdjoint_lift θ adj'
  exact ⟨⟨⟨_, ⟨rightAdjunctionLift θ adj⟩⟩, φ', ⟨a'⟩⟩,
    ⟨⟨_, ⟨rightAdjunctionLift (rightAdjointLift θ adj) adj'⟩⟩, θ, ⟨rightAdjunctionLift θ adj⟩⟩⟩

end Lift

end ModuleMerge

end HigherFusion.Reduction
