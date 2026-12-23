import Canon.Other.Proofs.Category.Fusion.VecG
import Canon.TensorCat.VecG

/-!
# The two categories of graded vector spaces twisted by a three-cocycle

For a group `G` and a three-cocycle `ω` with values in the units of `k`, both `TensorCat.VecG k ω`
and `Canon.VecG ω` are the category of finite-dimensional `G`-graded vector spaces with associator
`ω`, with homogeneous bases as objects and matrices that preserve degrees as morphisms. The first
takes its bases in the lowest universe, the second in the universe of `G`; the second is defined for
monoids too. For every group they are equivalent as linear monoidal categories, by the functor that
keeps the bases, the degrees and the matrices.

## Main definitions

* `Published.Links.VecG.cocycleEquiv`: the two groups of three-cocycles are the same.
* `Published.Links.VecG.functor`: the functor from `TensorCat.VecG` to `Canon.VecG`.
* `Published.Links.VecG.monoidal`: its monoidal structure.

## Main results

* `Published.Links.VecG.vecG`: the monoidal functor is a linear equivalence, and it keeps degrees,
  matrix entries and the lines `δ_g`.
-/

open CategoryTheory MonoidalCategory

universe u v

noncomputable section

namespace Published.Links.VecG

/-- The three-cocycles `groupCohomology.mulCocycles₃` of a group and the three-cocycles
`Canon.ThreeCocycle` are the same functions, with the same product. -/
def cocycleEquiv (G M : Type*) [Group G] [CommGroup M] :
    groupCohomology.mulCocycles₃ G M ≃* Canon.ThreeCocycle G M where
  toFun ω := ⟨ω.1, ω.2⟩
  invFun ω := ⟨ω, ω.isThreeCocycle⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

@[simp]
theorem cocycleEquiv_apply {G M : Type*} [Group G] [CommGroup M]
    (ω : groupCohomology.mulCocycles₃ G M) (g h l : G) : cocycleEquiv G M ω g h l = ω.1 g h l :=
  rfl

variable {k : Type u} [CommRing k] {G : Type v} [Group G]
  (ω : groupCohomology.mulCocycles₃ G kˣ)

/-- A graded vector space with its homogeneous basis, taken in the universe of the group. -/
abbrev lift {ω : groupCohomology.mulCocycles₃ G kˣ} (X : TensorCat.VecG k ω) :
    Canon.GradedVect k G :=
  ⟨ULift.{v} X.ι, fun i => X.deg i.down⟩

/-- The functor between the two categories of graded vector spaces that keeps the homogeneous
bases, their degrees and the matrices. -/
def functor : TensorCat.VecG k ω ⥤ Canon.VecG (cocycleEquiv G kˣ ω) where
  obj X := lift X
  map {X Y} f := Canon.GradedVect.homMk (X := lift X) (Y := lift Y)
    (fun i j => TensorCat.VecG.mat f i.down j.down) fun _ _ h => TensorCat.VecG.mat_eq_zero f h
  map_id X := Canon.GradedVect.hom_ext (X := lift X) (Y := lift X) fun i j => by
    refine Eq.trans ?_ (Canon.GradedVect.matrix_id_apply i j).symm
    refine (Matrix.one_apply (i := i.down) (j := j.down)).trans ?_
    simp only [ULift.down_inj]
    congr
  map_comp {X Y Z} f g := Canon.GradedVect.hom_ext (X := lift X) (Y := lift Z) fun i j =>
    (TensorCat.VecG.mat_comp_apply f g i.down j.down).trans
      (Equiv.ulift.symm.sum_comp (fun a : ULift.{v} Y.ι =>
        TensorCat.VecG.mat f i.down a.down * TensorCat.VecG.mat g a.down j.down))

variable {ω} {X Y : TensorCat.VecG k ω}

/-- The functor keeps the entries of a matrix. -/
theorem matrix_functor_map (f : X ⟶ Y) (i : X.ι) (j : Y.ι) :
    Canon.GradedVect.matrix (X := lift X) (Y := lift Y) ((functor ω).map f) (ULift.up i)
      (ULift.up j) = TensorCat.VecG.mat f i j :=
  rfl

instance : (functor ω).Faithful where
  map_injective h := TensorCat.VecG.hom_ext fun i j =>
    congrFun (congrFun (congrArg Canon.GradedVect.matrix h) (ULift.up i)) (ULift.up j)

instance : (functor ω).Full where
  map_surjective f := ⟨TensorCat.VecG.ofMat
    (Matrix.of fun i j => Canon.GradedVect.matrix f (ULift.up i) (ULift.up j))
    fun i j h => Canon.GradedVect.matrix_eq_zero f (s := ULift.up i) (t := ULift.up j) h, rfl⟩

instance : (functor ω).EssSurj where
  mem_essImage Y := by
    let Y' : Canon.GradedVect k G := Y
    classical
    refine ⟨TensorCat.VecG.Obj.of k ω (Fin (Fintype.card Y'.Index))
      fun i => Y'.degree ((Fintype.equivFin Y'.Index).symm i), ⟨?_⟩⟩
    exact Canon.VecG.monomialIso (Y := Y') (Equiv.ulift.trans (Fintype.equivFin Y'.Index).symm)
      (fun _ => rfl) fun _ => 1

/-- The functor is an equivalence of categories. -/
instance isEquivalence : (functor ω).IsEquivalence where

instance : (functor ω).Additive where
  map_add := rfl

instance : (functor ω).Linear k where
  map_smul _ _ := rfl

/-- The functor takes the monomial morphism of a bijection to the monomial morphism of the same
bijection. -/
theorem functor_map_mono (e : X.ι ≃ Y.ι) (he : TensorCat.VecG.Obj.DegPreserving X Y e)
    (s : X.ι → k) :
    (functor ω).map (TensorCat.VecG.mono e he s) =
      Canon.VecG.monomial (X := lift X) (Y := lift Y)
        ((Equiv.ulift.trans e).trans Equiv.ulift.symm) (fun i => he i.down) fun i => s i.down :=
  Canon.GradedVect.hom_ext (X := lift X) (Y := lift Y) fun i j => by
    refine Eq.trans ?_ (Canon.VecG.matrix_monomial _ _ _ i j).symm
    refine (TensorCat.VecG.mat_mono_apply e he s i.down j.down).trans ?_
    by_cases h : e i.down = j.down
    · exact (if_pos h).trans (if_pos (congrArg ULift.up h)).symm
    · exact (if_neg h).trans (if_neg fun h' => h (congrArg ULift.down h')).symm

/-- The tensor product of the images of two spaces is the image of their tensor product. -/
def tensorIso (X Y : TensorCat.VecG k ω) :
    Canon.VecG.tensorObj (lift X) (lift Y) ≅ lift (X ⊗ Y) :=
  Canon.VecG.monomialIso (X := Canon.VecG.tensorObj (lift X) (lift Y)) (Y := lift (X ⊗ Y))
    ((Equiv.ulift.prodCongr Equiv.ulift).trans Equiv.ulift.symm) (fun _ => rfl) fun _ => 1

variable (ω) in
/-- The unit object is the image of the unit object. -/
def unitIso : (Canon.VecG.unitObj : Canon.GradedVect k G) ≅ lift (𝟙_ (TensorCat.VecG k ω)) :=
  Canon.VecG.monomialIso (X := Canon.VecG.unitObj) (Y := lift (𝟙_ (TensorCat.VecG k ω)))
    (Equiv.ofUnique PUnit.{v + 1} (ULift.{v} PUnit.{1})) (fun _ => rfl) fun _ => 1

section

variable {W : Canon.GradedVect k G}

theorem comp_tensorIso_apply (f : W ⟶ Canon.VecG.tensorObj (lift X) (lift Y)) (w : W.Index)
    (q : (lift (X ⊗ Y)).Index) :
    Canon.GradedVect.matrix (f ≫ (tensorIso X Y).hom) w q =
      Canon.GradedVect.matrix f w (ULift.up q.down.1, ULift.up q.down.2) :=
  (Canon.VecG.comp_monomialIso_apply f w q).trans (mul_one _)

theorem tensorIso_comp_apply (f : lift (X ⊗ Y) ⟶ W)
    (p : (Canon.VecG.tensorObj (lift X) (lift Y)).Index) (w : W.Index) :
    Canon.GradedVect.matrix ((tensorIso X Y).hom ≫ f) p w =
      Canon.GradedVect.matrix f (ULift.up (p.1.down, p.2.down)) w :=
  (Canon.VecG.monomialIso_comp_apply f p w).trans (one_mul _)

theorem unitIso_comp_apply (f : lift (𝟙_ (TensorCat.VecG k ω)) ⟶ W)
    (p : (Canon.VecG.unitObj (k := k) (G := G)).Index) (w : W.Index) :
    Canon.GradedVect.matrix ((unitIso ω).hom ≫ f) p w =
      Canon.GradedVect.matrix f (ULift.up PUnit.unit) w :=
  (Canon.VecG.monomialIso_comp_apply f p w).trans (one_mul _)

end

/-- The comparison of tensor products is natural. -/
theorem tensorIso_natural {X' Y' : TensorCat.VecG k ω} (f : X ⟶ Y) (g : X' ⟶ Y') :
    Canon.VecG.tensorHom (X := lift X) (Y := lift Y) (X' := lift X') (Y' := lift Y')
        ((functor ω).map f) ((functor ω).map g) ≫ (tensorIso Y Y').hom =
      (tensorIso X X').hom ≫ (functor ω).map (f ⊗ₘ g) := by
  refine Canon.GradedVect.hom_ext (X := Canon.VecG.tensorObj (lift X) (lift X'))
    (Y := lift (Y ⊗ Y')) fun i j => ?_
  refine (comp_tensorIso_apply _ i j).trans (Eq.trans ?_
    (tensorIso_comp_apply ((functor ω).map (f ⊗ₘ g)) i j).symm)
  rfl

/-- The comparison of tensor products respects the associators. -/
theorem tensorIso_associativity (X Y Z : TensorCat.VecG k ω) :
    Canon.VecG.tensorHom (tensorIso X Y).hom (𝟙 (lift Z)) ≫ (tensorIso (X ⊗ Y) Z).hom ≫
        (functor ω).map (α_ X Y Z).hom =
      (Canon.VecG.associator (cocycleEquiv G kˣ ω) (lift X) (lift Y) (lift Z)).hom ≫
        Canon.VecG.tensorHom (𝟙 (lift X)) (tensorIso Y Z).hom ≫ (tensorIso X (Y ⊗ Z)).hom := by
  rw [TensorCat.VecG.associator_hom_eq, functor_map_mono]
  simp only [tensorIso, Canon.VecG.associator, Canon.VecG.id_eq_monomial]
  erw [Canon.VecG.tensorHom_monomial, Canon.VecG.tensorHom_monomial,
    Canon.VecG.monomial_comp_monomial, Canon.VecG.monomial_comp_monomial,
    Canon.VecG.monomial_comp_monomial, Canon.VecG.monomial_comp_monomial]
  · exact Canon.VecG.monomial_congr _ _ (fun _ => rfl) fun p => by simp
  · exact fun _ => (mul_assoc _ _ _).symm
  all_goals exact fun _ => rfl

/-- The comparisons respect the left unitors. -/
theorem tensorIso_left_unitality (X : TensorCat.VecG k ω) :
    (Canon.VecG.leftUnitor (cocycleEquiv G kˣ ω) (lift X)).hom =
      Canon.VecG.tensorHom (unitIso ω).hom (𝟙 (lift X)) ≫ (tensorIso (𝟙_ _) X).hom ≫
        (functor ω).map (λ_ X).hom := by
  rw [TensorCat.VecG.leftUnitor_hom_eq, functor_map_mono]
  simp only [tensorIso, unitIso, Canon.VecG.leftUnitor, Canon.VecG.id_eq_monomial]
  erw [Canon.VecG.tensorHom_monomial, Canon.VecG.monomial_comp_monomial,
    Canon.VecG.monomial_comp_monomial]
  · exact Canon.VecG.monomial_congr (fun _ => (one_mul _).symm) _ (fun _ => rfl) fun p => by simp
  all_goals exact fun _ => rfl

/-- The comparisons respect the right unitors. -/
theorem tensorIso_right_unitality (X : TensorCat.VecG k ω) :
    (Canon.VecG.rightUnitor (cocycleEquiv G kˣ ω) (lift X)).hom =
      Canon.VecG.tensorHom (𝟙 (lift X)) (unitIso ω).hom ≫ (tensorIso X (𝟙_ _)).hom ≫
        (functor ω).map (ρ_ X).hom := by
  rw [TensorCat.VecG.rightUnitor_hom_eq, functor_map_mono]
  simp only [tensorIso, unitIso, Canon.VecG.rightUnitor, Canon.VecG.id_eq_monomial]
  erw [Canon.VecG.tensorHom_monomial, Canon.VecG.monomial_comp_monomial,
    Canon.VecG.monomial_comp_monomial]
  · exact Canon.VecG.monomial_congr (fun _ => (mul_one _).symm) _ (fun _ => rfl) fun p => by simp
  all_goals exact fun _ => rfl

variable (ω) in
/-- The functor is monoidal: the comparison isomorphisms match the bases, with all scalars `1`. -/
@[instance_reducible]
def monoidal : (functor ω).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := unitIso ω
      μIso := tensorIso
      μIso_hom_natural_left {X Y} f Z := by
        refine Eq.trans ?_ (tensorIso_natural f (𝟙 Z))
        rw [(functor ω).map_id]
        rfl
      μIso_hom_natural_right {X Y} Z f := by
        refine Eq.trans ?_ (tensorIso_natural (𝟙 Z) f)
        rw [(functor ω).map_id]
        rfl
      associativity := tensorIso_associativity
      left_unitality := tensorIso_left_unitality
      right_unitality := tensorIso_right_unitality }

variable (ω) in
/-- The functor takes the line of degree `g` to the line of degree `g`. -/
def lineIso (g : G) :
    (functor ω).obj (TensorCat.VecG.single k ω g) ≅ Canon.VecG.δ (cocycleEquiv G kˣ ω) g :=
  Canon.VecG.monomialIso (X := lift (TensorCat.VecG.single k ω g)) (Y := Canon.GradedVect.single g)
    (Equiv.ofUnique (ULift.{v} PUnit.{1}) PUnit.{v + 1}) (fun _ => rfl) fun _ => 1

variable (ω) in
/-- **The two categories of graded vector spaces agree.** For every group `G` and three-cocycle `ω`
with values in the units of `k`, there is a monoidal functor from `TensorCat.VecG k ω` to
`Canon.VecG ω` that is an equivalence of categories and `k`-linear. It takes a space with a
homogeneous basis to the space whose basis has the same elements in the same degrees, and a morphism
to the morphism with the same matrix. It takes the line `δ_g` to `δ_g`. -/
theorem vecG :
    ∃ (F : TensorCat.VecG k ω ⥤ Canon.VecG (cocycleEquiv G kˣ ω)) (_ : F.Monoidal)
      (e : ∀ X : TensorCat.VecG k ω, X.ι ≃ (F.obj X : Canon.GradedVect k G).Index),
      F.IsEquivalence ∧ F.Linear k ∧
      (∀ X i, (F.obj X : Canon.GradedVect k G).degree (e X i) = X.deg i) ∧
      (∀ (X Y : TensorCat.VecG k ω) (f : X ⟶ Y) (i : X.ι) (j : Y.ι),
        Canon.GradedVect.matrix (X := F.obj X) (Y := F.obj Y) (F.map f) (e X i) (e Y j) =
          TensorCat.VecG.mat f i j) ∧
      ∀ g : G, Nonempty (F.obj (TensorCat.VecG.single k ω g) ≅
        Canon.VecG.δ (cocycleEquiv G kˣ ω) g) :=
  ⟨functor ω, monoidal ω, fun _ => Equiv.ulift.symm, isEquivalence, inferInstance,
    fun _ _ => rfl, fun _ _ _ _ _ => rfl, fun g => ⟨lineIso ω g⟩⟩

end Published.Links.VecG
