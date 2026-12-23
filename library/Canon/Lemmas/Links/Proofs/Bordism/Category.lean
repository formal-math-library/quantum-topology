/-
The bordism categories of the two parts of the library.
-/
import Canon.Bordism.Monoidal
import Canon.Lemmas.Links.Proofs.Bordism.Gluing
import Canon.Other.Proofs.TQFT.BordismCategory
import Mathlib.CategoryTheory.Monoidal.Functor

/-!
# The bordism categories of the two parts of the library

The category of closed oriented `m`-manifolds and classes of bordisms of
`BordismB.ClosedOrientedManifold.category` is equivalent, as a symmetric monoidal category, to the
category `Canon.Bord m`.  The equivalence keeps every manifold and sends the class of a bordism `W`
to the class of `(-1)^m W`, over the other model with boundary.

## Main results

* `Published.Links.Bordism.functor m`: the functor between the bordism categories.
* `Published.Links.Bordism.equivalence m`: the equivalence; its round trips fix every manifold.
* `Published.Links.Bordism.braided`, `Published.Links.Bordism.inverseBraided`: both functors are
  symmetric monoidal.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter BordismB CategoryTheory MonoidalCategory Functor.LaxMonoidal

noncomputable section

namespace Published.Links.Bordism

variable {m : ℕ} {M N P M' N' : ClosedOrientedManifold m}

/-- The class of the bordism `(-1)^m W` for a class of bordisms `W`. -/
def mapHom (f : M ⟶ N) : (⟨M.toOther⟩ : Canon.Bord m) ⟶ ⟨N.toOther⟩ :=
  Quotient.map toOther (fun _ _ h => isEquivalent_toOther_iff.2 h) f

/-- The class of `W` goes to the class of `(-1)^m W`. -/
theorem mapHom_mk (W : BordismB M N) : mapHom (Hom.mk W : M ⟶ N) = Canon.Bord.homMk (toOther W) :=
  rfl

/-- Classes of bordisms in the two parts of the library are in bijection. -/
theorem bijective_mapHom : Bijective (mapHom : (M ⟶ N) → _) := by
  constructor
  · intro f g h
    obtain ⟨W, rfl⟩ := Hom.exists_rep f
    obtain ⟨V, rfl⟩ := Hom.exists_rep g
    exact Quotient.sound (isEquivalent_toOther_iff.1 (Canon.Bord.homMk_eq_iff.1 h))
  · intro f
    obtain ⟨W, rfl⟩ := Canon.Bord.homMk_surjective f
    exact ⟨Hom.mk (ofOther W), Canon.Bord.homMk_sound (isEquivalent_toOther_ofOther W).symm⟩

/-- Composites go to composites. -/
theorem mapHom_comp (f : M ⟶ N) (g : N ⟶ P) : mapHom (f ≫ g) = mapHom f ≫ mapHom g := by
  obtain ⟨W₁, W₂, X, j₁, j₂, rfl, rfl, hX, h⟩ := Hom.isComp_comp f g
  exact (congrArg mapHom hX.symm).trans (Canon.Bord.homMk_sound (isEquivalent_comp_toOther h)).symm

/-- Identities go to identities. -/
theorem mapHom_id (M : ClosedOrientedManifold m) : mapHom (𝟙 M) = 𝟙 _ := by
  obtain ⟨f, hf⟩ := bijective_mapHom.2 (𝟙 (⟨M.toOther⟩ : Canon.Bord m))
  rw [← hf, ← Category.id_comp (mapHom f)]
  conv_lhs => rw [← Category.comp_id (mapHom (𝟙 M)), ← hf, ← mapHom_comp, Category.id_comp]
  rw [Category.id_comp]

variable (m) in
/-- The functor between the bordism categories of the two parts of the library: it keeps every manifold and
sends the class of `W` to the class of `(-1)^m W`. -/
def functor : ClosedOrientedManifold m ⥤ Canon.Bord m where
  obj M := ⟨M.toOther⟩
  map f := mapHom f
  map_id := mapHom_id
  map_comp := mapHom_comp

/-- Bordisms that are equivalent over the other model are equivalent. -/
instance faithful_functor : (functor m).Faithful := ⟨fun h => bijective_mapHom.1 h⟩

/-- Every bordism over the other model comes from one over the half-space. -/
instance full_functor : (functor m).Full := ⟨fun f => bijective_mapHom.2 f⟩

/-! ### Diffeomorphisms -/

/-- The class of a diffeomorphism goes to the class of the same diffeomorphism. -/
theorem mapHom_ofDiffeo (f : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N.carrier)
    (hf : M.orientation.Preserves N.orientation f) :
    mapHom (Hom.ofDiffeo f hf : M ⟶ N) =
      Canon.Bord.ofDiffeomorph (X := ⟨M.toOther⟩) (Y := ⟨N.toOther⟩) f
        ((Manifold.Orientation.preserves_toOther_iff _ _ _).2 hf) := by
  have h := Canon.Bord.homMk_comp_ofDiffeomorph (X := ⟨M.toOther⟩) (Y := ⟨M.toOther⟩)
    (Z := ⟨N.toOther⟩) (toOther (cylinder M)) f
      ((Manifold.Orientation.preserves_toOther_iff _ _ _).2 hf)
  have h' : Canon.Bord.homMk (X := ⟨M.toOther⟩) (Y := ⟨M.toOther⟩) (toOther (cylinder M)) = 𝟙 _ :=
    mapHom_id M
  rw [h', Category.id_comp] at h
  rw [h]
  exact Canon.Bord.homMk_sound (.refl _)

/-! ### Disjoint unions -/

/-- The identity of a disjoint union, from the union formed over the other model. -/
abbrev sumRefl (M M' : ClosedOrientedManifold m) :
    (M.toOther.disjointUnion M'.toOther).carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ (M.sum M').toOther.carrier :=
  Diffeomorph.refl _ _ _

/-- The two orientations of a disjoint union agree. -/
theorem isOrientationPreserving_sumRefl (M M' : ClosedOrientedManifold m) :
    Canon.IsOrientationPreserving (M.toOther.disjointUnion M'.toOther).orientation
      (M.sum M').toOther.orientation (sumRefl M M') := by
  have h := ClosedOrientedManifold.toOther_sum_orientation M M'
  exact (congrArg (fun o => Canon.IsOrientationPreserving
    (M.toOther.disjointUnion M'.toOther).orientation o id) h).mpr
      (Canon.isOrientationPreserving_id _)

/-- The identity from the disjoint union of two bordisms over the other model to their disjoint
union, changed to the other model. -/
def sumDiffeomorph (W : BordismB M N) (W' : BordismB M' N') :
    ((toOther W).sum (toOther W')).carrier ≃ₘ^∞⟮Canon.collarModel m, Canon.collarModel m⟯
      (toOther (W.sum W')).carrier :=
  (Diffeomorph.sumCongrModel (toOtherDiffeomorph W) (toOtherDiffeomorph W')).symm.trans
    (toOtherDiffeomorph (W.sum W'))

/-- The sign of the orientation of a disjoint union can be taken on each summand. -/
theorem signed_sum (W : BordismB M N) (W' : BordismB M' N') :
    signed m (W.sum W').orientation = (signed m W.orientation).sum (signed m W'.orientation) := by
  rcases m.even_or_odd with hm | hm
  · simp only [signed_of_even hm]
    rfl
  · simp only [signed_of_odd hm]
    exact Manifold.Orientation.neg_sum W.orientation W'.orientation

/-- The identity of a disjoint union of bordisms preserves the orientations. -/
theorem isOrientationPreserving_sumDiffeomorph (W : BordismB M N) (W' : BordismB M' N') :
    Canon.IsOrientationPreserving ((toOther W).sum (toOther W')).orientation
      (toOther (W.sum W')).orientation (sumDiffeomorph W W') := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have key := Manifold.Orientation.toOther_sum
    (Manifold.Orientation.ofOther (toOther W).orientation)
    (Manifold.Orientation.ofOther (toOther W').orientation)
  refine (congrArg (fun o => Canon.IsOrientationPreserving o _ _) key).mp ?_
  refine (Manifold.Orientation.preserves_toOther_iff _ _ _).2 fun x => ?_
  have h := (preserves_toOtherDiffeomorph_symm W).sumMap (preserves_toOtherDiffeomorph_symm W')
  rw [← signed_sum] at h
  exact (preserves_toOtherDiffeomorph (W.sum W') _).comp (h x)
    ((toOtherDiffeomorph (W.sum W')).mdifferentiable hn _)
    ((Diffeomorph.sumCongrModel (toOtherDiffeomorph W)
      (toOtherDiffeomorph W')).symm.mdifferentiable hn _)

/-- The disjoint union of two bordisms is the same bordism over both models. -/
theorem isEquivalent_sum (W : BordismB M N) (W' : BordismB M' N') :
    (((toOther W).sum (toOther W')).postcomp (sumRefl N N')
      (isOrientationPreserving_sumRefl N N')).IsEquivalent
      ((toOther (W.sum W')).precomp (sumRefl M M') (isOrientationPreserving_sumRefl M M')) := by
  refine ⟨sumDiffeomorph W W', isOrientationPreserving_sumDiffeomorph W W',
    fun x => .of_forall ?_, fun x => .of_forall ?_⟩
  · rintro ⟨x | x, t⟩ <;> rfl
  · rintro ⟨x | x, t⟩ <;> rfl

/-! ### The symmetric monoidal structure -/

/-- The tensorator: the identity of the disjoint union. -/
def tensorIso (M M' : ClosedOrientedManifold m) :
    (functor m).obj M ⊗ (functor m).obj M' ≅ (functor m).obj (M ⊗ M') :=
  Canon.Bord.isoOfDiffeomorph (sumRefl M M') (isOrientationPreserving_sumRefl M M')

/-- The tensorator is natural. -/
theorem tensorIso_naturality (f : M ⟶ N) (g : M' ⟶ N') :
    ((functor m).map f ⊗ₘ (functor m).map g) ≫ (tensorIso N N').hom =
      (tensorIso M M').hom ≫ (functor m).map (f ⊗ₘ g) := by
  obtain ⟨W, rfl⟩ := Hom.exists_rep f
  obtain ⟨W', rfl⟩ := Hom.exists_rep g
  exact (Canon.Bord.homMk_comp_ofDiffeomorph _ _ _).trans
    ((Canon.Bord.homMk_sound (isEquivalent_sum W W')).trans
      (Canon.Bord.ofDiffeomorph_comp_homMk _ _ _).symm)

/-- The tensorator is associative. -/
theorem tensorIso_associativity (X Y Z : ClosedOrientedManifold m) :
    ((tensorIso X Y).hom ▷ (functor m).obj Z) ≫ (tensorIso (X ⊗ Y) Z).hom ≫
        (functor m).map (α_ X Y Z).hom =
      (α_ ((functor m).obj X) ((functor m).obj Y) ((functor m).obj Z)).hom ≫
        ((functor m).obj X ◁ (tensorIso Y Z).hom) ≫ (tensorIso X (Y ⊗ Z)).hom := by
  have h : (functor m).map (α_ X Y Z).hom = _ :=
    mapHom_ofDiffeo (ClosedOrientedManifold.sumAssoc X Y Z)
      (Manifold.Orientation.preserves_sumAssoc _ _ _)
  rw [h]
  refine ((congrArg₂ CategoryStruct.comp (Canon.Bord.sumHom_ofDiffeomorph _ _ _ _)
    (Canon.Bord.ofDiffeomorph_comp _ _ _ _)).trans (Canon.Bord.ofDiffeomorph_comp _ _ _ _)).trans
      (Eq.trans ?_ ((congrArg (CategoryStruct.comp _) ((congrArg₂ CategoryStruct.comp
        (Canon.Bord.sumHom_ofDiffeomorph _ _ _ _) rfl).trans
          (Canon.Bord.ofDiffeomorph_comp _ _ _ _))).trans
            (Canon.Bord.ofDiffeomorph_comp _ _ _ _)).symm)
  exact Canon.Bord.ofDiffeomorph_congr fun x ↦ by rcases x with (x | x) | x <;> rfl

/-- The tensorator is compatible with the left unit isomorphisms. -/
theorem tensorIso_left_unitality (X : ClosedOrientedManifold m) :
    (λ_ ((functor m).obj X)).hom =
      (tensorIso (𝟙_ (ClosedOrientedManifold m)) X).hom ≫ (functor m).map (λ_ X).hom := by
  have h : (functor m).map (λ_ X).hom = _ :=
    mapHom_ofDiffeo (ClosedOrientedManifold.emptySum X)
      (Manifold.Orientation.preserves_emptySum _ _)
  rw [h]
  refine Eq.trans ?_ (Canon.Bord.ofDiffeomorph_comp _ _ _ _).symm
  exact Canon.Bord.ofDiffeomorph_congr fun x ↦ by
    rcases x with x | x
    · exact isEmptyElim (α := (ClosedOrientedManifold.empty m).carrier) x
    · rfl

/-- The tensorator is compatible with the right unit isomorphisms. -/
theorem tensorIso_right_unitality (X : ClosedOrientedManifold m) :
    (ρ_ ((functor m).obj X)).hom =
      (tensorIso X (𝟙_ (ClosedOrientedManifold m))).hom ≫ (functor m).map (ρ_ X).hom := by
  have h : (functor m).map (ρ_ X).hom = _ :=
    mapHom_ofDiffeo (ClosedOrientedManifold.sumEmpty X)
      (Manifold.Orientation.preserves_sumEmpty _ _)
  rw [h]
  refine Eq.trans ?_ (Canon.Bord.ofDiffeomorph_comp _ _ _ _).symm
  exact Canon.Bord.ofDiffeomorph_congr fun x ↦ by
    rcases x with x | x
    · rfl
    · exact isEmptyElim (α := (ClosedOrientedManifold.empty m).carrier) x

variable (m) in
/-- The data which make the functor monoidal. -/
def coreMonoidal : (functor m).CoreMonoidal where
  εIso := Iso.refl _
  μIso := tensorIso
  μIso_hom_natural_left {X Y} f X' := by
    have h := tensorIso_naturality f (𝟙 X')
    rw [CategoryTheory.Functor.map_id, tensorHom_id, tensorHom_id] at h
    exact h
  μIso_hom_natural_right {X Y} X' f := by
    have h := tensorIso_naturality (𝟙 X') f
    rw [CategoryTheory.Functor.map_id, id_tensorHom, id_tensorHom] at h
    exact h
  associativity := tensorIso_associativity
  left_unitality X := by
    refine (tensorIso_left_unitality X).trans ?_
    refine Eq.trans ?_ (congrArg₂ CategoryStruct.comp
      (id_whiskerRight (𝟙_ (Canon.Bord m)) ((functor m).obj X)).symm rfl)
    exact (Category.id_comp _).symm
  right_unitality X := by
    refine (tensorIso_right_unitality X).trans ?_
    refine Eq.trans ?_ (congrArg₂ CategoryStruct.comp
      (whiskerLeft_id ((functor m).obj X) (𝟙_ (Canon.Bord m))).symm rfl)
    exact (Category.id_comp _).symm

/-- The tensorator is compatible with the symmetries. -/
theorem tensorIso_braiding (X Y : ClosedOrientedManifold m) :
    (tensorIso X Y).hom ≫ (functor m).map (β_ X Y).hom =
      (β_ ((functor m).obj X) ((functor m).obj Y)).hom ≫ (tensorIso Y X).hom := by
  have h : (functor m).map (β_ X Y).hom = _ :=
    mapHom_ofDiffeo (ClosedOrientedManifold.sumComm X Y)
      (Manifold.Orientation.preserves_sumSwap _ _)
  rw [h]
  refine (Canon.Bord.ofDiffeomorph_comp _ _ _ _).trans
    (Eq.trans ?_ (Canon.Bord.ofDiffeomorph_comp _ _ _ _).symm)
  exact Canon.Bord.ofDiffeomorph_congr fun x ↦ by rcases x with x | x <;> rfl

/-- The functor between the bordism categories of the two parts of the library is symmetric monoidal. -/
instance braided : (functor m).Braided where
  __ := (coreMonoidal m).toMonoidal
  braided := tensorIso_braiding

/-! ### The inverse functor -/

/-- The bijection `mapHom` between the classes of bordisms in the two parts of the library. -/
def homEquiv (M N : ClosedOrientedManifold m) :
    (M ⟶ N) ≃ ((⟨M.toOther⟩ : Canon.Bord m) ⟶ ⟨N.toOther⟩) :=
  Equiv.ofBijective mapHom bijective_mapHom

variable (m) in
/-- The inverse of the functor between the bordism categories: it keeps every manifold. -/
def inverse : Canon.Bord m ⥤ ClosedOrientedManifold m where
  obj X := ClosedOrientedManifold.ofOther X.manifold
  map {X Y} f := (homEquiv (.ofOther X.manifold) (.ofOther Y.manifold)).symm f
  map_id X := (Equiv.symm_apply_eq _).2 (mapHom_id (.ofOther X.manifold)).symm
  map_comp {X Y Z} f g := by
    refine (Equiv.symm_apply_eq _).2 (Eq.trans ?_ (mapHom_comp _ _).symm)
    exact congrArg₂ CategoryStruct.comp
      ((homEquiv (.ofOther X.manifold) (.ofOther Y.manifold)).apply_symm_apply f).symm
      ((homEquiv (.ofOther Y.manifold) (.ofOther Z.manifold)).apply_symm_apply g).symm

/-- The functor undoes its inverse. -/
theorem functor_map_inverse_map {X Y : Canon.Bord m} (f : X ⟶ Y) :
    (functor m).map ((inverse m).map f) = f :=
  (homEquiv (.ofOther X.manifold) (.ofOther Y.manifold)).apply_symm_apply f

/-- The inverse undoes the functor. -/
theorem inverse_map_functor_map (f : M ⟶ N) : (inverse m).map ((functor m).map f) = f :=
  (homEquiv M N).symm_apply_apply f

variable (m) in
/-- **The bordism categories.**  The bordism category of `BordismB.ClosedOrientedManifold m` is
equivalent to `Canon.Bord m`; the round trips are the identity on manifolds. -/
def equivalence : ClosedOrientedManifold m ≌ Canon.Bord m where
  functor := functor m
  inverse := inverse m
  unitIso := NatIso.ofComponents (fun M => Iso.refl M) fun f =>
    (Category.comp_id _).trans ((inverse_map_functor_map f).symm.trans (Category.id_comp _).symm)
  counitIso := NatIso.ofComponents (fun X => Iso.refl X) fun f =>
    (Category.comp_id _).trans ((functor_map_inverse_map f).trans (Category.id_comp _).symm)
  functor_unitIso_comp M := (Category.comp_id _).trans (mapHom_id M)

/-- The functor of the equivalence of the bordism categories is symmetric monoidal. -/
instance equivalenceBraided : (equivalence m).functor.Braided := inferInstanceAs (functor m).Braided

/-- The inverse functor between the bordism categories is monoidal. -/
instance inverseMonoidal : (inverse m).Monoidal := (equivalence m).inverseMonoidal

/-- The tensorators of the two functors between the bordism categories are inverse to each other. -/
theorem μ_functor_comp_map_μ_inverse (X Y : Canon.Bord m) :
    μ (functor m) ((inverse m).obj X) ((inverse m).obj Y) ≫ (functor m).map (μ (inverse m) X Y) =
      𝟙 (X ⊗ Y) := by
  let : (equivalence m).inverse.Monoidal := inverseMonoidal
  have : (equivalence m).IsMonoidal := ⟨rfl, fun _ _ => rfl⟩
  have h := NatTrans.IsMonoidal.tensor (τ := (equivalence m).toAdjunction.counit) X Y
  exact (Category.comp_id _).symm.trans (h.trans ((Category.comp_id _).trans (id_tensorHom_id _ _)))

/-- The tensorators of the two functors between the bordism categories are inverse to each other,
on the other side. -/
theorem μ_inverse_comp_map_μ_functor (M N : ClosedOrientedManifold m) :
    μ (inverse m) ((functor m).obj M) ((functor m).obj N) ≫ (inverse m).map (μ (functor m) M N) =
      𝟙 (M ⊗ N) := by
  let : (equivalence m).inverse.Monoidal := inverseMonoidal
  have : (equivalence m).IsMonoidal := ⟨rfl, fun _ _ => rfl⟩
  have h := NatTrans.IsMonoidal.tensor (τ := (equivalence m).toAdjunction.unit) M N
  exact ((congrArg₂ CategoryStruct.comp (id_tensorHom_id M N) rfl).trans
    (Category.id_comp _)).symm.trans (h.symm.trans (Category.comp_id _))

/-- The unit maps of the two functors between the bordism categories are inverse to each other. -/
theorem ε_functor_comp_map_ε_inverse :
    ε (functor m) ≫ (functor m).map (ε (inverse m)) = 𝟙 (𝟙_ (Canon.Bord m)) := by
  let : (equivalence m).inverse.Monoidal := inverseMonoidal
  have : (equivalence m).IsMonoidal := ⟨rfl, fun _ _ => rfl⟩
  have h := NatTrans.IsMonoidal.unit (τ := (equivalence m).toAdjunction.counit)
  exact (Category.comp_id _).symm.trans h

/-- The unit maps of the two functors between the bordism categories are inverse to each other,
on the other side. -/
theorem ε_inverse_comp_map_ε_functor :
    ε (inverse m) ≫ (inverse m).map (ε (functor m)) = 𝟙 (𝟙_ (ClosedOrientedManifold m)) := by
  let : (equivalence m).inverse.Monoidal := inverseMonoidal
  have : (equivalence m).IsMonoidal := ⟨rfl, fun _ _ => rfl⟩
  have h := NatTrans.IsMonoidal.unit (τ := (equivalence m).toAdjunction.unit)
  exact h.symm.trans (Category.comp_id _)

/-- The inverse functor between the bordism categories is symmetric monoidal. -/
instance inverseBraided : (inverse m).Braided where
  braided X Y := by
    refine (functor m).map_injective ?_
    rw [← cancel_epi (μ (functor m) _ _), Functor.map_comp, Functor.map_comp,
      Functor.LaxBraided.braided_assoc (F := functor m)]
    refine Eq.trans ?_ (congrArg (CategoryStruct.comp _) (μ_functor_comp_map_μ_inverse Y X).symm)
    refine Eq.trans ?_ (Category.comp_id _).symm
    rw [← Category.assoc]
    refine (congrArg₂ CategoryStruct.comp (μ_functor_comp_map_μ_inverse X Y)
      (functor_map_inverse_map _)).trans ?_
    exact Category.id_comp _

end Published.Links.Bordism
