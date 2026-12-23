import Canon.AlgebraicTopology.Quasicategory.MappingSpace
import Canon.Lemmas.HigherCat.WeakEquivalence
import Mathlib.AlgebraicTopology.SimplexCategory.SemiSimplexCategory

/-!
# Adjoining degenerate simplices to the faces of a simplicial set

The functor that forgets the degeneracies of a simplicial set has a left adjoint, which adjoins
degenerate simplices. If every simplex of `Z` is the base of a cone over one vertex, naturally in
the simplex, then the same is true for `Z` with new degenerate simplices, which is therefore weakly
contractible. This applies to the nerve of a category with an initial object.

## Main definitions

* `SSet.faces`, `SSet.withDegeneracies`: forgetting and adjoining degeneracies.
* `SSet.coneBase`, `SSet.conePoint`: the base and the first vertex of a cone.

## Main results

* `SSet.isWeakEquivalence_toUnit_of_cone`: a simplicial set with natural cones is weakly
  contractible.
* `SSet.isWeakEquivalence_toUnit_withDegeneracies_nerve`: the nerve of a category with an initial
  object stays weakly contractible when its degenerate simplices are replaced by new ones.

Original citation: Goerss, Jardine, Simplicial homotopy theory.
See more: Ebert, Randal-Williams, Semi-simplicial spaces, arXiv:1705.03774, Section 1.1 (Freely
adding degeneracies), Lemma 1.8; Lemma 1.12 (extra degeneracies); Warner, Topics in Topology and
Homotopy Theory, arXiv:2007.02467; Sattler, Constructive homotopy theory of marked semisimplicial
sets, arXiv:1809.11168.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits

universe v u

namespace SimplexCategory

/-- The map `[n] ⟶ [0] ⋆ [n]` that moves the vertices over `0` to the new vertex. -/
def toCone {n : SimplexCategory} (τ : n ⟶ ⦋1⦌) : n ⟶ addBottom.obj n :=
  mkHom
    { toFun i := if τ.toOrderHom i = 0 then 0 else i.succ
      monotone' i j h := by
        have h' := τ.toOrderHom.monotone h
        dsimp only
        split_ifs with hi hj hj
        · exact le_rfl
        · exact Fin.zero_le _
        · exact absurd (Fin.le_zero_iff.1 (hj ▸ h')) hi
        · exact Fin.succ_le_succ_iff.2 h }

private theorem toCone_of_eq {n : SimplexCategory} {τ : n ⟶ ⦋1⦌} {i : Fin (n.len + 1)}
    (h : τ.toOrderHom i = 0) : (toCone τ).toOrderHom i = 0 :=
  if_pos h

private theorem toCone_of_ne {n : SimplexCategory} {τ : n ⟶ ⦋1⦌} {i : Fin (n.len + 1)}
    (h : τ.toOrderHom i ≠ 0) : (toCone τ).toOrderHom i = i.succ :=
  if_neg h

/-- Moving vertices to the new one is natural. -/
theorem comp_toCone {m n : SimplexCategory} (θ : m ⟶ n) (τ : n ⟶ ⦋1⦌) :
    θ ≫ toCone τ = toCone (θ ≫ τ) ≫ addBottom.map θ := by
  ext i : 3
  by_cases h : τ.toOrderHom (θ.toOrderHom i) = 0
  · exact (toCone_of_eq h).trans
      (congrArg (addBottom.map θ).toOrderHom (toCone_of_eq (τ := θ ≫ τ) h)).symm
  · exact (toCone_of_ne h).trans
      (congrArg (addBottom.map θ).toOrderHom (toCone_of_ne (τ := θ ≫ τ) h)).symm

/-- Over `0` all vertices move. -/
theorem toCone_zero (n : SimplexCategory) :
    toCone (const n ⦋1⦌ 0) = const n (addBottom.obj n) 0 := by
  ext i : 3
  exact toCone_of_eq rfl

/-- Over `1` no vertex moves. -/
theorem toCone_one (n : ℕ) : toCone (const ⦋n⦌ ⦋1⦌ 1) = δ 0 := by
  ext i : 3
  exact toCone_of_ne (τ := const ⦋n⦌ ⦋1⦌ 1) (by decide : (1 : Fin 2) ≠ 0)

/-- Adjoining a first vertex keeps injective maps injective. -/
theorem mono_addBottom_map {m n : SimplexCategory} (f : m ⟶ n) [Mono f] :
    Mono (addBottom.map f) := by
  rw [mono_iff_injective] at *
  intro i j h
  induction i using Fin.cases with
  | zero =>
    induction j using Fin.cases with
    | zero => rfl
    | succ j => exact absurd h.symm (Fin.succ_ne_zero _)
  | succ i =>
    induction j using Fin.cases with
    | zero => exact absurd h (Fin.succ_ne_zero _)
    | succ j => exact congrArg Fin.succ (‹Function.Injective f› (Fin.succ_injective _ h))

end SimplexCategory

namespace SemiSimplexCategory

/-- The map `[m + 1] ⟶ [n + 1]` that extends `f` and keeps the new first vertices. -/
noncomputable def coneMap {m n : SemiSimplexCategory} (f : m ⟶ n) :
    (⟨m.len + 1⟩ : SemiSimplexCategory) ⟶ ⟨n.len + 1⟩ :=
  @homOfMono ⟨m.len + 1⟩ ⟨n.len + 1⟩ (SimplexCategory.addBottom.map (toSimplexCategory.map f))
    (SimplexCategory.mono_addBottom_map _)

/-- The extended map as a map of ordinals. -/
theorem toSimplexCategory_map_coneMap {m n : SemiSimplexCategory} (f : m ⟶ n) :
    toSimplexCategory.map (coneMap f) =
      SimplexCategory.addBottom.map (toSimplexCategory.map f) :=
  @toSimplexCategory_map_homOfMono ⟨m.len + 1⟩ ⟨n.len + 1⟩
    (SimplexCategory.addBottom.map (toSimplexCategory.map f)) (SimplexCategory.mono_addBottom_map _)

end SemiSimplexCategory

namespace SSet

open SimplexCategory HigherCat

/-! ### Cones -/

/-- The face opposite to the first vertex. -/
def coneBase (K : SSet.{u}) : (addBottom.op ⋙ K : SSet.{u}) ⟶ K where
  app n := K.map (δ (n := n.unop.len) 0).op
  naturality n m f := by
    refine (K.map_comp _ _).symm.trans (Eq.trans ?_ (K.map_comp _ _))
    exact congrArg (fun g => K.map g.op) (Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ => rfl)))

/-- The first vertex. -/
def conePoint (K : SSet.{u}) :
    (addBottom.op ⋙ K : SSet.{u}) ⟶ ((Functor.const _).obj (K _⦋0⦌) : SSet.{u}) where
  app n := K.map (SimplexCategory.const ⦋0⦌ ⦋n.unop.len + 1⦌ 0).op
  naturality n m f := by
    refine (K.map_comp _ _).symm.trans (Eq.trans ?_ (Category.comp_id _).symm)
    exact congrArg (fun g => K.map g.op) (Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ => rfl)))

/-- A simplicial set is weakly contractible if every simplex is the base of a cone over one
vertex, naturally in the simplex. -/
theorem isWeakEquivalence_toUnit_of_cone {K : SSet.{u}} (s : K ⟶ addBottom.op ⋙ K)
    (hs : s ≫ coneBase K = 𝟙 K) (v : K _⦋0⦌)
    (hv : ∀ n, ∀ x : K _⦋n⦌, (conePoint K).app _ (s.app _ x) = v) :
    HigherCat.IsWeakEquivalence (toUnit K) := by
  let H : K ⊗ Δ[1] ⟶ K :=
    { app n := ↾fun x => K.map (toCone (stdSimplex.objEquiv x.2)).op (s.app n x.1)
      naturality n m f := by
        ext ⟨x, τ⟩
        have h := NatTrans.naturality_apply s f x
        change K.map (toCone (f.unop ≫ stdSimplex.objEquiv τ)).op (s.app m (K.map f x)) =
          K.map f (K.map (toCone (stdSimplex.objEquiv τ)).op (s.app n x))
        rw [h]
        exact (K.map_comp_apply _ _ _).symm.trans
          ((congrArg (fun g => K.map g (s.app n x))
            (congrArg Quiver.Hom.op (comp_toCone f.unop (stdSimplex.objEquiv τ)).symm)).trans
              (K.map_comp_apply _ _ _)) }
  have h₀ : ι₀ ≫ H = toUnit K ≫ const v := by
    ext ⟨n⟩ x
    change K.map (toCone (SimplexCategory.const n ⦋1⦌ 0)).op (s.app _ x) = K.map _ v
    rw [← hv n.len x]
    refine (congrArg (fun g => K.map g.op (s.app _ x)) (toCone_zero n)).trans ?_
    exact K.map_comp_apply (SimplexCategory.const ⦋0⦌ ⦋n.len + 1⦌ 0).op
      (SimplexCategory.const n ⦋0⦌ 0).op _
  have h₁ : ι₁ ≫ H = 𝟙 K := by
    ext ⟨n⟩ x
    change K.map (toCone (SimplexCategory.const ⦋n.len⦌ ⦋1⦌ 1)).op (s.app _ x) = x
    exact (congrArg (fun g : ⦋n.len⦌ ⟶ ⦋n.len + 1⦌ => K.map g.op (s.app (op ⦋n.len⦌) x))
      (toCone_one n.len)).trans congr($(hs).app (op ⦋n.len⦌) x)
  refine isWeakEquivalence_of_homotopyInverse _ (const v) ?_ ?_
  · refine HomotopyClass.mk_eq_of_homotopy { h := H, h₀ := h₀, h₁ := h₁, rel := ?_ }
    ext _ ⟨⟨_, hx⟩, _⟩
    simp at hx
  · exact congrArg HomotopyClass.mk (toUnit_unique _ _)

/-- The chains of arrows of a category with an initial object are the bases of chains that start
there. -/
def nerveCone {C : Type u} [Category.{v} C] {I : C} (hI : IsInitial I) :
    nerve C ⟶ (addBottom.op ⋙ nerve C : SSet) where
  app n := ↾fun F : ComposableArrows C n.unop.len => F.precomp (hI.to F.left)
  naturality n m θ := by
    ext F
    refine Functor.hext (Fin.cases rfl fun _ => rfl) ?_
    intro i j f
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => exact heq_of_eq (hI.hom_ext _ _)
      | succ j => exact heq_of_eq (hI.hom_ext _ _)
    | succ i =>
      induction j using Fin.cases with
      | zero => exact absurd (leOfHom f) (not_le.2 (Fin.succ_pos _))
      | succ j => rfl

/-- The cone over a chain has this chain as its base. -/
theorem nerveCone_comp_coneBase {C : Type u} [Category.{v} C] {I : C} (hI : IsInitial I) :
    nerveCone hI ≫ coneBase (nerve C) = 𝟙 _ := by
  ext n F
  exact Functor.hext (fun _ => rfl) fun _ _ _ => heq_of_eq rfl

/-- The cones over all chains have the same first vertex. -/
theorem conePoint_nerveCone {C : Type u} [Category.{v} C] {I : C} (hI : IsInitial I) {n : ℕ}
    (F : (nerve C) _⦋n⦌) :
    (conePoint (nerve C)).app _ ((nerveCone hI).app _ F) = ComposableArrows.mk₀ I :=
  Functor.hext (fun _ => rfl) fun _ _ _ => heq_of_eq (hI.hom_ext _ _)

/-! ### New degenerate simplices -/

/-- The semisimplicial set underlying a simplicial set. -/
abbrev faces : SSet.{u} ⥤ SemiSimplexCategoryᵒᵖ ⥤ Type u :=
  (Functor.whiskeringLeft _ _ _).obj SemiSimplexCategory.toSimplexCategory.op

/-- The simplicial set that arises from a semisimplicial set by adjoining degenerate simplices. -/
noncomputable abbrev withDegeneracies : (SemiSimplexCategoryᵒᵖ ⥤ Type u) ⥤ SSet.{u} :=
  SemiSimplexCategory.toSimplexCategory.op.lan

/-- Adjoining degenerate simplices is left adjoint to forgetting degeneracies. -/
noncomputable abbrev facesAdj : withDegeneracies.{u} ⊣ faces :=
  Functor.lanAdjunction SemiSimplexCategory.toSimplexCategory.op (Type u)

/-- The faces of a simplex of `Z` do not change when new degenerate simplices are adjoined. -/
theorem map_facesAdj_unit (Z : SSet.{u}) {m n : ℕ} (g : ⦋m⦌ ⟶ ⦋n⦌) (hg : Mono g) (y : Z _⦋n⦌) :
    (withDegeneracies.obj (faces.obj Z)).map g.op
        ((facesAdj.unit.app (faces.obj Z)).app (op ⟨n⟩) y) =
      (facesAdj.unit.app (faces.obj Z)).app (op ⟨m⟩) (Z.map g.op y) := by
  have h := NatTrans.naturality_apply (facesAdj.unit.app (faces.obj Z))
    (@SemiSimplexCategory.homOfMono ⟨m⟩ ⟨n⟩ g hg).op y
  have hm := @SemiSimplexCategory.toSimplexCategory_map_homOfMono ⟨m⟩ ⟨n⟩ g hg
  change (facesAdj.unit.app (faces.obj Z)).app (op ⟨m⟩)
    (Z.map (SemiSimplexCategory.toSimplexCategory.map
      (@SemiSimplexCategory.homOfMono ⟨m⟩ ⟨n⟩ g hg)).op y) =
    (withDegeneracies.obj (faces.obj Z)).map (SemiSimplexCategory.toSimplexCategory.map
      (@SemiSimplexCategory.homOfMono ⟨m⟩ ⟨n⟩ g hg)).op _ at h
  rw [hm] at h
  exact h.symm

variable {Z : SSet.{u}} (s : Z ⟶ addBottom.op ⋙ Z)

/-- The cones over the simplices of `Z`, with new degenerate simplices. -/
noncomputable def coneFaces :
    faces.obj Z ⟶ faces.obj (addBottom.op ⋙ withDegeneracies.obj (faces.obj Z) : SSet.{u}) where
  app n := s.app (op ⦋n.unop.len⦌) ≫ (facesAdj.unit.app (faces.obj Z)).app (op ⟨n.unop.len + 1⟩)
  naturality n m f := by
    let g := SemiSimplexCategory.coneMap f.unop
    have h := (facesAdj.unit.app (faces.obj Z)).naturality g.op
    have h' := s.naturality (SemiSimplexCategory.toSimplexCategory.map f.unop).op
    change Z.map (SemiSimplexCategory.toSimplexCategory.map g).op ≫ _ = _ ≫
      (withDegeneracies.obj (faces.obj Z)).map
        (SemiSimplexCategory.toSimplexCategory.map g).op at h
    rw [SemiSimplexCategory.toSimplexCategory_map_coneMap] at h
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫
      (facesAdj.unit.app (faces.obj Z)).app (op ⟨m.unop.len + 1⟩)) h').trans ?_)
    exact ((Category.assoc _ _ _).trans (congrArg (s.app (op ⦋n.unop.len⦌) ≫ ·) h)).trans
      (Category.assoc _ _ _).symm

/-- A simplicial set with natural cones stays weakly contractible when its degenerate simplices are
replaced by new ones. -/
theorem isWeakEquivalence_toUnit_withDegeneracies (hs : s ≫ coneBase Z = 𝟙 Z) (v : Z _⦋0⦌)
    (hv : ∀ n, ∀ x : Z _⦋n⦌, (conePoint Z).app _ (s.app _ x) = v) :
    HigherCat.IsWeakEquivalence (toUnit (withDegeneracies.obj (faces.obj Z))) := by
  let K := withDegeneracies.obj (faces.obj Z)
  let η : faces.obj Z ⟶ faces.obj K := facesAdj.unit.app (faces.obj Z)
  let t : K ⟶ (addBottom.op ⋙ K : SSet.{u}) := (facesAdj.homEquiv _ _).symm (coneFaces s)
  have ht : η ≫ faces.map t = coneFaces s :=
    (facesAdj.homEquiv_unit _ _ _).symm.trans (Equiv.apply_symm_apply _ _)
  have h₁ : t ≫ coneBase K = 𝟙 K := by
    apply (facesAdj.homEquiv _ _).injective
    rw [facesAdj.homEquiv_unit, facesAdj.homEquiv_unit, faces.map_comp, reassoc_of% ht]
    ext ⟨⟨n⟩⟩ x
    exact (map_facesAdj_unit Z (δ 0) inferInstance _).trans
      (congrArg (η.app (op ⟨n⟩)) congr($(hs).app _ x))
  have h₂ : t ≫ conePoint K = { app := fun _ => ↾fun _ => η.app (op ⟨0⟩) v } := by
    apply (facesAdj.homEquiv _ _).injective
    rw [facesAdj.homEquiv_unit, facesAdj.homEquiv_unit, faces.map_comp, reassoc_of% ht]
    ext ⟨⟨n⟩⟩ x
    exact (map_facesAdj_unit Z (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0)
      (SimplexCategory.mono_iff_injective.2 fun _ _ _ => Subsingleton.elim (α := Fin 1) _ _)
        _).trans (congrArg (η.app (op ⟨0⟩)) (hv n x))
  exact isWeakEquivalence_toUnit_of_cone t h₁ (η.app (op ⟨0⟩) v) fun n x => congr($(h₂).app _ x)

/-- The nerve of a category with an initial object stays weakly contractible when its degenerate
simplices are replaced by new ones. -/
theorem isWeakEquivalence_toUnit_withDegeneracies_nerve {C : Type u} [SmallCategory C] {I : C}
    (hI : IsInitial I) :
    HigherCat.IsWeakEquivalence (toUnit (withDegeneracies.obj (faces.obj (nerve C)))) :=
  isWeakEquivalence_toUnit_withDegeneracies (nerveCone hI) (nerveCone_comp_coneBase hI)
    (ComposableArrows.mk₀ I) fun _ F => conePoint_nerveCone hI F

end SSet
