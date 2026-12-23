import Canon.InfinityCat.CoherentNerve
import Canon.Lemmas.HigherCat.CylinderFillers
import Canon.Lemmas.HigherCat.OpenBox
import Canon.Lemmas.InfinityCat.CoherentNerveMap
import Canon.Lemmas.InfinityCat.CoherentSubcategory

/-!
# The simplicial category of paths along a simplicial functor

For a simplicial functor `G : C ⟶ D` let a simplex of maps from `X` to `Y` be a simplex `f` of the
mapping object of `C` with a homotopy that starts at `G f`.  The homotopies compose pointwise, so
this is a simplicial category, with one projection to `C` and one, the end of the homotopy, to
`D`.  When the mapping objects are Kan complexes both projections lift against monomorphisms, the
second as soon as `G` has on each mapping object a retraction that is a homotopy inverse.

See more: Lurie, *Higher topos theory*, A.3.2.

## Main definitions and results

* `CoherentNerve.Paths G` with `CoherentNerve.Paths.source`, `CoherentNerve.Paths.target` and
  the constant paths `CoherentNerve.Paths.constant`.
* `CoherentNerve.Paths.rlp_monomorphisms_source`,
  `CoherentNerve.Paths.rlp_monomorphisms_target`.
-/

universe v u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
  SSet SimplicialCategory

noncomputable section

namespace CoherentNerve

variable {C D : Type u} [Category.{v} C] [SimplicialCategory C] [Category.{v} D]
  [SimplicialCategory D] (G : EnrichedFunctor SSet.{v} C D)

/-- An object of `C`, to be read as an object of the simplicial category of paths. -/
structure Paths (G : EnrichedFunctor SSet.{v} C D) : Type u where
  /-- The object. -/
  obj : C

namespace Paths

variable {G}

/-- A path over a simplex `f`: a homotopy of simplices that starts at the image of `f`. -/
def IsPath {X Y : C} {d : SimplexCategoryᵒᵖ}
    (p : (sHom X Y).obj d × ((SSet.stdSimplex.obj d.unop ⊗ Δ[1]) ⟶ sHom (G.obj X) (G.obj Y))) :
    Prop :=
  ι₀ ≫ p.2 = SSet.yonedaEquiv.symm ((G.map X Y).app d p.1)

theorem IsPath.restrict {X Y : C} {d d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d')
    {p : (sHom X Y).obj d × ((SSet.stdSimplex.obj d.unop ⊗ Δ[1]) ⟶ sHom (G.obj X) (G.obj Y))}
    (hp : IsPath p) :
    IsPath ((sHom X Y).map θ p.1, SSet.stdSimplex.map θ.unop ▷ Δ[1] ≫ p.2) := by
  unfold IsPath at hp ⊢
  rw [ι₀_comp_assoc, hp, NatTrans.naturality_apply]
  exact SSet.yonedaEquiv_symm_naturality_left θ.unop _

/-- The paths between two objects. -/
def space (X Y : Paths G) : SSet.{v} where
  obj d := {p : (sHom X.obj Y.obj).obj d ×
    ((SSet.stdSimplex.obj d.unop ⊗ Δ[1]) ⟶ sHom (G.obj X.obj) (G.obj Y.obj)) // IsPath p}
  map θ := ↾fun p => ⟨_, p.2.restrict θ⟩
  map_id d := by
    refine ConcreteCategory.hom_ext _ _ fun p => Subtype.ext (Prod.ext ?_ ?_)
    · exact (sHom X.obj Y.obj).map_id_apply d _
    · exact (congrArg (fun φ => φ ▷ Δ[1] ≫ p.1.2) (SSet.stdSimplex.map_id d.unop)).trans
        ((congrArg (· ≫ p.1.2) (id_whiskerRight _ _)).trans (Category.id_comp _))
  map_comp θ χ := by
    refine ConcreteCategory.hom_ext _ _ fun p => Subtype.ext (Prod.ext ?_ ?_)
    · exact (sHom X.obj Y.obj).map_comp_apply θ χ _
    · exact (congrArg (fun φ => φ ▷ Δ[1] ≫ p.1.2) (SSet.stdSimplex.map_comp χ.unop θ.unop)).trans
        ((congrArg (· ≫ p.1.2) (comp_whiskerRight _ _ _)).trans (Category.assoc _ _ _))

/-- The composite of two paths: the pointwise composite of the homotopies. -/
theorem IsPath.comp {X Y Z : C} {d : SimplexCategoryᵒᵖ}
    {p : (sHom X Y).obj d × ((SSet.stdSimplex.obj d.unop ⊗ Δ[1]) ⟶ sHom (G.obj X) (G.obj Y))}
    {q : (sHom Y Z).obj d × ((SSet.stdSimplex.obj d.unop ⊗ Δ[1]) ⟶ sHom (G.obj Y) (G.obj Z))}
    (hp : IsPath p) (hq : IsPath q) :
    IsPath (G := G) (sComp p.1 q.1, lift p.2 q.2 ≫ sHomComp _ _ _) := by
  unfold IsPath at hp hq ⊢
  rw [comp_lift_assoc, hp, hq]
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, map_app_sComp]
  exact congrArg ((sHomComp _ _ _).app d)
    (Prod.ext (SSet.yonedaEquiv.apply_symm_apply _) (SSet.yonedaEquiv.apply_symm_apply _))

theorem isPath_id (X : C) (d : SimplexCategoryᵒᵖ) :
    IsPath (G := G) (sId X d,
      fst _ _ ≫ SSet.yonedaEquiv.symm (sId (G.obj X) d)) := by
  unfold IsPath
  rw [← Category.assoc, ι₀_fst, Category.id_comp]
  exact congrArg SSet.yonedaEquiv.symm
    (congrArg (fun φ => φ.app d PUnit.unit) (G.map_id X)).symm

/-- The composition of paths. -/
def comp (X Y Z : Paths G) : space X Y ⊗ space Y Z ⟶ space X Z where
  app d := ↾fun p => ⟨_, p.1.2.comp p.2.2⟩
  naturality d d' θ := by
    refine ConcreteCategory.hom_ext _ _ fun p => Subtype.ext (Prod.ext ?_ ?_)
    · exact (sComp_map θ _ _).symm
    · change lift (SSet.stdSimplex.map θ.unop ▷ Δ[1] ≫ p.1.1.2)
        (SSet.stdSimplex.map θ.unop ▷ Δ[1] ≫ p.2.1.2) ≫ sHomComp _ _ _ = _
      rw [← comp_lift, Category.assoc]
      rfl

/-- Maps to a mapping object agree when they agree on simplices. -/
theorem hom_ext_app {X Y : D} {T : SSet.{v}} {a b : T ⟶ sHom X Y}
    (h : ∀ (d : SimplexCategoryᵒᵖ) (t : T.obj d), a.app d t = b.app d t) : a = b :=
  SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ (h d)

theorem constPath_app {X : D} {d e : SimplexCategoryᵒᵖ}
    (t : (SSet.stdSimplex.obj d.unop ⊗ Δ[1] : SSet.{v}).obj e) :
    (fst _ _ ≫ SSet.yonedaEquiv.symm (sId X d)).app e t = sId X e :=
  (NatTrans.naturality_apply (eId SSet X) _ PUnit.unit).symm

instance category : Category.{v} (Paths G) where
  Hom X Y := (space X Y) _⦋0⦌
  id X := ⟨_, isPath_id X.obj _⟩
  comp {X Y Z} f g := (comp X Y Z).app _ (f, g)
  id_comp _ := Subtype.ext (Prod.ext (sId_comp _)
    (hom_ext_app fun _ t => (congrArg (sComp · _) (constPath_app t)).trans (sId_comp _)))
  comp_id _ := Subtype.ext (Prod.ext (sComp_id _)
    (hom_ext_app fun _ t => (congrArg (sComp _) (constPath_app t)).trans (sComp_id _)))
  assoc _ _ _ := Subtype.ext (Prod.ext (sComp_assoc _ _ _)
    (hom_ext_app fun _ _ => sComp_assoc _ _ _))

/-- The identity path as a map of simplicial sets. -/
def mappingId (X : Paths G) : 𝟙_ SSet.{v} ⟶ space X X where
  app d := ↾fun _ => ⟨_, isPath_id X.obj d⟩
  naturality d d' θ := by
    refine ConcreteCategory.hom_ext _ _ fun _ => Subtype.ext (Prod.ext ?_ ?_)
    · exact NatTrans.naturality_apply (eId SSet X.obj) θ PUnit.unit
    · refine hom_ext_app fun e t => (constPath_app t).trans ?_
      exact (constPath_app (d := d) ((SSet.stdSimplex.map θ.unop ▷ Δ[1]).app e t)).symm

instance simplicialCategory : SimplicialCategory (Paths G) where
  Hom := space
  id := mappingId
  comp := comp
  id_comp X Y := by
    ext d a
    exact Subtype.ext (Prod.ext (sId_comp _)
      (hom_ext_app fun _ t => (congrArg (sComp · _) (constPath_app t)).trans (sId_comp _)))
  comp_id X Y := by
    ext d a
    exact Subtype.ext (Prod.ext (sComp_id _)
      (hom_ext_app fun _ t => (congrArg (sComp _) (constPath_app t)).trans (sComp_id _)))
  assoc W X Y Z := by
    ext d ⟨a, b, c⟩
    exact Subtype.ext (Prod.ext (sComp_assoc _ _ _) (hom_ext_app fun _ _ => sComp_assoc _ _ _))
  homEquiv {X Y} := (SSet.unitHomEquiv (space X Y)).symm
  homEquiv_id X := by
    refine (SSet.unitHomEquiv _).injective ?_
    rw [Equiv.apply_symm_apply]
    rfl
  homEquiv_comp {X Y Z} f g := by
    refine (SSet.unitHomEquiv _).injective ?_
    rw [Equiv.apply_symm_apply]
    exact congrArg₂ (fun a b => (comp X Y Z).app _ (a, b))
      ((SSet.unitHomEquiv (space X Y)).apply_symm_apply f).symm
      ((SSet.unitHomEquiv (space Y Z)).apply_symm_apply g).symm

/-- The simplices that paths start from. -/
def sourceMap (X Y : Paths G) : space X Y ⟶ sHom X.obj Y.obj where
  app _ := ↾fun p => p.1.1
  naturality _ _ _ := rfl

/-- The ends of paths. -/
def targetMap (X Y : Paths G) : space X Y ⟶ sHom (G.obj X.obj) (G.obj Y.obj) where
  app d := ↾fun p => p.1.2.app d ((ι₁ : SSet.stdSimplex.obj d.unop ⟶ _).app d
    (SSet.stdSimplex.objEquiv.symm (𝟙 d.unop)))
  naturality d d' θ := by
    refine ConcreteCategory.hom_ext _ _ fun p => ?_
    refine Eq.trans ?_ (NatTrans.naturality_apply p.1.2 θ _)
    refine congrArg (p.1.2.app d') ?_
    refine Eq.trans ?_ (NatTrans.naturality_apply
      (ι₁ : SSet.stdSimplex.obj d.unop ⟶ _) θ _)
    refine congrArg ((ι₁ : SSet.stdSimplex.obj d.unop ⟶ _).app d') ?_
    exact congrArg (SSet.stdSimplex.objEquiv.symm) ((Category.id_comp θ.unop).trans
      (Category.comp_id θ.unop).symm)

variable (G) in
/-- The simplicial functor to the simplices that paths start from. -/
def source : EnrichedFunctor SSet.{v} (Paths G) C where
  obj X := X.obj
  map := sourceMap
  map_id _ := rfl
  map_comp _ _ _ := rfl

variable (G) in
/-- The simplicial functor to the ends of paths. -/
def target : EnrichedFunctor SSet.{v} (Paths G) D where
  obj X := G.obj X.obj
  map := targetMap
  map_id X := by
    ext d ⟨⟩
    exact constPath_app _
  map_comp _ _ _ := rfl

/-- The homotopy of a simplex of paths, evaluated at a point of the interval. -/
def eval (X Y : Paths G) : space X Y ⊗ Δ[1] ⟶ sHom (G.obj X.obj) (G.obj Y.obj) where
  app d := ↾fun q => q.1.1.2.app d (SSet.stdSimplex.objEquiv.symm (𝟙 d.unop), q.2)
  naturality d d' θ := by
    refine ConcreteCategory.hom_ext _ _ fun q => ?_
    refine Eq.trans ?_ (NatTrans.naturality_apply q.1.1.2 θ _)
    refine congrArg (q.1.1.2.app d') (Prod.ext ?_ rfl)
    exact congrArg (SSet.stdSimplex.objEquiv.symm) ((Category.id_comp θ.unop).trans
      (Category.comp_id θ.unop).symm)

theorem ι₀_eval (X Y : Paths G) :
    ι₀ ≫ eval X Y = sourceMap X Y ≫ G.map X.obj Y.obj := by
  ext d p
  refine Eq.trans ?_ ((congrArg (fun φ => φ.app d (SSet.stdSimplex.objEquiv.symm (𝟙 d.unop)))
    p.2).trans ((SSet.yonedaEquiv_symm_app_objEquiv_symm _ (𝟙 d.unop)).trans
      ((sHom _ _).map_id_apply d _)))
  rfl

theorem ι₁_eval (X Y : Paths G) : ι₁ ≫ eval X Y = targetMap X Y := rfl

/-- Paths are known by the simplices they start from and their homotopies. -/
theorem space_hom_ext {X Y : Paths G} {T : SSet.{v}} {a b : T ⟶ space X Y}
    (h₁ : a ≫ sourceMap X Y = b ≫ sourceMap X Y)
    (h₂ : a ▷ Δ[1] ≫ eval X Y = b ▷ Δ[1] ≫ eval X Y) : a = b := by
  ext d t
  refine Subtype.ext (Prod.ext (congrArg (fun φ => φ.app d t) h₁) (hom_ext_app fun e q => ?_))
  obtain ⟨x, i⟩ := q
  obtain ⟨φ, rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective x
  have h := congrArg (fun ψ => ψ.app e ((T.map φ.op t, i) : (T ⊗ Δ[1] : SSet.{v}).obj e)) h₂
  have key : ∀ c : T ⟶ space X Y,
      (c ▷ Δ[1] ≫ eval X Y).app e (T.map φ.op t, i) =
        (c.app d t).1.2.app e (SSet.stdSimplex.objEquiv.symm φ, i) := fun c => by
    refine (congrArg (fun p => (eval X Y).app e (p, i))
      (NatTrans.naturality_apply c φ.op t)).trans ?_
    exact congrArg (fun z => (c.app d t).1.2.app e (z, i))
      (congrArg SSet.stdSimplex.objEquiv.symm (Category.id_comp φ))
  exact (key a).symm.trans (h.trans (key b))

/-- A map to the paths from a map to the mapping object and a homotopy that starts at its image. -/
def toSpace {X Y : Paths G} {T : SSet.{v}} (g : T ⟶ sHom X.obj Y.obj)
    (H : T ⊗ Δ[1] ⟶ sHom (G.obj X.obj) (G.obj Y.obj)) (h : ι₀ ≫ H = g ≫ G.map X.obj Y.obj) :
    T ⟶ space X Y where
  app d := ↾fun t => ⟨(g.app d t, SSet.yonedaEquiv.symm t ▷ Δ[1] ≫ H), by
    unfold IsPath
    rw [ι₀_comp_assoc, h]
    exact SSet.yonedaEquiv_symm_comp _ _⟩
  naturality d d' θ := by
    refine ConcreteCategory.hom_ext _ _ fun t => Subtype.ext (Prod.ext ?_ ?_)
    · exact NatTrans.naturality_apply g θ t
    · exact (congrArg (fun φ => φ ▷ Δ[1] ≫ H)
        (SSet.yonedaEquiv_symm_naturality_left θ.unop t).symm).trans
          ((congrArg (· ≫ H) (comp_whiskerRight _ _ _)).trans (Category.assoc _ _ _))

theorem toSpace_source {X Y : Paths G} {T : SSet.{v}} (g : T ⟶ sHom X.obj Y.obj)
    (H : T ⊗ Δ[1] ⟶ sHom (G.obj X.obj) (G.obj Y.obj)) (h : ι₀ ≫ H = g ≫ G.map X.obj Y.obj) :
    toSpace g H h ≫ sourceMap X Y = g :=
  rfl

theorem toSpace_eval {X Y : Paths G} {T : SSet.{v}} (g : T ⟶ sHom X.obj Y.obj)
    (H : T ⊗ Δ[1] ⟶ sHom (G.obj X.obj) (G.obj Y.obj)) (h : ι₀ ≫ H = g ≫ G.map X.obj Y.obj) :
    toSpace g H h ▷ Δ[1] ≫ eval X Y = H := by
  ext d ⟨t, i⟩
  change H.app d ((SSet.yonedaEquiv.symm t).app d (SSet.stdSimplex.objEquiv.symm (𝟙 d.unop)), i) =
    H.app d (t, i)
  rw [SSet.yonedaEquiv_symm_app_objEquiv_symm]
  exact congrArg (fun z => H.app d (z, i)) (T.map_id_apply d t)

/-- On the boundary of the interval a map out of a cylinder is the pair of its ends. -/
theorem whiskerRight_boundary_eq {W Z : SSet.{v}} (F : Δ[1] ⊗ W ⟶ Z) :
    (∂Δ[1] : (Δ[1] : SSet.{v}).Subcomplex).ι ▷ W ≫ F = HigherCat.boundaryOneTensorDesc
      (lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 W) ≫ F)
      (lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) (𝟙 W) ≫ F) := by
  ext n ⟨x, w⟩
  have key : ∀ i, SSet.stdSimplex.asOrderHom x.1 0 = i →
      x.1 = (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i) :
        (Δ[1] : SSet.{v}) ⟶ Δ[1]).app n x.1 := fun i hi =>
    SSet.stdSimplex.ext _ _ fun a => (HigherCat.boundaryOne_asOrderHom_eq x a 0).trans hi
  change F.app n (x.1, w) = if SSet.stdSimplex.asOrderHom x.1 0 = 0 then _ else _
  rcases (show ∀ i : Fin 2, i = 0 ∨ i = 1 by decide) (SSet.stdSimplex.asOrderHom x.1 0) with
    hs | hs
  · rw [if_pos hs]
    exact congrArg (fun z => F.app n (z, w)) (key 0 hs)
  · rw [if_neg (by rw [hs]; decide)]
    exact congrArg (fun z => F.app n (z, w)) (key 1 hs)

/-- **The projection of paths to their starts lifts against monomorphisms.** -/
theorem rlp_monomorphisms_source [∀ X Y : D, KanComplex (sHom X Y)] (X Y : Paths G) :
    (MorphismProperty.monomorphisms SSet.{v}).rlp (sourceMap X Y) := by
  intro A B i hi
  have : Mono i := hi
  refine ⟨fun {a g} sq => ?_⟩
  obtain ⟨H, hH, hH₀⟩ := HigherCat.exists_cylinder_of_mono i (a ▷ Δ[1] ≫ eval X Y) 0
    (g ≫ G.map X.obj Y.obj) (by
      change i ≫ g ≫ _ = ι₀ ≫ a ▷ Δ[1] ≫ eval X Y
      rw [ι₀_comp_assoc, ι₀_eval, ← Category.assoc, ← sq.w, Category.assoc])
  refine ⟨⟨{ l := toSpace g H hH₀, fac_left := space_hom_ext ?_ ?_, fac_right := rfl }⟩⟩
  · exact sq.w.symm
  · rw [comp_whiskerRight, Category.assoc]
    exact (congrArg (i ▷ Δ[1] ≫ ·) (toSpace_eval g H hH₀)).trans hH

/-- **The projection of paths to their ends lifts against monomorphisms** when the simplicial
functor has on the mapping object a retraction that is a homotopy inverse. -/
theorem rlp_monomorphisms_target [∀ X Y : C, KanComplex (sHom X Y)]
    [∀ X Y : D, KanComplex (sHom X Y)] (X Y : Paths G)
    (h : ∃ (ψ : sHom (G.obj X.obj) (G.obj Y.obj) ⟶ sHom X.obj Y.obj)
      (K : sHom (G.obj X.obj) (G.obj Y.obj) ⊗ Δ[1] ⟶ sHom (G.obj X.obj) (G.obj Y.obj)),
      G.map X.obj Y.obj ≫ ψ = 𝟙 _ ∧ ι₀ ≫ K = 𝟙 _ ∧ ι₁ ≫ K = ψ ≫ G.map X.obj Y.obj) :
    (MorphismProperty.monomorphisms SSet.{v}).rlp (targetMap X Y) := by
  intro A B i hi
  have : Mono i := hi
  obtain ⟨ψ, K, hψ, hK₀, hK₁⟩ := h
  refine ⟨fun {a v} sq => ?_⟩
  let φ := G.map X.obj Y.obj
  let HA : A ⊗ Δ[1] ⟶ sHom (G.obj X.obj) (G.obj Y.obj) := a ▷ Δ[1] ≫ eval X Y
  have hA₀ : ι₀ ≫ HA = (a ≫ sourceMap X Y) ≫ φ := by
    change ι₀ ≫ a ▷ Δ[1] ≫ eval X Y = _
    rw [ι₀_comp_assoc, ι₀_eval, Category.assoc]
  have hA₁ : ι₁ ≫ HA = i ≫ v := by
    change ι₁ ≫ a ▷ Δ[1] ≫ eval X Y = _
    rw [ι₁_comp_assoc, ι₁_eval, sq.w]
  obtain ⟨G₁, hG₁, hG₁'⟩ := HigherCat.exists_cylinder_of_mono i (HA ≫ ψ) 1 (v ≫ ψ) (by
    change i ≫ v ≫ ψ = ι₁ ≫ HA ≫ ψ
    rw [reassoc_of% hA₁])
  change ι₁ ≫ G₁ = _ at hG₁'
  let g : B ⟶ sHom X.obj Y.obj := ι₀ ≫ G₁
  have hg : i ≫ g = a ≫ sourceMap X Y := by
    change i ≫ ι₀ ≫ G₁ = _
    rw [← ι₀_comp_assoc, hG₁, reassoc_of% hA₀, hψ, Category.comp_id]
  let S : (Δ[1] : SSet.{v}) ⊗ (A ⊗ Δ[1]) ⟶ (A ⊗ Δ[1]) ⊗ Δ[1] :=
    lift (lift (snd _ _ ≫ fst _ _) (fst _ _)) (snd _ _ ≫ snd _ _)
  have hS : ∀ j : Fin 2,
      lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm j)) (𝟙 (A ⊗ Δ[1])) ≫ S =
        (lift (𝟙 A) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm j))) ▷ Δ[1] := fun j => by
    ext : 1 <;> (try ext : 1) <;> simp [S, SSet.comp_const]
  have hβ : ∀ j : Fin 2,
      lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm j)) (𝟙 B) ≫ (β_ Δ[1] B).hom =
        lift (𝟙 B) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm j)) := fun j => by
    ext : 1 <;> simp
  let p := (MonoidalClosed.pre (∂Δ[1] : (Δ[1] : SSet.{v}).Subcomplex).ι).app
    (sHom (G.obj X.obj) (G.obj Y.obj))
  let top : A ⊗ Δ[1] ⟶ (ihom (Δ[1] : SSet.{v})).obj (sHom (G.obj X.obj) (G.obj Y.obj)) :=
    curry (S ≫ HA ▷ Δ[1] ≫ K)
  let base : B ⊗ Δ[1] ⟶ (ihom (∂Δ[1] : SSet.{v})).obj (sHom (G.obj X.obj) (G.obj Y.obj)) :=
    curry (HigherCat.boundaryOneTensorDesc ((g ≫ φ) ▷ Δ[1] ≫ K) (v ▷ Δ[1] ≫ K))
  obtain ⟨G₂, hG₂p, hG₂A, -⟩ := HigherCat.exists_lift_cylinder_of_mono i (p := p) base top 1
    (curry ((β_ Δ[1] B).hom ≫ G₁ ≫ φ)) (by
      simp only [top, base, p, curry_pre_app, ← curry_natural_left]
      refine congrArg curry ?_
      rw [HigherCat.whiskerLeft_boundaryOneTensorDesc, whiskerRight_boundary_eq, reassoc_of% hS,
        reassoc_of% hS]
      change HigherCat.boundaryOneTensorDesc (ι₀ ▷ Δ[1] ≫ HA ▷ Δ[1] ≫ K)
        (ι₁ ▷ Δ[1] ≫ HA ▷ Δ[1] ≫ K) = _
      rw [← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, hA₀, hA₁, ← hg]
      simp only [comp_whiskerRight, Category.assoc]) (by
      simp only [base, p, curry_pre_app, ← curry_natural_left]
      refine congrArg curry ?_
      rw [HigherCat.whiskerLeft_boundaryOneTensorDesc, whiskerRight_boundary_eq, reassoc_of% hβ,
        reassoc_of% hβ]
      change HigherCat.boundaryOneTensorDesc (ι₀ ≫ G₁ ≫ φ) (ι₁ ≫ G₁ ≫ φ) =
        HigherCat.boundaryOneTensorDesc (ι₁ ≫ (g ≫ φ) ▷ Δ[1] ≫ K) (ι₁ ≫ v ▷ Δ[1] ≫ K)
      rw [ι₁_comp_assoc, ι₁_comp_assoc, hK₁, reassoc_of% hG₁', Category.assoc,
        reassoc_of% hψ]
      rfl) (by
      simp only [top, ← curry_natural_left]
      refine congrArg curry ?_
      rw [BraidedCategory.braiding_naturality_right_assoc, reassoc_of% hG₁, ← hK₁]
      change (β_ Δ[1] A).hom ≫ HA ≫ ι₁ ≫ K = Δ[1] ◁ ι₁ ≫ S ≫ HA ▷ Δ[1] ≫ K
      rw [← ι₁_comp_assoc]
      simp only [← Category.assoc]
      refine congrArg (· ≫ _) ?_
      refine congrArg (· ≫ _) ?_
      ext : 1 <;> (try ext : 1) <;> simp [S, SSet.comp_const])
  let U : (Δ[1] : SSet.{v}) ⊗ B ⟶ sHom (G.obj X.obj) (G.obj Y.obj) := uncurry (ι₀ ≫ G₂)
  have hU : (∂Δ[1] : (Δ[1] : SSet.{v}).Subcomplex).ι ▷ B ≫ U =
      HigherCat.boundaryOneTensorDesc (g ≫ φ) v := by
    apply curry_injective
    rw [← curry_pre_app, curry_uncurry, Category.assoc, hG₂p]
    simp only [base, ← curry_natural_left, HigherCat.whiskerLeft_boundaryOneTensorDesc]
    rw [ι₀_comp_assoc, ι₀_comp_assoc, hK₀, Category.comp_id, Category.comp_id]
  rw [whiskerRight_boundary_eq] at hU
  obtain ⟨hU₀, hU₁⟩ := HigherCat.boundaryOneTensorDesc_inj hU
  let H : B ⊗ Δ[1] ⟶ sHom (G.obj X.obj) (G.obj Y.obj) := (β_ B Δ[1]).hom ≫ U
  have hH : ∀ j : Fin 2,
      lift (𝟙 B) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm j)) ≫ (β_ B Δ[1]).hom =
        lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm j)) (𝟙 B) := fun j => by
    ext : 1 <;> simp
  have hH₀ : ι₀ ≫ H = g ≫ φ := ((reassoc_of% hH 0) U).trans hU₀
  have hH₁ : ι₁ ≫ H = v := ((reassoc_of% hH 1) U).trans hU₁
  have hHA : i ▷ Δ[1] ≫ H = HA := by
    change i ▷ Δ[1] ≫ (β_ B Δ[1]).hom ≫ uncurry (ι₀ ≫ G₂) = _
    rw [BraidedCategory.braiding_naturality_left_assoc, ← uncurry_natural_left,
      ← ι₀_comp_assoc, hG₂A]
    simp only [top, ← curry_natural_left, uncurry_curry]
    change _ ≫ Δ[1] ◁ ι₀ ≫ S ≫ HA ▷ Δ[1] ≫ K = _
    have e : (β_ A Δ[1]).hom ≫ Δ[1] ◁ ι₀ ≫ S = ι₀ := by
      ext : 1 <;> (try ext : 1) <;> simp [S, SSet.comp_const]
    rw [reassoc_of% e, ι₀_comp_assoc, hK₀, Category.comp_id]
  refine ⟨⟨{ l := toSpace g H hH₀, fac_left := space_hom_ext hg ?_, fac_right := ?_ }⟩⟩
  · rw [comp_whiskerRight, Category.assoc, toSpace_eval, hHA]
  · rw [← ι₁_eval, ← ι₁_comp_assoc, toSpace_eval, hH₁]

end Paths

end CoherentNerve
