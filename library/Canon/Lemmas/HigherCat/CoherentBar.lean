import Canon.HigherCat.CoherentNat
import Canon.Lemmas.HigherCat.ArrowFunctor
import Canon.Lemmas.HigherCat.WeakEquivalence

/-!
# The bar resolution of a diagram of simplicial sets

For a diagram `F` of simplicial sets on a small category `D` the bar resolution is the diagram
whose `p`-simplices at `d` are the chains `d₀ ⟶ ⋯ ⟶ d_p` with an arrow `d_p ⟶ d` and a
`p`-simplex of `F(d₀)`: the diagonal of the simplicial replacement of `F`.  It maps to `F` by
levelwise weak homotopy equivalences.

## Main definitions

* `HigherCat.coherentBar F` and `HigherCat.coherentBar.counit F : coherentBar F ⟶ F`.

## Main results

* `HigherCat.coherentBar.isWeakEquivalence_counit_app`.
-/

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

universe u

namespace HigherCat

variable {D : Type} [SmallCategory D]

namespace coherentBar

/-- A simplex of the bar resolution: a chain, a simplex of the diagram at its start and an arrow
from its end. -/
structure Simplex (F : D ⥤ SSet.{u}) (d : D) (Δ : SimplexCategoryᵒᵖ) : Type u where
  /-- The chain. -/
  chain : ComposableArrows D Δ.unop.len
  /-- The simplex at the start. -/
  val : (F.obj chain.left).obj Δ
  /-- The arrow from the end. -/
  arrow : chain.right ⟶ d

variable {F : D ⥤ SSet.{u}}

/-- The functor of the vertices of a simplicial operator. -/
abbrev vertexFunctor {Δ Δ' : SimplexCategoryᵒᵖ} (θ : Δ ⟶ Δ') :
    Fin (Δ'.unop.len + 1) ⥤ Fin (Δ.unop.len + 1) :=
  θ.unop.toOrderHom.monotone.functor

/-- In a diagram on a thin category composites of arrows only depend on the ends. -/
theorem map_comp_map {J : Type} [SmallCategory J] [Quiver.IsThin J] (σ : J ⥤ D) {i j l : J}
    (f : i ⟶ j) (g : j ⟶ l) (h : i ⟶ l) : σ.map f ≫ σ.map g = σ.map h := by
  rw [← σ.map_comp, Subsingleton.elim (f ≫ g) h]

/-- The composite of two maps of a diagram, on simplices. -/
theorem map_app_map_app (F : D ⥤ SSet.{u}) {Δ : SimplexCategoryᵒᵖ} {a b c : D} (f : a ⟶ b)
    (g : b ⟶ c) (x : (F.obj a).obj Δ) :
    (F.map g).app Δ ((F.map f).app Δ x) = (F.map (f ≫ g)).app Δ x := by
  rw [F.map_comp]
  rfl

/-- Simplices of the bar resolution with equal chains are equal when their data correspond. -/
theorem Simplex.ext' {d : D} {Δ : SimplexCategoryᵒᵖ} {a b : Simplex F d Δ}
    (e : a.chain = b.chain)
    (hval : (F.map (eqToHom (congrArg ComposableArrows.left e))).app Δ a.val = b.val)
    (harrow : a.arrow = eqToHom (congrArg ComposableArrows.right e) ≫ b.arrow) : a = b := by
  obtain ⟨σ, x, h⟩ := a
  obtain ⟨σ', x', h'⟩ := b
  obtain rfl : σ = σ' := e
  simp only [eqToHom_refl, Category.id_comp] at hval harrow
  rw [F.map_id] at hval
  subst harrow
  congr 1

/-- The action of a simplicial operator. -/
def Simplex.pullback {d : D} {Δ Δ' : SimplexCategoryᵒᵖ} (θ : Δ ⟶ Δ') (a : Simplex F d Δ) :
    Simplex F d Δ' where
  chain := vertexFunctor θ ⋙ a.chain
  val := (F.map (a.chain.map (homOfLE (Fin.zero_le (θ.unop.toOrderHom 0))))).app Δ'
    ((F.obj a.chain.left).map θ a.val)
  arrow := a.chain.map (homOfLE (Fin.le_last (θ.unop.toOrderHom (Fin.last _)))) ≫ a.arrow

/-- The action of an arrow of the shape. -/
def Simplex.push {d d' : D} {Δ : SimplexCategoryᵒᵖ} (g : d ⟶ d') (a : Simplex F d Δ) :
    Simplex F d' Δ :=
  ⟨a.chain, a.val, a.arrow ≫ g⟩

theorem Simplex.pullback_id {d : D} {Δ : SimplexCategoryᵒᵖ} (a : Simplex F d Δ) :
    a.pullback (𝟙 Δ) = a := by
  refine Simplex.ext' rfl ?_ ?_
  · show (F.map (𝟙 _)).app Δ ((F.map (a.chain.map (𝟙 _))).app Δ
      ((F.obj a.chain.left).map (𝟙 Δ) a.val)) = a.val
    rw [a.chain.map_id, F.map_id, (F.obj a.chain.left).map_id]
    rfl
  · show a.chain.map (𝟙 _) ≫ a.arrow = 𝟙 _ ≫ a.arrow
    rw [a.chain.map_id]

theorem Simplex.pullback_comp {d : D} {Δ Δ' Δ'' : SimplexCategoryᵒᵖ} (θ : Δ ⟶ Δ')
    (θ' : Δ' ⟶ Δ'') (a : Simplex F d Δ) :
    a.pullback (θ ≫ θ') = (a.pullback θ).pullback θ' := by
  refine Simplex.ext' rfl ?_ ?_
  · show (F.map (𝟙 _)).app Δ'' ((F.map _).app Δ'' ((F.obj a.chain.left).map (θ ≫ θ') a.val)) =
      (F.map (a.chain.map _)).app Δ'' ((F.obj _).map θ'
        ((F.map _).app Δ' ((F.obj a.chain.left).map θ a.val)))
    rw [(F.obj a.chain.left).map_comp]
    refine Eq.trans ?_ (congrArg _ (NatTrans.naturality_apply (F.map _) θ' _))
    refine Eq.trans ?_ (map_app_map_app F _ _ _).symm
    refine (map_app_map_app F _ _ _).trans (congrArg (fun f => (F.map f).app Δ'' _) ?_)
    exact (Category.comp_id _).trans (map_comp_map a.chain _ _ _).symm
  · show a.chain.map _ ≫ a.arrow = 𝟙 _ ≫ a.chain.map _ ≫ a.chain.map _ ≫ a.arrow
    rw [Category.id_comp]
    exact ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ a.arrow) (map_comp_map a.chain _ _ _))).symm

end coherentBar

/-- The bar resolution of a diagram of simplicial sets. -/
def coherentBar (F : D ⥤ SSet.{u}) : D ⥤ SSet.{u} where
  obj d :=
    { obj := fun Δ => coherentBar.Simplex F d Δ
      map := fun θ => ↾coherentBar.Simplex.pullback θ
      map_id := fun Δ => by
        ext a
        exact a.pullback_id
      map_comp := fun θ θ' => by
        ext a
        exact a.pullback_comp θ θ' }
  map g :=
    { app := fun _ => ↾coherentBar.Simplex.push g
      naturality := fun Δ Δ' θ => ConcreteCategory.hom_ext _ _ fun a =>
        congrArg (fun h => (⟨_, (a.pullback θ).val, h⟩ : coherentBar.Simplex F _ Δ'))
          (Category.assoc (a.chain.map _) a.arrow g) }
  map_id d := by
    ext Δ a
    exact congrArg (coherentBar.Simplex.mk _ _) (Category.comp_id _)
  map_comp g g' := by
    ext Δ a
    exact congrArg (coherentBar.Simplex.mk _ _) (Category.assoc _ _ _).symm

namespace coherentBar

variable {F : D ⥤ SSet.{u}}

/-- The map of the bar resolution to the diagram that composes the chain. -/
def counit (F : D ⥤ SSet.{u}) : coherentBar F ⟶ F where
  app d :=
    { app := fun Δ => ↾fun a => (F.map (a.chain.hom ≫ a.arrow)).app Δ a.val
      naturality := fun Δ Δ' θ => by
        refine ConcreteCategory.hom_ext _ _ fun a => ?_
        show (F.map ((a.pullback θ).chain.hom ≫ (a.pullback θ).arrow)).app Δ'
            (a.pullback θ).val =
          (F.obj d).map θ ((F.map (a.chain.hom ≫ a.arrow)).app Δ a.val)
        rw [← NatTrans.naturality_apply]
        refine (map_app_map_app F _ _ _).trans (congrArg (fun f => (F.map f).app Δ' _) ?_)
        show a.chain.map _ ≫ a.chain.map _ ≫ a.chain.map _ ≫ a.arrow = a.chain.hom ≫ a.arrow
        refine (Category.assoc _ _ _).symm.trans ((Category.assoc _ _ _).symm.trans ?_)
        exact congrArg (· ≫ a.arrow) ((congrArg (· ≫ a.chain.map _)
          (map_comp_map a.chain _ _ (homOfLE (Fin.zero_le _)))).trans
            (map_comp_map a.chain _ _ _)) }
  naturality d d' g := by
    ext Δ a
    show (F.map (a.chain.hom ≫ a.arrow ≫ g)).app Δ a.val =
      (F.map g).app Δ ((F.map (a.chain.hom ≫ a.arrow)).app Δ a.val)
    rw [map_app_map_app, Category.assoc]

/-- The section of the counit at one object: the constant chain. -/
def sectionAt (F : D ⥤ SSet.{u}) (d : D) : F.obj d ⟶ (coherentBar F).obj d where
  app Δ := ↾fun x => ⟨(Functor.const _).obj d, x, 𝟙 d⟩
  naturality Δ Δ' θ := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    refine Simplex.ext' rfl ?_ ?_
    · show (F.map (𝟙 _)).app Δ' ((F.obj d).map θ x) =
        (F.map (𝟙 d)).app Δ' ((F.obj d).map θ x)
      rfl
    · show 𝟙 d = 𝟙 d ≫ 𝟙 d ≫ 𝟙 d
      simp

/-- The arrows from the chain of a simplex to its target, as a natural transformation to the
constant chain. -/
def Simplex.toTarget {d : D} {Δ : SimplexCategoryᵒᵖ} (a : Simplex F d Δ) :
    a.chain ⟶ (Functor.const _).obj d where
  app i := a.chain.map (homOfLE (Fin.le_last i)) ≫ a.arrow
  naturality i j f := by
    show a.chain.map f ≫ a.chain.map _ ≫ a.arrow = (a.chain.map _ ≫ a.arrow) ≫ 𝟙 d
    rw [Category.comp_id, ← Category.assoc, map_comp_map]

theorem Simplex.toTarget_pullback {d : D} {Δ Δ' : SimplexCategoryᵒᵖ} (θ : Δ ⟶ Δ')
    (a : Simplex F d Δ) :
    (a.pullback θ).toTarget = Functor.whiskerLeft (vertexFunctor θ) a.toTarget := by
  ext i
  show a.chain.map _ ≫ a.chain.map _ ≫ a.arrow = a.chain.map _ ≫ a.arrow
  exact (Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ a.arrow) (map_comp_map a.chain _ _ _))

/-- The chain of a simplex with the vertices over `1` of a simplex `c` of the interval moved to
the target. -/
abbrev Simplex.deformChain {d : D} {Δ : SimplexCategoryᵒᵖ} (a : Simplex F d Δ)
    (c : (Δ[1] : SSet.{u}).obj Δ) : ComposableArrows D Δ.unop.len :=
  (SSet.stdSimplex.objEquiv c).toOrderHom.monotone.functor.prod' (𝟭 _) ⋙
    arrowFunctor a.toTarget

/-- The arrow from the start of the chain of a simplex to that of the deformed chain. -/
def Simplex.deformStart {d : D} {Δ : SimplexCategoryᵒᵖ} (a : Simplex F d Δ)
    (c : (Δ[1] : SSet.{u}).obj Δ) : a.chain.left ⟶ (a.deformChain c).left :=
  (arrowFunctor a.toTarget).map (X := ((0 : Fin 2), (0 : Fin (Δ.unop.len + 1))))
    (CategoryTheory.Prod.mkHom
      (homOfLE (Fin.zero_le ((SSet.stdSimplex.objEquiv c).toOrderHom 0))) (𝟙 _))

/-- The arrow from the end of the deformed chain to the target. -/
def Simplex.deformEnd {d : D} {Δ : SimplexCategoryᵒᵖ} (a : Simplex F d Δ)
    (c : (Δ[1] : SSet.{u}).obj Δ) : (a.deformChain c).right ⟶ d :=
  (arrowFunctor a.toTarget).map (Y := ((Fin.last 1 : Fin 2), Fin.last Δ.unop.len))
    (CategoryTheory.Prod.mkHom
      (homOfLE (Fin.le_last ((SSet.stdSimplex.objEquiv c).toOrderHom (Fin.last _)))) (𝟙 _))

/-- The deformation of a simplex: the vertices over `1` are moved to the target. -/
def Simplex.deform {d : D} {Δ : SimplexCategoryᵒᵖ} (a : Simplex F d Δ)
    (c : (Δ[1] : SSet.{u}).obj Δ) : Simplex F d Δ :=
  ⟨a.deformChain c, (F.map (a.deformStart c)).app Δ a.val, a.deformEnd c⟩

instance isThin_prod {J J' : Type} [SmallCategory J] [SmallCategory J'] [Quiver.IsThin J]
    [Quiver.IsThin J'] : Quiver.IsThin (J × J') :=
  fun _ _ => ⟨fun _ _ => CategoryTheory.Prod.hom_ext (Subsingleton.elim _ _)
    (Subsingleton.elim _ _)⟩

theorem map_arrowFunctor_toTarget {d : D} {Δ : SimplexCategoryᵒᵖ} (a : Simplex F d Δ)
    {i j : Fin (Δ.unop.len + 1)} (g : i ⟶ j) :
    (arrowFunctor a.toTarget).map (CategoryTheory.Prod.mkHom (𝟙 (0 : Fin 2)) g) =
      a.chain.map g := by
  show ((ComposableArrows.mk₁ a.toTarget).map (𝟙 (0 : Fin 2))).app i ≫ a.chain.map g = _
  rw [CategoryTheory.Functor.map_id]
  exact Category.id_comp _

theorem map_arrowFunctor_toTarget_cross {d : D} {Δ : SimplexCategoryᵒᵖ} (a : Simplex F d Δ)
    (i : Fin (Δ.unop.len + 1)) (h : (0 : Fin 2) ⟶ 1) :
    (arrowFunctor a.toTarget).map (CategoryTheory.Prod.mkHom h (𝟙 i)) = a.toTarget.app i := by
  show a.toTarget.app i ≫ 𝟙 d = _
  exact Category.comp_id _

theorem map_arrowFunctor_toTarget_one {d : D} {Δ : SimplexCategoryᵒᵖ} (a : Simplex F d Δ)
    {i j : Fin (Δ.unop.len + 1)} (g : i ⟶ j) :
    (arrowFunctor a.toTarget).map (CategoryTheory.Prod.mkHom (𝟙 (1 : Fin 2)) g) = 𝟙 d := by
  show ((ComposableArrows.mk₁ a.toTarget).map (𝟙 (1 : Fin 2))).app i ≫ 𝟙 d = _
  rw [CategoryTheory.Functor.map_id]
  exact Category.id_comp _

/-- The simplex cut out of a diagram on a square by a simplex of the interval. -/
abbrev cutSquare {d : D} {Δ : SimplexCategoryᵒᵖ} (c : (Δ[1] : SSet.{u}).obj Δ)
    (T : Fin 2 × Fin (Δ.unop.len + 1) ⥤ D) (v : (F.obj (T.obj (0, 0))).obj Δ)
    (h : T.obj (Fin.last 1, Fin.last _) ⟶ d) : Simplex F d Δ :=
  ⟨(SSet.stdSimplex.objEquiv c).toOrderHom.monotone.functor.prod' (𝟭 _) ⋙ T,
    (F.map (T.map (CategoryTheory.Prod.mkHom
      (homOfLE (Fin.zero_le ((SSet.stdSimplex.objEquiv c).toOrderHom 0))) (𝟙 _)))).app Δ v,
    T.map (CategoryTheory.Prod.mkHom
      (homOfLE (Fin.le_last ((SSet.stdSimplex.objEquiv c).toOrderHom (Fin.last _)))) (𝟙 _)) ≫ h⟩

theorem cutSquare_congr {d : D} {Δ : SimplexCategoryᵒᵖ} (c : (Δ[1] : SSet.{u}).obj Δ)
    {T T' : Fin 2 × Fin (Δ.unop.len + 1) ⥤ D} (e : T = T')
    {v : (F.obj (T.obj (0, 0))).obj Δ} {v' : (F.obj (T'.obj (0, 0))).obj Δ}
    {h : T.obj (Fin.last 1, Fin.last _) ⟶ d} {h' : T'.obj (Fin.last 1, Fin.last _) ⟶ d}
    (hv : HEq v v') (hh : HEq h h') : cutSquare c T v h = cutSquare c T' v' h' := by
  subst e
  obtain rfl := eq_of_heq hv
  obtain rfl := eq_of_heq hh
  rfl

theorem Simplex.pullback_deform {d : D} {Δ Δ' : SimplexCategoryᵒᵖ} (θ : Δ ⟶ Δ')
    (a : Simplex F d Δ) (c : (Δ[1] : SSet.{u}).obj Δ) :
    (a.deform c).pullback θ = (a.pullback θ).deform ((Δ[1] : SSet.{u}).map θ c) := by
  have e : arrowFunctor (a.pullback θ).toTarget =
      (𝟭 (Fin 2)).prod (vertexFunctor θ) ⋙ arrowFunctor a.toTarget := by
    rw [a.toTarget_pullback θ]
    exact (prod_comp_arrowFunctor _ _).symm
  let c' := (Δ[1] : SSet.{u}).map θ c
  refine Eq.trans (b := cutSquare c' ((𝟭 (Fin 2)).prod (vertexFunctor θ) ⋙
    arrowFunctor a.toTarget) (a.pullback θ).val (𝟙 d)) ?_
      ((cutSquare_congr c' e.symm HEq.rfl HEq.rfl).trans
        (congrArg (Simplex.mk _ _) (Category.comp_id _)))
  refine Simplex.ext' rfl ?_ ?_
  · refine (congrArg _ (congrArg _ (NatTrans.naturality_apply (F.map _) θ _).symm)).trans ?_
    refine ((congrArg _ (map_app_map_app F _ _ _)).trans (map_app_map_app F _ _ _)).trans
      (Eq.trans ?_ (map_app_map_app F _ _ _).symm)
    refine congrArg (fun f => (F.map f).app Δ' ((F.obj a.chain.left).map θ a.val)) ?_
    refine (Category.comp_id _).trans ?_
    refine (map_comp_map (arrowFunctor a.toTarget) _ _ (CategoryTheory.Prod.mkHom
      (homOfLE (Fin.zero_le _)) (homOfLE (Fin.zero_le _)))).trans ?_
    refine Eq.trans (map_comp_map (arrowFunctor a.toTarget)
      (CategoryTheory.Prod.mkHom (𝟙 (0 : Fin 2))
        (homOfLE (Fin.zero_le (θ.unop.toOrderHom 0))))
      (CategoryTheory.Prod.mkHom (homOfLE (Fin.zero_le _)) (𝟙 _)) _).symm ?_
    exact congrArg (· ≫ _) (map_arrowFunctor_toTarget a _)
  · refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    exact map_comp_map (arrowFunctor a.toTarget) _ _ (CategoryTheory.Prod.mkHom
      (homOfLE (Fin.le_last _)) (homOfLE (Fin.le_last _)))

/-- The deformation of the bar resolution onto the constant chains. -/
def deformation (F : D ⥤ SSet.{u}) (d : D) : (coherentBar F).obj d ⊗ Δ[1] ⟶ (coherentBar F).obj d where
  app Δ := ↾fun p => Simplex.deform p.1 p.2
  naturality Δ Δ' θ := by
    refine ConcreteCategory.hom_ext _ _ fun p => ?_
    exact (Simplex.pullback_deform θ p.1 p.2).symm

theorem ι₀_deformation (F : D ⥤ SSet.{u}) (d : D) :
    SSet.ι₀ ≫ deformation F d = 𝟙 _ := by
  ext Δ a
  refine Simplex.ext' (CategoryTheory.Functor.hext (fun i => rfl) fun i j f =>
    heq_of_eq (map_arrowFunctor_toTarget (a : Simplex F d Δ) f)) ?_ ?_
  · refine (map_app_map_app F _ _ _).trans ?_
    refine Eq.trans (congrArg (fun f : (a : Simplex F d Δ).chain.left ⟶ (a : Simplex F d Δ).chain.left =>
      (F.map f).app Δ (a : Simplex F d Δ).val) (a₂ := 𝟙 _) ?_) ?_
    · exact (Category.comp_id _).trans ((map_arrowFunctor_toTarget (a : Simplex F d Δ)
        (𝟙 _)).trans (CategoryTheory.Functor.map_id _ _))
    · rw [F.map_id]
      rfl
  · refine Eq.trans (map_arrowFunctor_toTarget_cross (a : Simplex F d Δ) _ _) ?_
    refine Eq.trans ?_ (Category.id_comp _).symm
    exact (congrArg (· ≫ (a : Simplex F d Δ).arrow) (CategoryTheory.Functor.map_id _ _)).trans
      (Category.id_comp _)

theorem ι₁_deformation (F : D ⥤ SSet.{u}) (d : D) :
    SSet.ι₁ ≫ deformation F d = (counit F).app d ≫ sectionAt F d := by
  ext Δ a
  refine Simplex.ext' (CategoryTheory.Functor.hext (fun i => rfl) fun i j f =>
    heq_of_eq (map_arrowFunctor_toTarget_one (a : Simplex F d Δ) f)) ?_ ?_
  · refine (map_app_map_app F _ _ _).trans ?_
    refine congrArg (fun f : (a : Simplex F d Δ).chain.left ⟶ d =>
      (F.map f).app Δ (a : Simplex F d Δ).val) ?_
    exact (Category.comp_id _).trans (map_arrowFunctor_toTarget_cross _ _ _)
  · refine Eq.trans ?_ (Category.id_comp _).symm
    exact map_arrowFunctor_toTarget_one (a : Simplex F d Δ) _

/-- The counit of the bar resolution is a levelwise weak homotopy equivalence. -/
theorem isWeakEquivalence_counit_app (F : D ⥤ SSet.{u}) (d : D) :
    IsWeakEquivalence ((counit F).app d) := by
  refine isWeakEquivalence_of_homotopyInverse _ (sectionAt F d)
    (HomotopyClass.mk_eq_of_homotopy ?_).symm (congrArg HomotopyClass.mk ?_)
  · exact
      { h := deformation F d
        h₀ := ι₀_deformation F d
        h₁ := ι₁_deformation F d
        rel := by ext _ ⟨⟨_, hx⟩, _⟩; simp at hx }
  · ext Δ x
    show (F.map (_ ≫ 𝟙 d)).app Δ x = x
    refine (congrArg (fun f => (F.map f).app Δ x) (Category.comp_id (𝟙 d))).trans ?_
    rw [F.map_id]
    rfl

end coherentBar

end HigherCat
