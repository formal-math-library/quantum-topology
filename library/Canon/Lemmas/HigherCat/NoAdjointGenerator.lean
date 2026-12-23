import Canon.HigherCat.Adjoints
import Canon.HigherCat.DwyerKan
import Canon.HigherCat.KMonoidal
import Canon.Lemmas.HigherCat.AdjunctionUnit
import Canon.Lemmas.HigherCat.ContractibleBase
import Canon.Lemmas.HigherCat.PointedPair
import Canon.Lemmas.HigherCat.SegalSpaceIso

/-!
# A monoid with an element that has no right inverse has no adjoints after completion

A simplicial set with one vertex, placed in the first of two directions, deloops a discrete
monoidal category.  If it is levelwise weakly equivalent to a Segal space with a Dwyer–Kan
equivalence to a monoidal 2-fold Segal space that has adjoints, then every edge has a right
inverse: the adjoint of its image is isomorphic to an image, and the unit, an arrow between images,
comes from an arrow of a discrete space, hence relates equal edges.

Everything takes place in the bisimplicial sets of path components.

## Main results

* `HigherCat.NoAdjointGenerator.not_hasAdjoints`
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace HigherCat.NoAdjointGenerator

universe u

open NUpleSimplicialSpace

/-- The levels with entry zero after the first, functorially. -/
def zeroSliceFunctor (n : ℕ) : NUpleSimplicialSpace.{u} (n + 1) ⥤ SimplicialObject SSet.{u} :=
  (Functor.whiskeringLeft _ _ _).obj ((prodOpEquiv SimplexCategory).inverse ⋙ (consFunctor n).op) ⋙
    Functor.curry ⋙ (Functor.whiskeringRight _ _ _).obj ((evaluation _ _).obj (op (zeroIndex n)))

/-- A 2-uple simplicial space as a bisimplicial space. -/
def cells₂ (X : NUpleSimplicialSpace.{u} 2) : SimplicialObject (SimplicialObject SSet.{u}) :=
  X.curry ⋙ zeroSliceFunctor 0

/-- A map of 2-uple simplicial spaces as a map of bisimplicial spaces. -/
def cells₂Map {X Y : NUpleSimplicialSpace.{u} 2} (f : X ⟶ Y) : cells₂ X ⟶ cells₂ Y :=
  Functor.whiskerRight (curryMap f) (zeroSliceFunctor 0)

/-- The two descriptions of the index of cells agree. -/
def indexIso (a b : SimplexCategory) :
    (cellIndexFunctor 1 2).obj (a, b) ≅ (consFunctor 1).obj
        (a, (consFunctor 0).obj (b, zeroIndex 0)) :=
  Pi.isoMk fun i => Fin.cases (Iso.refl a) (fun j => Fin.cases (Iso.refl b) (fun k => k.elim0) j) i

/-- The bisimplicial space is that of 1- and 2-morphisms. -/
noncomputable def cellsIso (X : NUpleSimplicialSpace.{u} 2) : X.cells 1 ≅ cells₂ X :=
  NatIso.ofComponents (fun a => NatIso.ofComponents
    (fun b => X.mapIso (indexIso a.unop b.unop).symm.op)
    (fun {b b'} f => by
      refine (X.map_comp _ _).symm.trans ((congrArg X.map ?_).trans (X.map_comp _ _))
      refine Quiver.Hom.unop_inj (funext fun i => ?_)
      fin_cases i <;> rfl))
    (fun {a a'} f => by
      refine NatTrans.ext (funext fun b => ?_)
      refine (X.map_comp _ _).symm.trans ((congrArg X.map ?_).trans (X.map_comp _ _))
      refine Quiver.Hom.unop_inj (funext fun i => ?_)
      fin_cases i <;> rfl)

theorem isSegalSpace_cells₂ {X : NUpleSimplicialSpace.{u} 2} (h : IsNUpleSegal X) (a : ℕ) :
    IsSegalSpace ((cells₂ X).obj (op ⦋a⦌)) := by
  let I (b : SimplexCategory) : (sliceFunctor (1 : Fin 2) fun _ => ⦋a⦌).obj b ≅
      (consFunctor 1).obj (⦋a⦌, (consFunctor 0).obj (b, zeroIndex 0)) :=
    Pi.isoMk fun i => Fin.cases (Iso.refl _)
        (fun j => Fin.cases (Iso.refl _) (fun k => k.elim0) j) i
  refine IsSegalSpace.of_iso (NatIso.ofComponents (fun b => X.mapIso (I b.unop).symm.op)
    fun {b b'} f => ?_) (h 1 fun _ => ⦋a⦌)
  refine (X.map_comp _ _).symm.trans ((congrArg X.map ?_).trans (X.map_comp _ _))
  refine Quiver.Hom.unop_inj (funext fun i => ?_)
  fin_cases i <;> rfl

/-- The path components of a simplicial space, a simplicial set. -/
abbrev comps (Z : SimplicialObject SSet.{u}) : SimplicialObject (Type u) :=
  Z ⋙ SSet.π₀Functor

/-- The class of a point. -/
abbrev cls {Z : SimplicialObject SSet.{u}} {m : SimplexCategoryᵒᵖ} (z : (Z.obj m) _⦋0⦌) :
    (comps Z).obj m :=
  SSet.π₀.mk z

/-- Two components of objects are joined by an arrow. -/
def Joined (Z : SimplicialObject SSet.{u}) (a b : (comps Z).obj (op ⦋0⦌)) : Prop :=
  ∃ e : (comps Z).obj (op ⦋1⦌),
    (comps Z).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op e = a ∧
      (comps Z).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op e = b

theorem map_cls {Z : SimplicialObject SSet.{u}} {a b : SimplexCategoryᵒᵖ} (f : a ⟶ b)
    (z : (Z.obj a) _⦋0⦌) : (comps Z).map f (cls z) = cls ((Z.map f).app (op ⦋0⦌) z) :=
  rfl

theorem map_map {Z : SimplicialObject SSet.{u}} {a b c : SimplexCategory} (f : a ⟶ b) (g : b ⟶ c)
    (z : (comps Z).obj (op c)) :
    (comps Z).map f.op ((comps Z).map g.op z) = (comps Z).map (f ≫ g).op z := by
  rw [op_comp, Functor.map_comp_apply]

theorem Joined.map {Z Z' : SimplicialObject SSet.{u}} (φ : Z ⟶ Z')
    {a b : (comps Z).obj (op ⦋0⦌)} (h : Joined Z a b) :
    Joined Z' ((Functor.whiskerRight φ SSet.π₀Functor).app _ a)
      ((Functor.whiskerRight φ SSet.π₀Functor).app _ b) := by
  obtain ⟨e, rfl, rfl⟩ := h
  exact ⟨(Functor.whiskerRight φ SSet.π₀Functor).app _ e,
    (NatTrans.naturality_apply (Functor.whiskerRight φ SSet.π₀Functor) _ e).symm,
    (NatTrans.naturality_apply (Functor.whiskerRight φ SSet.π₀Functor) _ e).symm⟩

theorem Joined.of_mapSpace {Z : SimplicialObject SSet.{u}} {x y : (Z _⦋0⦌) _⦋0⦌}
    (f : (mapSpace Z x y) _⦋0⦌) : Joined Z (cls x) (cls y) := by
  obtain ⟨a, ⟨e₀⟩, ⟨e₁⟩⟩ := mapSpace.exists_edges Z f
  exact ⟨cls a, SSet.π₀.sound e₀, SSet.π₀.sound e₁⟩

theorem Joined.of_hoArrow {Z : SimplicialObject SSet.{u}} (v : HoArrow Z) :
    Joined Z (cls v.src) (cls v.tgt) := by
  obtain ⟨x, y, c⟩ := v
  obtain ⟨f, rfl⟩ := SSet.π₀.mk_surjective c
  exact Joined.of_mapSpace f

theorem Joined.nonempty_mapSpace {Z : SimplicialObject SSet.{u}} [SSet.KanComplex (Z _⦋0⦌)]
    {x y : (Z _⦋0⦌) _⦋0⦌} (h : Joined Z (cls x) (cls y)) :
    Nonempty ((mapSpace Z x y) _⦋0⦌) := by
  obtain ⟨e, he, he'⟩ := h
  obtain ⟨a, rfl⟩ := SSet.π₀.mk_surjective e
  obtain ⟨p⟩ := nonempty_edge_of_π₀_mk_eq (Z _⦋0⦌) he
  obtain ⟨q⟩ := nonempty_edge_of_π₀_mk_eq (Z _⦋0⦌) he'
  exact ⟨SSet.yonedaEquiv (mapSpace.pathPoint Z a _ _ (intervalVertex_zero_comp_edge p)
    (intervalVertex_one_comp_edge p) (intervalVertex_zero_comp_edge q)
    (intervalVertex_one_comp_edge q))⟩

theorem Joined.trans {Z : SimplicialObject SSet.{u}} (hZ : IsSegalSpace Z)
    {a b c : (comps Z).obj (op ⦋0⦌)} (h : Joined Z a b) (h' : Joined Z b c) : Joined Z a c := by
  obtain ⟨p, rfl, hp⟩ := h
  obtain ⟨q, hq, rfl⟩ := h'
  obtain ⟨p, rfl⟩ := SSet.π₀.mk_surjective p
  obtain ⟨q, rfl⟩ := SSet.π₀.mk_surjective q
  have : SSet.KanComplex (Z _⦋0⦌) := hZ.1 0
  have : SSet.KanComplex (Z _⦋1⦌) := hZ.1 1
  obtain ⟨γ⟩ := nonempty_edge_of_π₀_mk_eq (Z _⦋0⦌) (hp.trans hq.symm)
  let r : Δ[0] ⟶ hoPullback (Z.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ (Fin.last 1)).op)
      (Z.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op) :=
    hoPullback.mk (SSet.const p) (SSet.const q) (pathSpace.ofHom (SSet.yonedaEquiv.symm γ.edge))
      (by rw [pathSpace.ofHom_ev, intervalVertex_zero_comp_edge, SSet.const_comp]; rfl)
      (by rw [pathSpace.ofHom_ev, intervalVertex_one_comp_edge, SSet.const_comp])
  obtain ⟨w, hw⟩ := (hZ.2 1 1).isWeakEquivalence_lift.bijective_mapπ₀.2
    (SSet.π₀.mk (SSet.yonedaEquiv r))
  obtain ⟨t, rfl⟩ := SSet.π₀.mk_surjective w
  have h₁ : cls (Z := Z) ((Z.map (SimplexCategory.subinterval (n := 1 + 1) 0 1 (by omega)).op).app
      (op ⦋0⦌) t) = cls p := by
    refine Eq.trans ?_ ((congrArg (SSet.mapπ₀ (hoPullback.fst _ _)) hw).trans ?_)
    · exact congrArg SSet.π₀.mk (congrArg (fun g => g.app (op ⦋0⦌) t)
        (hoPullback.lift_fst (hZ.2 1 1).w).symm)
    · exact congrArg SSet.π₀.mk ((SSet.yonedaEquiv_comp r _).symm.trans
        ((congrArg SSet.yonedaEquiv (hoPullback.mk_fst _ _ _ _ _)).trans
          (SSet.yonedaEquiv_const _)))
  have h₂ : cls (Z := Z) ((Z.map (SimplexCategory.subinterval (n := 1 + 1) 1 1 le_rfl).op).app
      (op ⦋0⦌) t) = cls q := by
    refine Eq.trans ?_ ((congrArg (SSet.mapπ₀ (hoPullback.snd _ _)) hw).trans ?_)
    · exact congrArg SSet.π₀.mk (congrArg (fun g => g.app (op ⦋0⦌) t)
        (hoPullback.lift_snd (hZ.2 1 1).w).symm)
    · exact congrArg SSet.π₀.mk ((SSet.yonedaEquiv_comp r _).symm.trans
        ((congrArg SSet.yonedaEquiv (hoPullback.mk_snd _ _ _ _ _)).trans
          (SSet.yonedaEquiv_const _)))
  refine ⟨(comps Z).map (SimplexCategory.δ 1).op (cls t), ?_, ?_⟩
  · refine ((map_map (Z := Z) _ _ _).trans ?_).trans (congrArg _ h₁)
    exact (congrArg (fun g : ⦋0⦌ ⟶ ⦋1 + 1⦌ => (comps Z).map g.op (cls t))
      (by ext i; fin_cases i; rfl)).trans (map_map (Z := Z) _ _ (cls t)).symm
  · refine ((map_map (Z := Z) _ _ _).trans ?_).trans (congrArg _ h₂)
    exact (congrArg (fun g : ⦋0⦌ ⟶ ⦋1 + 1⦌ => (comps Z).map g.op (cls t))
      (by ext i; fin_cases i; rfl)).trans (map_map (Z := Z) _ _ (cls t)).symm

variable {X : NUpleSimplicialSpace.{u} 2}

/-- The classes of the bisimplicial space. -/
abbrev classes (X : NUpleSimplicialSpace.{u} 2) : SimplicialObject (SimplicialObject (Type u)) :=
  cells₂ X ⋙ (Functor.whiskeringRight _ _ _).obj SSet.π₀Functor

/-- The map of classes. -/
noncomputable abbrev classesMap {X Y : NUpleSimplicialSpace.{u} 2} (f : X ⟶ Y) :
    classes X ⟶ classes Y :=
  Functor.whiskerRight (cells₂Map f) _

theorem isWeakEquivalence_toUnit_zero (h : IsKMonoidal 1 0 X) (k : Fin 1 → SimplexCategory) :
    IsWeakEquivalence (toUnit ((X.curry _⦋0⦌).obj (op k))) := by
  have e : (consFunctor 1).obj (⦋0⦌, k) = (freezeFunctor (0 : Fin 2) fun _ => ⦋1⦌).obj
      (Fin.cases ⦋0⦌ k) := funext fun i => by fin_cases i <;> rfl
  change IsWeakEquivalence (toUnit (X.obj (op ((consFunctor 1).obj (⦋0⦌, k)))))
  rw [e]
  exact h.2 0 rfl 0 rfl _

theorem subsingleton_zero (h : IsKMonoidal 1 0 X) (b : ℕ) :
    Subsingleton (((classes X).obj (op ⦋0⦌)).obj (op ⦋b⦌)) :=
  ⟨fun x y => by
    obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective x
    obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective y
    exact π₀_mk_eq_of_isWeakEquivalence_toUnit (isWeakEquivalence_toUnit_zero h _) x y⟩

/-- Triangles are pairs of their outer edges. -/
theorem bijective_faces (h : IsKMonoidal 1 0 X) (b : ℕ) :
    Function.Bijective fun t : ((classes X).obj (op ⦋2⦌)).obj (op ⦋b⦌) =>
      (((classes X).map (SimplexCategory.δ 2).op).app (op ⦋b⦌) t,
        ((classes X).map (SimplexCategory.δ 0).op).app (op ⦋b⦌) t) := by
  have h0 : IsWeakEquivalence (toUnit ((X.slice 0 fun _ => ⦋b⦌) _⦋0⦌)) := by
    have e : (sliceFunctor (0 : Fin 2) fun _ => ⦋b⦌).obj ⦋0⦌ =
        (freezeFunctor (0 : Fin 2) fun _ => ⦋1⦌).obj fun _ => ⦋b⦌ :=
      funext fun i => by fin_cases i <;> rfl
    change IsWeakEquivalence (toUnit (X.obj (op ((sliceFunctor (0 : Fin 2) fun _ => ⦋b⦌).obj ⦋0⦌))))
    rw [e]
    exact h.2 0 rfl 0 rfl _
  have hs := h.1.1.1 0 fun _ => ⦋b⦌
  have := hs.1 0
  have := hs.1 1
  have hm := isWeakEquivalence_lift_of_isHomotopyPullback_of_isWeakEquivalence_toUnit h0 (hs.2 1 1)
  have hX : ∀ a, SSet.KanComplex (((cells₂ X).obj a).obj (op ⦋b⦌)) := fun a => h.1.2.1 _
  let l : ((cells₂ X).obj (op ⦋2⦌)).obj (op ⦋b⦌) ⟶
      ((cells₂ X).obj (op ⦋1⦌)).obj (op ⦋b⦌) ⊗ ((cells₂ X).obj (op ⦋1⦌)).obj (op ⦋b⦌) :=
    lift (((cells₂ X).map (SimplexCategory.δ 2).op).app (op ⦋b⦌))
      (((cells₂ X).map (SimplexCategory.δ 0).op).app (op ⦋b⦌))
  have hl : IsWeakEquivalence l := by
    let I (a : SimplexCategory) : (sliceFunctor (0 : Fin 2) fun _ => ⦋b⦌).obj a ≅
        (consFunctor 1).obj (a, (consFunctor 0).obj (⦋b⦌, zeroIndex 0)) :=
      Pi.isoMk fun i =>
        Fin.cases (Iso.refl _) (fun j => Fin.cases (Iso.refl _) (fun k => k.elim0) j) i
    let e : X.slice 0 (fun _ => ⦋b⦌) ≅ cells₂ X ⋙ (evaluation _ _).obj (op ⦋b⦌) :=
      NatIso.ofComponents (fun a => X.mapIso (I a.unop).symm.op) fun {a a'} f => by
        refine (X.map_comp _ _).symm.trans ((congrArg X.map ?_).trans (X.map_comp _ _))
        refine Quiver.Hom.unop_inj (funext fun i => ?_)
        fin_cases i <;> rfl
    have e2 : (SimplexCategory.subinterval (n := 1 + 1) 0 1 (by omega)) =
        SimplexCategory.δ 2 := by ext i; fin_cases i <;> rfl
    have e0 : (SimplexCategory.subinterval (n := 1 + 1) 1 1 le_rfl) =
        SimplexCategory.δ 0 := by ext i; fin_cases i <;> rfl
    rw [e2, e0] at hm
    have hc := ((isWeakEquivalence_of_isIso (e.inv.app (op ⦋2⦌))).comp hm).comp
      (isWeakEquivalence_of_isIso (e.hom.app (op ⦋1⦌) ⊗ₘ e.hom.app (op ⦋1⦌)))
    have key : ∀ d : ⦋1⦌ ⟶ ⦋2⦌, e.inv.app (op ⦋2⦌) ≫ (X.slice 0 fun _ => ⦋b⦌).map d.op ≫
        e.hom.app (op ⦋1⦌) = ((cells₂ X).map d.op).app (op ⦋b⦌) := fun d =>
      (congrArg (e.inv.app (op ⦋2⦌) ≫ ·) (e.hom.naturality d.op)).trans
        (e.inv_hom_id_app_assoc _ _)
    have el : (e.inv.app (op ⦋2⦌) ≫
        lift ((X.slice 0 fun _ => ⦋b⦌).map (SimplexCategory.δ 2).op)
          ((X.slice 0 fun _ => ⦋b⦌).map (SimplexCategory.δ 0).op)) ≫
        (e.hom.app (op ⦋1⦌) ⊗ₘ e.hom.app (op ⦋1⦌)) = l := by
      refine (Category.assoc _ _ _).trans ?_
      refine (congrArg (e.inv.app (op ⦋2⦌) ≫ ·) (lift_map _ _ _ _)).trans
        ((comp_lift _ _ _).trans ?_)
      exact congrArg₂ lift (key (SimplexCategory.δ 2)) (key (SimplexCategory.δ 0))
    exact el ▸ hc
  refine ⟨fun t t' e => ?_, ?_⟩
  · obtain ⟨t, rfl⟩ := SSet.π₀.mk_surjective t
    obtain ⟨t', rfl⟩ := SSet.π₀.mk_surjective t'
    have := hX (op ⦋1⦌)
    obtain ⟨p⟩ := nonempty_edge_of_π₀_mk_eq _ (congrArg Prod.fst e)
    obtain ⟨q⟩ := nonempty_edge_of_π₀_mk_eq _ (congrArg Prod.snd e)
    exact hl.bijective_mapπ₀.1 (SSet.π₀.sound (X := _ ⊗ _)
      (SSet.Edge.mk (p.edge, q.edge) (Prod.ext p.src_eq q.src_eq) (Prod.ext p.tgt_eq q.tgt_eq)))
  · rintro ⟨p, q⟩
    obtain ⟨p, rfl⟩ := SSet.π₀.mk_surjective p
    obtain ⟨q, rfl⟩ := SSet.π₀.mk_surjective q
    obtain ⟨w, hw⟩ := hl.bijective_mapπ₀.2
      (SSet.π₀.mk (X := _ ⊗ _) ((p, q) : _ × _))
    exact ⟨w, Prod.ext (by
      obtain ⟨t, rfl⟩ := SSet.π₀.mk_surjective w
      exact (congrArg (SSet.mapπ₀ (fst _ _)) hw)) (by
      obtain ⟨t, rfl⟩ := SSet.π₀.mk_surjective w
      exact (congrArg (SSet.mapπ₀ (snd _ _)) hw))⟩

/-- The projection of the space of arrows to the level of arrows. -/
noncomputable def toArrows (X : NUpleSimplicialSpace.{u} 2) (x y : X.Obj) :
    X.homSpace x y ⟶ X.curry _⦋1⦌ where
  app k := hoPullback.fst _ _
  naturality k k' f := by
    dsimp only [NUpleSimplicialSpace.homSpace, hoPullbackFunctor]
    exact hoPullback.map_fst _ _ _ _ _

theorem homSpaceMap_toArrows {X Y : NUpleSimplicialSpace.{u} 2} (f : X ⟶ Y) (x y : X.Obj) :
    homSpaceMap f x y ≫ toArrows Y _ _ = toArrows X x y ≫ (curryMap f).app (op ⦋1⦌) := by
  ext1
  ext1 k
  exact homSpaceMap_app_comp_fst f x y k

/-- Classes in a space of arrows and in the level of arrows agree. -/
theorem bijective_toArrows (h : IsKMonoidal 1 0 X) (x y : X.Obj) (m : SimplexCategoryᵒᵖ) :
    Function.Bijective
      ((Functor.whiskerRight ((zeroSliceFunctor 0).map (toArrows X x y)) SSet.π₀Functor).app m) :=
          by
  let k : (Fin 1 → SimplexCategory)ᵒᵖ := op ((consFunctor 0).obj (m.unop, zeroIndex 0))
  have h1 : SSet.KanComplex ((X.curry _⦋1⦌).obj k) := h.1.2.1 _
  have h0 : SSet.KanComplex ((X.curry _⦋0⦌).obj k) := h.1.2.1 _
  have hc := isWeakEquivalence_toUnit_zero h k.unop
  have : SSet.KanComplex (Δ[0] : SSet.{u}) := kanComplex_stdSimplex_zero
  have : IsIso (toUnit (Δ[0] : SSet.{u})) :=
    Limits.isIso_of_isTerminal SSet.stdSimplex.isTerminalObj₀ isTerminalTensorUnit _
  have : SSet.KanComplex (𝟙_ SSet.{u}) :=
    kanComplex_of_isIso (inv (toUnit (Δ[0] : SSet.{u})))
  have := kanComplex_tensor ((X.curry _⦋0⦌).obj k) ((X.curry _⦋0⦌).obj k)
  have hp : IsWeakEquivalence (toUnit ((X.curry _⦋0⦌).obj k ⊗ (X.curry _⦋0⦌).obj k)) := by
    have h2 := (isWeakEquivalence_tensorHom_of_kanComplex hc hc).comp
      (isWeakEquivalence_of_isIso (λ_ (𝟙_ SSet.{u})).hom)
    rwa [toUnit_unique (_ ≫ _) (toUnit _)] at h2
  exact (@isWeakEquivalence_hoPullback_fst_of_toUnit _ _ h1 this hp _ _).bijective_mapπ₀

theorem kanComplex_homSpace (h : IsKMonoidal 1 0 X) (x y : X.Obj)
    (k : (Fin 1 → SimplexCategory)ᵒᵖ) : SSet.KanComplex ((X.homSpace x y).obj k) := by
  have : SSet.KanComplex ((X.curry _⦋1⦌).obj k) := h.1.2.1 _
  have : SSet.KanComplex ((X.curry _⦋0⦌).obj k) := h.1.2.1 _
  have := kanComplex_tensor ((X.curry _⦋0⦌).obj k) ((X.curry _⦋0⦌).obj k)
  have : SSet.KanComplex (Δ[0] : SSet.{u}) := kanComplex_stdSimplex_zero
  exact @kanComplex_hoPullback _ _ _ _ _ (h.1.2.1 _) ‹_› ‹_›

/-- An object of an index with one entry, as the object of the zero index. -/
def toObj (W : NUpleSimplicialSpace.{u} 1) (z : (W.zeroSlice _⦋0⦌) _⦋0⦌) : W.Obj :=
  (W.map (Quiver.Hom.op (Y := (consFunctor 0).obj (⦋0⦌, zeroIndex 0))
    (X := zeroIndex 1) fun i => Fin.cases (𝟙 ⦋0⦌) (fun j => j.elim0) i)).app (op ⦋0⦌) z

theorem objZero_toObj (W : NUpleSimplicialSpace.{u} 1) (z : (W.zeroSlice _⦋0⦌) _⦋0⦌) :
    W.objZero (toObj W z) = z := by
  have e : toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0)) ≫
      (show zeroIndex 1 ⟶ (consFunctor 0).obj (⦋0⦌, zeroIndex 0) from
        fun i => Fin.cases (𝟙 ⦋0⦌) (fun j => j.elim0) i) = 𝟙 _ :=
    funext fun i => by
      obtain rfl : i = 0 := Fin.fin_one_eq_zero i
      exact @Subsingleton.elim _ (inferInstance : Subsingleton (⦋0⦌ ⟶ ⦋0⦌)) _ _
  refine (NatTrans.comp_app_apply (W.map _) (W.map _) _ z).symm.trans ?_
  rw [← Functor.map_comp, ← op_comp]
  exact (congrArg (fun g => (W.map g.op).app (op ⦋0⦌) z) e).trans
    (congrArg (fun g => g.app (op ⦋0⦌) z) (W.map_id _))

theorem objZero_objMap {W W' : NUpleSimplicialSpace.{u} 1} (φ : W ⟶ W') (w : W.Obj) :
    (((zeroSliceFunctor 0).map φ).app (op ⦋0⦌)).app (op ⦋0⦌) (W.objZero w) =
      W'.objZero (objMap φ w) :=
  congrArg (fun g => g.app (op ⦋0⦌) w)
    (φ.naturality (toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))).op)

/-- The edges of a triangle of a simplex are faces of the triangle. -/
theorem edgeOf_eq_face (Y : SimplicialObject (SimplicialObject SSet.{u})) {n : ℕ}
    (ω : ((Y _⦋n⦌) _⦋0⦌) _⦋0⦌) (a b c p q : Fin (n + 1)) (d : Fin 3)
    (h₀ : (SimplexCategory.mkOfLe p (p ⊔ q) le_sup_left).toOrderHom 0 =
      (SimplexCategory.δ d ≫ SimplexCategory.mkOfLeComp a (a ⊔ b) (a ⊔ b ⊔ c) le_sup_left
        le_sup_left).toOrderHom 0)
    (h₁ : (SimplexCategory.mkOfLe p (p ⊔ q) le_sup_left).toOrderHom 1 =
      (SimplexCategory.δ d ≫ SimplexCategory.mkOfLeComp a (a ⊔ b) (a ⊔ b ⊔ c) le_sup_left
        le_sup_left).toOrderHom 1) :
    edgeOf Y ω p q = ((Y.map (SimplexCategory.δ d).op).app (op ⦋0⦌)).app (op ⦋0⦌)
      (triangleOf Y ω a b c) := by
  have e : SimplexCategory.mkOfLe p (p ⊔ q) le_sup_left = SimplexCategory.δ d ≫
      SimplexCategory.mkOfLeComp a (a ⊔ b) (a ⊔ b ⊔ c) le_sup_left le_sup_left :=
    SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => by
      fin_cases i
      · exact h₀
      · exact h₁))
  unfold edgeOf triangleOf
  rw [e, op_comp, Y.map_comp]
  rfl

/-- The class in the level of arrows of an object of a space of arrows. -/
noncomputable def arrowClass (X : NUpleSimplicialSpace.{u} 2) {x y : X.Obj}
    (h : (X.homSpace x y).Obj) : (comps ((cells₂ X).obj (op ⦋1⦌))).obj (op ⦋0⦌) :=
  cls ((((zeroSliceFunctor 0).map (toArrows X x y)).app (op ⦋0⦌)).app (op ⦋0⦌)
    ((X.homSpace x y).objZero h))

theorem arrowClass_objMap {X Y : NUpleSimplicialSpace.{u} 2} (f : X ⟶ Y) {x y : X.Obj}
    (h : (X.homSpace x y).Obj) :
    arrowClass Y (objMap (homSpaceMap f x y) h) =
      ((classesMap f).app (op ⦋1⦌)).app (op ⦋0⦌) (arrowClass X h) := by
  have hP : (zeroSliceFunctor 0).map (homSpaceMap f x y) ≫
      (zeroSliceFunctor 0).map (toArrows Y _ _) =
      (zeroSliceFunctor 0).map (toArrows X x y) ≫ (cells₂Map f).app (op ⦋1⦌) := by
    refine ((zeroSliceFunctor 0).map_comp _ _).symm.trans
      (((zeroSliceFunctor 0).congr_map (homSpaceMap_toArrows f x y)).trans ?_)
    exact (zeroSliceFunctor 0).map_comp _ _
  exact congrArg SSet.π₀.mk ((congrArg _ (objZero_objMap _ h).symm).trans
    (congrArg (fun g => (g.app (op ⦋0⦌)).app (op ⦋0⦌) ((X.homSpace x y).objZero h)) hP))

/-- With connected levels of objects, every class of arrows comes from the space of arrows. -/
theorem exists_arrow_eq {X : NUpleSimplicialSpace.{u} 2} (x : X.Obj)
    (hK : SSet.KanComplex (X.zeroSlice _⦋0⦌))
    (hsub : ∀ k, ∀ a b : SSet.π₀ ((X.curry _⦋0⦌).obj k), a = b)
    (a : (comps ((cells₂ X).obj (op ⦋1⦌))).obj (op ⦋0⦌)) :
    ∃ h : (X.homSpace x x).Obj, arrowClass X h = a := by
  obtain ⟨a, rfl⟩ := SSet.π₀.mk_surjective a
  let a' : (X.zeroSlice _⦋1⦌) _⦋0⦌ := toObj (X.curry _⦋1⦌) a
  obtain ⟨p⟩ := nonempty_edge_of_π₀_mk_eq _ (hsub _ (cls (edgeSource X.zeroSlice a'))
    (cls (X.objZero x)))
  obtain ⟨q⟩ := nonempty_edge_of_π₀_mk_eq _ (hsub _ (cls (edgeTarget X.zeroSlice a'))
    (cls (X.objZero x)))
  let h : (X.homSpace x x).Obj := SSet.yonedaEquiv (mapSpace.pathPoint X.zeroSlice a' _ _
    (intervalVertex_zero_comp_edge p) (intervalVertex_one_comp_edge p)
    (intervalVertex_zero_comp_edge q) (intervalVertex_one_comp_edge q))
  refine ⟨h, congrArg SSet.π₀.mk ?_⟩
  refine (objZero_objMap (toArrows X x x) h).trans ?_
  refine (congrArg _ ?_).trans (objZero_toObj (X.curry _⦋1⦌) a)
  exact ((SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv
    (hoPullback.mk_fst _ _ _ _ _))).trans (SSet.yonedaEquiv_const _)

/-- A Dwyer–Kan equivalence is one on all spaces of arrows. -/
theorem isDwyerKanEquivalence_homSpaceMap {n : ℕ} {W W' : NUpleSimplicialSpace.{u} (n + 1)}
    {φ : W ⟶ W'} (h : IsDwyerKanEquivalence φ) (a b : W.Obj) :
    IsDwyerKanEquivalence (homSpaceMap φ a b) :=
  h.2 a b

theorem nonempty_mapSpace_of_map {W W' : NUpleSimplicialSpace.{u} 1} {φ : W ⟶ W'}
    (h : IsDwyerKanEquivalence φ) (a b : W.Obj)
    (g : (mapSpace W'.zeroSlice (W'.objZero (objMap φ a)) (W'.objZero (objMap φ b))) _⦋0⦌) :
    Nonempty ((mapSpace W.zeroSlice (W.objZero a) (W.objZero b)) _⦋0⦌) := by
  have h₀ := isDwyerKanEquivalence_homSpaceMap (n := 0) h a b
  obtain ⟨c, -⟩ := (IsWeakEquivalence.bijective_mapπ₀ h₀).2 (SSet.π₀.mk g)
  obtain ⟨f, -⟩ := SSet.π₀.mk_surjective c
  exact ⟨f⟩

theorem exists_nonempty_mapSpace_map {W W' : NUpleSimplicialSpace.{u} 1} {φ : W ⟶ W'}
    (h : IsDwyerKanEquivalence φ) (y : W'.Obj) :
    ∃ a, Nonempty ((mapSpace W'.zeroSlice (W'.objZero y) (W'.objZero (objMap φ a))) _⦋0⦌) := by
  obtain ⟨a, u, v, -, -⟩ := h.1 y
  obtain ⟨g, -⟩ := Quot.exists_rep v
  exact ⟨a, ⟨g⟩⟩

/-- A Dwyer–Kan equivalence reflects arrows between arrows. -/
theorem joined_of_joined_map {T₀ T : NUpleSimplicialSpace.{u} 2} {c : T₀ ⟶ T}
    (hc : IsDwyerKanEquivalence c) (hT : IsKMonoidal 1 0 T) (x : T₀.Obj)
    (ha hb : (T₀.homSpace x x).Obj)
    (hab : Joined ((cells₂ T).obj (op ⦋1⦌))
      (((classesMap c).app (op ⦋1⦌)).app (op ⦋0⦌) (arrowClass T₀ ha))
      (((classesMap c).app (op ⦋1⦌)).app (op ⦋0⦌) (arrowClass T₀ hb))) :
    Joined ((cells₂ T₀).obj (op ⦋1⦌)) (arrowClass T₀ ha) (arrowClass T₀ hb) := by
  rw [← arrowClass_objMap, ← arrowClass_objMap] at hab
  have : SSet.KanComplex ((T.homSpace (objMap c x) (objMap c x)).zeroSlice _⦋0⦌) :=
    kanComplex_homSpace hT _ _ _
  have bijP := fun m => bijective_toArrows hT (objMap c x) (objMap c x) m
  obtain ⟨e, he₀, he₁⟩ := hab
  obtain ⟨e', rfl⟩ := (bijP _).2 e
  obtain ⟨f⟩ := Joined.nonempty_mapSpace (Z := (T.homSpace _ _).zeroSlice)
    (x := (T.homSpace _ _).objZero (objMap (homSpaceMap c x x) ha))
    (y := (T.homSpace _ _).objZero (objMap (homSpaceMap c x x) hb))
    ⟨e', (bijP _).1 ((NatTrans.naturality_apply
        (Functor.whiskerRight ((zeroSliceFunctor 0).map (toArrows T _ _)) SSet.π₀Functor) _
          e').trans he₀),
      (bijP _).1 ((NatTrans.naturality_apply
        (Functor.whiskerRight ((zeroSliceFunctor 0).map (toArrows T _ _)) SSet.π₀Functor) _
          e').trans he₁)⟩
  obtain ⟨f'⟩ := nonempty_mapSpace_of_map (isDwyerKanEquivalence_homSpaceMap (n := 1) hc x x) ha
      hb f
  exact (Joined.of_mapSpace (Z := (T₀.homSpace x x).zeroSlice) f').map
    ((zeroSliceFunctor 0).map (toArrows T₀ x x))

/-- A Dwyer–Kan equivalence reaches every arrow up to an arrow. -/
theorem exists_joined_map {T₀ T : NUpleSimplicialSpace.{u} 2} {c : T₀ ⟶ T}
    (hc : IsDwyerKanEquivalence c) (hT : IsKMonoidal 1 0 T) (x : T₀.Obj)
    (y : (comps ((cells₂ T).obj (op ⦋1⦌))).obj (op ⦋0⦌)) :
    ∃ h : (T₀.homSpace x x).Obj, Joined ((cells₂ T).obj (op ⦋1⦌)) y
      (((classesMap c).app (op ⦋1⦌)).app (op ⦋0⦌) (arrowClass T₀ h)) := by
  obtain ⟨q, rfl⟩ := (bijective_toArrows hT (objMap c x) (objMap c x) (op ⦋0⦌)).2 y
  obtain ⟨q, rfl⟩ := SSet.π₀.mk_surjective q
  obtain ⟨h, ⟨f⟩⟩ := exists_nonempty_mapSpace_map
    (isDwyerKanEquivalence_homSpaceMap (n := 1) hc x x) (toObj _ q)
  refine ⟨h, ?_⟩
  have hj := (Joined.of_mapSpace (Z := (T.homSpace _ _).zeroSlice) f).map
    ((zeroSliceFunctor 0).map (toArrows T (objMap c x) (objMap c x)))
  rw [← arrowClass_objMap]
  exact (congrArg (fun z => Joined _ z _) (congrArg (fun z => cls
    ((((zeroSliceFunctor 0).map (toArrows T (objMap c x) (objMap c x))).app (op ⦋0⦌)).app (op ⦋0⦌)
        z))
      (objZero_toObj (T.homSpace (objMap c x) (objMap c x)) q))).mp hj

/-- A monoidal space receiving a simplicial set with one vertex and an edge without right inverse,
through a levelwise weak equivalence and a Dwyer–Kan equivalence, does not have adjoints. -/
theorem not_hasAdjoints {N : SSet.{u}} [Subsingleton (N _⦋0⦌)] (o : N _⦋0⦌)
    (f : N _⦋1⦌) (hex : ∀ g : N _⦋1⦌, ∃ t : N _⦋2⦌, N.δ 2 t = f ∧ N.δ 0 t = g)
    (hne : ∀ t : N _⦋2⦌, N.δ 2 t = f → N.δ 1 t ≠ N.σ 0 o)
    {T₀ T : NUpleSimplicialSpace.{u} 2}
    (i : (Pi.eval (fun _ : Fin 2 => SimplexCategory) 0).op ⋙ N ⋙ discrete ⟶ T₀)
    (hi : ∀ K, IsWeakEquivalence (i.app K)) (hK₀ : ∀ K, SSet.KanComplex (T₀.obj K))
    {c : T₀ ⟶ T} (hc : IsDwyerKanEquivalence c) (hT : IsKMonoidal 1 0 T) : ¬ HasAdjoints T := by
  intro had
  let A : NUpleSimplicialSpace.{u} 2 :=
    (Pi.eval (fun _ : Fin 2 => SimplexCategory) 0).op ⋙ N ⋙ discrete
  let cT := classesMap c
  let cA := classesMap i
  have bij : ∀ a b, Function.Bijective ((cA.app a).app b) := fun a b => (hi _).bijective_mapπ₀
  -- the class in `T₀` of an edge of `N`
  let val (g : N _⦋1⦌) : ((classes T₀).obj (op ⦋1⦌)).obj (op ⦋0⦌) :=
    (cA.app (op ⦋1⦌)).app (op ⦋0⦌) (SSet.π₀.mk (X := discrete.obj (N _⦋1⦌)) g)
  have val_inj : Function.Injective val := fun g g' e =>
    (π₀DiscreteEquiv _).symm.injective ((bij _ _).1 e)
  have val_surj : Function.Surjective val := fun v => by
    obtain ⟨w, rfl⟩ := (bij (op ⦋1⦌) (op ⦋0⦌)).2 v
    obtain ⟨g, rfl⟩ := SSet.π₀.mk_surjective w
    exact ⟨g, rfl⟩
  -- arrows of `T₀` between edges relate equal edges
  have const₀ : ∀ {a b}, Joined ((cells₂ T₀).obj (op ⦋1⦌)) a b → a = b := by
    rintro _ _ ⟨e, rfl, rfl⟩
    obtain ⟨e', rfl⟩ := (bij (op ⦋1⦌) (op ⦋1⦌)).2 e
    refine (NatTrans.naturality_apply (cA.app (op ⦋1⦌)) _ e').symm.trans
      (Eq.trans ?_ (NatTrans.naturality_apply (cA.app (op ⦋1⦌)) _ e'))
    congr 1
  let x₀ : T₀.Obj := objMap i (show A.Obj from o)
  have sub₀ : ∀ k, ∀ x y : SSet.π₀ ((T₀.curry _⦋0⦌).obj k), x = y := by
    intro k x y
    obtain ⟨x, rfl⟩ := (hi _).bijective_mapπ₀.2 x
    obtain ⟨y, rfl⟩ := (hi _).bijective_mapπ₀.2 y
    exact congrArg _ ((π₀DiscreteEquiv _).injective
      (@Subsingleton.elim _ (inferInstance : Subsingleton (N _⦋0⦌)) _ _))
  have surj₀ := exists_arrow_eq x₀ (hK₀ _) sub₀
  -- arrows of `T` between images come from arrows of `T₀`
  have reflect : ∀ {a b}, Joined ((cells₂ T).obj (op ⦋1⦌)) ((cT.app (op ⦋1⦌)).app (op ⦋0⦌) a)
      ((cT.app (op ⦋1⦌)).app (op ⦋0⦌) b) → a = b := by
    intro a b hab
    obtain ⟨ha, rfl⟩ := surj₀ a
    obtain ⟨hb, rfl⟩ := surj₀ b
    exact const₀ (joined_of_joined_map hc hT x₀ ha hb hab)
  -- every arrow of `T` has an arrow to an image
  have ess : ∀ y, ∃ a, Joined ((cells₂ T).obj (op ⦋1⦌)) y
      ((cT.app (op ⦋1⦌)).app (op ⦋0⦌) a) := fun y =>
    let ⟨_, hh⟩ := exists_joined_map hc hT x₀ y
    ⟨_, hh⟩
  -- adjoints in `T`
  let y := (((cells₂Map c).app (op ⦋1⦌)).app (op ⦋0⦌) |>.app (op ⦋0⦌)
      (((cells₂Map i).app (op ⦋1⦌)).app (op ⦋0⦌) |>.app (op ⦋0⦌) f))
  obtain ⟨-, r, hr⟩ := had 1 one_pos one_lt_two
    ((((cellsIso T).inv.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) y)
  have hr' := exists_simplex_edges_map (cellsIso T).hom
    (fun _ hω => UnitCounitCell.map (cellsIso T).hom hω) 1 2 2 3 _ _ hr
  rw [show (((cellsIso T).hom.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌)
      ((((cellsIso T).inv.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) y) = y from
    congrArg (fun z : cells₂ T ⟶ cells₂ T => ((z.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) y)
      (cellsIso T).inv_hom_id] at hr'
  obtain ⟨ω, hω, ⟨e, ⟨-, v, hv⟩, hes, het⟩, -⟩ := hr'
  obtain ⟨x, y, z, v', e', w', -, rfl, he, hw⟩ := hv
  obtain ⟨T₁, T₁', η, ε, η', ε', lη, εl, ηr, rε, -, -, -, -, hηs, hηt, -⟩ := hω
  have j₁₂ : Joined ((cells₂ T).obj (op ⦋1⦌)) (cls (edgeOf (cells₂ T) ω 1 2))
      ((cT.app (op ⦋1⦌)).app (op ⦋0⦌) (val f)) := by
    have hx : x = e.tgt := (congrArg HoArrow.src hw).symm
    have hy : y = e.src := (congrArg HoArrow.src he).symm
    have hj := Joined.of_hoArrow (⟨x, y, v'⟩ : HoArrow ((cells₂ T).obj (op ⦋1⦌)))
    rw [show HoArrow.src (⟨x, y, v'⟩ : HoArrow ((cells₂ T).obj (op ⦋1⦌))) = _ from hx, het,
      show HoArrow.tgt (⟨x, y, v'⟩ : HoArrow ((cells₂ T).obj (op ⦋1⦌))) = _ from hy, hes] at hj
    exact hj
  obtain ⟨a, ha⟩ := ess (cls (edgeOf (cells₂ T) ω 2 3))
  obtain ⟨g, rfl⟩ := val_surj a
  obtain ⟨t, ht₂, ht₀⟩ := hex g
  let vt : ((classes T₀).obj (op ⦋2⦌)).obj (op ⦋0⦌) :=
    (cA.app (op ⦋2⦌)).app (op ⦋0⦌) (SSet.π₀.mk (X := discrete.obj (N _⦋2⦌)) t)
  have vtδ : ∀ d : Fin 3, ((classes T₀).map (SimplexCategory.δ d).op).app (op ⦋0⦌) vt =
      val (N.δ d t) := fun d =>
    (congrArg (fun z => z.app (op ⦋0⦌) (SSet.π₀.mk (X := discrete.obj (N _⦋2⦌)) t))
      (cA.naturality (SimplexCategory.δ d).op)).symm
  obtain ⟨e₁, he₁, he₁'⟩ := j₁₂
  obtain ⟨e₂, he₂, he₂'⟩ := ha
  obtain ⟨w, hw⟩ := (bijective_faces hT 1).2 (e₁, e₂)
  have face : ∀ (j : Fin 2) (d : Fin 3),
      ((classes T).map (SimplexCategory.δ d).op).app (op ⦋0⦌)
        (((classes T).obj (op ⦋2⦌)).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op w) =
      ((classes T).obj (op ⦋1⦌)).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op
        (((classes T).map (SimplexCategory.δ d).op).app (op ⦋1⦌) w) := fun j d =>
    NatTrans.naturality_apply ((classes T).map (SimplexCategory.δ d).op) _ w
  have s₀ : ((classes T).obj (op ⦋2⦌)).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op w =
      cls (triangleOf (cells₂ T) ω 1 2 3) := by
    refine (bijective_faces hT 0).1 (Prod.ext ?_ ?_)
    · refine ((face 0 2).trans ((congrArg _ (congrArg Prod.fst hw)).trans he₁)).trans
        (congrArg SSet.π₀.mk ?_)
      exact (edgeOf_eq_face (cells₂ T) ω 1 2 3 1 2 2 (by decide) (by decide))
    · refine ((face 0 0).trans ((congrArg _ (congrArg Prod.snd hw)).trans he₂)).trans
        (congrArg SSet.π₀.mk ?_)
      exact (edgeOf_eq_face (cells₂ T) ω 1 2 3 2 3 0 (by decide) (by decide))
  have s₁ : ((classes T).obj (op ⦋2⦌)).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op w =
      (cT.app (op ⦋2⦌)).app (op ⦋0⦌) vt := by
    refine (bijective_faces hT 0).1 (Prod.ext ?_ ?_)
    · refine ((face 1 2).trans ((congrArg _ (congrArg Prod.fst hw)).trans he₁')).trans ?_
      refine Eq.trans ?_ (congrArg (fun z => z.app (op ⦋0⦌) vt)
        (cT.naturality (SimplexCategory.δ 2).op))
      exact congrArg ((cT.app (op ⦋1⦌)).app (op ⦋0⦌)) ((vtδ 2).trans (congrArg val ht₂)).symm
    · refine ((face 1 0).trans ((congrArg _ (congrArg Prod.snd hw)).trans he₂')).trans ?_
      refine Eq.trans ?_ (congrArg (fun z => z.app (op ⦋0⦌) vt)
        (cT.naturality (SimplexCategory.δ 0).op))
      exact congrArg ((cT.app (op ⦋1⦌)).app (op ⦋0⦌)) ((vtδ 0).trans (congrArg val ht₀)).symm
  have j₁₃ : Joined ((cells₂ T).obj (op ⦋1⦌)) (cls (edgeOf (cells₂ T) ω 1 3))
      ((cT.app (op ⦋1⦌)).app (op ⦋0⦌) (val (N.δ 1 t))) := by
    refine ⟨((classes T).map (SimplexCategory.δ 1).op).app (op ⦋1⦌) w, ?_, ?_⟩
    · refine ((face 0 1).symm.trans (congrArg _ s₀)).trans (congrArg SSet.π₀.mk ?_)
      exact (edgeOf_eq_face (cells₂ T) ω 1 2 3 1 3 1 (by decide) (by decide)).symm
    · refine ((face 1 1).symm.trans (congrArg _ s₁)).trans ?_
      exact ((congrArg (fun z => z.app (op ⦋0⦌) vt)
        (cT.naturality (SimplexCategory.δ 1).op)).symm).trans
          (congrArg ((cT.app (op ⦋1⦌)).app (op ⦋0⦌)) (vtδ 1))
  have e₁₁ : cls (edgeOf (cells₂ T) ω 1 1) = (cT.app (op ⦋1⦌)).app (op ⦋0⦌) (val (N.σ 0 o)) := by
    have := subsingleton_zero hT 0
    have hd : SimplexCategory.mkOfLe (1 : Fin 5) (1 ⊔ 1) le_sup_left =
        SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.const ⦋0⦌ ⦋4⦌ 1 := by
      ext i; fin_cases i <;> rfl
    let vo : ((classes T₀).obj (op ⦋0⦌)).obj (op ⦋0⦌) :=
      (cA.app (op ⦋0⦌)).app (op ⦋0⦌) (SSet.π₀.mk (X := discrete.obj (N _⦋0⦌)) o)
    have e : cls (edgeOf (cells₂ T) ω 1 1) = ((classes T).map (SimplexCategory.σ 0).op).app (op ⦋0⦌)
        (((classes T).map (SimplexCategory.const ⦋0⦌ ⦋4⦌ 1).op).app (op ⦋0⦌) (cls ω)) := by
      refine (congrArg (fun g : ⦋1⦌ ⟶ ⦋4⦌ => ((classes T).map g.op).app (op ⦋0⦌) (cls ω))
          hd).trans ?_
      rw [op_comp, Functor.map_comp]
      rfl
    rw [e, Subsingleton.elim (((classes T).map (SimplexCategory.const ⦋0⦌ ⦋4⦌ 1).op).app (op ⦋0⦌)
      (cls ω)) ((cT.app (op ⦋0⦌)).app (op ⦋0⦌) vo)]
    refine (congrArg (fun z => z.app (op ⦋0⦌) vo)
      (cT.naturality (SimplexCategory.σ 0).op)).symm.trans ?_
    exact congrArg ((cT.app (op ⦋1⦌)).app (op ⦋0⦌))
      (congrArg (fun z => z.app (op ⦋0⦌) (SSet.π₀.mk (X := discrete.obj (N _⦋0⦌)) o))
        (cA.naturality (SimplexCategory.σ 0).op)).symm
  have jη : Joined ((cells₂ T).obj (op ⦋1⦌)) (cls (edgeOf (cells₂ T) ω 1 1))
      (cls (edgeOf (cells₂ T) ω 1 3)) := by
    rw [← hηs, ← hηt]
    exact Joined.of_hoArrow η
  rw [e₁₁] at jη
  exact hne t ht₂ (val_inj (reflect (jη.trans (isSegalSpace_cells₂ hT.1.1.1 1) j₁₃))).symm

end HigherCat.NoAdjointGenerator
