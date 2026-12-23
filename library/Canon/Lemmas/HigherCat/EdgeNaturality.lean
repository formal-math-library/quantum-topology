import Canon.Lemmas.HigherCat.EdgeFunctor
import Mathlib.Logic.Relation

/-!
# Naturality on the classes of arrows

Isomorphisms between the values of two functors on the homotopy category of a simplicial space that
are natural for the classes of arrows are natural, if every path of objects can be moved to a
constant one by paths of arrows that the functors send to isomorphisms.

A point of a space of arrows is an arrow with a path from its source and a path from its target. Its
class (`hoCat.spanClass`) differs from the class of the arrow by the classes of the two paths
(`hoCat.pathClass_comp_spanClass`), which are isomorphisms, and a path of arrows makes a commuting
square of the classes of its ends and of its paths of sources and targets
(`hoCat.homOfEdge_comp_pathClass`).

## Main results

* `HigherCat.NUpleSimplicialSpace.bijective_objZero`: the objects of a simplicial space are the
  points of its level zero.
* `HigherCat.hoCat.nonempty_iso_of_classes`: functors that agree on the classes of arrows and of
  paths of objects are isomorphic.
* `HigherCat.hoCat.nonempty_iso_of_edges`: functors that agree on the classes of arrows are
  isomorphic, if every path of objects is moved to a constant one.
-/

universe v u w

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace HigherCat

open NUpleSimplicialSpace

section Family

variable (Y : SimplicialObject SSet.{u}) {x y : (Y _⦋0⦌) _⦋0⦌}

/-- The edge of the space of arrows from `x` to `y` that runs through the arrows of a path `A` of
arrows from `a` to an arrow with the ends `x` and `y`, each with the rests of the paths of sources
and of targets. -/
noncomputable def mapSpace.arrowEdge (A : Δ[1] ⟶ Y _⦋1⦌)
    (hx : intervalVertex 1 ≫ A ≫ Y.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op = SSet.const x)
    (hy : intervalVertex 1 ≫ A ≫ Y.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op = SSet.const y) :
    Δ[1] ⟶ mapSpace Y x y :=
  hoPullback.mk A (SSet.stdSimplex.isTerminalObj₀.from Δ[1])
    (MonoidalClosed.curry (intervalMax ≫ A ≫ lift (Y.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
      (Y.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)))
    (by
      rw [pathSpace.comp_ev, MonoidalClosed.uncurry_curry, pathSpace.incl,
        reassoc_of% lift_const_zero_id_intervalMax])
    (by
      have h : intervalVertex 1 ≫ A ≫ lift (Y.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
          (Y.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op) = lift (SSet.const x) (SSet.const y) := by
        rw [comp_lift, comp_lift, hx, hy]
      rw [pathSpace.comp_ev, MonoidalClosed.uncurry_curry, pathSpace.incl,
        reassoc_of% lift_const_one_id_intervalMax,
        ← SSet.comp_const (SSet.stdSimplex.isTerminalObj₀.from Δ[1])
          (SSet.stdSimplex.obj₀Equiv.symm 1), Category.assoc, h])

variable {Y} {a a' : (Y _⦋1⦌) _⦋0⦌} {A : Δ[1] ⟶ Y _⦋1⦌}
  (hx : intervalVertex 1 ≫ A ≫ Y.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op = SSet.const x)
  (hy : intervalVertex 1 ≫ A ≫ Y.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op = SSet.const y)

/-- The edge of a path of arrows starts at its first arrow, with the paths of sources and of
targets. -/
theorem mapSpace.vertex_zero_comp_arrowEdge (h₀ : intervalVertex 0 ≫ A = SSet.const a) :
    intervalVertex 0 ≫ mapSpace.arrowEdge Y A hx hy =
      mapSpace.pathPoint Y a (A ≫ Y.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
        (A ≫ Y.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)
        (by rw [← Category.assoc, h₀, SSet.const_comp]) hx
        (by rw [← Category.assoc, h₀, SSet.const_comp]) hy := by
  refine (hoPullback.comp_mk _ _ _ _ _ _).trans (hoPullback.mk_congr _ _ h₀
    (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_)
  rw [pathSpace.vertex_zero_comp_curry_intervalMax, comp_lift]

/-- The edge of a path of arrows ends at its last arrow, with constant paths. -/
theorem mapSpace.vertex_one_comp_arrowEdge (h₁ : intervalVertex 1 ≫ A = SSet.const a')
    (hs : edgeSource Y a' = x) (ht : edgeTarget Y a' = y) :
    intervalVertex 1 ≫ mapSpace.arrowEdge Y A hx hy =
      mapSpace.pathPoint Y a' (SSet.const x) (SSet.const y)
      (by rw [SSet.comp_const, hs]) (SSet.comp_const _ _) (by rw [SSet.comp_const, ht])
      (SSet.comp_const _ _) := by
  refine (hoPullback.comp_mk _ _ _ _ _ _).trans (hoPullback.mk_congr _ _ h₁
    (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_)
  rw [pathSpace.vertex_one_comp_curry_intervalMax, comp_lift, comp_lift, hx, hy]
  exact pathSpace.const_comp_const (Z := Y _⦋0⦌ ⊗ Y _⦋0⦌) (x, y)

end Family

variable {X : NUpleSimplicialSpace.{u} 1} {D : Type w} [Category.{v} D]

/-- The class of a point of the space of arrows. -/
noncomputable def hoCat.pointClass {x y : X.Obj}
    (φ : Δ[0] ⟶ mapSpace X.zeroSlice (X.objZero x) (X.objZero y)) : hoCat.mk x ⟶ hoCat.mk y :=
  hoCat.homMk (x := x) (y := y) (SSet.yonedaEquiv φ)

/-- The ends of an edge of a space of arrows have the same class. -/
theorem hoCat.pointClass_eq_of_edge {x y : X.Obj}
    {φ ψ : Δ[0] ⟶ mapSpace X.zeroSlice (X.objZero x) (X.objZero y)}
    (E : Δ[1] ⟶ mapSpace X.zeroSlice (X.objZero x) (X.objZero y)) (h₀ : intervalVertex 0 ≫ E = φ)
    (h₁ : intervalVertex 1 ≫ E = ψ) : hoCat.pointClass φ = hoCat.pointClass ψ := by
  refine hoCat.homMk_eq_of_isEquivalentObj ?_
  rw [IsEquivalentObj]
  exact SSet.π₀.sound (edgeOfEndpoints E h₀ h₁)

/-- The classes of the first and second arrows of a composition compose to that of its composite. -/
theorem hoCat.pointClass_comp {x y z : X.Obj}
    (φ : Δ[0] ⟶ compSpace X.zeroSlice (X.objZero x) (X.objZero y) (X.objZero z)) :
    hoCat.pointClass (φ ≫ compSpace.first X.zeroSlice _ _ _) ≫
      hoCat.pointClass (φ ≫ compSpace.second X.zeroSlice _ _ _) =
      hoCat.pointClass (φ ≫ compSpace.composite X.zeroSlice _ _ _) :=
  hoCat.homMk_comp (x := x) (y := y) (z := z) (SSet.yonedaEquiv φ : _)

/-- The class of an arrow with a path from its source to `x` and a path from its target to `y`. -/
noncomputable def hoCat.spanClass {x y : X.Obj} (a : (X.zeroSlice _⦋1⦌) _⦋0⦌)
    (p q : Δ[1] ⟶ X.zeroSlice _⦋0⦌)
    (hp₀ : intervalVertex 0 ≫ p = SSet.const (edgeSource X.zeroSlice a))
    (hp₁ : intervalVertex 1 ≫ p = SSet.const (X.objZero x))
    (hq₀ : intervalVertex 0 ≫ q = SSet.const (edgeTarget X.zeroSlice a))
    (hq₁ : intervalVertex 1 ≫ q = SSet.const (X.objZero y)) : hoCat.mk x ⟶ hoCat.mk y :=
  hoCat.pointClass (mapSpace.pathPoint X.zeroSlice a p q hp₀ hp₁ hq₀ hq₁)

/-- The arrows of a triangle with paths compose. -/
theorem hoCat.spanClass_comp {x y z : X.Obj} (t : (X.zeroSlice _⦋2⦌) _⦋0⦌)
    {a b c : (X.zeroSlice _⦋1⦌) _⦋0⦌} (ha : (X.zeroSlice.δ 2).app (op ⦋0⦌) t = a)
    (hb : (X.zeroSlice.δ 0).app (op ⦋0⦌) t = b) (hc : (X.zeroSlice.δ 1).app (op ⦋0⦌) t = c)
    (p q r : Δ[1] ⟶ X.zeroSlice _⦋0⦌) (hp₀ hp₁ hq₀ hq₁ hq₀' hr₀ hr₁ hp₀' hr₀') :
    hoCat.spanClass (x := x) (y := y) a p q hp₀ hp₁ hq₀ hq₁ ≫
        hoCat.spanClass (y := z) b q r hq₀' hq₁ hr₀ hr₁ =
      hoCat.spanClass c p r hp₀' hp₁ hr₀' hr₁ := by
  subst ha hb hc
  have v₀ : intervalVertex 0 ≫ p = SSet.const (triangleVertex X.zeroSlice t 0) :=
    hp₀.trans (congrArg SSet.const (edgeSource_δ X.zeroSlice t 2))
  have v₁ : intervalVertex 0 ≫ q = SSet.const (triangleVertex X.zeroSlice t 1) :=
    hq₀.trans (congrArg SSet.const (edgeTarget_δ X.zeroSlice t 2))
  have v₂ : intervalVertex 0 ≫ r = SSet.const (triangleVertex X.zeroSlice t 2) :=
    hr₀.trans (congrArg SSet.const (edgeTarget_δ X.zeroSlice t 0))
  have k := hoCat.pointClass_comp (compSpace.pathPoint X.zeroSlice t p q r v₀ hp₁ v₁ hq₁ v₂ hr₁)
  rw [compSpace.pathPoint_first, compSpace.pathPoint_second, compSpace.pathPoint_composite] at k
  exact k

/-- The class of a path of arrows: its first arrow with the paths of sources and targets has the
class of its last arrow. -/
theorem hoCat.spanClass_eq_homOfEdge {x y : X.Obj} {A : Δ[1] ⟶ X.zeroSlice _⦋1⦌}
    {a b : (X.zeroSlice _⦋1⦌) _⦋0⦌} (h₀ : intervalVertex 0 ≫ A = SSet.const a)
    (h₁ : intervalVertex 1 ≫ A = SSet.const b) {s t : Δ[1] ⟶ X.zeroSlice _⦋0⦌}
    (hs : A ≫ X.zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op = s)
    (ht : A ≫ X.zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op = t) (hx hy hs₀ hs₁ ht₀ ht₁) :
    hoCat.spanClass (x := x) (y := y) a s t hs₀ hs₁ ht₀ ht₁ = hoCat.homOfEdge b hx hy := by
  subst hs ht
  refine (hoCat.pointClass_eq_of_edge (mapSpace.arrowEdge X.zeroSlice A hs₁ ht₁)
    (mapSpace.vertex_zero_comp_arrowEdge hs₁ ht₁ h₀)
    (mapSpace.vertex_one_comp_arrowEdge hs₁ ht₁ h₁ hx hy)).trans ?_
  exact congrArg (hoCat.homMk (x := x) (y := y)) (mapSpace.yonedaEquiv_pathPoint_const _ b hx hy)

/-- An arrow with constant paths has the class of the arrow. -/
theorem hoCat.spanClass_const {x y : X.Obj} (a : (X.zeroSlice _⦋1⦌) _⦋0⦌)
    (hx : edgeSource X.zeroSlice a = X.objZero x) (hy : edgeTarget X.zeroSlice a = X.objZero y)
    (hp₀ hp₁ hq₀ hq₁) :
    hoCat.spanClass (x := x) (y := y) a (SSet.const (X.objZero x)) (SSet.const (X.objZero y))
      hp₀ hp₁ hq₀ hq₁ = hoCat.homOfEdge a hx hy :=
  congrArg (hoCat.homMk (x := x) (y := y)) (mapSpace.yonedaEquiv_pathPoint_const _ a hx hy)

section Paths

variable {x y : X.Obj} (γ : Δ[1] ⟶ X.zeroSlice _⦋0⦌)
  (h₀ : intervalVertex 0 ≫ γ = SSet.const (X.objZero x))
  (h₁ : intervalVertex 1 ≫ γ = SSet.const (X.objZero y))

/-- The class of a path of objects: the degenerate arrow on its start, with this path from the
target. -/
noncomputable def hoCat.pathClass : hoCat.mk x ⟶ hoCat.mk y :=
  hoCat.spanClass ((X.zeroSlice.σ 0).app (op ⦋0⦌) (X.objZero x)) (SSet.const (X.objZero x)) γ
    (by rw [SSet.comp_const, mapSpace.edgeSource_σ]) (SSet.comp_const _ _)
    (by rw [h₀, mapSpace.edgeTarget_σ]) h₁

/-- The class of a path of objects is an isomorphism. -/
theorem hoCat.isIso_pathClass : IsIso (hoCat.pathClass γ h₀ h₁) := by
  have c : intervalVertex 0 ≫ (SSet.const (X.objZero x) : Δ[1] ⟶ X.zeroSlice _⦋0⦌) =
    SSet.const (X.objZero x) := SSet.comp_const _ _
  have s : ∀ {p : Δ[1] ⟶ X.zeroSlice _⦋0⦌}, intervalVertex 0 ≫ p = SSet.const (X.objZero x) →
      intervalVertex 0 ≫ p = SSet.const
        (edgeSource X.zeroSlice ((X.zeroSlice.σ 0).app (op ⦋0⦌) (X.objZero x))) := fun h => by
    rw [h, mapSpace.edgeSource_σ]
  have t : ∀ {p : Δ[1] ⟶ X.zeroSlice _⦋0⦌}, intervalVertex 0 ≫ p = SSet.const (X.objZero x) →
      intervalVertex 0 ≫ p = SSet.const
        (edgeTarget X.zeroSlice ((X.zeroSlice.σ 0).app (op ⦋0⦌) (X.objZero x))) := fun h => by
    rw [h, mapSpace.edgeTarget_σ]
  have d := δ_σ_σ (X := X.zeroSlice) (X.objZero x)
  refine ⟨hoCat.spanClass _ γ (SSet.const (X.objZero x)) (s h₀) h₁ (t c) (SSet.comp_const _ _),
    ?_, ?_⟩
  · refine (hoCat.spanClass_comp _ (d 2) (d 0) (d 1) _ _ _ _ _ _ _ _ _ _ (s c) (t c)).trans ?_
    rw [hoCat.spanClass_const _ (mapSpace.edgeSource_σ ..) (mapSpace.edgeTarget_σ ..)]
    exact hoCat.homOfEdge_σ X x _ _ _
  · refine (hoCat.spanClass_comp _ (d 2) (d 0) (d 1) _ _ _ _ _ _ _ _ _ _ (s h₀) (t h₀)).trans ?_
    refine (hoCat.spanClass_eq_homOfEdge (A := γ ≫ X.zeroSlice.σ 0)
      (b := (X.zeroSlice.σ 0).app (op ⦋0⦌) (X.objZero y)) ?_ ?_ ?_ ?_
      (mapSpace.edgeSource_σ ..) (mapSpace.edgeTarget_σ ..) _ _ _ _).trans
        (hoCat.homOfEdge_σ X y _ _ _)
    · rw [← Category.assoc, h₀, SSet.const_comp]
    · rw [← Category.assoc, h₁, SSet.const_comp]
    · rw [Category.assoc, σ_comp_map_const, Category.comp_id]
    · rw [Category.assoc, σ_comp_map_const, Category.comp_id]

end Paths

/-- The class of an arrow with paths, in terms of the classes of the arrow and of the paths. -/
theorem hoCat.pathClass_comp_spanClass {s t x y : X.Obj} {a : (X.zeroSlice _⦋1⦌) _⦋0⦌}
    (hs : edgeSource X.zeroSlice a = X.objZero s) (ht : edgeTarget X.zeroSlice a = X.objZero t)
    (p q : Δ[1] ⟶ X.zeroSlice _⦋0⦌) (hp₀ hp₁ hq₀ hq₁ hp hq) :
    hoCat.pathClass (x := s) (y := x) p hp hp₁ ≫
        hoCat.spanClass (x := x) (y := y) a p q hp₀ hp₁ hq₀ hq₁ =
      hoCat.homOfEdge a hs ht ≫ hoCat.pathClass (x := t) q hq hq₁ := by
  have app : ∀ {i j k : ℕ} (α : ⦋i⦌ ⟶ ⦋j⦌) (β : ⦋j⦌ ⟶ ⦋k⦌) (w : (X.zeroSlice _⦋k⦌) _⦋0⦌),
      (X.zeroSlice.map α.op).app (op ⦋0⦌) ((X.zeroSlice.map β.op).app (op ⦋0⦌) w) =
        (X.zeroSlice.map (α ≫ β).op).app (op ⦋0⦌) w := fun α β w => by
    rw [op_comp, X.zeroSlice.map_comp]
    rfl
  have keep : ∀ {j : Fin 3} {l : Fin 2},
      SimplexCategory.δ (n := 1) j ≫ SimplexCategory.σ l = 𝟙 _ →
        (X.zeroSlice.δ j).app (op ⦋0⦌) ((X.zeroSlice.σ l).app (op ⦋0⦌) a) = a := fun hjl => by
    refine (app _ _ a).trans ?_
    rw [hjl, op_id, X.zeroSlice.map_id]
    rfl
  have hs' : (X.zeroSlice.δ 2).app (op ⦋0⦌) ((X.zeroSlice.σ (0 : Fin 2)).app (op ⦋0⦌) a) =
      (X.zeroSlice.σ 0).app (op ⦋0⦌) (X.objZero s) := by
    rw [← hs]
    refine (app _ _ a).trans (Eq.trans ?_ (app _ _ a).symm)
    exact congrArg (fun θ : ⦋1⦌ ⟶ ⦋1⦌ => (X.zeroSlice.map θ.op).app (op ⦋0⦌) a) (by decide)
  have ht' : (X.zeroSlice.δ 0).app (op ⦋0⦌) ((X.zeroSlice.σ (1 : Fin 2)).app (op ⦋0⦌) a) =
      (X.zeroSlice.σ 0).app (op ⦋0⦌) (X.objZero t) := by
    rw [← ht]
    refine (app _ _ a).trans (Eq.trans ?_ (app _ _ a).symm)
    exact congrArg (fun θ : ⦋1⦌ ⟶ ⦋1⦌ => (X.zeroSlice.map θ.op).app (op ⦋0⦌) a) (by decide)
  rw [← hoCat.spanClass_const a hs ht (by rw [hs, SSet.comp_const]) (SSet.comp_const _ _)
    (by rw [ht, SSet.comp_const]) (SSet.comp_const _ _)]
  refine (hoCat.spanClass_comp _ hs' (keep (by decide)) (keep (by decide)) _ _ _ _ _ _ _ _ _ _
    (by rw [hs, SSet.comp_const]) hq₀).trans ?_
  exact (hoCat.spanClass_comp _ (keep (by decide)) ht' (keep (by decide)) _ _ _ _ _ _ _ _ _ _
    _ _).symm

/-- A path of arrows gives a commuting square of classes. -/
theorem hoCat.homOfEdge_comp_pathClass {x y x' y' : X.Obj} {A : Δ[1] ⟶ X.zeroSlice _⦋1⦌}
    {a b : (X.zeroSlice _⦋1⦌) _⦋0⦌} (h₀ : intervalVertex 0 ≫ A = SSet.const a)
    (h₁ : intervalVertex 1 ≫ A = SSet.const b) {s t : Δ[1] ⟶ X.zeroSlice _⦋0⦌}
    (hs : A ≫ X.zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op = s)
    (ht : A ≫ X.zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op = t)
    (hx hy hx' hy' hs₀ hs₁ ht₀ ht₁) :
    hoCat.homOfEdge (x := x) (y := y) a hx hy ≫ hoCat.pathClass (y := y') t ht₀ ht₁ =
      hoCat.pathClass (y := x') s hs₀ hs₁ ≫ hoCat.homOfEdge b hx' hy' := by
  rw [← hoCat.spanClass_eq_homOfEdge h₀ h₁ hs ht hx' hy' (hs₀.trans (congrArg _ hx.symm)) hs₁
    (ht₀.trans (congrArg _ hy.symm)) ht₁, hoCat.pathClass_comp_spanClass hx hy]

/-- The objects of a simplicial space are the points of its level zero. -/
theorem NUpleSimplicialSpace.bijective_objZero : Function.Bijective X.objZero := by
  let g : zeroIndex 1 ⟶ (consFunctor 0).obj (⦋0⦌, zeroIndex 0) :=
    fun i => Fin.cases (𝟙 _) (fun _ => 𝟙 _) i
  have hg : toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0)) ≫ g = 𝟙 _ :=
    funext (Fin.cases (Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _)
      fun _ => Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _)
  have h : X.map (toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))).op ≫ X.map g.op = 𝟙 _ := by
    rw [← X.map_comp, ← op_comp, hom_zeroIndex_ext (g ≫ toZero _) (𝟙 _), op_id, X.map_id]
  have h' : X.map g.op ≫ X.map (toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))).op = 𝟙 _ := by
    rw [← X.map_comp, ← op_comp, hg, op_id, X.map_id]
  exact Function.bijective_iff_has_inverse.2 ⟨fun a => (X.map g.op).app (op ⦋0⦌) a,
    fun a => congrArg (fun φ => φ.app (op ⦋0⦌) a) h,
    fun a => congrArg (fun φ => φ.app (op ⦋0⦌) a) h'⟩

/-- A path `p` of objects is moved to `q` by a path of arrows whose two ends `G` sends to
isomorphisms. -/
def IsMovedTo (G : hoCat X ⥤ D) (p q : (X.zeroSlice _⦋0⦌) _⦋1⦌) : Prop :=
  ∃ A : (X.zeroSlice _⦋1⦌) _⦋1⦌, (X.zeroSlice.δ 1).app (op ⦋1⦌) A = p ∧
    (X.zeroSlice.δ 0).app (op ⦋1⦌) A = q ∧ ∀ (i : Fin 2) (x y : X.Obj)
      (hs : edgeSource X.zeroSlice ((X.zeroSlice _⦋1⦌).δ i A) = X.objZero x)
      (ht : edgeTarget X.zeroSlice ((X.zeroSlice _⦋1⦌).δ i A) = X.objZero y),
      IsIso (G.map (hoCat.homOfEdge _ hs ht))

/-- The class of a constant path is an identity. -/
theorem hoCat.pathClass_const (x : X.Obj) (h₀ h₁) :
    hoCat.pathClass (x := x) (y := x) (SSet.const (X.objZero x)) h₀ h₁ = 𝟙 (hoCat.mk x) :=
  (hoCat.spanClass_const _ (mapSpace.edgeSource_σ ..) (mapSpace.edgeTarget_σ ..) _ _ _ _).trans
    (hoCat.homOfEdge_σ X x _ _ _)

section Naturality

variable {F G : hoCat X ⥤ D} (φ : ∀ x : X.Obj, F.obj (hoCat.mk x) ≅ G.obj (hoCat.mk x))

/-- The isomorphisms `φ` are natural for the morphism `f`. -/
def IsNaturalFor {x y : X.Obj} (f : hoCat.mk x ⟶ hoCat.mk y) : Prop :=
  F.map f ≫ (φ y).hom = (φ x).hom ≫ G.map f

variable {φ} {x y z : X.Obj} {f : hoCat.mk x ⟶ hoCat.mk y} {g : hoCat.mk y ⟶ hoCat.mk z}

/-- Isomorphisms that are natural for two morphisms are natural for their composite. -/
theorem IsNaturalFor.comp (hf : IsNaturalFor φ f) (hg : IsNaturalFor φ g) :
    IsNaturalFor φ (f ≫ g) := by
  unfold IsNaturalFor at *
  rw [F.map_comp, G.map_comp, Category.assoc, hg, reassoc_of% hf]

/-- Isomorphisms that are natural for a composite and for its first morphism, which `F` sends to an
isomorphism, are natural for its second morphism. -/
theorem IsNaturalFor.of_comp_left [IsIso (F.map f)] (hf : IsNaturalFor φ f)
    (h : IsNaturalFor φ (f ≫ g)) : IsNaturalFor φ g := by
  unfold IsNaturalFor at *
  rw [F.map_comp, G.map_comp, Category.assoc] at h
  rw [← cancel_epi (F.map f), h, reassoc_of% hf]

/-- Isomorphisms that are natural for a composite and for its second morphism, which `G` sends to an
isomorphism, are natural for its first morphism. -/
theorem IsNaturalFor.of_comp_right [IsIso (G.map g)] (hg : IsNaturalFor φ g)
    (h : IsNaturalFor φ (f ≫ g)) : IsNaturalFor φ f := by
  unfold IsNaturalFor at *
  rw [F.map_comp, G.map_comp, Category.assoc, hg] at h
  rw [← cancel_mono (G.map g), Category.assoc, h, Category.assoc]

/-- If isomorphisms are natural for a morphism that `G` sends to an isomorphism, then `F` also sends
it to one. -/
theorem IsNaturalFor.isIso_map [IsIso (G.map f)] (hf : IsNaturalFor φ f) : IsIso (F.map f) := by
  have h : F.map f = (φ x).hom ≫ G.map f ≫ (φ y).inv := by
    rw [← Category.assoc, ← hf, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [h]
  infer_instance

/-- Isomorphisms that are natural for the arrows are natural for the class of a path of objects if
and only if they are for the class of a path to which it is moved. -/
theorem isNaturalFor_pathClass_iff {φ : ∀ x : X.Obj, F.obj (hoCat.mk x) ≅ G.obj (hoCat.mk x)}
    (hφ : ∀ (x y : X.Obj) (a : (X.zeroSlice _⦋1⦌) _⦋0⦌)
      (hs : edgeSource X.zeroSlice a = X.objZero x) (ht : edgeTarget X.zeroSlice a = X.objZero y),
      IsNaturalFor φ (hoCat.homOfEdge a hs ht))
    {p q : (X.zeroSlice _⦋0⦌) _⦋1⦌} (h : IsMovedTo G p q) :
    (∀ (x y : X.Obj) (h₀ h₁), IsNaturalFor φ
      (hoCat.pathClass (x := x) (y := y) (SSet.yonedaEquiv.symm p) h₀ h₁)) ↔
    ∀ (x y : X.Obj) (h₀ h₁), IsNaturalFor φ
      (hoCat.pathClass (x := x) (y := y) (SSet.yonedaEquiv.symm q) h₀ h₁) := by
  obtain ⟨A, rfl, rfl, hA⟩ := h
  obtain ⟨B, rfl⟩ := SSet.yonedaEquiv.surjective A
  have h₀ : intervalVertex 0 ≫ B = SSet.const ((X.zeroSlice _⦋1⦌).δ 1 (SSet.yonedaEquiv B)) := by
    rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.δ_one_eq_const]
    exact eq_const_yonedaEquiv _
  have h₁ : intervalVertex 1 ≫ B = SSet.const ((X.zeroSlice _⦋1⦌).δ 0 (SSet.yonedaEquiv B)) := by
    rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.δ_zero_eq_const]
    exact eq_const_yonedaEquiv _
  have hs : B ≫ X.zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op =
      SSet.yonedaEquiv.symm ((X.zeroSlice.δ 1).app (op ⦋1⦌) (SSet.yonedaEquiv B)) := by
    rw [← SSet.yonedaEquiv_comp, Equiv.symm_apply_apply, ← SimplexCategory.δ_one_eq_const]
    rfl
  have ht : B ≫ X.zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op =
      SSet.yonedaEquiv.symm ((X.zeroSlice.δ 0).app (op ⦋1⦌) (SSet.yonedaEquiv B)) := by
    rw [← SSet.yonedaEquiv_comp, Equiv.symm_apply_apply, ← SimplexCategory.δ_zero_eq_const]
    rfl
  rw [← hs, ← ht]
  have e : ∀ {i j : Fin 2} {b : (X.zeroSlice _⦋1⦌) _⦋0⦌} (x : X.Obj),
      intervalVertex i ≫ B = SSet.const b →
      (intervalVertex i ≫ B ≫ X.zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op =
        SSet.const (X.objZero x) ↔
        (X.zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op).app (op ⦋0⦌) b = X.objZero x) := by
    intro i j b x h
    rw [← Category.assoc, h, SSet.const_comp]
    refine ⟨fun h' => ?_, fun h' => congrArg SSet.const h'⟩
    have h'' := congrArg SSet.yonedaEquiv h'
    rwa [SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at h''
  refine ⟨fun k y y' hy hy' => ?_, fun k x x' hx hx' => ?_⟩
  · obtain ⟨x, hx⟩ := X.bijective_objZero.2 (edgeSource X.zeroSlice _)
    obtain ⟨x', hx'⟩ := X.bijective_objZero.2 (edgeSource X.zeroSlice _)
    have sq := hoCat.homOfEdge_comp_pathClass h₀ h₁ rfl rfl hx.symm ((e y h₀).1 hy) hx'.symm
      ((e y' h₁).1 hy') ((e x h₀).2 hx.symm) ((e x' h₁).2 hx'.symm) hy hy'
    have := hA 1 _ _ hx.symm ((e y h₀).1 hy)
    have := (hφ _ _ _ hx.symm ((e y h₀).1 hy)).isIso_map
    refine IsNaturalFor.of_comp_left (hφ _ _ _ hx.symm ((e y h₀).1 hy)) ?_
    rw [sq]
    exact (k _ _ _ _).comp (hφ _ _ _ _ _)
  · obtain ⟨y, hy⟩ := X.bijective_objZero.2 (edgeTarget X.zeroSlice _)
    obtain ⟨y', hy'⟩ := X.bijective_objZero.2 (edgeTarget X.zeroSlice _)
    have sq := hoCat.homOfEdge_comp_pathClass h₀ h₁ rfl rfl ((e x h₀).1 hx) hy.symm
      ((e x' h₁).1 hx') hy'.symm hx hx' ((e y h₀).2 hy.symm) ((e y' h₁).2 hy'.symm)
    have := hA 0 _ _ ((e x' h₁).1 hx') hy'.symm
    refine IsNaturalFor.of_comp_right (hφ _ _ _ ((e x' h₁).1 hx') hy'.symm) ?_
    rw [← sq]
    exact (hφ _ _ _ _ _).comp (k _ _ _ _)

end Naturality

/-- **Functors that agree on the classes of arrows and of paths of objects are isomorphic.** -/
theorem hoCat.nonempty_iso_of_classes {F G : hoCat X ⥤ D}
    (φ : ∀ x : X.Obj, F.obj (hoCat.mk x) ≅ G.obj (hoCat.mk x))
    (hφ : ∀ (x y : X.Obj) (a : (X.zeroSlice _⦋1⦌) _⦋0⦌)
      (hs : edgeSource X.zeroSlice a = X.objZero x) (ht : edgeTarget X.zeroSlice a = X.objZero y),
      F.map (hoCat.homOfEdge a hs ht) ≫ (φ y).hom = (φ x).hom ≫ G.map (hoCat.homOfEdge a hs ht))
    (path : ∀ {x y : X.Obj} (p : Δ[1] ⟶ X.zeroSlice _⦋0⦌) (h₀ h₁),
      F.map (hoCat.pathClass (x := x) (y := y) p h₀ h₁) ≫ (φ y).hom =
        (φ x).hom ≫ G.map (hoCat.pathClass (x := x) (y := y) p h₀ h₁)) : Nonempty (F ≅ G) := by
  refine ⟨NatIso.ofComponents (fun c => φ c.as) fun {x y} f => ?_⟩
  refine hoCat.hom_induction (P := fun f => IsNaturalFor φ f) (fun x => ?_) (fun f a hf => ?_) f
  · rw [IsNaturalFor, F.map_id, G.map_id, Category.id_comp, Category.comp_id]
  · refine hf.comp ?_
    obtain ⟨b, p, q, hp₀, hp₁, hq₀, hq₁, h⟩ :=
      mapSpace.exists_eq_pathPoint X.zeroSlice (SSet.yonedaEquiv.symm a)
    obtain ⟨s, hs⟩ := X.bijective_objZero.2 (edgeSource X.zeroSlice b)
    obtain ⟨t, ht⟩ := X.bijective_objZero.2 (edgeTarget X.zeroSlice b)
    have hp := hp₀.trans (congrArg SSet.const hs.symm)
    have hq := hq₀.trans (congrArg SSet.const ht.symm)
    have ha : hoCat.homMk a = hoCat.spanClass b p q hp₀ hp₁ hq₀ hq₁ :=
      congrArg hoCat.homMk (SSet.yonedaEquiv.symm_apply_eq.1 h)
    rw [ha]
    have := hoCat.isIso_pathClass p hp hp₁
    refine IsNaturalFor.of_comp_left (path p hp hp₁) ?_
    rw [hoCat.pathClass_comp_spanClass hs.symm ht.symm p q hp₀ hp₁ hq₀ hq₁ hp hq]
    exact IsNaturalFor.comp (hφ _ _ _ _ _) (path q hq hq₁)

/-- **Functors that agree on the classes of arrows are isomorphic**, if every path of objects is
moved to a constant one. -/
theorem hoCat.nonempty_iso_of_edges {F G : hoCat X ⥤ D}
    (φ : ∀ x : X.Obj, F.obj (hoCat.mk x) ≅ G.obj (hoCat.mk x))
    (hφ : ∀ (x y : X.Obj) (a : (X.zeroSlice _⦋1⦌) _⦋0⦌)
      (hs : edgeSource X.zeroSlice a = X.objZero x) (ht : edgeTarget X.zeroSlice a = X.objZero y),
      F.map (hoCat.homOfEdge a hs ht) ≫ (φ y).hom = (φ x).hom ≫ G.map (hoCat.homOfEdge a hs ht))
    (hp : ∀ p : (X.zeroSlice _⦋0⦌) _⦋1⦌, ∃ x, Relation.EqvGen (IsMovedTo G) p
      ((X.zeroSlice _⦋0⦌).σ 0 x)) : Nonempty (F ≅ G) := by
  have key : ∀ {p q : (X.zeroSlice _⦋0⦌) _⦋1⦌}, Relation.EqvGen (IsMovedTo G) p q →
      ((∀ (x y : X.Obj) (h₀ h₁), IsNaturalFor φ
        (hoCat.pathClass (x := x) (y := y) (SSet.yonedaEquiv.symm p) h₀ h₁)) ↔
      ∀ (x y : X.Obj) (h₀ h₁), IsNaturalFor φ
        (hoCat.pathClass (x := x) (y := y) (SSet.yonedaEquiv.symm q) h₀ h₁)) := fun h => by
    induction h with
    | rel p q h => exact isNaturalFor_pathClass_iff hφ h
    | refl p => exact Iff.rfl
    | symm p q _ ih => exact ih.symm
    | trans p q r _ _ ih ih' => exact ih.trans ih'
  have path : ∀ {x y : X.Obj} (p : Δ[1] ⟶ X.zeroSlice _⦋0⦌) (h₀ h₁),
      IsNaturalFor φ (hoCat.pathClass (x := x) (y := y) p h₀ h₁) := fun {x y} p => by
    obtain ⟨p, rfl⟩ := SSet.yonedaEquiv.symm.surjective p
    obtain ⟨z, hz⟩ := hp p
    refine (key hz).2 (fun x y => ?_) x y
    obtain ⟨z, rfl⟩ := X.bijective_objZero.2 z
    have hc : SSet.yonedaEquiv.symm ((X.zeroSlice _⦋0⦌).σ 0 (X.objZero z)) =
        SSet.const (X.objZero z) := SSet.yonedaEquiv.symm_apply_eq.2
      (congrArg (fun θ : ⦋1⦌ ⟶ ⦋0⦌ => (X.zeroSlice _⦋0⦌).map θ.op (X.objZero z))
        (Subsingleton.elim _ _))
    rw [hc]
    intro h₀ h₁
    have e : ∀ {i : Fin 2} {w : X.Obj}, intervalVertex i ≫ (SSet.const (X.objZero z) : Δ[1] ⟶
        X.zeroSlice _⦋0⦌) = SSet.const (X.objZero w) → z = w := fun h => by
      have h' := congrArg SSet.yonedaEquiv ((SSet.comp_const _ _).symm.trans h)
      rw [SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at h'
      exact X.bijective_objZero.1 h'
    obtain rfl := e h₀
    obtain rfl := e h₁
    rw [hoCat.pathClass_const, IsNaturalFor, F.map_id, G.map_id, Category.id_comp, Category.comp_id]
  exact hoCat.nonempty_iso_of_classes φ hφ path

end HigherCat
