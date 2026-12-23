import Canon.Lemmas.InfinityCat.CoCartesianComposition
import Canon.Lemmas.InfinityCat.CoCartesianQuasicategoryBase
import Canon.Lemmas.InfinityCat.SpanDiagram.Simplices
import Mathlib.CategoryTheory.ComposableArrows.Basic

/-!
# A correspondence is its forward leg followed by its backward leg

Moving the two ends of intervals by two monotone maps, the first below the second, keeps diagrams
admissible.  So an edge of correspondences over a category is a composite of the edge of its
forward leg alone and the edge of its backward leg alone, which lies over an identity, and a map
to a fibration sends it to a coCartesian edge when it does so with the first part and inverts the
second.

## Main definitions and results

* `InfinityCat.SpanShape.mapEnds`, `InfinityCat.spanDiagramsOver.reindexEnds`.
* `InfinityCat.spanDiagramsOver.forward`: the correspondences of a chain.
* `InfinityCat.spanDiagramsOver.isCoCartesianEdge_of_legs`,
  `InfinityCat.spanDiagramsOver.isCoCartesianEdge_forward_comp`.
-/

universe u

open CategoryTheory Simplicial Opposite SSet

noncomputable section

namespace InfinityCat

namespace SpanShape

variable {m n : ℕ} (φ ψ : Fin (m + 1) →o Fin (n + 1)) (h : φ ≤ ψ)

/-- Intervals with their first ends moved by one map and their last ends by a map above it. -/
def mapEnds : SpanShape.{u} m ⥤ SpanShape.{u} n :=
  Monotone.functor
    (f := fun x : SpanShape.{u} m => (⟨φ x.first, ψ x.last,
      (h x.first).trans (ψ.monotone x.first_le_last)⟩ : SpanShape.{u} n))
    fun _ _ e => ⟨φ.monotone e.1, ψ.monotone e.2⟩

variable {φ ψ h} {O : Type (u + 1)} [Category.{u} O] {F : O ⥤ SSet.{u}}

/-- An admissible diagram stays so when the ends of intervals are moved. -/
theorem IsAdmissible.mapEnds {D : SpanShape.{u} n ⥤ O} (hD : IsAdmissible F D) :
    IsAdmissible F (SpanShape.mapEnds φ ψ h ⋙ D) where
  terminal e hl := hD.terminal ((SpanShape.mapEnds φ ψ h).map (homOfLE e)).le (congrArg ψ hl)
  exchange hx hy e e' e₁ e₂ e₃ e₄ :=
    hD.exchange ((SpanShape.mapEnds φ ψ h).map (homOfLE hx)).le
      ((SpanShape.mapEnds φ ψ h).map (homOfLE hy)).le ((SpanShape.mapEnds φ ψ h).map (homOfLE e)).le
      ((SpanShape.mapEnds φ ψ h).map (homOfLE e')).le (congrArg ψ e₁) (congrArg ψ e₂)
      (congrArg φ e₃) (congrArg φ e₄)

/-- The intervals that start at the first point. -/
def initialFunctor (n : ℕ) : Fin (n + 1) ⥤ SpanShape.{u} n :=
  Monotone.functor (f := fun i => (⟨0, i, Fin.zero_le _⟩ : SpanShape.{u} n))
    fun _ _ e => ⟨le_rfl, e⟩

end SpanShape

namespace spanDiagramsOver

variable {O : Type (u + 1)} [Category.{u} O] {F : O ⥤ SSet.{u}} {B : Type (u + 1)}
  [Category.{0} B] {P : O ⥤ B}

/-- Along an interval inclusion with the same last end a correspondence lies over an
isomorphism. -/
theorem isIso_map_of_last_eq {n : SimplexCategoryᵒᵖ} (z : (spanDiagramsOver F P).obj n)
    {x y : SpanShape.{u} n.unop.len} (e : x ≤ y) (hl : x.last = y.last) :
    IsIso (P.map (z.1.1.1.map (homOfLE e))) := by
  have hb : IsIso ((SpanShape.lastFunctor.{u} n.unop.len).map (homOfLE e)) :=
    ⟨homOfLE hl.ge, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  have h := Functor.congr_hom z.2 (homOfLE e)
  rw [Functor.comp_map] at h
  rw [h]
  have : IsIso ((SpanShape.lastFunctor.{u} n.unop.len ⋙
      (show ComposableArrows B n.unop.len from z.1.2)).map (homOfLE e)) :=
    Functor.map_isIso (show ComposableArrows B n.unop.len from z.1.2)
      ((SpanShape.lastFunctor.{u} n.unop.len).map (homOfLE e))
  infer_instance

/-- A simplex of correspondences with the ends of its intervals moved. -/
def reindexEnds {m n : SimplexCategory} (φ ψ : Fin (m.len + 1) →o Fin (n.len + 1)) (h : φ ≤ ψ)
    (z : (spanDiagramsOver F P).obj (op n)) : (spanDiagramsOver F P).obj (op m) :=
  ⟨(⟨SpanShape.mapEnds φ ψ h ⋙ z.1.1.1, z.1.1.2.mapEnds⟩,
      ψ.monotone.functor ⋙ (show ComposableArrows B n.len from z.1.2)), by
    change SpanShape.mapEnds φ ψ h ⋙ (z.1.1.1 ⋙ P) = _
    rw [z.2]
    rfl⟩

/-- Operators act on moved ends by composition. -/
theorem map_reindexEnds {l m n : SimplexCategory} (φ ψ : Fin (m.len + 1) →o Fin (n.len + 1))
    (h : φ ≤ ψ) (θ : l ⟶ m) (z : (spanDiagramsOver F P).obj (op n)) :
    (spanDiagramsOver F P).map θ.op (reindexEnds φ ψ h z) =
      reindexEnds (φ.comp θ.toOrderHom) (ψ.comp θ.toOrderHom)
        (fun i => h (θ.toOrderHom i)) z :=
  rfl

/-- The ends moved by equal maps are equally moved. -/
theorem reindexEnds_congr {m n : SimplexCategory} {φ ψ φ' ψ' : Fin (m.len + 1) →o Fin (n.len + 1)}
    {h : φ ≤ ψ} {h' : φ' ≤ ψ'} (hφ : φ = φ') (hψ : ψ = ψ')
    (z : (spanDiagramsOver F P).obj (op n)) : reindexEnds φ ψ h z = reindexEnds φ' ψ' h' z := by
  subst hφ hψ
  rfl

/-- Unmoved ends change nothing. -/
theorem reindexEnds_id {n : SimplexCategory} (z : (spanDiagramsOver F P).obj (op n)) :
    reindexEnds OrderHom.id OrderHom.id le_rfl z = z :=
  rfl

/-- The part of an edge with its forward leg only. -/
abbrev forwardPart (e : (spanDiagramsOver F P) _⦋1⦌) : (spanDiagramsOver F P) _⦋1⦌ :=
  reindexEnds (OrderHom.const _ 0) OrderHom.id (fun _ => Fin.zero_le _) e

/-- The part of an edge with its backward leg only. -/
abbrev backwardPart (e : (spanDiagramsOver F P) _⦋1⦌) : (spanDiagramsOver F P) _⦋1⦌ :=
  reindexEnds OrderHom.id (OrderHom.const _ (Fin.last 1)) (fun _ => Fin.le_last _) e

/-- The backward part lies over an identity. -/
theorem isIso_map_backwardPart (e : (spanDiagramsOver F P) _⦋1⦌) {x y : SpanShape.{u} 1}
    (h : x ≤ y) : IsIso (P.map ((backwardPart e).1.1.1.map (homOfLE h))) :=
  isIso_map_of_last_eq e
    ((SpanShape.mapEnds OrderHom.id (OrderHom.const (Fin 2) (Fin.last 1))
      fun _ => Fin.le_last _).map (homOfLE h)).le rfl

variable {T : SSet.{u + 1}} {q : T ⟶ nerve B} (Φ : spanDiagramsOver F P ⟶ T)

/-- **An edge is coCartesian when its forward part is and its backward part is invertible.** -/
theorem isCoCartesianEdge_of_legs (hq : InnerFibration q) (e : (spanDiagramsOver F P) _⦋1⦌)
    (hfwd : IsCoCartesianEdge q (Φ.app _ (forwardPart e)))
    (hback : T.IsInvertibleEdge (Φ.app _ (backwardPart e))) :
    IsCoCartesianEdge q (Φ.app _ e) := by
  let φ : Fin (2 + 1) →o Fin (1 + 1) := (SimplexCategory.σ (0 : Fin 2)).toOrderHom
  let ψ : Fin (2 + 1) →o Fin (1 + 1) := (SimplexCategory.σ (1 : Fin 2)).toOrderHom
  have hle : φ ≤ ψ := fun i => by fin_cases i <;> decide
  let t : (spanDiagramsOver F P) _⦋2⦌ :=
    reindexEnds (m := ⦋2⦌) (n := ⦋1⦌) φ ψ hle e
  have t₁ : (spanDiagramsOver F P).δ 1 t = e := by
    refine (map_reindexEnds _ _ _ _ e).trans ((reindexEnds_congr (h' := le_rfl) ?_ ?_ e).trans
      (reindexEnds_id e)) <;> (ext i : 2; fin_cases i <;> rfl)
  have t₂ : (spanDiagramsOver F P).δ 2 t = forwardPart e := by
    refine (map_reindexEnds _ _ _ _ e).trans (reindexEnds_congr ?_ ?_ e) <;>
      (ext i : 2; fin_cases i <;> rfl)
  have t₀ : (spanDiagramsOver F P).δ 0 t = backwardPart e := by
    refine (map_reindexEnds _ _ _ _ e).trans (reindexEnds_congr ?_ ?_ e) <;>
      (ext i : 2; fin_cases i <;> rfl)
  have h := IsCoCartesianEdge.comp_triangle hq (Φ.app _ t)
    (by rw [← δ_naturality_apply, t₂]; exact hfwd)
    (by
      rw [← δ_naturality_apply, t₀]
      exact isCoCartesianEdge_of_isInvertibleEdge hq (Edge.mk' _) hback)
  rwa [← δ_naturality_apply, t₁] at h

variable (hadm : ∀ (n : ℕ) (G : Fin (n + 1) ⥤ O),
  SpanShape.IsAdmissible F (SpanShape.lastFunctor.{u} n ⋙ G))

/-- The correspondence of a chain: all backward legs are identities. -/
def forward {n : SimplexCategory} (G : ComposableArrows O n.len) :
    (spanDiagramsOver F P).obj (op n) :=
  ⟨(⟨SpanShape.lastFunctor n.len ⋙ G, hadm _ G⟩, G ⋙ P), rfl⟩

/-- The forward part of an edge is the correspondence of its forward leg. -/
theorem forwardPart_eq (e : (spanDiagramsOver F P) _⦋1⦌) : forwardPart e =
    forward hadm (n := ⦋1⦌)
      (ComposableArrows.mk₁
        (e.1.1.1.map ((SpanShape.initialFunctor 1).map (homOfLE (Fin.zero_le 1))))) := by
  let G : ComposableArrows O 1 := SpanShape.initialFunctor 1 ⋙ e.1.1.1
  have hG : G = ComposableArrows.mk₁ (G.map (homOfLE (Fin.zero_le (1 : Fin 2)))) :=
    ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  refine Eq.trans ?_ (congrArg (forward hadm (n := ⦋1⦌)) hG)
  refine Subtype.ext (Prod.ext (Subtype.ext ?_) ?_)
  · rfl
  · refine Eq.trans ?_ (congrArg (SpanShape.initialFunctor 1 ⋙ ·) e.2.symm)
    rfl

/-- **Composite forward legs.** The forward edge of a composite is coCartesian when that of the
first leg is and that of the second is. -/
theorem isCoCartesianEdge_forward_comp (hq : InnerFibration q) {X Y Z : O} (f : X ⟶ Y)
    (g : Y ⟶ Z)
    (hf : IsCoCartesianEdge q (Φ.app _ (forward hadm (n := ⦋1⦌) (ComposableArrows.mk₁ f))))
    (hg : IsCoCartesianEdge q (Φ.app _ (forward hadm (n := ⦋1⦌) (ComposableArrows.mk₁ g)))) :
    IsCoCartesianEdge q (Φ.app _ (forward hadm (n := ⦋1⦌) (ComposableArrows.mk₁ (f ≫ g)))) := by
  let t : (spanDiagramsOver F P) _⦋2⦌ :=
    forward hadm (n := ⦋2⦌) (ComposableArrows.mk₂ f g)
  have face : ∀ (i : Fin 3) (G : ComposableArrows O 1),
      (nerve O).δ i (ComposableArrows.mk₂ f g) = G →
      (spanDiagramsOver F P).δ i t = forward hadm (n := ⦋1⦌) G := by
    rintro i _ rfl
    rfl
  have h := IsCoCartesianEdge.comp_triangle hq (Φ.app _ t)
    (by rw [← δ_naturality_apply, face 2 _ (nerve.δ₂_mk₂_eq f g)]; exact hf)
    (by rw [← δ_naturality_apply, face 0 _ (nerve.δ₀_mk₂_eq f g)]; exact hg)
  rwa [← δ_naturality_apply, face 1 _ (nerve.δ₁_mk₂_eq f g)] at h

end spanDiagramsOver

end InfinityCat
