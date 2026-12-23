/-
The circles of two filled pairs with the same fillings.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.CircleContract
import Canon.Lemmas.LinkPoly.FoamEvaluation.ComplexReduce

/-!
# Circles in filled pairs

The circles of a filled pair consist of those of the lower filling, squeezed to the heights up
to `1/8`, those of the two foams at the heights up to `1/4` and up to `1/2`, and those of the
upper filling above.  Two filled pairs with the same fillings have as many positive circles when
paths in their middle storeys lead out and can be carried into one another.

* `GlFoam.FoamBetween.MiddleEdge`: the circle edges of the two foams in a filled pair.
* `GlFoam.FoamBetween.positiveCircleCount_fillPair_eq`: the comparison.
-/

namespace GlFoam

open Triangulation

namespace FoamBetween

variable {N : ℕ} {Γ Γ₁ Γ₂ Γ' : PlaneWeb}

/-- The place of the lower filling in a filled pair. -/
noncomputable def bottomStorey (v : (ℝ × ℝ) × ℝ) : (ℝ × ℝ) × ℝ := (v.1, v.2 / 8)

/-- The place of the first foam in a filled pair. -/
noncomputable def firstStorey (v : (ℝ × ℝ) × ℝ) : (ℝ × ℝ) × ℝ := (v.1, (v.2 + 1) / 8)

/-- The place of the second foam in a filled pair. -/
noncomputable def secondStorey (v : (ℝ × ℝ) × ℝ) : (ℝ × ℝ) × ℝ := (v.1, (v.2 + 1) / 4)

/-- An edge of a circle of `i` and `j` in one of the two foams of a filled pair. -/
def MiddleEdge {W : FoamBetween Γ Γ₁} {W' : FoamBetween Γ₁ Γ'} (p : ColouringPair N W W')
    (i j : Fin N) (e : Sym2 ((ℝ × ℝ) × ℝ)) : Prop :=
  (∃ u, p.1.1.IsCircleSide i j u ∧ (edge W.vertex u).map firstStorey = e) ∨
    ∃ u, p.1.2.IsCircleSide i j u ∧ (edge W'.vertex u).map secondStorey = e

/-- The sides of the lower part in a glued colouring. -/
theorem glueColouring_lowerSide {Γ₀ Γ₃ : PlaneWeb} (F : FoamBetween Γ₀ Γ)
    (G : FoamBetween Γ Γ₃) (x : Colouring N F.toFoam) (z : Colouring N G.toFoam)
    (e : F.topPigments x = G.bottomPigments z) (i j : Fin N) (u : F.Side) :
    ((F.glueColouring G x z e).IsCircleSide i j (F.lowerSide G u) ↔ x.IsCircleSide i j u) ∧
      ((F.glueColouring G x z e).IsPositiveSide i j (F.lowerSide G u) ↔
        x.IsPositiveSide i j u) ∧
      edge (F.stack G).vertex (F.lowerSide G u) = (edge F.vertex u).map lowerHalf := by
  have := circleSide_lowerSide F G (F.glueColouring G x z e) i j u
  rw [(restrict_glueColouring F G x z e).1] at this
  exact ⟨this.1, this.2, edge_lowerSide F G u⟩

/-- The sides of the upper part in a glued colouring. -/
theorem glueColouring_upperSide {Γ₀ Γ₃ : PlaneWeb} (F : FoamBetween Γ₀ Γ)
    (G : FoamBetween Γ Γ₃) (x : Colouring N F.toFoam) (z : Colouring N G.toFoam)
    (e : F.topPigments x = G.bottomPigments z) (i j : Fin N) (u : G.Side) :
    ((F.glueColouring G x z e).IsCircleSide i j (F.upperSide G u) ↔ z.IsCircleSide i j u) ∧
      ((F.glueColouring G x z e).IsPositiveSide i j (F.upperSide G u) ↔
        z.IsPositiveSide i j u) ∧
      edge (F.stack G).vertex (F.upperSide G u) = (edge G.vertex u).map upperHalf := by
  have := circleSide_upperSide F G (F.glueColouring G x z e) i j u
  rw [(restrict_glueColouring F G x z e).2] at this
  exact ⟨this.1, this.2, edge_upperSide F G u⟩

section Parts

variable {W : FoamBetween Γ Γ₁} {W' : FoamBetween Γ₁ Γ'} (p : ColouringPair N W W')
  (F : FoamBetween PlaneWeb.empty Γ) (G : FoamBetween Γ' PlaneWeb.empty)
  (x : Colouring N F.toFoam) (z : Colouring N G.toFoam)
  (hx : F.topPigments x = W.bottomPigments p.1.1)
  (hz : W'.topPigments p.1.2 = G.bottomPigments z) (i j : Fin N)

/-- The squeezes of the four storeys. -/
theorem storeys_eq : (lowerHalf ∘ lowerHalf) ∘ lowerHalf = bottomStorey ∧
    (lowerHalf ∘ lowerHalf) ∘ upperHalf = firstStorey ∧
      lowerHalf ∘ upperHalf = secondStorey := by
  refine ⟨?_, ?_, ?_⟩ <;> funext v <;>
    simp [lowerHalf, upperHalf, bottomStorey, firstStorey, secondStorey] <;> ring

/-- A circle of a filled pair runs in a filling, with the same sense, or in one of the foams. -/
theorem circleSide_fillPair_cases {s} (hs : (fillPair p F G x z hx hz).IsCircleSide i j s) :
    (∃ u, x.IsCircleSide i j u ∧ (edge F.vertex u).map bottomStorey =
        edge (((F.stack W).stack W').stack G).vertex s ∧
      ((fillPair p F G x z hx hz).IsPositiveSide i j s ↔ x.IsPositiveSide i j u)) ∨
    MiddleEdge p i j (edge (((F.stack W).stack W').stack G).vertex s) ∨
    ∃ u, z.IsCircleSide i j u ∧ (edge G.vertex u).map upperHalf =
        edge (((F.stack W).stack W').stack G).vertex s ∧
      ((fillPair p F G x z hx hz).IsPositiveSide i j s ↔ z.IsPositiveSide i j u) := by
  obtain ⟨b, f, g⟩ := storeys_eq
  rcases ((F.stack W).stack W').stackSide_cases G s with ⟨u, rfl⟩ | ⟨u, rfl⟩
  · obtain ⟨k₁, k₂⟩ := circleSide_lowerSide ((F.stack W).stack W') G _ i j u
    rw [k₁] at hs
    rw [k₂, show edge (((F.stack W).stack W').stack G).vertex _ = _ from edge_lowerSide _ G u]
    unfold fillPair at hs ⊢
    rw [(restrict_glueColouring ((F.stack W).stack W') G _ _ _).1] at hs ⊢
    rcases (F.stack W).stackSide_cases W' u with ⟨u, rfl⟩ | ⟨u, rfl⟩
    · obtain ⟨k₁, k₂⟩ := circleSide_lowerSide (F.stack W) W' _ i j u
      rw [k₁, (restrict_glueColouring (F.stack W) W' _ _ _).1] at hs
      rw [k₂, (restrict_glueColouring (F.stack W) W' _ _ _).1,
        show edge ((F.stack W).stack W').vertex _ = _ from edge_lowerSide _ W' u]
      rcases F.stackSide_cases W u with ⟨u, rfl⟩ | ⟨u, rfl⟩
      · obtain ⟨k₁, k₂⟩ := circleSide_lowerSide F W _ i j u
        rw [k₁, (restrict_glueColouring F W _ _ _).1] at hs
        refine Or.inl ⟨u, hs, ?_, ?_⟩
        · rw [show edge (F.stack W).vertex _ = _ from edge_lowerSide F W u, Sym2.map_map,
            Sym2.map_map, b]
        · rw [k₂, (restrict_glueColouring F W _ _ _).1]
      · rw [(circleSide_upperSide F W _ i j u).1, (restrict_glueColouring F W _ _ _).2] at hs
        refine Or.inr (Or.inl (Or.inl ⟨u, hs, ?_⟩))
        rw [show edge (F.stack W).vertex _ = _ from edge_upperSide F W u, Sym2.map_map,
          Sym2.map_map, f]
    · rw [(circleSide_upperSide (F.stack W) W' _ i j u).1,
        (restrict_glueColouring (F.stack W) W' _ _ _).2] at hs
      refine Or.inr (Or.inl (Or.inr ⟨u, hs, ?_⟩))
      rw [show edge ((F.stack W).stack W').vertex _ = _ from edge_upperSide _ W' u, Sym2.map_map,
        g]
  · obtain ⟨k₁, k₂⟩ := circleSide_upperSide ((F.stack W).stack W') G _ i j u
    rw [k₁] at hs
    rw [k₂, show edge (((F.stack W).stack W').stack G).vertex _ = _ from edge_upperSide _ G u]
    unfold fillPair at hs ⊢
    rw [(restrict_glueColouring ((F.stack W).stack W') G _ _ _).2] at hs ⊢
    exact Or.inr (Or.inr ⟨u, hs, rfl, Iff.rfl⟩)

/-- The circles of the fillings and the foams are circles of the filled pair. -/
theorem exists_circleSide_fillPair :
    (∀ u, x.IsCircleSide i j u → ∃ s, (fillPair p F G x z hx hz).IsCircleSide i j s ∧
      edge (((F.stack W).stack W').stack G).vertex s = (edge F.vertex u).map bottomStorey ∧
      ((fillPair p F G x z hx hz).IsPositiveSide i j s ↔ x.IsPositiveSide i j u)) ∧
    (∀ e, MiddleEdge p i j e → ∃ s, (fillPair p F G x z hx hz).IsCircleSide i j s ∧
      edge (((F.stack W).stack W').stack G).vertex s = e) ∧
    ∀ u, z.IsCircleSide i j u → ∃ s, (fillPair p F G x z hx hz).IsCircleSide i j s ∧
      edge (((F.stack W).stack W').stack G).vertex s = (edge G.vertex u).map upperHalf ∧
      ((fillPair p F G x z hx hz).IsPositiveSide i j s ↔ z.IsPositiveSide i j u) := by
  obtain ⟨b, f, g⟩ := storeys_eq
  refine ⟨fun u hu => ?_, fun e he => ?_, fun u hu => ?_⟩
  · obtain ⟨a₁, b₁, c₁⟩ := glueColouring_lowerSide F W x p.1.1 hx i j u
    obtain ⟨a₂, b₂, c₂⟩ := glueColouring_lowerSide (F.stack W) W'
      (F.glueColouring W x p.1.1 hx) p.1.2
      (by rw [topPigments_stack, (restrict_glueColouring F W x _ hx).2, p.2]) i j
      (F.lowerSide W u)
    obtain ⟨a₃, b₃, c₃⟩ := glueColouring_lowerSide ((F.stack W).stack W') G
      ((F.stack W).glueColouring W' (F.glueColouring W x p.1.1 hx) p.1.2
        (by rw [topPigments_stack, (restrict_glueColouring F W x _ hx).2, p.2])) z
      (by rw [topPigments_stack, (restrict_glueColouring (F.stack W) W' _ _ _).2, hz]) i j
      ((F.stack W).lowerSide W' (F.lowerSide W u))
    refine ⟨_, a₃.2 (a₂.2 (a₁.2 hu)), c₃.trans ?_, b₃.trans (b₂.trans b₁)⟩
    refine ((congrArg (Sym2.map lowerHalf) (c₂.trans (congrArg (Sym2.map lowerHalf) c₁)))).trans ?_
    rw [Sym2.map_map, Sym2.map_map, b]
  · rcases he with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
    · obtain ⟨a₁, -, c₁⟩ := glueColouring_upperSide F W x p.1.1 hx i j u
      obtain ⟨a₂, -, c₂⟩ := glueColouring_lowerSide (F.stack W) W'
        (F.glueColouring W x p.1.1 hx) p.1.2
        (by rw [topPigments_stack, (restrict_glueColouring F W x _ hx).2, p.2]) i j
        (F.upperSide W u)
      obtain ⟨a₃, -, c₃⟩ := glueColouring_lowerSide ((F.stack W).stack W') G
        ((F.stack W).glueColouring W' (F.glueColouring W x p.1.1 hx) p.1.2
          (by rw [topPigments_stack, (restrict_glueColouring F W x _ hx).2, p.2])) z
        (by rw [topPigments_stack, (restrict_glueColouring (F.stack W) W' _ _ _).2, hz]) i j
        ((F.stack W).lowerSide W' (F.upperSide W u))
      refine ⟨_, a₃.2 (a₂.2 (a₁.2 hu)), c₃.trans ?_⟩
      refine (congrArg (Sym2.map lowerHalf) (c₂.trans (congrArg (Sym2.map lowerHalf) c₁))).trans ?_
      rw [Sym2.map_map, Sym2.map_map, f]
    · obtain ⟨a₂, -, c₂⟩ := glueColouring_upperSide (F.stack W) W'
        (F.glueColouring W x p.1.1 hx) p.1.2
        (by rw [topPigments_stack, (restrict_glueColouring F W x _ hx).2, p.2]) i j u
      obtain ⟨a₃, -, c₃⟩ := glueColouring_lowerSide ((F.stack W).stack W') G
        ((F.stack W).glueColouring W' (F.glueColouring W x p.1.1 hx) p.1.2
          (by rw [topPigments_stack, (restrict_glueColouring F W x _ hx).2, p.2])) z
        (by rw [topPigments_stack, (restrict_glueColouring (F.stack W) W' _ _ _).2, hz]) i j
        ((F.stack W).upperSide W' u)
      refine ⟨_, a₃.2 (a₂.2 hu), c₃.trans ((congrArg (Sym2.map lowerHalf) c₂).trans ?_)⟩
      rw [Sym2.map_map, g]
  · obtain ⟨a₃, b₃, c₃⟩ := glueColouring_upperSide ((F.stack W).stack W') G
      ((F.stack W).glueColouring W' (F.glueColouring W x p.1.1 hx) p.1.2
        (by rw [topPigments_stack, (restrict_glueColouring F W x _ hx).2, p.2])) z
      (by rw [topPigments_stack, (restrict_glueColouring (F.stack W) W' _ _ _).2, hz]) i j u
    exact ⟨_, a₃.2 hu, c₃, b₃⟩

/-- The fillings lie outside the middle storeys. -/
theorem storey_mem_outside :
    (∀ u v, v ∈ (edge F.vertex u).map bottomStorey → v.2 ≤ 1 / 8 ∨ 1 / 2 ≤ v.2) ∧
      ∀ u v, v ∈ (edge G.vertex u).map upperHalf → v.2 ≤ 1 / 8 ∨ 1 / 2 ≤ v.2 := by
  refine ⟨fun u v hv => ?_, fun u v hv => ?_⟩ <;>
    obtain ⟨w, hw, rfl⟩ := Sym2.mem_map.1 hv
  · refine Or.inl ?_
    have : w.2 ≤ 1 := by
      rcases Sym2.mem_iff.1 hw with rfl | rfl
      · exact (F.height_mem u.1 u.2).2
      · exact (F.height_mem u.1 (u.2 + 1)).2
    simp only [bottomStorey]
    exact div_le_div_of_nonneg_right this (by norm_num)
  · refine Or.inr ?_
    have : 0 ≤ w.2 := by
      rcases Sym2.mem_iff.1 hw with rfl | rfl
      · exact (G.height_mem u.1 u.2).1
      · exact (G.height_mem u.1 (u.2 + 1)).1
    simp only [upperHalf]
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_left this) zero_le_two

end Parts

section Compare

variable {W : FoamBetween Γ Γ₁} {W' : FoamBetween Γ₁ Γ'} {V : FoamBetween Γ Γ₂}
  {V' : FoamBetween Γ₂ Γ'} (p : ColouringPair N W W') (q : ColouringPair N V V')
  (F : FoamBetween PlaneWeb.empty Γ) (G : FoamBetween Γ' PlaneWeb.empty)
  (x : Colouring N F.toFoam) (z : Colouring N G.toFoam)
  (hx : F.topPigments x = W.bottomPigments p.1.1)
  (hz : W'.topPigments p.1.2 = G.bottomPigments z)
  (hx' : F.topPigments x = V.bottomPigments q.1.1)
  (hz' : V'.topPigments q.1.2 = G.bottomPigments z) (i j : Fin N)

/-- **Circles of filled pairs.**  With the same fillings, two pairs have as many positive circles
if at each point outside at most one middle edge of either ends, their paths lead out, and maps
that fix the outside carry the middle edges of each into paths of the other. -/
theorem positiveCircleCount_fillPair_eq (f g : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ)
    (hf : ∀ v, (v.2 ≤ 1 / 8 ∨ 1 / 2 ≤ v.2) → f v = v)
    (hg : ∀ v, (v.2 ≤ 1 / 8 ∨ 1 / 2 ≤ v.2) → g v = v)
    (huniq : ∀ v, (v.2 ≤ 1 / 8 ∨ 1 / 2 ≤ v.2) → ∀ e e', MiddleEdge p i j e →
      MiddleEdge p i j e' → v ∈ e → v ∈ e' → e = e')
    (huniq' : ∀ v, (v.2 ≤ 1 / 8 ∨ 1 / 2 ≤ v.2) → ∀ e e', MiddleEdge q i j e →
      MiddleEdge q i j e' → v ∈ e → v ∈ e' → e = e')
    (hout : ∀ e v, MiddleEdge p i j e → v ∈ e → ∀ K : SimpleGraph ((ℝ × ℝ) × ℝ),
      (∀ a b, MiddleEdge p i j s(a, b) → K.Reachable a b) →
      ∃ w : (ℝ × ℝ) × ℝ, (w.2 ≤ 1 / 8 ∨ 1 / 2 ≤ w.2) ∧ K.Reachable v w)
    (hout' : ∀ e v, MiddleEdge q i j e → v ∈ e → ∀ K : SimpleGraph ((ℝ × ℝ) × ℝ),
      (∀ a b, MiddleEdge q i j s(a, b) → K.Reachable a b) →
      ∃ w : (ℝ × ℝ) × ℝ, (w.2 ≤ 1 / 8 ∨ 1 / 2 ≤ w.2) ∧ K.Reachable v w)
    (hcarry : ∀ a b, MiddleEdge p i j s(a, b) → ∀ K : SimpleGraph ((ℝ × ℝ) × ℝ),
      (∀ a b, MiddleEdge q i j s(a, b) → K.Reachable a b) → K.Reachable (f a) (f b))
    (hcarry' : ∀ a b, MiddleEdge q i j s(a, b) → ∀ K : SimpleGraph ((ℝ × ℝ) × ℝ),
      (∀ a b, MiddleEdge p i j s(a, b) → K.Reachable a b) → K.Reachable (g a) (g b)) :
    (fillPair p F G x z hx hz).positiveCircleCount i j =
      (fillPair q F G x z hx' hz').positiveCircleCount i j := by
  have hX : (((F.stack W).stack W').stack G).IsClosed := isClosed_stack _ _
  have hY : (((F.stack V).stack V').stack G).IsClosed := isClosed_stack _ _
  -- one side at a time
  have adj : ∀ {Γ₂ : PlaneWeb} {V : FoamBetween Γ Γ₂} {V' : FoamBetween Γ₂ Γ'}
      (q : ColouringPair N V V') (hx' : F.topPigments x = V.bottomPigments q.1.1)
      (hz' : V'.topPigments q.1.2 = G.bottomPigments z) (e : Sym2 ((ℝ × ℝ) × ℝ)),
      (∃ s, (fillPair q F G x z hx' hz').IsCircleSide i j s ∧
        edge (((F.stack V).stack V').stack G).vertex s = e) →
      ∀ a b, s(a, b) = e → ((fillPair q F G x z hx' hz').circleGraph i j).Reachable a b := by
    rintro Γ₂ V V' q hx' hz' _ ⟨s, hs, rfl⟩ a b hab
    have hadj := ((fillPair q F G x z hx' hz').circleGraph_adj hs).reachable
    rcases Sym2.eq_iff.1 hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [hadj, hadj.symm]
  have side : ∀ {Γ₂ Γ₂' : PlaneWeb} {V : FoamBetween Γ Γ₂} {V' : FoamBetween Γ₂ Γ'}
      {U : FoamBetween Γ Γ₂'} {U' : FoamBetween Γ₂' Γ'}
      (p : ColouringPair N V V') (q : ColouringPair N U U')
      (hxp : F.topPigments x = V.bottomPigments p.1.1)
      (hzp : V'.topPigments p.1.2 = G.bottomPigments z)
      (hxq : F.topPigments x = U.bottomPigments q.1.1)
      (hzq : U'.topPigments q.1.2 = G.bottomPigments z) (f : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ),
      (∀ v, (v.2 ≤ 1 / 8 ∨ 1 / 2 ≤ v.2) → f v = v) →
      (∀ v, (v.2 ≤ 1 / 8 ∨ 1 / 2 ≤ v.2) → ∀ e e', MiddleEdge p i j e →
        MiddleEdge p i j e' → v ∈ e → v ∈ e' → e = e') →
      (∀ e v, MiddleEdge p i j e → v ∈ e → ∀ K : SimpleGraph ((ℝ × ℝ) × ℝ),
        (∀ a b, MiddleEdge p i j s(a, b) → K.Reachable a b) →
        ∃ w : (ℝ × ℝ) × ℝ, (w.2 ≤ 1 / 8 ∨ 1 / 2 ≤ w.2) ∧ K.Reachable v w) →
      (∀ a b, MiddleEdge p i j s(a, b) → ∀ K : SimpleGraph ((ℝ × ℝ) × ℝ),
        (∀ a b, MiddleEdge q i j s(a, b) → K.Reachable a b) → K.Reachable (f a) (f b)) →
      (∀ s, (fillPair p F G x z hxp hzp).IsCircleSide i j s →
        ((fillPair q F G x z hxq hzq).circleGraph i j).Reachable
          (f (tail (((F.stack V).stack V').stack G).vertex s))
          (f (head (((F.stack V).stack V').stack G).vertex s))) ∧
      (∀ s, (fillPair p F G x z hxp hzp).IsCircleSide i j s →
        ∃ v ∈ {v : (ℝ × ℝ) × ℝ | v.2 ≤ 1 / 8 ∨ 1 / 2 ≤ v.2},
          ((fillPair p F G x z hxp hzp).circleGraph i j).Reachable
            (tail (((F.stack V).stack V').stack G).vertex s) v) ∧
      ∀ v : (ℝ × ℝ) × ℝ, (v.2 ≤ 1 / 8 ∨ 1 / 2 ≤ v.2) →
        (fillPair p F G x z hxp hzp).PositiveAt i j v →
        (fillPair q F G x z hxq hzq).PositiveAt i j v := by
    intro Γ₂ Γ₂' V V' U U' p q hxp hzp hxq hzq f hf huniq hout hcarry
    have hP : (((F.stack V).stack V').stack G).IsClosed := isClosed_stack _ _
    obtain ⟨hlow, hupp⟩ := storey_mem_outside F G
    obtain ⟨qlow, qmid, qupp⟩ := exists_circleSide_fillPair q F G x z hxq hzq i j
    obtain ⟨-, pmid, -⟩ := exists_circleSide_fillPair p F G x z hxp hzp i j
    have ends : ∀ (s : (((F.stack V).stack V').stack G).Side) e,
        edge (((F.stack V).stack V').stack G).vertex s = e →
        s(tail (((F.stack V).stack V').stack G).vertex s,
          head (((F.stack V).stack V').stack G).vertex s) = e := fun s e he => he
    refine ⟨fun s hs => ?_, fun s hs => ?_, fun v hv hpv => ?_⟩
    · rcases circleSide_fillPair_cases p F G x z hxp hzp i j hs with
        ⟨u, hu, he, -⟩ | hm | ⟨u, hu, he, -⟩
      · obtain ⟨s', hs', he', -⟩ := qlow u hu
        have hh := ends s _ he.symm
        rw [hf _ (hlow u _ (hh ▸ Sym2.mem_mk_left _ _)),
          hf _ (hlow u _ (hh ▸ Sym2.mem_mk_right _ _))]
        exact adj q hxq hzq _ ⟨s', hs', he'⟩ _ _ hh
      · exact hcarry _ _ hm _ fun a b hab => adj q hxq hzq _ (qmid _ hab) _ _ rfl
      · obtain ⟨s', hs', he', -⟩ := qupp u hu
        have hh := ends s _ he.symm
        rw [hf _ (hupp u _ (hh ▸ Sym2.mem_mk_left _ _)),
          hf _ (hupp u _ (hh ▸ Sym2.mem_mk_right _ _))]
        exact adj q hxq hzq _ ⟨s', hs', he'⟩ _ _ hh
    · rcases circleSide_fillPair_cases p F G x z hxp hzp i j hs with
        ⟨u, -, he, -⟩ | hm | ⟨u, -, he, -⟩
      · exact ⟨_, hlow u _ (ends s _ he.symm ▸ Sym2.mem_mk_left _ _),
          SimpleGraph.Reachable.refl _⟩
      · exact hout _ _ hm (Sym2.mem_mk_left _ _) _
          fun a b hab => adj p hxp hzp _ (pmid _ hab) _ _ rfl
      · exact ⟨_, hupp u _ (ends s _ he.symm ▸ Sym2.mem_mk_left _ _),
          SimpleGraph.Reachable.refl _⟩
    · obtain ⟨s, hs, hp, hsv⟩ := hpv
      obtain ⟨s', hs', hp', hv', hnm⟩ : ∃ s', (fillPair p F G x z hxp hzp).IsCircleSide i j s' ∧
          (fillPair p F G x z hxp hzp).IsPositiveSide i j s' ∧
          v ∈ edge (((F.stack V).stack V').stack G).vertex s' ∧
          ¬ MiddleEdge p i j (edge (((F.stack V).stack V').stack G).vertex s') := by
        have memv : ∀ s : (((F.stack V).stack V').stack G).Side,
            (tail (((F.stack V).stack V').stack G).vertex s = v ∨
              head (((F.stack V).stack V').stack G).vertex s = v) →
            v ∈ edge (((F.stack V).stack V').stack G).vertex s := fun s hh =>
          Sym2.mem_iff.2 (hh.imp Eq.symm Eq.symm)
        by_cases hm : MiddleEdge p i j (edge (((F.stack V).stack V').stack G).vertex s)
        · obtain ⟨s', hs', hne, hsv'⟩ :=
            (fillPair p F G x z hxp hzp).exists_other_circleSide hP hs hsv
          exact ⟨s', hs',
            (fillPair p F G x z hxp hzp).isPositiveSide_of_point hP hs hs' hp hsv hsv',
            memv s' hsv', fun hm' => hne (huniq v hv _ _ hm' hm (memv s' hsv') (memv s hsv))⟩
        · exact ⟨s, hs, hp, memv s hsv, hm⟩
      have found : ∀ e, v ∈ e → (∃ s, (fillPair q F G x z hxq hzq).IsCircleSide i j s ∧
          edge (((F.stack U).stack U').stack G).vertex s = e ∧
          (fillPair q F G x z hxq hzq).IsPositiveSide i j s) →
          (fillPair q F G x z hxq hzq).PositiveAt i j v := by
        rintro _ hve ⟨t, ht, rfl, htp⟩
        exact ⟨t, ht, htp, (Sym2.mem_iff.1 hve).imp Eq.symm Eq.symm⟩
      rcases circleSide_fillPair_cases p F G x z hxp hzp i j hs' with
        ⟨u, hu, he, hiff⟩ | hm | ⟨u, hu, he, hiff⟩
      · obtain ⟨t, ht, hte, htp⟩ := qlow u hu
        exact found _ (he ▸ hv') ⟨t, ht, hte, htp.2 (hiff.1 hp')⟩
      · exact absurd hm hnm
      · obtain ⟨t, ht, hte, htp⟩ := qupp u hu
        exact found _ (he ▸ hv') ⟨t, ht, hte, htp.2 (hiff.1 hp')⟩
  obtain ⟨hfs, hA, hpq⟩ := side p q hx hz hx' hz' f hf huniq hout hcarry
  obtain ⟨hgs, hA', hqp⟩ := side q p hx' hz' hx hz g hg huniq' hout' hcarry'
  exact (fillPair p F G x z hx hz).positiveCircleCount_eq_of_maps _ hX hY _ f g hf hg
    hfs hgs hA hA' fun v hv => ⟨hpq v hv, hqp v hv⟩

end Compare

end FoamBetween

end GlFoam
