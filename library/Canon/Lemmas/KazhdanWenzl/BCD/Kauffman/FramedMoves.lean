/-
The values of tangle diagrams are invariants of framed tangles.
-/
import Canon.Lemmas.BMW.TangleEval.Invariance
import Canon.Lemmas.KazhdanWenzl.BCD.Kauffman.RowValue
import Canon.Published3.Tangle.UnorientedFramedTangle
import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# Values of diagrams under framed Turaev moves

The value `TubaWenzl.tangleValue` of a tangle diagram is a morphism between tensor powers of a
self-dual object of a braided category.  If a curl on the cup of the self-duality is an invertible
scalar, diagrams that differ by a framed Turaev move have the same value.

## Main definitions

* `TubaWenzl.SameValue`: two diagrams with the same ends and the same value.

## Main results

* `TubaWenzl.tangleValue_eq_of_isFramedStep`: the value does not change under the moves.
-/

open BraidRep (tensorPow)
open CategoryTheory MonoidalCategory Diagram Diagram.Sliced

namespace TubaWenzl

universe w v u

variable {D : Type u} [Category.{v} D] [MonoidalCategory D] {V Y : D}

/-! ### Cups, caps and crossings -/

/-- Two morphisms of two strands on top of each other. -/
theorem crossOn_crossOn (x y : V ⊗ V ⟶ V ⊗ V) (Y : D) :
    crossOn x Y ≫ crossOn y Y = crossOn (x ≫ y) Y := by
  simp [crossOn]

/-- Two vertical strands. -/
theorem crossOn_id (Y : D) : crossOn (𝟙 (V ⊗ V)) Y = 𝟙 _ := by
  simp [crossOn]

/-- A morphism of two strands on top of a cup. -/
theorem cupOn_crossOn (c : 𝟙_ D ⟶ V ⊗ V) (x : V ⊗ V ⟶ V ⊗ V) (Y : D) :
    cupOn c Y ≫ crossOn x Y = cupOn (c ≫ x) Y := by
  simp [crossOn, cupOn]

/-- A cap and a cup on the right of its right leg make a strand. -/
theorem whiskerLeft_cupOn_capOn (p : ExactPairing V V) (Y : D) :
    V ◁ cupOn p.coevaluation' Y ≫ capOn p.evaluation' (V ⊗ Y) = 𝟙 (V ⊗ Y) := by
  calc _ = 𝟙 _ ⊗≫ (V ◁ p.coevaluation' ≫ (α_ V V V).inv ≫ p.evaluation' ▷ V) ▷ Y ⊗≫ 𝟙 _ := by
        simp only [cupOn, capOn]
        monoidal
    _ = _ := by rw [p.coevaluation_evaluation']; monoidal

/-- A cup and a cap on the right of its right leg make a strand. -/
theorem cupOn_whiskerLeft_capOn (p : ExactPairing V V) (Y : D) :
    cupOn p.coevaluation' (V ⊗ Y) ≫ V ◁ capOn p.evaluation' Y = 𝟙 (V ⊗ Y) := by
  calc _ = 𝟙 _ ⊗≫ (p.coevaluation' ▷ V ≫ (α_ V V V).hom ≫ V ◁ p.evaluation') ▷ Y ⊗≫ 𝟙 _ := by
        simp only [cupOn, capOn]
        monoidal
    _ = _ := by rw [p.evaluation_coevaluation']; monoidal

variable [BraidedCategory D]

/-- A crossing under the left leg of a cap is the opposite one under its right leg. -/
theorem crossOn_hom_capOn (e : V ⊗ V ⟶ 𝟙_ D) (Y : D) :
    crossOn (β_ V V).hom (V ⊗ Y) ≫ V ◁ capOn e Y =
      V ◁ crossOn (β_ V V).inv Y ≫ capOn e (V ⊗ Y) := by
  have h : V ◁ crossOn (β_ V V).hom Y ≫ crossOn (β_ V V).hom (V ⊗ Y) ≫ V ◁ capOn e Y =
      capOn e (V ⊗ Y) := by
    calc _ = 𝟙 _ ⊗≫ ((β_ (V ⊗ V) V).hom ≫ V ◁ e) ▷ Y ⊗≫ 𝟙 _ := by
          rw [BraidedCategory.braiding_tensor_left_hom]
          simp only [crossOn, capOn]
          monoidal
      _ = _ := by
          rw [← BraidedCategory.braiding_naturality_left e V, braiding_tensorUnit_left]
          simp only [capOn]
          monoidal
  rw [← h, ← whiskerLeft_comp_assoc, crossOn_crossOn, Iso.inv_hom_id, crossOn_id, whiskerLeft_id,
    Category.id_comp]

/-- An inverse crossing under the left leg of a cap is the opposite one under its right leg. -/
theorem crossOn_inv_capOn (e : V ⊗ V ⟶ 𝟙_ D) (Y : D) :
    crossOn (β_ V V).inv (V ⊗ Y) ≫ V ◁ capOn e Y =
      V ◁ crossOn (β_ V V).hom Y ≫ capOn e (V ⊗ Y) := by
  have h : V ◁ crossOn (β_ V V).inv Y ≫ crossOn (β_ V V).inv (V ⊗ Y) ≫ V ◁ capOn e Y =
      capOn e (V ⊗ Y) := by
    calc _ = 𝟙 _ ⊗≫ ((β_ V (V ⊗ V)).inv ≫ V ◁ e) ▷ Y ⊗≫ 𝟙 _ := by
          rw [BraidedCategory.braiding_tensor_right_inv]
          simp only [crossOn, capOn]
          monoidal
      _ = _ := by
          rw [← BraidedCategory.braiding_inv_naturality_left e V, braiding_inv_tensorUnit_right]
          simp only [capOn]
          monoidal
  rw [← h, ← whiskerLeft_comp_assoc, crossOn_crossOn, Iso.hom_inv_id, crossOn_id, whiskerLeft_id,
    Category.id_comp]

/-! ### Moves -/

open IsWordValue IsRowValue

/-- The diagrams `L` and `M` have the same numbers of ends and the same value. -/
def SameValue (p : ExactPairing V V) (L M : List (List Elementary)) : Prop :=
  ∃ (a b : ℕ) (f : tensorPow V a ⟶ tensorPow V b), IsWordValue p L a b f ∧ IsWordValue p M a b f

variable {p : ExactPairing V V} {L M : List (List Elementary)} {a b : ℕ}

namespace SameValue

/-- Diagrams with the same ends and equal values. -/
theorem of_eq {f g : tensorPow V a ⟶ tensorPow V b} (hL : IsWordValue p L a b f)
    (hM : IsWordValue p M a b g) (e : f = g) : SameValue p L M :=
  ⟨a, b, g, hL.congr e, hM⟩

/-- Opposite crossings cancel. -/
theorem pos_neg : SameValue p [[.crossPos], [.crossNeg]] [[.id, .id]] :=
  of_eq (cons (crossPosRow 0) (row (crossNegRow 0))) (row (replicate 2))
    ((crossOn_crossOn _ _ _).trans ((congrArg (crossOn · _) (β_ V V).inv_hom_id).trans
      (crossOn_id _)))

/-- Opposite crossings cancel. -/
theorem neg_pos : SameValue p [[.crossNeg], [.crossPos]] [[.id, .id]] :=
  of_eq (cons (crossNegRow 0) (row (crossPosRow 0))) (row (replicate 2))
    ((crossOn_crossOn _ _ _).trans ((congrArg (crossOn · _) (β_ V V).hom_inv_id).trans
      (crossOn_id _)))

/-- The third Reidemeister move. -/
theorem third : SameValue p [[.crossPos, .id], [.id, .crossPos], [.crossPos, .id]]
    [[.id, .crossPos], [.crossPos, .id], [.id, .crossPos]] :=
  of_eq (cons (crossPosRow 1) (cons (crossPosRow 0).id (row (crossPosRow 1))))
    (cons (crossPosRow 0).id (cons (crossPosRow 1) (row (crossPosRow 0).id)))
    ((Category.assoc _ _ _).trans ((BraidRep.braidFirst_yang_baxter V (𝟙_ D)).trans
      (Category.assoc _ _ _).symm))

/-- Pieces side by side may be drawn one on top of the other, the left ones on top. -/
theorem left_top (s s' : List Elementary) : SameValue p [s ++ s']
    [s ++ .replicate (simpleEnds s' true) .id, .replicate (simpleEnds s false) .id ++ s'] :=
  of_eq (row ((IsRowValue.self s).append (IsRowValue.self s')))
    (cons ((IsRowValue.self s).append (replicate _)) (row ((replicate _).append (.self s'))))
    (by rw [← beside_comp, Category.id_comp, Category.comp_id])

/-- Pieces side by side may be drawn one on top of the other, the right ones on top. -/
theorem right_top (s s' : List Elementary) : SameValue p [s ++ s']
    [.replicate (simpleEnds s true) .id ++ s', s ++ .replicate (simpleEnds s' false) .id] :=
  of_eq (row ((IsRowValue.self s).append (IsRowValue.self s')))
    (cons ((replicate _).append (.self s')) (row ((IsRowValue.self s).append (replicate _))))
    (by rw [← beside_comp, Category.id_comp, Category.comp_id])

/-- Diagrams with the same value may be exchanged inside a diagram. -/
theorem inside {x y : List (List Elementary)} {m n l r : ℕ} (h : SameValue p L M) (hL : L ≠ [])
    (h₁ : IsSliced (x ++ L.map (Sliced.pad l r) ++ y) m n)
    (h₂ : IsSliced (x ++ M.map (Sliced.pad l r) ++ y) m n) :
    tangleValue p _ m n h₁ = tangleValue p _ m n h₂ := by
  obtain ⟨a, b, f, hf, hf'⟩ := h
  obtain ⟨i, h, hy⟩ := TangleEval.isSliced_append.1 h₁
  obtain ⟨j, hx, h⟩ := TangleEval.isSliced_append.1 h
  obtain ⟨rfl, rfl⟩ := TangleEval.isSliced_unique (by simpa using hL) h (hf.pad l r).1
  exact ((self h₁).unique (((self hx).append (hf.pad l r)).append (self hy))).trans
    ((((self hx).append (hf'.pad l r)).append (self hy)).unique (self h₂))

end SameValue

/-! ### Curls -/

variable {k : Type w} [Field k] [Preadditive D] [Linear k D] [MonoidalPreadditive D]
  [MonoidalLinear k D] {r : k}

omit [BraidedCategory D] in
/-- A multiple of a cup. -/
theorem cupOn_smul (c : k) (x : 𝟙_ D ⟶ V ⊗ V) (Y : D) : cupOn (c • x) Y = c • cupOn x Y := by
  simp [cupOn, MonoidalLinear.smul_whiskerRight]

omit [BraidedCategory D] in
/-- A curl is a scalar when its crossing, put on the other leg of the maximum and read on the cup,
is one. -/
theorem curl_eq_smul {x y : V ⊗ V ⟶ V ⊗ V} {c : k}
    (hc : p.coevaluation' ≫ y = c • p.coevaluation')
    (h : crossOn x (V ⊗ Y) ≫ V ◁ capOn p.evaluation' Y =
      V ◁ crossOn y Y ≫ capOn p.evaluation' (V ⊗ Y)) :
    V ◁ cupOn p.coevaluation' Y ≫ crossOn x (V ⊗ Y) ≫ V ◁ capOn p.evaluation' Y =
      c • 𝟙 (V ⊗ Y) := by
  rw [h, ← whiskerLeft_comp_assoc, cupOn_crossOn, hc, cupOn_smul, MonoidalLinear.whiskerLeft_smul,
    Linear.smul_comp, whiskerLeft_cupOn_capOn]

open Published3.UnorientedSlicedTangle (curl IsFramedMove IsFramedStep)

variable (hr : r ≠ 0) (hk : p.coevaluation' ≫ (β_ V V).hom = r⁻¹ • p.coevaluation')

include hr hk

/-- The two sides of a framed Turaev move that replaces some rows have the same value. -/
theorem SameValue.of_isFramedMove (h : IsFramedMove L M) (hM : M ≠ []) :
    L ≠ [] ∧ SameValue p L M := by
  have hp : IsWordValue p (curl .crossPos) 1 1 (r • 𝟙 (tensorPow V 1)) :=
    (cons (maxRow 0).id (cons (crossPosRow 1) (row (minRow 0).id))).congr <|
      (Category.assoc _ _ _).trans <| curl_eq_smul (by
        rw [Iso.comp_inv_eq, Linear.smul_comp, hk, smul_inv_smul₀ hr])
          (crossOn_hom_capOn p.evaluation' (𝟙_ D))
  have hn : IsWordValue p (curl .crossNeg) 1 1 (r⁻¹ • 𝟙 (tensorPow V 1)) :=
    (cons (maxRow 0).id (cons (crossNegRow 1) (row (minRow 0).id))).congr <|
      (Category.assoc _ _ _).trans <| curl_eq_smul hk (crossOn_inv_capOn p.evaluation' (𝟙_ D))
  obtain ⟨rfl, rfl | rfl⟩ | h | ⟨s, s', rfl, rfl | rfl⟩ := h
  · exact ⟨by simp [curl], .of_eq (hp.append hn) (row (replicate 1)) (by simp [smul_smul, hr])⟩
  · exact ⟨by simp [curl], .of_eq (hn.append hp) (row (replicate 1)) (by simp [smul_smul, hr])⟩
  · simp only [regularMoves, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := h
    · exact absurd rfl hM
    · exact ⟨by simp, pos_neg⟩
    · exact ⟨by simp, neg_pos⟩
    · exact ⟨by simp, third⟩
    · exact ⟨by simp, of_eq (cons (maxRow 1) (row (minRow 0).id)) (row (replicate 1))
        (whiskerLeft_cupOn_capOn p (𝟙_ D))⟩
    · exact ⟨by simp, of_eq (cons (maxRow 0).id (row (minRow 1))) (row (replicate 1))
        (cupOn_whiskerLeft_capOn p (𝟙_ D))⟩
    · exact ⟨by simp, of_eq (cons (maxRow 0).id (row (crossPosRow 1)))
        (cons (maxRow 1) (row (crossNegRow 0).id)) (crossOn_hom_capOn p.evaluation' (𝟙_ D))⟩
    · exact ⟨by simp, of_eq (cons (maxRow 0).id (row (crossNegRow 1)))
        (cons (maxRow 1) (row (crossPosRow 0).id)) (crossOn_inv_capOn p.evaluation' (𝟙_ D))⟩
  · exact ⟨by simp, left_top s s'⟩
  · exact ⟨by simp, right_top s s'⟩

/-- **The value of a diagram does not change under a framed Turaev move.** -/
theorem tangleValue_eq_of_isFramedStep {x x' : List (List Elementary)} {m n : ℕ}
    (h : IsFramedStep x x') (hx : IsSliced x m n) (hx' : IsSliced x' m n) :
    tangleValue p x m n hx = tangleValue p x' m n hx' := by
  obtain ⟨y, z, L, M, l, r, hm, rfl, rfl⟩ := h
  by_cases hM : M = []
  · subst hM
    obtain rfl : L = [[]] := by
      obtain ⟨h, -⟩ | h | ⟨s, s', -, h | h⟩ := hm
      · cases h
      · simpa [regularMoves] using h
      · cases h
      · cases h
    have e : [[]].map (Sliced.pad l r) = [.replicate (l + r) .id] := by simp [Sliced.pad]
    obtain ⟨i, h, hz⟩ := TangleEval.isSliced_append.1 hx
    obtain ⟨j, hy, h⟩ := TangleEval.isSliced_append.1 h
    have hN := row (p := p) (replicate (l + r))
    rw [← e] at hN
    obtain ⟨rfl, rfl⟩ := TangleEval.isSliced_unique (by simp) h hN.1
    exact ((self hx).unique (((self hy).append hN).append (self hz))).trans
      ((((self (p := p) hy).append (nil (l + r))).append (self hz)).unique (self hx'))
  · obtain ⟨hL, h⟩ := SameValue.of_isFramedMove hr hk hm hM
    exact h.inside hL hx hx'

end TubaWenzl
