/-
Matrices for framed tangles without directions.
-/
import Canon.Lemmas.BMW.TangleEval.Representation
import Canon.Lemmas.FurtherNotions.UndirectedTangle.LocalRelations

/-!
# Matrices for framed tangles

The state sums of the Kauffman bracket at `A = 2` in `ℤ/19` give each framed tangle with `n` end
points at the bottom and `n` at the top a matrix, with products for composites, and Kauffman's local
relations hold for `λ = 11`, `δ = 10` and `z = 8`.

## Main definitions

* `FurtherNotions.UndirectedTangle.stateSum`: the matrix of a framed tangle.

## Main results

* `FurtherNotions.UndirectedTangle.stateSum_skein`, `FurtherNotions.UndirectedTangle.stateSum_curl`,
  `FurtherNotions.UndirectedTangle.stateSum_loop`: the relations.
-/

open Diagram Diagram.Sliced TangleEval

noncomputable section

namespace FurtherNotions.UndirectedTangle

variable {a l n r : ℕ}

/-- The matrix of a framed tangle. -/
def stateSum (x : UndirectedTangle n n) : Matrix (Fin n → Bool) (Fin n → Bool) K :=
  matrixRep n (kauffmanClass eleven 10 8 x)

theorem stateSum_comp (x y : UndirectedTangle n n) :
    stateSum (comp x y) = stateSum y * stateSum x := by
  rw [stateSum, kauffmanClass_comp, map_mul]
  rfl

theorem stateSum_strands : stateSum (strands n) = 1 := by
  rw [stateSum, kauffmanClass_strands, map_one]

/-- The matrix of rows between vertical strands. -/
theorem stateSum_place {w : List (List Elementary)} (hw : IsSliced w a a) (h : l + (a + r) = n) :
    stateSum (h ▸ tensor (strands l) (tensor (ofRows w hw) (strands r)) : UndirectedTangle n n) =
      wordMatrix n (w.map (pad l r)) := by
  have h' : IsSliced (w.map (pad l r)) n n := by
    subst h
    simpa only [add_assoc] using isSliced_padded hw l r
  rw [place_ofRows hw h h', stateSum, kauffmanClass_ofRows, matrixRep_mk]

/-- The matrix of a crossing between vertical strands. -/
theorem stateSum_crossing (p : Bool) (hp) (h : l + (2 + r) = n) :
    stateSum (h ▸ tensor (strands l) (tensor (mk (FramedTangleB.crossing p true true) hp)
      (strands r)) : UndirectedTangle n n) =
        wordMatrix n [pad l r [bif p then .crossPos else .crossNeg]] := by
  cases p
  · rw [← ofRows_crossNeg]
    exact stateSum_place _ h
  · rw [← ofRows_crossPos]
    exact stateSum_place _ h

/-- The matrix of a minimum on top of a maximum, between vertical strands. -/
theorem stateSum_cap_cup (he hf) (h : l + (2 + r) = n) :
    stateSum (h ▸ tensor (strands l) (tensor (comp (mk (FramedTangleB.cap true) he :
      UndirectedTangle 2 0) (mk (FramedTangleB.cup true) hf)) (strands r)) : UndirectedTangle n n) =
        wordMatrix n [pad l r [.min], pad l r [.max]] := by
  rw [← ofRows_min, ← ofRows_max, comp_ofRows]
  exact stateSum_place _ h

/-- No strands on the left of a tangle may be left out. -/
theorem strands_zero_tensor {a b : ℕ} (x : UndirectedTangle a b) :
    HEq (tensor (strands 0) x) x := by
  obtain ⟨v, w, f, rfl, rfl, rfl⟩ := exists_ofClass x
  have key : ∀ {a b : ℕ} (ha : v.length = a) (hb : w.length = b),
      HEq (ofClass f ha hb) (ofClass f rfl rfl) := by
    rintro _ _ rfl rfl
    rfl
  have h := tensor_ofClass (TangleB.FramedHom.strands []) f (m := 0) (n := 0) rfl rfl rfl rfl
  rw [ofClass_strands, TangleB.FramedHom.strands_nil_tensor] at h
  rw [h]
  exact key _ _

/-- The matrix of a crossing with a vertical strand on its right. -/
theorem stateSum_crossing_strand (p : Bool) {a c : ℕ} {U : FramedTangleB a c}
    (hU : (FramedTangleB.crossing p true true).IsTensor (FramedTangleB.strands [true]) U) (h) :
    stateSum (mk U h : UndirectedTangle 3 3) =
      wordMatrix 3 [[bif p then .crossPos else .crossNeg, .id]] := by
  have hc := Supplements.meetsFaces_crossing p true true
  have hT := existsUnique_isTensor (mk (FramedTangleB.crossing p true true) hc) (strands 1)
  have e : (mk U h : UndirectedTangle 3 3) = tensor (mk _ hc) (strands 1) :=
    hT.unique ⟨_, _, _, _, _, _, _, _, U, _, _, h, rfl, rfl, rfl, hU⟩ hT.choose_spec.1
  rw [e, ← eq_of_heq (strands_zero_tensor (tensor (mk _ hc : UndirectedTangle 2 2) (strands 1)))]
  exact stateSum_crossing (l := 0) (r := 1) p hc rfl

/-- **The skein relation.** -/
theorem stateSum_skein (v : UndirectedTangle n (l + (2 + r))) (u : UndirectedTangle (l + (2 + r)) n)
    (hp hm he hf) :
    stateSum (comp v (comp (tensor (strands l)
          (tensor (mk (FramedTangleB.crossing true true true) hp) (strands r))) u)) -
        stateSum (comp v (comp (tensor (strands l)
          (tensor (mk (FramedTangleB.crossing false true true) hm) (strands r))) u)) =
      (8 : K) • (stateSum (comp v (comp (tensor (strands l) (tensor (comp
          (mk (FramedTangleB.cap true) he : UndirectedTangle 2 0) (mk (FramedTangleB.cup true) hf))
            (strands r))) u)) -
        stateSum (comp v (comp (tensor (strands l) (tensor (strands 2) (strands r))) u))) := by
  rw [← ofRows_crossPos, ← ofRows_crossNeg, ← ofRows_min, ← ofRows_max, comp_ofRows]
  simpa [stateSum] using congrArg (matrixRep n) (kauffmanClass_skein eleven (10 : K) 8 v u)

/-- **A minimum with a curl** is a multiple of the minimum. -/
theorem stateSum_curl (p : Bool) (v : UndirectedTangle n (l + (0 + r)))
    (u : UndirectedTangle (l + (2 + r)) n) (hp hf) :
    stateSum (comp v (comp (tensor (strands l) (tensor (comp (mk (FramedTangleB.cup true) hf)
        (mk (FramedTangleB.crossing p true true) hp)) (strands r))) u)) =
      ((bif p then eleven⁻¹ else eleven : Kˣ) : K) • stateSum (comp v (comp (tensor (strands l)
        (tensor (mk (FramedTangleB.cup true) hf) (strands r))) u)) := by
  cases p
  · rw [← ofRows_crossNeg, ← ofRows_min, comp_ofRows]
    simpa [stateSum] using congrArg (matrixRep n) (kauffmanClass_curl_neg eleven (10 : K) 8 v u)
  · rw [← ofRows_crossPos, ← ofRows_min, comp_ofRows]
    simpa [stateSum] using congrArg (matrixRep n) (kauffmanClass_curl_pos eleven (10 : K) 8 v u)

/-- **A free loop** is a scalar. -/
theorem stateSum_loop (v : UndirectedTangle n (l + (0 + r))) (u : UndirectedTangle (l + (0 + r)) n)
    (he hf) :
    stateSum (comp v (comp (tensor (strands l) (tensor (comp
        (mk (FramedTangleB.cup true) hf : UndirectedTangle 0 2) (mk (FramedTangleB.cap true) he))
          (strands r))) u)) =
      (10 : K) •
        stateSum (comp v (comp (tensor (strands l) (tensor (strands 0) (strands r))) u)) := by
  rw [← ofRows_min, ← ofRows_max, comp_ofRows]
  simpa [stateSum] using congrArg (matrixRep n) (kauffmanClass_loop eleven (10 : K) 8 v u)

end FurtherNotions.UndirectedTangle
