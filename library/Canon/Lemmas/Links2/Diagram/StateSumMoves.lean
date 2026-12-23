import Canon.Lemmas.Diagram.SlicedStateSum

/-!
# State sums of sliced diagrams and local moves

The operator of a sliced diagram does not change when some consecutive rows, on some neighbouring
strands, are replaced by rows with the same operator.  This applies to the moves of regular isotopy
and, under one more law, to curls.  The numbers of Fox colourings are an example.

## Main results

* `Diagram.Sliced.Weights.wordOp_replace`, `Diagram.Sliced.Weights.IsRegular.wordOp_eq`
* `Diagram.Sliced.Weights.same_curl`
* `Diagram.Sliced.colours`, `Diagram.Sliced.isRegular_colours`, `Diagram.Sliced.same_colours_curl`
-/

open Finset

namespace Diagram.Sliced

namespace Weights

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] {W : Weights R ι}

/-- Rows with the same ends and the same operator may be exchanged inside a diagram, between other
rows and with vertical strands on their sides. -/
theorem wordOp_replace {L L' u v : List (List Elementary)} {b t b' t' l r : ℕ}
    (hL : IsSliced L b t) (hL' : IsSliced L' b t) (hne : L ≠ []) (h : W.Same t L L')
    (hw : IsSliced (u ++ L.map (pad l r) ++ v) b' t') (f : List ι → R) {x : List ι}
    (hx : x.length = t') :
    W.wordOp (u ++ L.map (pad l r) ++ v) f x = W.wordOp (u ++ L'.map (pad l r) ++ v) f x := by
  rw [List.append_assoc] at hw
  obtain ⟨m, hu, hLv⟩ := isSliced_split hw
  have hm : m = l + t + r := by
    obtain ⟨s, L, rfl⟩ := List.exists_cons_of_ne_nil hne
    exact hLv.1.symm.trans (isSliced_map_pad hL l r).1
  subst hm
  simp only [List.append_assoc, wordOp_append]
  refine W.wordOp_congr hu fun z hz => ?_
  rw [W.wordOp_map_pad hL l r _ (by omega), W.wordOp_map_pad hL' l r _ (by omega)]
  refine under_congr l fun p q hpq hp => h _ _ ?_
  have := congrArg List.length hpq
  simp at this
  omega

variable [DecidableEq ι]

/-- The moves of regular isotopy do not change the operator of a diagram. -/
theorem IsRegular.wordOp_eq (hW : W.IsRegular) {w w' : List (List Elementary)} {b t : ℕ}
    (hw : IsSliced w b t) (h : IsRegularMove w w') (f : List ι → R) {x : List ι}
    (hx : x.length = t) : W.wordOp w f x = W.wordOp w' f x := by
  obtain ⟨u, v, L, L', l, r, hm, rfl, rfl⟩ := h
  obtain ⟨b', t', hL, hL', hsame⟩ := hW.same_of_isLocalRegularMove hm
  refine wordOp_replace hL hL' ?_ hsame hw f hx
  rintro rfl
  rcases hm with h | ⟨s, s', h, -⟩
  · simp [regularMoves] at h
  · simp at h

/-- A curl with the weights `p` at its crossing acts as a vertical strand when this holds for the
weights. -/
theorem same_curl {X : Elementary} {p : ι → ι → ι → ι → R}
    (hX : X = .crossPos ∧ p = W.pos ∨ X = .crossNeg ∧ p = W.neg)
    (h : ∀ x a, ∑ i, ∑ j, W.cap i j * ∑ b, p x i a b * W.cup b j = if x = a then 1 else 0) :
    W.Same 1 [[.id, .max], [X, .id], [.id, .min]] [[.id]] := by
  intro f u hu
  obtain ⟨x, u, rfl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos hu)
  have key : ∑ i, ∑ j, W.cap i j * ∑ a, ∑ b, p x i a b * (W.cup b j * f (a :: u)) =
      f (x :: u) := by
    calc _ = ∑ a, (∑ i, ∑ j, W.cap i j * ∑ b, p x i a b * W.cup b j) * f (a :: u) := by
          simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
          exact (Finset.sum_congr rfl fun i _ => Finset.sum_comm).trans Finset.sum_comm
      _ = f (x :: u) := by simp [h]
  rcases hX with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simpa [wordOp, rowOp] using key
  · simpa [wordOp, rowOp] using key

end Weights

/-! ### Numbers of colourings -/

variable (K : Type*) [CommRing K] [DecidableEq K]

/-- The Fox colourings with colours in a finite ring as a state sum: each colouring counts with the
weight one. -/
def colours : Weights ℤ K where
  pos x y u v := if u = y ∧ v = 2 * y - x then 1 else 0
  neg x y u v := if u = 2 * x - y ∧ v = x then 1 else 0
  cup x y := if x = y then 1 else 0
  cap u v := if u = v then 1 else 0

variable {K} [Fintype K]

theorem colours_pos_sum (x y : K) (g : K → K → ℤ) :
    ∑ p, ∑ r, (colours K).pos x y p r * g p r = g y (2 * y - x) := by
  simp [colours, ite_and]

theorem colours_neg_sum (x y : K) (g : K → K → ℤ) :
    ∑ p, ∑ r, (colours K).neg x y p r * g p r = g (2 * x - y) x := by
  simp [colours, ite_and]

theorem colours_cap_sum (a : K) (g : K → ℤ) : ∑ j, (colours K).cap a j * g j = g a := by
  simp [colours]

theorem colours_sum_cap (c : K) (g : K → ℤ) : ∑ i, g i * (colours K).cap i c = g c := by
  simp [colours]

/-- The number of colourings is invariant under regular isotopy. -/
theorem isRegular_colours : (colours K).IsRegular where
  pos_neg x y u v := by
    rw [colours_pos_sum]
    simp [colours, eq_comm]
  neg_pos x y u v := by
    rw [colours_neg_sum]
    simp [colours, eq_comm]
  braid x y w u v t := by
    have h₁ : ∑ p, ∑ r, ∑ s, (colours K).pos x y p r * (colours K).pos r w s t *
        (colours K).pos p s u v =
          ∑ s, (colours K).pos (2 * y - x) w s t * (colours K).pos y s u v := by
      simp only [mul_assoc, ← Finset.mul_sum, colours_pos_sum]
    have h₂ : ∑ p, ∑ r, ∑ s, (colours K).pos y w r s * (colours K).pos x r u p *
        (colours K).pos p s v t =
          ∑ p, (colours K).pos x w u p * (colours K).pos p (2 * w - y) v t := by
      simp only [mul_assoc, colours_pos_sum]
    have h₃ (g : K → ℤ) : ∑ p, (colours K).pos x w u p * g p =
        if u = w then g (2 * w - x) else 0 := by
      simp [colours, ite_and]
    have h₄ : 2 * (2 * w - y) - (2 * w - x) = 2 * w - (2 * y - x) := by ring
    rw [h₁, h₂, h₃]
    by_cases hu : u = w
    · by_cases hv : v = 2 * w - y
      · simp [colours, ite_and, hu, hv, h₄]
      · simp [colours, ite_and, hu, hv]
    · simp [colours, ite_and, hu]
  zigzag := by simp [colours]
  zigzag' := by simp [colours]
  slide x a b c := by
    rw [colours_sum_cap, colours_cap_sum]
    simp only [colours]
    grind
  slide' x a b c := by
    rw [colours_sum_cap, colours_cap_sum]
    simp only [colours]
    grind

/-- A curl has the colourings of a vertical strand. -/
theorem same_colours_curl {X : Elementary} (hX : X ∈ [Elementary.crossPos, .crossNeg]) :
    (colours K).Same 1 [[.id, .max], [X, .id], [.id, .min]] [[.id]] := by
  have key (p : K → K → K → K → ℤ) (x a : K) :
      ∑ i, ∑ j, (colours K).cap i j * ∑ b, p x i a b * (colours K).cup b j = ∑ i, p x i a i := by
    simp only [colours_cap_sum]
    simp [colours]
  have hX : X = .crossPos ∨ X = .crossNeg := by simpa using hX
  rcases hX with rfl | rfl
  · refine Weights.same_curl (Or.inl ⟨rfl, rfl⟩) fun x a => ?_
    rw [key, Finset.sum_eq_single a (by simp +contextual [colours, eq_comm]) (by simp)]
    simp only [colours]
    grind
  · refine Weights.same_curl (Or.inr ⟨rfl, rfl⟩) fun x a => ?_
    rw [key, Finset.sum_eq_single x (by simp +contextual [colours]) (by simp)]
    simp only [colours]
    grind

end Diagram.Sliced
