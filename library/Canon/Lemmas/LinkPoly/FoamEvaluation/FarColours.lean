/-
Colourings of two far steps, exchanged.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.PolygonStepEuler
import Canon.Lemmas.LinkPoly.FoamEvaluation.ComplexPieces
import Canon.Lemmas.LinkPoly.FoamEvaluation.PigmentLegs

/-!
# Exchanging the colourings of two far steps

A colouring of a web is the same as the flows of its pigments between pairs of points.  Two steps
round cycles without common point add pigments to the flows at pairs that do not meet, so at each
point the web between the steps in the other order has the flows of one of the outer webs, and so
is coloured by them.

* `GlFoam.PlaneWeb.flowColour`: the pigments that flow between two points.
* `GlFoam.PlaneWeb.flowColour_ends`: they are those of the segment there.
* `GlFoam.PlaneWeb.exists_colouring_of_flows`: balanced flows are those of a colouring.
* `GlFoam.exists_exchanged_colouring`: the colouring between two far steps in the other order.
* `GlFoam.exchanged_colouring_unique`: it is determined by the first web and the step.
-/

namespace GlFoam

open Triangulation

variable {N : ℕ}

namespace PlaneWeb

variable (Δ : PlaneWeb) (γ : Fin Δ.numEdges → Finset (Fin N))

/-- The pigments that flow between two points, one way or the other. -/
noncomputable def flowColour (p q : ℝ × ℝ) : Finset (Fin N) :=
  Finset.univ.filter fun i => Δ.pigmentFlow γ i p q ≠ 0

/-- The pigments that flow along a segment are its own. -/
theorem flowColour_ends {e : Fin Δ.numEdges} {p q : ℝ × ℝ}
    (he : s(Δ.tail e, Δ.head e) = s(p, q)) : Δ.flowColour γ p q = γ e := by
  ext i
  rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp [flowColour, pigmentFlow_eq]
  · simp [flowColour, pigmentFlow_swap _ _ _ (Δ.tail e), pigmentFlow_eq]

/-- No pigment flows between points that no segment joins. -/
theorem flowColour_eq_empty {p q : ℝ × ℝ} (h : ∀ e, s(Δ.tail e, Δ.head e) ≠ s(p, q)) :
    Δ.flowColour γ p q = ∅ := by
  simp [flowColour, pigmentFlow_eq_zero _ _ _ h]

open Classical in
/-- The balance of a pigment at a point is the flow out of it. -/
theorem sum_pigmentFlow_out (i : Fin N) (p : ℝ × ℝ) {X : Finset (ℝ × ℝ)}
    (hX : ∀ e, Δ.tail e ∈ X ∧ Δ.head e ∈ X) :
    ∑ q ∈ X, Δ.pigmentFlow γ i p q = ∑ e, if i ∈ γ e then
      (if Δ.tail e = p then 1 else 0) - (if Δ.head e = p then (1 : ℤ) else 0) else 0 := by
  simp only [pigmentFlow, Finset.sum_sub_distrib, Finset.sum_filter]
  rw [Finset.sum_comm, Finset.sum_comm (s := X), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [ite_and, Finset.sum_ite_eq, hX e, if_true]
  by_cases hi : i ∈ γ e
  · by_cases ht : Δ.tail e = p
    · have hh : Δ.head e ≠ p := fun h => Δ.tail_ne_head e (ht.trans h.symm)
      simp [hi, ht, hh, Finset.sum_ite_eq, (hX e).2]
    · by_cases hh : Δ.head e = p <;> simp [hi, ht, hh]
  · simp [hi]

open Classical in
/-- **Colourings from flows.**  If at every pair of points the flows of a web with as many
pigments as the thicknesses agree with given ones that balance at every point, it is coloured. -/
theorem isColouring_of_flow (hcard : ∀ e, (γ e).card = Δ.thickness e)
    (h : ∀ p i, ∑ e, (if i ∈ γ e then
      (if Δ.tail e = p then 1 else 0) - (if Δ.head e = p then (1 : ℤ) else 0) else 0) = 0) :
    Δ.IsColouring γ := by
  refine Δ.isColouring_iff_sum.2 ⟨hcard, fun p i => ?_⟩
  rw [← neg_eq_zero, ← Finset.sum_neg_distrib]
  refine Eq.trans (Finset.sum_congr rfl fun e _ => ?_) (h p i)
  by_cases hi : i ∈ γ e <;> simp [hi]

open Classical in
/-- **Webs coloured by flows.**  Values between pairs of points that are of one sign at each pair,
change the sign with the direction, add up to the flow of a web and balance at every point are the
flows of a colouring of it. -/
theorem exists_colouring_of_flows {x : Fin N → ℝ × ℝ → ℝ × ℝ → ℤ}
    (hswap : ∀ i p q, x i q p = -x i p q)
    (hsign : ∀ p q, (∀ i, x i p q = 0 ∨ x i p q = 1) ∨ ∀ i, x i p q = 0 ∨ x i p q = -1)
    (hsum : ∀ p q, ∑ i, x i p q = Δ.netFlow p q) {X : Finset (ℝ × ℝ)}
    (hX : ∀ e, Δ.tail e ∈ X ∧ Δ.head e ∈ X) (hbal : ∀ i p, ∑ q ∈ X, x i p q = 0) :
    ∃ γ : Fin Δ.numEdges → Finset (Fin N), Δ.IsColouring γ ∧
      ∀ i p q, Δ.pigmentFlow γ i p q = x i p q := by
  let γ : Fin Δ.numEdges → Finset (Fin N) := fun e =>
    Finset.univ.filter fun i => x i (Δ.tail e) (Δ.head e) ≠ 0
  have hnet : ∀ e, Δ.netFlow (Δ.tail e) (Δ.head e) = Δ.thickness e := fun e => by
    have h₁ : Finset.univ.filter
        (fun d => Δ.tail d = Δ.tail e ∧ Δ.head d = Δ.head e) = {e} := by
      refine Finset.eq_singleton_iff_unique_mem.2 ⟨by simp, fun d hd => ?_⟩
      obtain ⟨ht, hh⟩ := (Finset.mem_filter.1 hd).2
      exact Δ.eq_of_ends (by rw [ht, hh])
    have h₂ : Finset.univ.filter
        (fun d => Δ.tail d = Δ.head e ∧ Δ.head d = Δ.tail e) = ∅ := by
      refine Finset.filter_eq_empty_iff.2 fun d _ ⟨ht, hh⟩ => ?_
      obtain rfl : d = e := Δ.eq_of_ends (by rw [ht, hh, Sym2.eq_swap])
      exact Δ.tail_ne_head d ht
    rw [netFlow, h₁, h₂, Finset.sum_singleton, Finset.sum_empty, sub_zero]
  have hpos : ∀ e i, x i (Δ.tail e) (Δ.head e) = if i ∈ γ e then 1 else 0 := by
    intro e i
    have hi : i ∈ γ e ↔ x i (Δ.tail e) (Δ.head e) ≠ 0 := by simp [γ]
    rcases hsign (Δ.tail e) (Δ.head e) with h | h
    · rcases h i with h | h <;> simp [hi, h]
    · exfalso
      have := hsum (Δ.tail e) (Δ.head e)
      have := hnet e
      have := Δ.thickness_pos e
      have hle : ∑ i, x i (Δ.tail e) (Δ.head e) ≤ 0 :=
        Finset.sum_nonpos fun i _ => by rcases h i with h | h <;> omega
      omega
  have hcard : ∀ e, (γ e).card = Δ.thickness e := fun e => by
    have := (hsum (Δ.tail e) (Δ.head e)).trans (hnet e)
    simp only [hpos] at this
    rw [Finset.sum_boole, Finset.filter_univ_mem] at this
    exact_mod_cast this
  have hflows : ∀ i p q, Δ.pigmentFlow γ i p q = x i p q := by
    intro i p q
    by_cases h : ∃ e, s(Δ.tail e, Δ.head e) = s(p, q)
    · obtain ⟨e, he⟩ := h
      rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [pigmentFlow_eq, hpos]
      · rw [pigmentFlow_swap, pigmentFlow_eq, hswap i (Δ.tail e), hpos]
    · simp only [not_exists] at h
      rw [pigmentFlow_eq_zero _ _ _ h]
      have hz : Δ.netFlow p q = 0 := by
        rw [netFlow, Finset.sum_eq_zero, Finset.sum_eq_zero, sub_zero] <;>
          intro e he <;> obtain ⟨ht, hh⟩ := (Finset.mem_filter.1 he).2 <;> refine absurd ?_ (h e)
        · rw [ht, hh, Sym2.eq_swap]
        · rw [ht, hh]
      have hs := hsum p q
      rw [hz] at hs
      rcases hsign p q with h | h
      · exact ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => by
          rcases h i with h | h <;> omega).1 hs i (Finset.mem_univ i)).symm
      · exact ((Finset.sum_eq_zero_iff_of_nonpos fun i _ => by
          rcases h i with h | h <;> omega).1 hs i (Finset.mem_univ i)).symm
  refine ⟨γ, Δ.isColouring_of_flow γ hcard fun p i => ?_, hflows⟩
  rw [← Δ.sum_pigmentFlow_out γ i p hX]
  simp only [hflows, hbal]

end PlaneWeb

section Exchange

variable {n k : ℕ} [NeZero n] [NeZero k] {Γ Γ₁ Γ₂ Γ' : PlaneWeb} {P : Fin n → ℝ × ℝ}
  {Q : Fin k → ℝ × ℝ}

omit [NeZero k] in
/-- Cycles without common point turn at no common pair, and not at the points of each other. -/
theorem polygonTurns_eq_zero_of_corner (hPQ : ∀ a b, P a ≠ Q b) (b : Fin k) (q : ℝ × ℝ) :
    polygonTurns P (Q b) q = 0 := by
  refine polygonTurns_eq_zero fun h => ?_
  obtain ⟨a, -, ha⟩ := Finset.mem_image.1 h
  rcases Sym2.eq_iff.1 ha with ⟨e, -⟩ | ⟨-, e⟩ <;> exact hPQ _ b e

/-- A cycle turns only between its own points. -/
theorem polygonTurns_eq_zero_of_not_corner {p : ℝ × ℝ} (hp : ∀ b, Q b ≠ p) (q : ℝ × ℝ) :
    polygonTurns Q p q = 0 := by
  refine polygonTurns_eq_zero fun h => ?_
  obtain ⟨a, -, ha⟩ := Finset.mem_image.1 h
  rcases Sym2.eq_iff.1 ha with ⟨e, -⟩ | ⟨-, e⟩ <;> exact hp _ e

variable {l : ℕ} {γ : Fin Γ.numEdges → Finset (Fin N)} {γ₁ : Fin Γ₁.numEdges → Finset (Fin N)}
  {γ' : Fin Γ'.numEdges → Finset (Fin N)} {S T : Finset (Fin N)}

/-- The flows of two steps, by the kind of the point they start from. -/
theorem flow_at_point (hPQ : ∀ a b, P a ≠ Q b) (s₁ : IsPigmentStep γ γ₁ S P)
    (s₂ : IsPigmentStep γ₁ γ' T Q) (i : Fin N) (p q : ℝ × ℝ) :
    ((∃ b, Q b = p) ∧ Γ₁.pigmentFlow γ₁ i p q = Γ.pigmentFlow γ i p q ∧
        Γ.pigmentFlow γ i p q + (if i ∈ T then polygonTurns Q p q else 0) =
          Γ'.pigmentFlow γ' i p q) ∨
      (∀ b, Q b ≠ p) ∧ Γ'.pigmentFlow γ' i p q = Γ₁.pigmentFlow γ₁ i p q ∧
        Γ.pigmentFlow γ i p q + (if i ∈ T then polygonTurns Q p q else 0) =
          Γ.pigmentFlow γ i p q := by
  by_cases h : ∃ b, Q b = p
  · obtain ⟨b, rfl⟩ := h
    have e₁ : Γ₁.pigmentFlow γ₁ i (Q b) q = Γ.pigmentFlow γ i (Q b) q := by
      rw [s₁, polygonTurns_eq_zero_of_corner hPQ, ite_self, add_zero]
    exact Or.inl ⟨⟨b, rfl⟩, e₁, by rw [s₂, e₁]⟩
  · simp only [not_exists] at h
    exact Or.inr ⟨h, by rw [s₂, polygonTurns_eq_zero_of_not_corner h, ite_self, add_zero],
      by rw [polygonTurns_eq_zero_of_not_corner h, ite_self, add_zero]⟩

open Classical in
/-- **The exchanged colouring.**  The web between two far steps in the other order is coloured by
the flows of the first web and the pigments that the second step adds. -/
theorem exists_exchanged_colouring (hPQ : ∀ a b, P a ≠ Q b) (hγ : Γ.IsColouring γ)
    (hγ' : Γ'.IsColouring γ') (hT : T.card = l)
    (hflow : ∀ p q, Γ₂.netFlow p q = Γ.netFlow p q + (l : ℤ) * polygonTurns Q p q)
    (s₁ : IsPigmentStep γ γ₁ S P) (s₂ : IsPigmentStep γ₁ γ' T Q) :
    ∃ γ₂ : Fin Γ₂.numEdges → Finset (Fin N), Γ₂.IsColouring γ₂ ∧ IsPigmentStep γ γ₂ T Q ∧
      IsPigmentStep γ₂ γ' S P := by
  let x : Fin N → ℝ × ℝ → ℝ × ℝ → ℤ := fun i p q =>
    Γ.pigmentFlow γ i p q + if i ∈ T then polygonTurns Q p q else 0
  have hsum : ∀ p q, ∑ i, x i p q = Γ₂.netFlow p q := fun p q => by
    simp only [x, Finset.sum_add_distrib, Γ.sum_pigmentFlow γ hγ.1, Finset.sum_ite_mem,
      Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, hT, hflow p q]
  have hside : ∀ p q, (∀ i, x i p q = Γ.pigmentFlow γ i p q) ∨
      ∀ i, x i p q = Γ'.pigmentFlow γ' i p q := fun p q => by
    by_cases hb : ∀ b, Q b ≠ p
    · exact Or.inl fun i => by
        simp only [x, polygonTurns_eq_zero_of_not_corner hb, ite_self, add_zero]
    · refine Or.inr fun i => ?_
      rcases flow_at_point hPQ s₁ s₂ i p q with ⟨-, -, e⟩ | ⟨hb', -⟩
      · exact e
      · exact absurd hb' hb
  have hsign : ∀ p q, (∀ i, x i p q = 0 ∨ x i p q = 1) ∨ ∀ i, x i p q = 0 ∨ x i p q = -1 := by
    intro p q
    rcases hside p q with h | h <;> simp only [h]
    exacts [Γ.pigmentFlow_sign γ p q, Γ'.pigmentFlow_sign γ' p q]
  set X := (Γ.points ∪ Γ₂.points) ∪ Γ'.points
  have mem : ∀ (Δ : PlaneWeb), Δ.points ⊆ X → ∀ e, Δ.tail e ∈ X ∧ Δ.head e ∈ X :=
    fun Δ hΔ e => ⟨hΔ (by simp [PlaneWeb.points]), hΔ (by simp [PlaneWeb.points])⟩
  obtain ⟨γ₂, hγ₂, hflows⟩ := Γ₂.exists_colouring_of_flows (x := x) (fun i p q => by
      have ht : polygonTurns Q q p = -polygonTurns Q p q := by
        simp only [polygonTurns, ← Finset.sum_neg_distrib, neg_sub]
      simp only [x, Γ.pigmentFlow_swap γ i p q, ht]
      by_cases hi : i ∈ T <;> simp [hi]; exact add_comm _ _) hsign hsum
    (mem Γ₂ (fun a ha => by simp [X, ha])) fun i p => by
      by_cases hb : ∀ b, Q b ≠ p
      · simp only [x, polygonTurns_eq_zero_of_not_corner hb, ite_self, add_zero]
        rw [Γ.sum_pigmentFlow_out γ i p (mem Γ (fun a ha => by simp [X, ha]))]
        exact hγ.sum_out_sub_in p i
      · have e : ∀ q, x i p q = Γ'.pigmentFlow γ' i p q := fun q => by
          rcases flow_at_point hPQ s₁ s₂ i p q with ⟨-, -, e⟩ | ⟨hb', -⟩
          · exact e
          · exact absurd hb' hb
        simp only [e]
        rw [Γ'.sum_pigmentFlow_out γ' i p (mem Γ' (fun a ha => by simp [X, ha]))]
        exact hγ'.sum_out_sub_in p i
  refine ⟨γ₂, hγ₂, hflows, fun i p q => ?_⟩
  rw [hflows, s₂, s₁]
  simp only [x]
  exact add_right_comm _ _ _

/-- The exchanged colouring is determined by the first web and the step. -/
theorem exchanged_colouring_unique {γ₂ γ₃ : Fin Γ₂.numEdges → Finset (Fin N)}
    (h : IsPigmentStep γ γ₂ T Q) (h' : IsPigmentStep γ γ₃ T Q) : γ₂ = γ₃ := by
  funext e
  rw [← Γ₂.flowColour_ends γ₂ (e := e) rfl, ← Γ₂.flowColour_ends γ₃ (e := e) rfl]
  exact Finset.filter_congr fun i _ => by rw [h, h']

end Exchange

end GlFoam
