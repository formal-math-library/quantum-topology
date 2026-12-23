/-
Rectangles turned over so that a parametrisation respects the directions of the framed points.
-/
import Canon.Lemmas.Skein.Relative.EitherWayModule

/-!
# Turning the rectangles of a relative framed link

The rectangles of a relative framed link may run through the intervals in which they end in either
direction.  If one parametrisation of a link respects given directions of the intervals
(`Skein.IsRelLinkParam`), then every other one does so after some of its rectangles have been turned
over, `(s, t) ↦ (s, -t)`: the parity of the half twists of a rectangle is determined by the link.
In a family of links the same rectangles are turned at all times.

## Main results

* `FurtherNotions.TransverseEnds.exists_turn_isRelLinkParam`: the statement for one link.
* `FurtherNotions.TransverseEnds.exists_turn_forall_isRelLinkParam`: the statement for a family of
  links that starts at a link respecting the directions.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.TransverseEnds

open Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [T2Space W] [IsManifold I ∞ W] {N : Set W} {k n m n' m' : ℕ} {ξ : Fin k → ℝ → W}
  {b' : Fin n' → ℝ × ℝ → W} {a' : Fin m' → ℝ × ℝ → W}

/-- **Turning the rectangles of a link.**  If a relative framed link respects the directions of the
framed points, then every parametrisation of it, by rectangles that run through the framed points in
either direction, respects them after some of the rectangles have been turned over. -/
theorem exists_turn_isRelLinkParam (hξ : IsFramedPoints I N ξ) {b : Fin n → ℝ × ℝ → W}
    {a : Fin m → ℝ × ℝ → W} {δ : Fin k → ℝ} (hδ : ∀ i, |δ i| = 1)
    (h : IsRelLinkParam I N (fun i t => ξ i (δ i * t)) b a) (h' : IsRelLinkParam I N ξ b' a')
    (hL : bandSet b ∪ arcSet a = bandSet b' ∪ arcSet a') :
    ∃ σ : Fin m → ℝ, (∀ j, |σ j| = 1) ∧
      IsRelLinkParam I N ξ b fun j p => a j (p.1, σ j * p.2) := by
  choose i i' hi using h.2.2.2.2.2.2.2.1
  have hpar : ∀ j, δ (i j) * δ (i' j) = 1 := fun j => by
    have h1 := IsRelLinkParam.mul_eq_mul_of_union_eq hξ hδ (δ' := fun _ => 1) (by simp) h
      (by simpa using h') hL (hi j)
    simpa using h1
  have hsq : ∀ l, δ l * δ l = 1 := fun l => mul_self_eq_one_of_abs_eq_one (hδ l)
  obtain ⟨δ', -, h1, h2, h3, h4, h5, h6, h7, -, h9⟩ :=
    h.exists_turn hδ (σ := fun j => δ (i j)) fun j => hδ _
  refine ⟨fun j => δ (i j), fun j => hδ _, h1, h2, h3, h4, h5, h6, h7, fun j =>
    ⟨i j, i' j, fun t ht => ?_⟩, fun l => by simpa using h9 l⟩
  have ht' : δ (i j) * t ∈ Icc (-1 : ℝ) 1 :=
    abs_le.1 (by rw [abs_mul, hδ, one_mul]; exact abs_le.2 ht)
  have h8 := hi j _ ht'
  refine ⟨h8.1.trans (congrArg _ ?_), h8.2.trans (congrArg _ ?_)⟩
  · linear_combination -t * hsq (i j)
  · linear_combination t * hpar j

/-- A system of bands which respects the directions of the framed points determines them. -/
theorem eq_one_of_isRelLinkParam (hξ : IsFramedPoints I N ξ) {b : Fin n → ℝ × ℝ → W}
    {a : Fin m → ℝ × ℝ → W} {δ : Fin k → ℝ} (hδ : ∀ i, |δ i| = 1)
    (h : IsRelLinkParam I N (fun i t => ξ i (δ i * t)) b a) (h' : IsRelLinkParam I N ξ b a)
    (i : Fin k) : δ i = 1 := by
  have hz : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have ho : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
  have hm : ∀ l, ∀ t ∈ Icc (-1 : ℝ) 1, δ l * t ∈ Icc (-1 : ℝ) 1 := fun l t ht =>
    abs_le.1 (by rw [abs_mul, hδ, one_mul]; exact abs_le.2 ht)
  have hn : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
  obtain ⟨j, hj⟩ := h'.2.2.2.2.2.2.2.2 i
  obtain ⟨l, l', hl⟩ := h.2.2.2.2.2.2.2.1 j
  obtain ⟨r, r', hr⟩ := h'.2.2.2.2.2.2.2.1 j
  rcases hj with hj | hj
  · obtain rfl : r = i := (hξ.2.2.1 r i 0 hz 0 hz (by rw [← hj, (hr 0 hz).1, neg_zero])).1
    obtain ⟨rfl, h1⟩ := hξ.2.2.1 l r _ (hm l _ hn) _ hn ((hl 1 ho).1.symm.trans (hr 1 ho).1)
    linarith
  · obtain rfl : r' = i := (hξ.2.2.1 r' i 0 hz 0 hz (by rw [← hj, (hr 0 hz).2])).1
    obtain ⟨rfl, h1⟩ := hξ.2.2.1 l' r' _ (hm l' _ ho) _ ho ((hl 1 ho).2.symm.trans (hr 1 ho).2)
    linarith

/-- **Turning the rectangles of a family of links.**  If a family of relative framed links, whose
rectangles run through the framed points in either direction, starts at a link that respects the
directions of the framed points, then all its members respect them after the same rectangles have
been turned over. -/
theorem exists_turn_forall_isRelLinkParam (hξ : IsFramedPoints I N ξ)
    {b : ℝ → Fin n → ℝ × ℝ → W} {a : ℝ → Fin m → ℝ × ℝ → W}
    (ha : ∀ j, ∀ p ∈ bandRect, ContinuousOn (fun u => a u j p) (Icc 0 1))
    (h : ∀ u ∈ Icc (0 : ℝ) 1, ∃ δ : Fin k → ℝ, (∀ i, |δ i| = 1) ∧
      IsRelLinkParam I N (fun i t => ξ i (δ i * t)) (b u) (a u))
    (h' : IsRelLinkParam I N ξ b' a')
    (hL : bandSet (b 0) ∪ arcSet (a 0) = bandSet b' ∪ arcSet a') :
    ∃ σ : Fin m → ℝ, (∀ j, |σ j| = 1) ∧
      ∀ u ∈ Icc (0 : ℝ) 1, IsRelLinkParam I N ξ (b u) fun j p => a u j (p.1, σ j * p.2) := by
  have h00 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  obtain ⟨δ₀, hδ₀, h0⟩ := h 0 h00
  obtain ⟨σ, hσ, h1⟩ := exists_turn_isRelLinkParam hξ hδ₀ h0 h' hL
  obtain ⟨δ, hδ, h2⟩ := exists_sign_forall_isRelLinkParam hξ
    (a := fun u j p => a u j (p.1, σ j * p.2)) (fun j p hp => ha j _ ⟨hp.1, abs_le.1 (by
      rw [abs_mul, hσ, one_mul]; exact abs_le.2 hp.2)⟩) fun u hu => by
        obtain ⟨δ', hδ', h3⟩ := h u hu
        exact h3.exists_turn hδ' hσ
  refine ⟨σ, hσ, fun u hu => ?_⟩
  have h3 := eq_one_of_isRelLinkParam hξ hδ (h2 0 h00) h1
  simpa [h3] using h2 u hu

end FurtherNotions.TransverseEnds
