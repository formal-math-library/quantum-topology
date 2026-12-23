/-
Level links on horizontal lines, and level links of maps which agree on a level.
-/
import Canon.Lemmas.Knot.Concordance.LevelLink

/-!
# Horizontal level links

A level link of a map of the parameter plane at a height `c` depends on the map only through its
height and its values on the level `c`.  If the height of a slab map is the second coordinate
of the plane, its levels are the horizontal lines, and the horizontal line at a height of the
set of heights, run in the direction of the first coordinate, lifts a level link.

## Main results

* `Knot.IsLevelLink.congr`: a level link of a map is a level link of every map with the same
  height which agrees with it on the level.
* `Knot.IsSlabMap.exists_isLevelLink_of_snd`: the horizontal level link of a slab map whose
  height is the second coordinate.
-/

open Set Filter Topology
open scoped ContDiff Manifold

noncomputable section

namespace Knot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A level link depends on the map only through its height and its values on the level: a
level link of `F` at the height `c` is a level link of every map `F'` with the same height which
agrees with `F` on the level `c`. -/
theorem IsLevelLink.congr {F F' : ℝ × ℝ → E × ℝ} {c : ℝ} {n : ℕ} {L : Link 𝓘(ℝ, E) E n}
    {γ : Fin n → ℝ → ℝ × ℝ} (h : IsLevelLink F c L γ) (h2 : ∀ p, (F' p).2 = (F p).2)
    (h1 : ∀ p, (F p).2 = c → (F' p).1 = (F p).1) : IsLevelLink F' c L γ := by
  have hfun : (fun p => (F' p).2) = fun p => (F p).2 := funext h2
  refine ⟨h.contDiff, fun i s => ?_, fun p hp => h.surj p (by rw [← h2]; exact hp),
    fun i s => ?_⟩
  · have h3 := h.apply i s
    refine Prod.ext ?_ ?_
    · rw [h1 _ (by rw [h3]), h3]
    · rw [h2, h3]
  · rw [hfun]
    exact h.direction i s

/-- **The horizontal level link.**  For a slab map whose height is the second coordinate, the
horizontal line at a height `c` of its set of heights, run in the direction of the first
coordinate, lifts a level link at the height `c`: the knot `θ ↦ (F (θ, c)).1`. -/
theorem IsSlabMap.exists_isLevelLink_of_snd {F : ℝ × ℝ → E × ℝ} {S : Set ℝ} (hF : IsSlabMap F S)
    {c : ℝ} (hc : c ∈ S) (hsnd : ∀ p, (F p).2 = p.2) :
    ∃ K : Link 𝓘(ℝ, E) E 1, (∀ θ, K 0 θ = (F (θ, c)).1) ∧
      IsLevelLink F c K fun _ θ => (θ, c) := by
  have hfun : (fun p => (F p).2) = Prod.snd := funext hsnd
  have hline : ∀ θ : ℝ, HasDerivAt (fun s : ℝ => (s, c)) ((1 : ℝ), (0 : ℝ)) θ := fun θ =>
    (hasDerivAt_id θ).prodMk (hasDerivAt_const θ c)
  have hsmooth : ContDiff ℝ ∞ fun θ : ℝ => (F (θ, c)).1 :=
    contDiff_fst.comp (hF.contDiff.comp (contDiff_id.prodMk contDiff_const))
  have hper : Function.Periodic (fun θ : ℝ => (F (θ, c)).1) (2 * Real.pi) := by
    intro θ
    have h1 := hF.apply_add_deck (θ, c) 1
    have e : ((θ, c) : ℝ × ℝ) + deck 1 = (θ + 2 * Real.pi, c) := by
      ext <;> simp [deck]
    rw [e] at h1
    show (F (θ + 2 * Real.pi, c)).1 = (F (θ, c)).1
    rw [h1]
  have hderiv : ∀ θ : ℝ, deriv (fun θ : ℝ => (F (θ, c)).1) θ ≠ 0 := by
    intro θ
    refine hF.deriv_fst_ne_zero (c := fun s : ℝ => (s, c)) (hline θ) ?_ ?_ fun s => ?_
    · intro h0
      have := congrArg Prod.fst h0
      simp at this
    · rw [hsnd]
      exact hc
    · rw [hsnd, hsnd]
  have hinj : ∀ (i j : Fin 1) (s t : ℝ), (F (s, c)).1 = (F (t, c)).1 →
      i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
    intro i j s t h
    refine ⟨Subsingleton.elim i j, ?_⟩
    have hFeq : F (s, c) = F (t, c) := Prod.ext h (by rw [hsnd, hsnd])
    obtain ⟨k, hk⟩ := hF.exists_eq_add_deck (by rw [hsnd]; exact hc) hFeq
    refine ⟨k, ?_⟩
    have h1 := congrArg Prod.fst hk
    simp only [Prod.fst_add, deck_fst] at h1
    linarith
  refine ⟨Link.ofContDiff (fun _ θ => (F (θ, c)).1) (fun _ => hsmooth) (fun _ => hper)
    (fun _ => hderiv) hinj, fun θ => rfl, fun _ => contDiff_id.prodMk contDiff_const,
    fun i s => Prod.ext rfl (hsnd _), fun p hp => ?_, fun i s => ⟨1, one_pos, ?_⟩⟩
  · rw [hsnd] at hp
    refine ⟨0, p.1, 0, ?_⟩
    rw [deck_zero, add_zero]
    exact Prod.ext rfl hp
  · rw [one_smul, (hline s).deriv, hfun]
    simp [hamiltonian, _root_.fderiv_snd]

end Knot
