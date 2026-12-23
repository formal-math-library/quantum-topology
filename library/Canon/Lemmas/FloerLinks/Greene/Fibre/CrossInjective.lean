/-
Immersions of the plane that are periodic and injective on the lines through the lattice.
-/
import Canon.Lemmas.FloerLinks.Greene.Fibre.Push
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# A periodic map near the lines through the lattice

A periodic map of the plane which is an immersion at the lines `u ∈ 2πℤ`, `v ∈ 2πℤ` and injective
on them modulo the lattice is an immersion, injective modulo the lattice, on a neighbourhood of
these lines: the torus is compact and an immersion is locally injective.

## Main results

* `FloerLinks.Greene.Fibre.exists_crossNhd_subset`: a periodic neighbourhood of the lines
  contains a standard one.
* `FloerLinks.Greene.Fibre.exists_crossNhd_injOn`: the injectivity.
-/

open Set Function Filter
open scoped ContDiff Topology Real

noncomputable section

namespace FloerLinks.Greene.Fibre

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The lines through the lattice. -/
def axes : Set (ℝ × ℝ) :=
  {p | Real.cos p.1 = 1 ∨ Real.cos p.2 = 1}

/-- Translations by lattice vectors add. -/
theorem latticeShift_latticeShift (m n m' n' : ℤ) (p : ℝ × ℝ) :
    latticeShift m n (latticeShift m' n' p) = latticeShift (m + m') (n + n') p := by
  simp only [latticeShift, Int.cast_add, Prod.mk.injEq]
  constructor <;> ring

/-- The translation by the zero vector is the identity. -/
theorem latticeShift_zero (p : ℝ × ℝ) : latticeShift 0 0 p = p := by
  simp [latticeShift]

/-- The translation by a lattice vector as a sum. -/
theorem latticeShift_eq_add (m n : ℤ) (p : ℝ × ℝ) :
    latticeShift m n p = p + ((m : ℝ) * (2 * π), (n : ℝ) * (2 * π)) := rfl

/-- Translations by lattice vectors are continuous. -/
theorem continuous_latticeShift (m n : ℤ) : Continuous (latticeShift m n) := by
  unfold latticeShift
  fun_prop

/-- The standard neighbourhoods of the lines are periodic. -/
theorem latticeShift_mem_crossNhd {ε : ℝ} (m n : ℤ) {p : ℝ × ℝ} :
    latticeShift m n p ∈ crossNhd ε ↔ p ∈ crossNhd ε := by
  simp [crossNhd, latticeShift, Real.cos_add_int_mul_two_pi]

/-- The standard neighbourhoods grow with their width. -/
theorem crossNhd_mono {ε ε' : ℝ} (h : ε ≤ ε') : crossNhd ε ⊆ crossNhd ε' := fun _ hp =>
  hp.imp (fun hq => hq.trans_le h) fun hq => hq.trans_le h

/-- A point of the lines is a lattice translate of a point of an axis. -/
theorem mem_axes_exists {p : ℝ × ℝ} (hp : p ∈ axes) :
    ∃ (m n : ℤ) (t : ℝ), p = latticeShift m n (t, 0) ∨ p = latticeShift m n (0, t) := by
  rcases hp with h | h <;> obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff _).1 h
  · exact ⟨k, 0, p.2, Or.inr (by simp [latticeShift, hk])⟩
  · exact ⟨0, k, p.1, Or.inl (by simp [latticeShift, hk])⟩

/-- Each point has a lattice translate in the square `[-π, π]²`. -/
theorem exists_shift_mem_square (p : ℝ × ℝ) :
    ∃ m n : ℤ, latticeShift m n p ∈ Icc (-π, -π) (π, π) := by
  have key : ∀ u : ℝ, ∃ m : ℤ, u + m * (2 * π) ∈ Icc (-π) π := fun u => by
    refine ⟨-round (u / (2 * π)), ?_⟩
    have h := abs_sub_round (u / (2 * π))
    have e : u + ((-round (u / (2 * π)) : ℤ) : ℝ) * (2 * π) =
        (u / (2 * π) - round (u / (2 * π))) * (2 * π) := by
      rw [sub_mul, div_mul_cancel₀ _ Real.two_pi_pos.ne']
      push_cast
      ring
    rw [e, mem_Icc, ← abs_le, abs_mul, abs_of_pos Real.two_pi_pos]
    nlinarith [Real.pi_pos]
  obtain ⟨m, hm⟩ := key p.1
  obtain ⟨n, hn⟩ := key p.2
  exact ⟨m, n, ⟨hm.1, hn.1⟩, ⟨hm.2, hn.2⟩⟩

/-- A periodic neighbourhood of the lines contains a standard one. -/
theorem exists_crossNhd_subset {W : Set (ℝ × ℝ)} (hW : IsOpen W) (ha : axes ⊆ W)
    (hl : ∀ m n p, p ∈ W → latticeShift m n p ∈ W) : ∃ ε : ℝ, 0 < ε ∧ crossNhd ε ⊆ W := by
  rcases (Icc (-π, -π) (π, π) \ W : Set (ℝ × ℝ)).eq_empty_or_nonempty with he | hne
  · refine ⟨1, one_pos, fun p _ => ?_⟩
    obtain ⟨m, n, hmn⟩ := exists_shift_mem_square p
    have h := hl (-m) (-n) _ (by_contra fun h => eq_empty_iff_forall_notMem.1 he _ ⟨hmn, h⟩)
    rwa [latticeShift_latticeShift, neg_add_cancel, neg_add_cancel, latticeShift_zero] at h
  obtain ⟨q, hq, hmin⟩ := (isCompact_Icc.diff hW).exists_isMinOn hne
    (f := fun p : ℝ × ℝ => min (1 - Real.cos p.1) (1 - Real.cos p.2)) (by fun_prop)
  refine ⟨min (1 - Real.cos q.1) (1 - Real.cos q.2), lt_min ?_ ?_, fun p hp => ?_⟩
  · exact sub_pos.2 (lt_of_le_of_ne (Real.cos_le_one _) fun h => hq.2 (ha (Or.inl h)))
  · exact sub_pos.2 (lt_of_le_of_ne (Real.cos_le_one _) fun h => hq.2 (ha (Or.inr h)))
  obtain ⟨m, n, hmn⟩ := exists_shift_mem_square p
  by_contra hpW
  have hs : latticeShift m n p ∉ W := fun h => hpW (by
    simpa [latticeShift_latticeShift, latticeShift_zero] using hl (-m) (-n) _ h)
  have hle := hmin (show latticeShift m n p ∈ Icc (-π, -π) (π, π) \ W from ⟨hmn, hs⟩)
  have hp' : min (1 - Real.cos p.1) (1 - Real.cos p.2) <
      min (1 - Real.cos q.1) (1 - Real.cos q.2) := min_lt_iff.2 hp
  simp only [mem_ofPred_eq, latticeShift, Real.cos_add_int_mul_two_pi] at hle
  exact hp'.not_ge hle

/-- The derivative of a periodic map is periodic. -/
theorem fderiv_latticeShift {f : ℝ × ℝ → E} (hf : ∀ m n p, f (latticeShift m n p) = f p)
    (m n : ℤ) (p : ℝ × ℝ) : fderiv ℝ f (latticeShift m n p) = fderiv ℝ f p := by
  have he : (fun x => f (x + ((m : ℝ) * (2 * π), (n : ℝ) * (2 * π)))) = f :=
    funext fun x => hf m n x
  rw [latticeShift_eq_add, ← fderiv_comp_add_right, he]

/-- A strict immersion is locally injective. -/
theorem exists_mem_nhds_injOn {f : ℝ × ℝ → E} {f' : ℝ × ℝ →L[ℝ] E} {p : ℝ × ℝ}
    (hf : HasStrictFDerivAt f f' p) (hinj : Injective f') [FiniteDimensional ℝ E] :
    ∃ U ∈ 𝓝 p, InjOn f U := by
  obtain ⟨L, hL⟩ :=
    (f' : ℝ × ℝ →ₗ[ℝ] E).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hinj)
  have hg : HasStrictFDerivAt (fun x => LinearMap.toContinuousLinearMap L (f x))
      ((ContinuousLinearEquiv.refl ℝ (ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ)) p := by
    refine ((LinearMap.toContinuousLinearMap L).hasStrictFDerivAt.comp p hf).congr_fderiv ?_
    exact ContinuousLinearMap.coe_injective hL
  refine ⟨_, (hg.toOpenPartialHomeomorph _).open_source.mem_nhds
    hg.mem_toOpenPartialHomeomorph_source, fun x hx y hy h => ?_⟩
  exact (hg.toOpenPartialHomeomorph _).injOn hx hy
    (congrArg (LinearMap.toContinuousLinearMap L) h)

/-- A periodic immersion near the lines through the lattice, injective on them modulo the lattice,
is so on a neighbourhood of them. -/
theorem exists_crossNhd_injOn [FiniteDimensional ℝ E] {f : ℝ × ℝ → E} {W : Set (ℝ × ℝ)}
    (hW : IsOpen W) (ha : axes ⊆ W) (hl : ∀ m n p, p ∈ W → latticeShift m n p ∈ W)
    (hf : ContDiffOn ℝ ∞ f W) (hp : ∀ m n p, f (latticeShift m n p) = f p)
    (hd : ∀ p ∈ axes, Injective (fderiv ℝ f p))
    (hi : ∀ p ∈ axes, ∀ q ∈ axes, f p = f q → ∃ m n, p = latticeShift m n q) :
    ∃ ε : ℝ, 0 < ε ∧ crossNhd ε ⊆ W ∧ (∀ p ∈ crossNhd ε, Injective (fderiv ℝ f p)) ∧
      ∀ p ∈ crossNhd ε, ∀ q ∈ crossNhd ε, f p = f q → ∃ m n, p = latticeShift m n q := by
  have hW' : IsOpen (W ∩ fderiv ℝ f ⁻¹' {L | Injective L}) :=
    (hf.continuousOn_fderiv_of_isOpen hW (by simp)).isOpen_inter_preimage hW
      ContinuousLinearMap.isOpen_injective
  obtain ⟨ε, hε, hsub⟩ := exists_crossNhd_subset hW' (fun p h => ⟨ha h, hd p h⟩) fun m n p h =>
    ⟨hl m n p h.1, by rw [mem_preimage, fderiv_latticeShift hp]; exact h.2⟩
  suffices ∃ ε' : ℝ, 0 < ε' ∧ ∀ p ∈ crossNhd ε', ∀ q ∈ crossNhd ε', f p = f q →
      ∃ m n, p = latticeShift m n q by
    obtain ⟨ε', hε', h⟩ := this
    have h1 : crossNhd (min ε ε') ⊆ crossNhd ε := crossNhd_mono (min_le_left _ _)
    have h2 : crossNhd (min ε ε') ⊆ crossNhd ε' := crossNhd_mono (min_le_right _ _)
    exact ⟨min ε ε', lt_min hε hε', fun p hp => (hsub (h1 hp)).1, fun p hp => (hsub (h1 hp)).2,
      fun p hp q hq => h p (h2 hp) q (h2 hq)⟩
  by_contra hno
  have hno' : ∀ k : ℕ, ∃ x : (ℝ × ℝ) × (ℝ × ℝ), x ∈ Icc (-π, -π) (π, π) ×ˢ Icc (-π, -π) (π, π) ∧
      x.1 ∈ crossNhd (1 / ((k : ℝ) + 1)) ∧ x.2 ∈ crossNhd (1 / ((k : ℝ) + 1)) ∧
        f x.1 = f x.2 ∧ ∀ m n, x.1 ≠ latticeShift m n x.2 := by
    intro k
    push Not at hno
    obtain ⟨p, hpm, q, hqm, hpq, hne⟩ := hno (1 / ((k : ℝ) + 1)) (by positivity)
    obtain ⟨a, b, hab⟩ := exists_shift_mem_square p
    obtain ⟨c, d, hcd⟩ := exists_shift_mem_square q
    refine ⟨(latticeShift a b p, latticeShift c d q), ⟨hab, hcd⟩,
      (latticeShift_mem_crossNhd a b).2 hpm, (latticeShift_mem_crossNhd c d).2 hqm,
      by rw [hp, hp, hpq], fun m n h => hne (-a + (m + c)) (-b + (n + d)) ?_⟩
    have h' := congrArg (latticeShift (-a) (-b)) h
    simpa [latticeShift_latticeShift, latticeShift_zero] using h'
  choose x hxs hx1 hx2 hxf hxn using hno'
  obtain ⟨⟨p, q⟩, -, φ, hφ, hlim⟩ := (isCompact_Icc.prod isCompact_Icc).tendsto_subseq hxs
  have htend : Tendsto (fun j => 1 / ((φ j : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  have haxes : ∀ (y : ℕ → ℝ × ℝ) (z : ℝ × ℝ), (∀ j, y j ∈ crossNhd (1 / ((φ j : ℝ) + 1))) →
      Tendsto y atTop (𝓝 z) → z ∈ axes := by
    intro y z hy hz
    have h1 : min (1 - Real.cos z.1) (1 - Real.cos z.2) ≤ 0 := by
      refine le_of_tendsto_of_tendsto' ((Continuous.tendsto (f := fun r : ℝ × ℝ =>
        min (1 - Real.cos r.1) (1 - Real.cos r.2)) (by fun_prop) z).comp hz) htend fun j => ?_
      exact (min_lt_iff.2 (hy j)).le
    rcases min_le_iff.1 h1 with h | h
    · exact Or.inl (le_antisymm (Real.cos_le_one _) (by linarith))
    · exact Or.inr (le_antisymm (Real.cos_le_one _) (by linarith))
  have hl1 : Tendsto (fun j => (x (φ j)).1) atTop (𝓝 p) := hlim.fst_nhds
  have hl2 : Tendsto (fun j => (x (φ j)).2) atTop (𝓝 q) := hlim.snd_nhds
  have hpa := haxes _ _ (fun j => hx1 (φ j)) hl1
  have hqa := haxes _ _ (fun j => hx2 (φ j)) hl2
  have hf' : ∀ z ∈ axes, ContinuousAt f z := fun z hz =>
    (hf.continuousOn.continuousAt (hW.mem_nhds (ha hz)))
  have heq : f p = f q := by
    refine tendsto_nhds_unique ((hf' p hpa).tendsto.comp hl1) ?_
    exact ((hf' q hqa).tendsto.comp hl2).congr fun j => (hxf (φ j)).symm
  obtain ⟨m, n, hmn⟩ := hi p hpa q hqa heq
  obtain ⟨U, hU, hinj⟩ := exists_mem_nhds_injOn
    ((hf.contDiffAt (hW.mem_nhds (ha hpa))).hasStrictFDerivAt (by simp)) (hd p hpa)
  have hshift : Tendsto (fun j => latticeShift m n (x (φ j)).2) atTop (𝓝 p) := by
    rw [hmn]
    exact ((continuous_latticeShift m n).tendsto q).comp hl2
  obtain ⟨j, hj1, hj2⟩ := ((hl1.eventually_mem hU).and (hshift.eventually_mem hU)).exists
  exact hxn (φ j) m n (hinj hj1 hj2 (by rw [hp]; exact hxf (φ j)))

end FloerLinks.Greene.Fibre

end
