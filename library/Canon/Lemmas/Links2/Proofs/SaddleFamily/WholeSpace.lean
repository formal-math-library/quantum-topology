/-
Families of saddle functions on whole spaces.
-/
import Canon.Published2.SaddleFamily
import Canon.TangleGeneral.Higher.Proofs.Morse.Squeeze.Saddle
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Families of saddle functions on whole spaces

The proofs on the squeezing of Morse slots use families of functions `F(s, p, q)` of `j` real rows
`p` and a vector `q` of a normed space, with a moving centre `(a, b)`. These functions need not be
saddle functions, because they are concave in `p` on the row `q = b` only. On the other hand they
are strictly convex in `q`, and the centre is the only maximum of its row. This file says how these
families and the official ones determine each other.

## Main results

* `Published2.Links.SaddleFamily.isSaddleFamily_iff`: a continuous family is one of the proofs when
  the functions `F(s, p, b) + F(s, a, q)` are an official family and the two strict conditions hold.
* `Published2.Links.SaddleFamily.isSaddleFamily_and_concaveOn_iff`: a family of the proofs that is
  concave on every row is an official family for which the two strict conditions hold.
* `Published2.Links.SaddleFamily.exists_isSaddleFamily_not_official`,
  `Published2.Links.SaddleFamily.exists_official_not_isSaddleFamily`: neither of the two notions
  contains the other.
-/

open Set

namespace Published2.Links.SaddleFamily

variable {P : Type*} [TopologicalSpace P] {j : ℕ} {Y : Type*} [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] {F : P × (Fin j → ℝ) × Y → ℝ} {c : P → (Fin j → ℝ) × Y}

/-- For real-valued functions on whole spaces, an official family is a continuous family of
functions that are concave in the first and convex in the second variable, with a saddle point that
moves continuously. -/
theorem isSaddleFamily_coe_iff :
    Published2.SaddleFamily.IsSaddleFamily univ univ (fun s p q => (F (s, p, q) : EReal)) c ↔
      Continuous F ∧ Continuous c ∧ (∀ s q, ConcaveOn ℝ univ fun p => F (s, p, q)) ∧
        (∀ s p, ConvexOn ℝ univ fun q => F (s, p, q)) ∧
        ∀ s p q, F (s, p, (c s).2) ≤ F (s, (c s).1, q) := by
  simp only [concaveOn_iff_convex_hypograph, convexOn_iff_convex_epigraph]
  refine ⟨fun h => ⟨?_, h.continuous, fun s q => ?_, fun s p => ?_, fun s p q => ?_⟩,
    fun ⟨hF, hc, h₁, h₂, h₃⟩ => ⟨fun s => ⟨convex_univ, convex_univ, fun q _ => ?_, fun p _ => ?_⟩,
      (continuous_coe_real_ereal.comp hF).continuousOn, fun _ => ⟨trivial, trivial⟩,
      fun s q _ p _ => EReal.coe_le_coe_iff.2 (h₃ s p q), hc⟩⟩
  · simpa [univ_prod_univ, continuousOn_univ, EReal.continuous_coe_iff] using h.continuousOn
  · simpa using (h.isSaddleFunctionOn s).convex_hypograph q trivial
  · simpa using (h.isSaddleFunctionOn s).convex_epigraph p trivial
  · simpa using h.isSaddlePointOn s q trivial p trivial
  · simpa using h₁ s q
  · simpa using h₂ s p

/-- **The families of the proofs that are concave on every row are the official families that are
strictly convex and have strict maxima.** -/
theorem isSaddleFamily_and_concaveOn_iff :
    (TangleGeneral.Higher.IsSaddleFamily F c ∧ ∀ s q, ConcaveOn ℝ univ fun p => F (s, p, q)) ↔
      Published2.SaddleFamily.IsSaddleFamily univ univ (fun s p q => (F (s, p, q) : EReal)) c ∧
        (∀ s p, StrictConvexOn ℝ univ fun q => F (s, p, q)) ∧
        ∀ s p, p ≠ (c s).1 → F (s, p, (c s).2) < F (s, c s) := by
  rw [isSaddleFamily_coe_iff]
  refine ⟨fun ⟨h, h'⟩ => ⟨⟨h.continuous, h.continuous_centre, h', fun s p =>
    (h.strictConvex s p).convexOn, fun s p q => ?_⟩, h.strictConvex, h.lt_centre⟩,
    fun ⟨⟨hF, hc, h₁, _, h₃⟩, h, h'⟩ => ⟨⟨hF, hc, h, fun s => h₁ s _, fun s q => h₃ s _ q, h'⟩, h₁⟩⟩
  rcases eq_or_ne p (c s).1 with rfl | hp
  · exact h.centre_min s q
  · exact (h.lt_centre s p hp).le.trans (h.centre_min s q)

/-- **A continuous family is one of the proofs when the functions `F(s, p, b) + F(s, a, q)`, which
take from it the row and the column through the centre `(a, b)` alone, are an official family, and
it is strictly convex and has strict maxima.** -/
theorem isSaddleFamily_iff :
    TangleGeneral.Higher.IsSaddleFamily F c ↔ Continuous F ∧
      Published2.SaddleFamily.IsSaddleFamily univ univ
        (fun s p q => ((F (s, p, (c s).2) + F (s, (c s).1, q) : ℝ) : EReal)) c ∧
      (∀ s p, StrictConvexOn ℝ univ fun q => F (s, p, q)) ∧
      ∀ s p, p ≠ (c s).1 → F (s, p, (c s).2) < F (s, c s) := by
  rw [isSaddleFamily_coe_iff (F := fun x => F (x.1, x.2.1, (c x.1).2) + F (x.1, (c x.1).1, x.2.2))]
  refine ⟨fun h => ⟨h.continuous, ⟨?_, h.continuous_centre,
    fun s q => (h.concave s).add_const (F (s, (c s).1, q)), fun s p => ?_, fun s p q => ?_⟩,
    h.strictConvex, h.lt_centre⟩,
    fun ⟨hF, ⟨_, hc, h₁, _, h₃⟩, h, h'⟩ => ⟨hF, hc, h, fun s => ?_, fun s q => ?_, h'⟩⟩
  · have := h.continuous
    have := h.continuous_centre
    fun_prop
  · exact ((h.strictConvex s (c s).1).convexOn.add_const (F (s, p, (c s).2))).congr fun q _ =>
      add_comm (F (s, (c s).1, q)) _
  · have := h.centre_min s q
    rcases eq_or_ne p (c s).1 with rfl | hp
    · exact add_le_add_right this _
    · have := h.lt_centre s p hp
      simp only [Prod.mk.eta]
      linarith
  · exact ((h₁ s (c s).2).add_const (-F (s, c s))).congr fun p _ => by simp
  · have := h₃ s (c s).1 q
    simp only [Prod.mk.eta] at this
    linarith

/-- The function `q² (1 + p²) - p²` is a family of the proofs, but no saddle function: it is concave
in `p` for `q = 0` and not for `q = 2`. -/
theorem exists_isSaddleFamily_not_official :
    ∃ (F : Unit × (Fin 1 → ℝ) × ℝ → ℝ) (c : Unit → (Fin 1 → ℝ) × ℝ),
      TangleGeneral.Higher.IsSaddleFamily F c ∧ ¬ Published2.SaddleFamily.IsSaddleFamily univ univ
        (fun s p q => (F (s, p, q) : EReal)) c := by
  let F : Unit × (Fin 1 → ℝ) × ℝ → ℝ := fun x => x.2.2 ^ 2 * (1 + x.2.1 0 ^ 2) - x.2.1 0 ^ 2
  refine ⟨F, fun _ => (0, 0), ⟨by fun_prop, continuous_const,
    fun _ p => ⟨convex_univ, fun x _ y _ hxy s t hs ht hst => ?_⟩, fun _ => ?_,
    fun _ q => by simpa [F] using sq_nonneg q, fun _ p hp => ?_⟩, fun h => ?_⟩
  · have h := (even_two.strictConvexOn_pow two_ne_zero).2 (mem_univ x) (mem_univ y) hxy hs ht hst
    simp only [smul_eq_mul, F] at h ⊢
    have := mul_lt_mul_of_pos_right h (show (0 : ℝ) < 1 + p 0 ^ 2 by positivity)
    linear_combination this + p 0 ^ 2 * hst
  · exact ((even_two.convexOn_pow.comp_linearMap
      (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0)).neg).congr fun p _ => by simp [F]
  · have : p 0 ≠ 0 := fun h => hp (funext fun i => by rwa [Subsingleton.elim i 0])
    simpa [F] using sq_pos_of_ne_zero this
  · have := ((isSaddleFamily_coe_iff (F := F)).1 h |>.2.2.1 () 2).2 (mem_univ fun _ => -1)
      (mem_univ fun _ => 1) one_half_pos.le one_half_pos.le (by norm_num)
    norm_num [F] at this

/-- The function `p q` is a saddle function with a saddle point at the origin, but no family of the
proofs, because it is linear in `q`. -/
theorem exists_official_not_isSaddleFamily :
    ∃ (F : Unit × (Fin 1 → ℝ) × ℝ → ℝ) (c : Unit → (Fin 1 → ℝ) × ℝ),
      Published2.SaddleFamily.IsSaddleFamily univ univ (fun s p q => (F (s, p, q) : EReal)) c ∧
        ¬ TangleGeneral.Higher.IsSaddleFamily F c := by
  let F : Unit × (Fin 1 → ℝ) × ℝ → ℝ := fun x => x.2.1 0 * x.2.2
  refine ⟨F, fun _ => (0, 0), isSaddleFamily_coe_iff.2 ⟨by fun_prop, continuous_const,
    fun _ q => ?_, fun _ p => (LinearMap.mulLeft ℝ (p 0)).convexOn convex_univ,
    fun _ p q => by simp [F]⟩, fun h => ?_⟩
  · exact ((LinearMap.mulRight ℝ q).comp (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ)
      0)).concaveOn convex_univ
  · have := h.lt_centre () 1 one_ne_zero
    simp [F] at this

end Published2.Links.SaddleFamily
