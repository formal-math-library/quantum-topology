/-
The self-linking numbers of a framed link in Euclidean 3-space.
-/
import Canon.Lemmas.Knot.FramedLinking

/-!
# The self-linking numbers of a framed link

A component of a framed link in `ℝ³` and its push-off by a small amount along the field are
disjoint closed curves, so their Gauss linking integral is `4π` times an integer, and this integer
is the same for all small amounts: it is the self-linking number of the component.

## Main result

* `Knot.FramedLink.exists_int_forall_linkingIntegral_pushoff`: the self-linking numbers exist,
  and a component with its small push-off is a link with two components.
-/

open scoped Manifold ContDiff

namespace Knot

namespace FramedLink

variable {n : ℕ}

/-- **The self-linking numbers of a framed link.**  For a framed link `K` in `ℝ³` there are
integers `k i` and a bound `ε₀ > 0` such that, for `0 < ε ≤ ε₀`, the `i`-th component and its
push-off by `ε` along the field are the two components of a link, and their Gauss linking integral
is `4π k i`. -/
theorem exists_int_forall_linkingIntegral_pushoff (K : FramedLink (EuclideanSpace ℝ (Fin 3)) n) :
    ∃ (k : Fin n → ℤ) (ε₀ : ℝ), 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ i : Fin n,
      linkingIntegral (K.toFun i) (K.pushoff i ε) = 4 * Real.pi * k i ∧
        ∃ P : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 2,
          P 0 = K.toFun i ∧ P 1 = K.pushoff i ε := by
  have hc : ∀ i, ContDiff ℝ 1 fun p : ℝ × ℝ => K.toFun i p.2 := fun i =>
    ((K.toLink.contDiff i).comp contDiff_snd).of_le (by exact_mod_cast le_top)
  have hv : ∀ i, ContDiff ℝ 1 fun p : ℝ × ℝ => K.framing i p.2 := fun i =>
    ((K.contDiff_framing i).comp contDiff_snd).of_le (by exact_mod_cast le_top)
  obtain ⟨ε₀, hε₀, hband⟩ := NormalBand.exists_pos_band_family
    (c := fun _ i => K.toFun i) (v := fun _ i => K.framing i) Real.two_pi_pos hc hv
    (fun _ i => K.toLink.periodic i) (fun _ i => K.periodic_framing i)
    (fun _ _ i j s t h => K.toLink.injective h)
    (fun _ _ i t => (LinearIndependent.pair_iff' (K.toLink.deriv_ne_zero i t)).2
      fun a h => K.not_tangent i t a h.symm)
  have hinj := (hband 0 ⟨le_rfl, zero_le_one⟩).1
  have hind := (hband 0 ⟨le_rfl, zero_le_one⟩).2
  have hdisj : ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ (i : Fin n) (s t : ℝ),
      K.toFun i s ≠ K.toFun i t + ε • K.framing i t := by
    intro ε hε hle i s t heq
    have h0 := hinj i i s t 0 ε (by simpa using hε₀.le)
      (by rw [abs_of_pos hε]; exact hle) (by simpa using heq)
    exact hε.ne' h0.2.1.symm
  have hint : ∀ i, ∃ k : ℤ, linkingIntegral (K.toFun i) (K.pushoff i ε₀) = 4 * Real.pi * k :=
    fun i => exists_int_linkingIntegral
      ((K.toLink.contDiff i).of_le (by exact_mod_cast le_top))
      (((K.toLink.contDiff i).add ((K.contDiff_framing i).const_smul ε₀)).of_le
        (by exact_mod_cast le_top))
      (K.toLink.periodic i)
      (fun t => by
        show K.toFun i (t + 2 * Real.pi) + ε₀ • K.framing i (t + 2 * Real.pi) = _
        rw [K.toLink.periodic i t, K.periodic_framing i t]; rfl)
      (hdisj ε₀ hε₀ le_rfl i)
  choose k hk using hint
  refine ⟨k, ε₀, hε₀, fun ε hε hle i => ⟨?_, ?_⟩⟩
  · rw [← hk i]
    have hσ : ∀ u : ℝ, Real.smoothTransition u ∈ Set.Icc (0 : ℝ) 1 := fun u =>
      ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
    have he : ContDiff ℝ ∞ fun p : ℝ × ℝ => ε + Real.smoothTransition p.1 * (ε₀ - ε) :=
      contDiff_const.add ((Real.smoothTransition.contDiff.comp contDiff_fst).mul contDiff_const)
    have h1 : ContDiff ℝ 2 fun p : ℝ × ℝ => K.toFun i p.2 :=
      ((K.toLink.contDiff i).comp contDiff_snd).of_le ENat.LEInfty.out
    have h2 : ContDiff ℝ 2 fun p : ℝ × ℝ => K.toFun i p.2 +
        (ε + Real.smoothTransition p.1 * (ε₀ - ε)) • K.framing i p.2 :=
      (((K.toLink.contDiff i).comp contDiff_snd).add
        (he.smul ((K.contDiff_framing i).comp contDiff_snd))).of_le ENat.LEInfty.out
    have key := linkingIntegral_eq_of_contDiff_family
      (g₁ := fun _ s => K.toFun i s)
      (g₂ := fun u t => K.toFun i t + (ε + Real.smoothTransition u * (ε₀ - ε)) • K.framing i t)
      h1 h2 (fun _ => K.toLink.periodic i)
      (fun u t => by
        show K.toFun i (t + 2 * Real.pi) + _ • K.framing i (t + 2 * Real.pi) = _
        rw [K.toLink.periodic i t, K.periodic_framing i t])
      (fun u s t => hdisj _
        (by nlinarith [(hσ u).1, (hσ u).2])
        (by nlinarith [(hσ u).1, (hσ u).2]) i s t) 0 1
    simp only [Real.smoothTransition.zero, Real.smoothTransition.one, zero_mul, add_zero, one_mul,
      add_sub_cancel] at key
    exact key
  · have hb : ∀ j : Fin 2, |((j : ℕ) : ℝ) * ε| ≤ ε₀ := by
      intro j
      fin_cases j
      · simpa using hε₀.le
      · simpa [abs_of_pos hε] using hle
    refine ⟨Link.ofContDiff (fun (j : Fin 2) t => K.toFun i t + (((j : ℕ) : ℝ) * ε) • K.framing i t)
      (fun j => (K.toLink.contDiff i).add ((K.contDiff_framing i).const_smul _))
      (fun j t => by
        show K.toFun i (t + 2 * Real.pi) + _ • K.framing i (t + 2 * Real.pi) = _
        rw [K.toLink.periodic i t, K.periodic_framing i t])
      (fun j t => ?_) (fun j j' s t h => ?_), ?_, ?_⟩
    · have hd : deriv (fun t => K.toFun i t + (((j : ℕ) : ℝ) * ε) • K.framing i t) t =
          deriv (K.toFun i) t + (((j : ℕ) : ℝ) * ε) • deriv (K.framing i) t := by
        have h1 : DifferentiableAt ℝ (K.toFun i) t :=
          ((K.toLink.contDiff i).differentiable (by simp)).differentiableAt
        have h2 : DifferentiableAt ℝ (K.framing i) t :=
          ((K.contDiff_framing i).differentiable (by simp)).differentiableAt
        exact (h1.hasDerivAt.add (h2.hasDerivAt.const_smul (((j : ℕ) : ℝ) * ε))).deriv
      rw [hd]
      exact (hind i t _ (hb j)).ne_zero 0
    · obtain ⟨-, hab, hk'⟩ := hinj i i s t _ _ (hb j) (hb j') h
      refine ⟨?_, hk'⟩
      have h3 : ((j : ℕ) : ℝ) = ((j' : ℕ) : ℝ) := mul_right_cancel₀ hε.ne' hab
      exact Fin.ext (Nat.cast_injective h3)
    · funext t
      show K.toFun i t + (((0 : Fin 2) : ℕ) * ε) • K.framing i t = K.toFun i t
      simp
    · funext t
      show K.toFun i t + (((1 : Fin 2) : ℕ) * ε) • K.framing i t = K.pushoff i ε t
      simp [pushoff]

end FramedLink

end Knot
