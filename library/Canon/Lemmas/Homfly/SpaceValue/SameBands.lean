/-
Two families of bands with one point set and one direction on every band.
-/
import Canon.Lemmas.Homfly.FramedSkein.AnnulusDegree
import Canon.Lemmas.Homfly.PlaneValue.Basic
import Canon.Lemmas.Homfly.SpaceValue.Band
import Canon.Lemmas.Skein.CoreLink

/-!
# Bands with one point set run in one direction

Let two families of bands of three-space sweep out one set, and let every band have a circle
valued function on this set with positive degree along the core of the first family and with
non-negative degrees along the cores of the second.  Then the edges of the two families are the
same curves run in the same directions, so the cores have the same link and the total linking
integrals agree.

## Main results

* `Homfly.HasDegree.comp_lift`: degrees of reparametrised paths.
* `Homfly.SpaceValue.linkValue_eq_of_bandSet_eq`: the total linking integrals and the values.
-/

noncomputable section

namespace Homfly

open Set Function Skein GaussLinking
open Knot (coords3 coords3_injective)
open scoped ContDiff Manifold Real

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

/-- A path reparametrised by a lift of degree `d` has `d` times the degree. -/
theorem HasDegree.comp_lift {γ : ℝ → Circle} {k d : ℤ} (h : HasDegree γ k) {θ : ℝ → ℝ}
    (hθ : Continuous θ) (hd : ∀ s, θ (s + 1) = θ s + d) :
    HasDegree (fun s => γ (θ s)) (d * k) := by
  obtain ⟨L, hL, hLγ, hLk⟩ := h
  have key : ∀ (m : ℤ) x, L (x + m) = L x + m * (k * (2 * π)) := by
    intro m
    induction m using Int.induction_on with
    | zero => simp
    | succ j ih =>
      intro x
      have := hLk (x + j)
      have := ih x
      push_cast at *
      rw [← add_assoc]
      linarith
    | pred j ih =>
      intro x
      have h1 := hLk (x + ((-(j : ℤ) - 1 : ℤ) : ℝ))
      have h2 := ih x
      rw [show x + ((-(j : ℤ) - 1 : ℤ) : ℝ) + 1 = x + ((-(j : ℤ) : ℤ) : ℝ) by push_cast; ring,
        h2] at h1
      push_cast at *
      linarith
  refine ⟨fun s => L (θ s), hL.comp hθ, fun s => hLγ _, fun s => ?_⟩
  show L (θ (s + 1)) = L (θ s) + _
  rw [hd, key]
  push_cast
  ring

namespace SpaceValue

variable {n n' : ℕ} {b : Fin n → ℝ × ℝ → R3} {b' : Fin n' → ℝ × ℝ → R3}

/-- All levels of a band have the degree of its core. -/
theorem hasDegree_level (hb : IsBandFamily 𝓘(ℝ, R3) b) {G : R3 → Circle}
    (hG : ContinuousOn G (bandSet b)) (i : Fin n) {t : ℝ} (ht : |t| ≤ 1) {k : ℤ}
    (hk : HasDegree (fun s => G (core b i s)) k) : HasDegree (fun s => G (b i (s, t))) k := by
  set H : ℝ × ℝ → Circle := fun q => G (b i (q.2, max (-1) (min 1 (q.1 * t)))) with hH
  have hmem : ∀ q : ℝ × ℝ, |max (-1) (min 1 (q.1 * t))| ≤ 1 := fun q =>
    abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hHc : Continuous H := hG.comp_continuous
    ((hb.contDiff i).continuous.comp (by fun_prop)) fun q => ⟨i, _, _, hmem q, rfl⟩
  have hp : ∀ u s, H (u, s + 1) = H (u, s) := fun u s => by simp only [hH, hb.2.1]
  obtain ⟨l, hl⟩ := exists_hasDegree (γ := fun s => H (1, s)) (hHc.comp (by fun_prop)) (hp 1)
  have h0 : (fun s => H (0, s)) = fun s => G (core b i s) := by
    funext s; simp [hH, core]
  have h1 : (fun s => H (1, s)) = fun s => G (b i (s, t)) := by
    funext s
    simp [hH, max_eq_right (abs_le.1 ht).1, min_eq_right (abs_le.1 ht).2]
  have hkl := HasDegree.of_family hHc hp (h0.symm ▸ hk : HasDegree (fun s => H (0, s)) k) hl
  rw [hkl, ← h1]
  exact hl

/-- **One point set and one direction on every band**: one total linking integral and one value
of the cores. -/
theorem linkValue_eq_of_bandSet_eq (hb : IsBandFamily 𝓘(ℝ, R3) b)
    (hb' : IsBandFamily 𝓘(ℝ, R3) b') (h : bandSet b' = bandSet b)
    (hG : ∀ j, ∃ G : R3 → Circle, ContinuousOn G (bandSet b) ∧
      (∃ k, 0 < k ∧ HasDegree (fun s => G (core b j s)) k) ∧
      ∀ i, ∃ l, 0 ≤ l ∧ HasDegree (fun s => G (core b' i s)) l) :
    totalLinkingIntegral b' = totalLinkingIntegral b ∧
      ∀ {R : Type*} [CommRing R] (v : Rˣ) {z : R} (hz : IsUnit z),
        linkValue v hz (isFramed_band hb').link = linkValue v hz (isFramed_band hb).link := by
  obtain ⟨ε, τ, d, Θp, Θm, hτ, hd, hΘp, hΘm, hpd, hmd, hP, hM⟩ :=
    hb'.isEdgePresentation.exists_reparam hb (hb'.iUnion_range_annulus.trans h)
  have hτ1 : ∀ k, |τ k| ≤ 1 := fun k => by rcases hτ k with h | h <;> simp [h]
  have hd1 : ∀ k, d k = 1 := fun k => by
    obtain ⟨G, hGc, ⟨m, hm, hdeg⟩, hG'⟩ := hG (ε k)
    obtain ⟨l, hl, hdeg'⟩ := hG' k
    have h1 := hasDegree_level hb' (h ▸ hGc) k (t := 1) (by simp) hdeg'
    have h2 := (hasDegree_level hb hGc (ε k) (hτ1 k) hdeg).comp_lift (hΘp k).continuous (hpd k)
    have e : (fun s => G (b' k (s, 1))) = fun s => G (b (ε k) (Θp k s, τ k)) :=
      funext fun s => congrArg G (coords3_injective (hP k s))
    rw [e] at h1
    rcases hd k with hk | hk
    · exact hk
    · have := h1.unique h2
      rw [hk] at this
      omega
  constructor
  · have hterm : ∀ k l, gaussLinking 1 (edgeCurve b' k 1) (edgeCurve b' l (-1)) =
        gaussLinking 1 (edgeCurve b (ε k) 1) (edgeCurve b (ε l) (-1)) := by
      intro k l
      have hne : ε k ≠ ε l ∨ τ k ≠ -τ l := by
        rcases eq_or_ne k l with rfl | hkl
        · exact Or.inr (by rcases hτ k with h | h <;> simp [h] <;> norm_num)
        · exact Or.inl (ε.injective.ne hkl)
      rw [show edgeCurve b' k 1 = fun s => edgeCurve b (ε k) (τ k) (Θp k s) from funext (hP k),
        show edgeCurve b' l (-1) = fun s => edgeCurve b (ε l) (-τ l) (Θm l s) from funext (hM l),
        gaussLinking_comp_reparam_of_degree
          (hb.contDiff_edgeCurve_apply _ _ ENat.LEInfty.out)
          (hb.contDiff_edgeCurve_apply _ _ ENat.LEInfty.out)
          (fun s => hb.edgeCurve_add_one _ _ s) (fun s => hb.edgeCurve_add_one _ _ s)
          (fun s t => hb.edgeCurve_ne (hτ1 k) (by rw [abs_neg]; exact hτ1 l) hne s t)
          (hΘp k) (hΘm l) (Or.inl (hd1 k)) (Or.inl (hd1 l)) (hpd k) (hmd l),
        hd1, hd1, Int.cast_one, one_mul, one_mul]
      rcases eq_or_ne k l with rfl | hkl
      · rcases hτ k with hk | hk
        · rw [hk]
        · rw [hk, neg_neg]
          exact gaussLinking_symm zero_le_one (hb.contDiff_edgeCurve_apply _ _ ENat.LEInfty.out)
            (hb.contDiff_edgeCurve_apply _ _ ENat.LEInfty.out)
            fun s t => hb.edgeCurve_ne (by simp) (by simp) (Or.inr (by norm_num)) s t
      · rw [hb.gaussLinking_edgeCurve_eq (ε.injective.ne hkl) (hτ1 k)
          (by rw [abs_neg]; exact hτ1 l),
          hb.gaussLinking_edgeCurve_eq (ε.injective.ne hkl) (t := 1) (t' := -1) (by simp) (by simp)]
    rw [totalLinkingIntegral, totalLinkingIntegral, ← ε.sum_comp]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← ε.sum_comp]
    exact Finset.sum_congr rfl fun l _ => hterm k l
  intro R _ v z hz
  obtain rfl : n' = n := by simpa using Fintype.card_congr ε
  refine linkValue_eq_of_equivalent v hz rfl ?_
  have e0 : ∀ {c : Fin n' → ℝ × ℝ → R3} (hc : IsBandFamily 𝓘(ℝ, R3) c),
      (isFramed_band hc).link = hc.levelLink (fun _ => 0) (fun _ => by simp) :=
    fun hc => Knot.Link.ext fun _ _ => rfl
  have hτ' : ∀ i, |τ (ε.symm i)| ≤ 1 := fun i => hτ1 _
  rw [e0 hb', e0 hb]
  refine ((hb'.isotopic_levelLink (fun _ => 0) (fun _ => 1) (fun _ => by simp)
    (fun _ => by simp)).equivalent.trans (Knot.Link.Equivalent.symm ?_)).trans
      (hb.isotopic_levelLink (fun _ => 0) (fun i => τ (ε.symm i)) (fun _ => by simp)
        hτ').equivalent.symm
  refine Knot.Link.equivalent_of_range_subset _ _ ε (fun k => ?_) fun k => ?_
  · rintro x ⟨s, rfl⟩
    refine ⟨2 * π * Θp k (s / (2 * π)), ?_⟩
    rw [IsBandFamily.levelLink_apply, IsBandFamily.levelLink_apply, ε.symm_apply_apply,
      mul_div_cancel_left₀ _ Real.two_pi_pos.ne']
    exact (coords3_injective (hP k _)).symm
  · obtain ⟨s, -, hs⟩ := exists_hasDerivAt_eq_slope (Θp k) (deriv (Θp k)) zero_lt_one
      (hΘp k).continuous.continuousOn
      fun x _ => ((hΘp k).differentiable two_ne_zero x).hasDerivAt
    have hs1 : deriv (Θp k) s = 1 := by
      have := hpd k 0
      rw [hd1, Int.cast_one, zero_add] at this
      rw [hs, this]
      ring
    refine ⟨2 * π * s, 2 * π * Θp k s, ?_, 1, one_pos, ?_⟩
    · rw [IsBandFamily.levelLink_apply, IsBandFamily.levelLink_apply, ε.symm_apply_apply,
        mul_div_cancel_left₀ _ Real.two_pi_pos.ne', mul_div_cancel_left₀ _ Real.two_pi_pos.ne']
      exact coords3_injective (hP k _)
    · have e : (hb'.levelLink (fun _ => 1) (fun _ => by simp) k : ℝ → R3) =
          fun θ => (fun x => b (ε k) (Θp k x, τ k)) (θ / (2 * π)) :=
        funext fun θ => coords3_injective (hP k _)
      have hin : Differentiable ℝ fun x => b (ε k) (x, τ k) :=
        ((hb.contDiff _).differentiable (by simp)).comp (by fun_prop)
      have hc : Differentiable ℝ fun x => b (ε k) (Θp k x, τ k) :=
        hin.comp ((hΘp k).differentiable two_ne_zero)
      have e' : (hb.levelLink (fun i => τ (ε.symm i)) hτ' (ε k) : ℝ → R3) =
          fun θ => (fun x => b (ε k) (x, τ k)) (θ / (2 * π)) := funext fun θ => by
        rw [IsBandFamily.levelLink_apply, ε.symm_apply_apply]
      rw [one_smul, e, e', Writhe.deriv_comp_div hc, Writhe.deriv_comp_div hin,
        mul_div_cancel_left₀ _ Real.two_pi_pos.ne', mul_div_cancel_left₀ _ Real.two_pi_pos.ne']
      congr 1
      refine (((hin _).hasDerivAt.scomp s
        (((hΘp k).differentiable two_ne_zero s).hasDerivAt)).deriv).trans ?_
      rw [hs1, one_smul]

end SpaceValue

end Homfly
