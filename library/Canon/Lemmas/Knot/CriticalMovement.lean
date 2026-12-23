/-
Knots that differ only inside a closed set: derivative of the height, count of critical points,
and the set swept out by the moving part during an isotopy.
-/
import Canon.Knot.Morse
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Knot.Morse

/-!
# Knots that differ only inside a closed set

These lemmas serve movements of a critical point (`Knot.Link.IsCriticalPointMovement`, an isotopy
of a knot that fixes the knot outside a compact neighbourhood of a critical point and creates no
critical points); they are stated on the data of such an isotopy.

* `Knot.Link.deriv_height_eq_of_forall_notMem`: two knots that agree at the points of the first
  outside a closed set have the same derivative of the height there.
* `Knot.Link.ncard_critical_le_of_forall_notMem`: if moreover the second knot has at most one
  critical point among the points that started in the closed set, which contains a critical point
  of the first, then the second knot has at most as many critical points as the first.
* `Knot.Link.exists_isCompact_forall_mem_of_forall_notMem`: the compact set outside which an
  isotopy is the identity can be enlarged to a compact set that the moving part of the knot does
  not leave.
* `Knot.Link.range_eq_image_Icc`, `Knot.Link.exists_forall_mem_ball`: a knot is the image of one
  period, and the knots of an isotopy stay in one ball during the time `[0, 1]`.
* `Knot.Link.exists_apply_mem_ne`: every neighbourhood of a point of a knot contains another
  point of the knot.
-/

open scoped Manifold ContDiff Topology

namespace Knot

namespace Link

/-- A component of a link in a normed space is a continuous curve. -/
theorem continuous_component {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    (L : Link 𝓘(ℝ, E) E n) (i : Fin n) : Continuous (L i) :=
  (L.contDiff i).continuous

variable {K K' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
  {N : Set (EuclideanSpace ℝ (Fin 3))}

/-- If a knot `K'` agrees with a knot `K` at all parameters at which `K` is outside a closed set
`N`, then at these parameters the heights along the two knots have the same derivative: the
parameters in question form an open set. -/
theorem deriv_height_eq_of_forall_notMem (hN : IsClosed N)
    (h : ∀ s, K 0 s ∉ N → K' 0 s = K 0 s) {s : ℝ} (hs : K 0 s ∉ N) :
    deriv (K'.height 0) s = deriv (K.height 0) s := by
  have hopen : IsOpen {s' : ℝ | K 0 s' ∉ N} :=
    hN.isOpen_compl.preimage (K.continuous_component 0)
  refine Filter.EventuallyEq.deriv_eq ?_
  filter_upwards [hopen.mem_nhds hs] with s' hs'
  show K' 0 s' 2 = K 0 s' 2
  rw [h s' hs']

/-- Two parameters in `[0, 2π)` with the same point of a knot are equal. -/
theorem eq_of_apply_eq_of_mem_Ico {s s' : ℝ} (hs : 0 ≤ s ∧ s < 2 * Real.pi)
    (hs' : 0 ≤ s' ∧ s' < 2 * Real.pi) (h : K 0 s = K 0 s') : s = s' := by
  obtain ⟨-, k, hk⟩ := K.injective h
  have h1 : (k : ℝ) < 1 := by
    by_contra hc
    have hc' := not_lt.1 hc
    nlinarith [Real.two_pi_pos, hs.1, hs.2, hs'.1, hs'.2]
  have h2 : (-1 : ℝ) < k := by
    by_contra hc
    have hc' := not_lt.1 hc
    nlinarith [Real.two_pi_pos, hs.1, hs.2, hs'.1, hs'.2]
  have h1' : k < 1 := by exact_mod_cast h1
  have h2' : -1 < k := by exact_mod_cast h2
  have hk0 : k = 0 := by omega
  rw [hk0] at hk
  simp only [Int.cast_zero, zero_mul] at hk
  linarith

/-- **No critical points are created.**  Let a knot `K'` agree with a knot `K` at the points of
`K` outside a closed set `N` that contains a critical point of the height on `K`, and let at most
one of the points of `K'` that started in `N` be a critical point of the height on `K'`.  If `K`
has finitely many critical points, counted by their parameters in `[0, 2π)`, then `K'` has at
most as many. -/
theorem ncard_critical_le_of_forall_notMem (hN : IsClosed N) {s₁ : ℝ} (hs₁N : K 0 s₁ ∈ N)
    (hs₁ : deriv (K.height 0) s₁ = 0) (hfix : ∀ s, K 0 s ∉ N → K' 0 s = K 0 s)
    (hone : ∀ s s', K 0 s ∈ N → K 0 s' ∈ N → deriv (K'.height 0) s = 0 →
      deriv (K'.height 0) s' = 0 → K' 0 s = K' 0 s')
    (hfin : {s : ℝ | (0 ≤ s ∧ s < 2 * Real.pi) ∧ deriv (K.height 0) s = 0}.Finite) :
    Set.ncard {s : ℝ | (0 ≤ s ∧ s < 2 * Real.pi) ∧ deriv (K'.height 0) s = 0} ≤
      Set.ncard {s : ℝ | (0 ≤ s ∧ s < 2 * Real.pi) ∧ deriv (K.height 0) s = 0} := by
  have hper : Function.Periodic (deriv (K.height 0)) (2 * Real.pi) := by
    intro x
    have e : (fun y => K.height 0 (y + 2 * Real.pi)) = K.height 0 :=
      funext (K.periodic_height 0)
    rw [← deriv_comp_add_const, e]
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : ℝ, s₀ = s₁ - ⌊s₁ / (2 * Real.pi)⌋ * (2 * Real.pi) := ⟨_, rfl⟩
  have hs₀0 : 0 ≤ s₀ := hs₀ ▸ Int.sub_floor_div_mul_nonneg s₁ Real.two_pi_pos
  have hs₀1 : s₀ < 2 * Real.pi := hs₀ ▸ Int.sub_floor_div_mul_lt s₁ Real.two_pi_pos
  have hKs₀ : K 0 s₀ ∈ N := by
    rw [hs₀, (K.periodic 0).sub_int_mul_eq]
    exact hs₁N
  have hds₀ : deriv (K.height 0) s₀ = 0 := by
    rw [hs₀, hper.sub_int_mul_eq]
    exact hs₁
  classical
  refine Set.ncard_le_ncard_of_injOn (fun s => if K 0 s ∈ N then s₀ else s) ?_ ?_ hfin
  · rintro s ⟨hsI, hsc⟩
    by_cases hsN : K 0 s ∈ N
    · simp only [hsN, if_true]
      exact ⟨⟨hs₀0, hs₀1⟩, hds₀⟩
    · simp only [hsN, if_false]
      refine ⟨hsI, ?_⟩
      rw [← deriv_height_eq_of_forall_notMem hN hfix hsN]
      exact hsc
  · rintro s ⟨hsI, hsc⟩ s' ⟨hs'I, hs'c⟩ hφ
    by_cases hsN : K 0 s ∈ N <;> by_cases hs'N : K 0 s' ∈ N
    · exact eq_of_apply_eq_of_mem_Ico hsI hs'I (hone s s' hsN hs'N hsc hs'c)
    · simp only [hsN, hs'N, if_true, if_false] at hφ
      exact absurd (hφ ▸ hKs₀ : K 0 s' ∈ N) hs'N
    · simp only [hsN, hs'N, if_true, if_false] at hφ
      exact absurd (hφ ▸ hKs₀ : K 0 s ∈ N) hsN
    · simpa only [hsN, hs'N, if_false] using hφ

/-- **The moving part sweeps out a compact set.**  Let `F` be a continuous family of knots that
agrees with the knot `K` at the points of `K` outside a compact set `N₀`, at every time of
`[0, 1]`.  Then `N₀` lies in a compact set `N` with the same property such that the points of `K`
inside `N` stay inside `N`, and the points of the knots `F u` in `N` are those that started in
`N₀`: add to `N₀` the set swept out by the points of `K` in `N₀`. -/
theorem exists_isCompact_forall_mem_of_forall_notMem
    {F : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (hF : Continuous fun p : ℝ × ℝ => F p.1 0 p.2) {N₀ : Set (EuclideanSpace ℝ (Fin 3))}
    (hN₀ : IsCompact N₀)
    (hfix : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ s, K 0 s ∉ N₀ → F u 0 s = K 0 s) :
    ∃ N : Set (EuclideanSpace ℝ (Fin 3)), IsCompact N ∧ N₀ ⊆ N ∧
      (∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ s, K 0 s ∉ N → F u 0 s = K 0 s) ∧
      (∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ s, K 0 s ∈ N → F u 0 s ∈ N) ∧
      ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ s, F u 0 s ∈ N → K 0 s ∈ N₀ := by
  have hP : IsClosed {s : ℝ | K 0 s ∈ N₀} := hN₀.isClosed.preimage (K.continuous_component 0)
  have hcomp : IsCompact
      (Set.Icc (0 : ℝ) 1 ×ˢ (Set.Icc (0 : ℝ) (2 * Real.pi) ∩ {s : ℝ | K 0 s ∈ N₀})) :=
    isCompact_Icc.prod (isCompact_Icc.inter_right hP)
  have hS : IsCompact ((fun p : ℝ × ℝ => F p.1 0 p.2) ''
      (Set.Icc (0 : ℝ) 1 ×ˢ (Set.Icc (0 : ℝ) (2 * Real.pi) ∩ {s : ℝ | K 0 s ∈ N₀}))) :=
    hcomp.image hF
  have hsweep : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ s, K 0 s ∈ N₀ → F u 0 s ∈
      (fun p : ℝ × ℝ => F p.1 0 p.2) ''
        (Set.Icc (0 : ℝ) 1 ×ˢ (Set.Icc (0 : ℝ) (2 * Real.pi) ∩ {s : ℝ | K 0 s ∈ N₀})) := by
    intro u hu s hs
    refine ⟨(u, s - ⌊s / (2 * Real.pi)⌋ * (2 * Real.pi)), ⟨hu, ⟨?_, ?_⟩, ?_⟩, ?_⟩
    · exact Int.sub_floor_div_mul_nonneg s Real.two_pi_pos
    · exact (Int.sub_floor_div_mul_lt s Real.two_pi_pos).le
    · show K 0 (s - ⌊s / (2 * Real.pi)⌋ * (2 * Real.pi)) ∈ N₀
      rw [(K.periodic 0).sub_int_mul_eq]
      exact hs
    · show F u 0 (s - ⌊s / (2 * Real.pi)⌋ * (2 * Real.pi)) = F u 0 s
      rw [((F u).periodic 0).sub_int_mul_eq]
  have hstart : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ s, F u 0 s ∈ N₀ ∪ (fun p : ℝ × ℝ => F p.1 0 p.2) ''
      (Set.Icc (0 : ℝ) 1 ×ˢ (Set.Icc (0 : ℝ) (2 * Real.pi) ∩ {s : ℝ | K 0 s ∈ N₀})) →
      K 0 s ∈ N₀ := by
    intro u hu s hs
    by_contra hsN
    rw [hfix u hu s hsN] at hs
    rcases hs with hs | ⟨⟨u', s''⟩, ⟨hu', -, hs''⟩, he⟩
    · exact hsN hs
    · have he' : F u' 0 s'' = F u' 0 s := by
        rw [hfix u' hu' s hsN]
        exact he
      obtain ⟨-, k, hk⟩ := (F u').injective he'
      have hs''s : s'' = s + k * (2 * Real.pi) := by linarith
      have hKs'' : K 0 s'' = K 0 s := by
        rw [hs''s]
        exact (K.periodic 0).int_mul k s
      exact hsN (hKs'' ▸ hs'')
  refine ⟨N₀ ∪ (fun p : ℝ × ℝ => F p.1 0 p.2) ''
      (Set.Icc (0 : ℝ) 1 ×ˢ (Set.Icc (0 : ℝ) (2 * Real.pi) ∩ {s : ℝ | K 0 s ∈ N₀})),
    hN₀.union hS, Set.subset_union_left, fun u hu s hs => hfix u hu s fun h => hs (Or.inl h),
    fun u hu s hs => ?_, hstart⟩
  by_cases hsN : K 0 s ∈ N₀
  · exact Or.inr (hsweep u hu s hsN)
  · rw [hfix u hu s hsN]
    exact hs

/-- A knot is the image of one period of its parameter. -/
theorem range_eq_image_Icc : Set.range (K 0) = K 0 '' Set.Icc 0 (2 * Real.pi) := by
  refine Set.Subset.antisymm ?_ (Set.image_subset_range _ _)
  rintro _ ⟨s, rfl⟩
  refine ⟨s - ⌊s / (2 * Real.pi)⌋ * (2 * Real.pi),
    ⟨Int.sub_floor_div_mul_nonneg s Real.two_pi_pos,
      (Int.sub_floor_div_mul_lt s Real.two_pi_pos).le⟩, ?_⟩
  rw [(K.periodic 0).sub_int_mul_eq]

/-- During the time `[0, 1]` the knots of a continuous family stay in one ball about the
origin. -/
theorem exists_forall_mem_ball
    {F : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (hF : Continuous fun p : ℝ × ℝ => F p.1 0 p.2) :
    ∃ R : ℝ, ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ s,
      F u 0 s ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R := by
  have hcomp : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)) :=
    isCompact_Icc.prod isCompact_Icc
  obtain ⟨R, hR⟩ := (hcomp.image hF).isBounded.subset_closedBall
    (0 : EuclideanSpace ℝ (Fin 3))
  refine ⟨R + 1, fun u hu s => Metric.closedBall_subset_ball (lt_add_one R) (hR ?_)⟩
  refine ⟨(u, s - ⌊s / (2 * Real.pi)⌋ * (2 * Real.pi)), ⟨hu, ?_, ?_⟩, ?_⟩
  · exact Int.sub_floor_div_mul_nonneg s Real.two_pi_pos
  · exact (Int.sub_floor_div_mul_lt s Real.two_pi_pos).le
  · show F u 0 (s - ⌊s / (2 * Real.pi)⌋ * (2 * Real.pi)) = F u 0 s
    rw [((F u).periodic 0).sub_int_mul_eq]

/-- Every neighbourhood of a point of a knot contains another point of the knot. -/
theorem exists_apply_mem_ne {s₁ : ℝ} (hN : N ∈ 𝓝 (K 0 s₁)) :
    ∃ s₂, K 0 s₂ ∈ N ∧ K 0 s₂ ≠ K 0 s₁ := by
  have hpre : K 0 ⁻¹' N ∈ 𝓝 s₁ := (K.continuous_component 0).continuousAt hN
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hpre
  have hδ0 : 0 < min (ε / 2) 1 := lt_min (half_pos hε) one_pos
  have hmem : s₁ + min (ε / 2) 1 ∈ Metric.ball s₁ ε := by
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ0]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  refine ⟨s₁ + min (ε / 2) 1, hball hmem, fun h0 => ?_⟩
  obtain ⟨-, k, hk⟩ := K.injective h0
  rw [add_sub_cancel_left] at hk
  have hδ1 : min (ε / 2) 1 ≤ 1 := min_le_right _ _
  have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  have hk0 : (0 : ℝ) < k := by
    by_contra hc
    have hc' := not_lt.1 hc
    nlinarith [Real.pi_pos]
  have hk0' : (0 : ℤ) < k := by exact_mod_cast hk0
  have hk1' : (1 : ℤ) ≤ k := by omega
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk1'
  nlinarith [Real.pi_pos]

end Link

end Knot
