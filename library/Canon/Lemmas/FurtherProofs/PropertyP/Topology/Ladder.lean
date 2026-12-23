/-
The part of a cyclic covering of a surface between two levels.
-/
import Canon.Lemmas.Manifold.SurjectiveMFDerivOpen
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Laws

/-!
# Ladders

A map of a closed surface to the circle has a cyclic covering with a height.  If the map is a
crossing, the part of the covering between two levels is connected as soon as it contains a whole
sheet.

## Main definitions and results

* `FurtherProofs.PropertyP.ladder`
* `FurtherProofs.PropertyP.IsCrossing.isConnected_ladder`
-/

noncomputable section

open Set Filter Function Topology Complex
open scoped Manifold ContDiff ComplexConjugate

namespace FurtherProofs.PropertyP

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] {g b : S → ℂ}

/-- A map to the circle takes all nearby values next to a regular point. -/
theorem eventually_exists_eq_mul_exp [IsManifold (𝓡 2) ∞ S] (hg : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ g)
    (h1 : ∀ s, ‖g s‖ = 1) {s : S} (hs : mfderiv (𝓡 2) 𝓘(ℝ, ℂ) g s ≠ 0) {U : Set S} (hU : U ∈ 𝓝 s) :
    ∀ᶠ t : ℝ in 𝓝 0, ∃ s' ∈ U, g s' = g s * exp (t * I) := by
  let φ : S → ℝ := fun s' => arg (g s' * conj (g s))
  have hgs : g s * conj (g s) = 1 := by
    rw [mul_conj, normSq_eq_norm_sq, h1, one_pow, ofReal_one]
  have hφs : φ s = 0 := by simp only [φ, hgs, arg_one]
  have hmul : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ fun s' => g s' * conj (g s) :=
    (contDiff_id.mul contDiff_const : ContDiff ℝ ∞ fun z : ℂ => z * conj (g s)).contMDiff.comp hg
  have hφ : ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ) ∞ φ s :=
    (Manifold.contDiffAt_arg (by rw [hgs]; exact one_mem_slitPlane)).contMDiffAt.comp s
      hmul.contMDiffAt
  have heq : ∀ s', g s' = g s * exp (φ s' * I) := fun s' => by
    have h2 := norm_mul_exp_arg_mul_I (g s' * conj (g s))
    rw [norm_mul, norm_conj, h1, h1, one_mul, ofReal_one, one_mul] at h2
    rw [show exp (φ s' * I) = g s' * conj (g s) from h2, mul_left_comm, hgs, mul_one]
  have hsurj : Surjective (mfderiv (𝓡 2) 𝓘(ℝ, ℝ) φ s) := by
    let D : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := mfderiv (𝓡 2) 𝓘(ℝ, ℝ) φ s
    have hD : D ≠ 0 := fun h => hs <| by
      have h2 : DifferentiableAt ℝ (fun t : ℝ => g s * exp (t * I)) (φ s) := by fun_prop
      have h3 := h2.hasFDerivAt.hasMFDerivAt.comp s (hφ.mdifferentiableAt (by simp)).hasMFDerivAt
      rw [show g = (fun t : ℝ => g s * exp (t * I)) ∘ φ from funext heq, h3.mfderiv]
      exact (congrArg _ h).trans (ContinuousLinearMap.comp_zero _)
    exact LinearMap.surjective (f := D.toLinearMap) fun h =>
      hD (ContinuousLinearMap.coe_injective h)
  have hmap := Manifold.map_nhds_eq_of_surjective_mfderiv (hφ.of_le (by simp)) hsurj
    BoundarylessManifold.isInteriorPoint
  rw [hφs] at hmap
  rw [← hmap]
  filter_upwards [image_mem_map hU] with t ht
  obtain ⟨s', hs', rfl⟩ := ht
  exact ⟨s', hs', heq s'⟩

/-- The part between two levels of the cyclic covering of a surface that belongs to a map to the
circle. -/
def ladder (g : S → ℂ) (A B : ℝ) : Set (S × ℝ) :=
  {p | p.2 ∈ Ioo A B ∧ g p.1 * exp (p.2 * I) = 1}

variable {A B : ℝ} {u v : Set (S × ℝ)}

/-- A part of the ladder that is open and closed reaches all levels up to the next sheet. -/
theorem exists_mem_ladder [IsManifold (𝓡 2) ∞ S] [CompactSpace S]
    (hg : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ g) (h1 : ∀ s, ‖g s‖ = 1)
    (hreg : ∀ s, g s ≠ 1 → mfderiv (𝓡 2) 𝓘(ℝ, ℂ) g s ≠ 0) (hu : IsOpen u) (hv : IsOpen v)
    (huv : ladder g A B ⊆ u ∪ v) (hd : ladder g A B ∩ (u ∩ v) = ∅) {x y : ℝ} (hx : x ∈ Ioo A B)
    (hy : y ∈ Ioo A B) (hxy : ∀ r ∈ Ico (0 : ℝ) 1, exp ((x + r * (y - x) : ℝ) * I) ≠ 1) {s : S}
    (hs : (s, x) ∈ ladder g A B ∩ u) : ∃ s', (s', y) ∈ ladder g A B ∩ u := by
  let z : ℝ → ℝ := fun r => x + r * (y - x)
  have hz : Continuous z := by fun_prop
  have hzAB : ∀ r ∈ Icc (0 : ℝ) 1, z r ∈ Ioo A B := fun r hr => by
    have := (convex_Ioo A B) hx hy (sub_nonneg.2 hr.2) hr.1 (sub_add_cancel 1 r)
    convert this using 1
    simp only [z, smul_eq_mul]
    ring
  let C : Set ℝ := {r | ∃ s', (s', z r) ∈ ladder g A B ∩ u}
  have hC : IsClosed (C ∩ Icc 0 1) := by
    let D : Set (S × ℝ) :=
      {p | p.2 ∈ Icc (0 : ℝ) 1 ∧ g p.1 * exp (z p.2 * I) = 1 ∧ (p.1, z p.2) ∉ v}
    have hD : IsClosed D := by
      refine (isClosed_Icc.preimage continuous_snd).inter (IsClosed.inter ?_ ?_)
      · have := hg.continuous
        exact isClosed_eq (by fun_prop) continuous_const
      · exact (hv.preimage (by fun_prop : Continuous fun p : S × ℝ => (p.1, z p.2))).isClosed_compl
    have hDc : IsCompact D := (isCompact_univ.prod isCompact_Icc).of_isClosed_subset hD
      fun p hp => ⟨mem_univ _, hp.1⟩
    convert (hDc.image continuous_snd).isClosed using 1
    ext r
    constructor
    · rintro ⟨⟨s', h2, h3⟩, hr⟩
      exact ⟨(s', r), ⟨hr, h2.2, fun h4 => hd.subset ⟨h2, h3, h4⟩⟩, rfl⟩
    · rintro ⟨⟨s', r'⟩, ⟨hr, h2, h3⟩, rfl⟩
      have h4 : (s', z r') ∈ ladder g A B := ⟨hzAB _ hr, h2⟩
      exact ⟨⟨s', h4, (huv h4).resolve_right h3⟩, hr⟩
  have h0 : (0 : ℝ) ∈ C := ⟨s, by simpa [z] using hs⟩
  have := hC.Icc_subset_of_forall_exists_gt h0 fun r hr t ht => ?_
  · simpa [z, C] using this (right_mem_Icc.2 zero_le_one)
  obtain ⟨⟨s₁, h2, h3⟩, hr⟩ := hr
  have hgs : g s₁ ≠ 1 := fun h => hxy r hr ((one_mul _).symm.trans (h ▸ h2.2))
  obtain ⟨U, hU, W, hW, hUW⟩ := mem_nhds_prod_iff.1 (hu.mem_nhds h3)
  have h4 := eventually_exists_eq_mul_exp hg h1 (hreg _ hgs) hU
  have h5 : Tendsto (fun r' => z r - z r') (𝓝[>] r) (𝓝 0) := by
    have : Tendsto (fun r' => z r - z r') (𝓝 r) (𝓝 (z r - z r)) := by
      exact (continuous_const.sub hz).tendsto r
    rw [sub_self] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h6 : ∀ᶠ r' in 𝓝[>] r, z r' ∈ W :=
    (hz.continuousAt.mono_left nhdsWithin_le_nhds).eventually hW
  have h7 : ∀ᶠ r' in 𝓝[>] r, r' ∈ Ioc r (min t 1) :=
    Ioc_mem_nhdsGT (lt_min ht hr.2)
  obtain ⟨r', ⟨s', hs', hgs'⟩, hW', hr'⟩ := ((h5.eventually h4).and (h6.and h7)).exists
  refine ⟨r', ⟨s', ⟨hzAB r' ⟨hr.1.trans hr'.1.le, hr'.2.trans (min_le_right _ _)⟩, ?_⟩,
    hUW ⟨hs', hW'⟩⟩, hr'.1, hr'.2.trans (min_le_left _ _)⟩
  have h8 := h2.2
  simp only at h8 ⊢
  rw [hgs', mul_assoc, ← exp_add, ← h8]
  congr 2
  push_cast
  ring

/-- Between two sheets the exponential is not one. -/
private theorem exp_ne_one {k : ℤ} {x : ℝ}
    (hx : x ∈ Ioo (2 * Real.pi * k) (2 * Real.pi * (k + 1))) : exp (x * I) ≠ 1 := fun h => by
  obtain ⟨m, hm⟩ := exp_eq_one_iff.1 h
  have h1 : x = 2 * Real.pi * m := by
    have : (x : ℂ) = 2 * Real.pi * m := mul_right_cancel₀ I_ne_zero (hm.trans (by ring))
    exact_mod_cast this
  have h2 : k < m := by
    have := hx.1
    rw [h1] at this
    exact_mod_cast lt_of_mul_lt_mul_left this Real.two_pi_pos.le
  have h3 : m < k + 1 := by
    have := hx.2
    rw [h1] at this
    exact_mod_cast lt_of_mul_lt_mul_left this Real.two_pi_pos.le
  omega

/-- **The ladder is connected** when it is higher than one sheet. -/
theorem IsCrossing.isConnected_ladder [IsManifold (𝓡 2) ∞ S] [CompactSpace S] (hg : IsCrossing g b)
    (hAB : A + 2 * Real.pi < B) : IsConnected (ladder g A B) := by
  have hπ := Real.two_pi_pos
  have hexp : ∀ k : ℤ, exp ((2 * Real.pi * k : ℝ) * I) = 1 := fun k => by
    rw [exp_eq_one_iff]
    exact ⟨k, by push_cast; ring⟩
  -- the sheets
  have hsheet : ∀ {k : ℤ}, 2 * Real.pi * k ∈ Ioo A B → ∀ s, g s = 1 →
      (s, 2 * Real.pi * (k : ℝ)) ∈ ladder g A B :=
    fun {k} hk s hs => ⟨hk, by rw [hs, one_mul, hexp]⟩
  have hmem : ∀ {k : ℤ} {s : S}, (s, 2 * Real.pi * (k : ℝ)) ∈ ladder g A B → g s = 1 := by
    intro k s h
    have := h.2
    simp only at this
    rwa [hexp, mul_one] at this
  obtain ⟨s₁, hs₁⟩ := hg.isConnected.nonempty
  obtain ⟨c, hc, -⟩ := hg.exists_curve
  refine ⟨?_, isPreconnected_iff_subset_of_disjoint.2 fun u v hu hv huv hd => ?_⟩
  · let k : ℤ := ⌊A / (2 * Real.pi)⌋ + 1
    refine ⟨_, hsheet (k := k) ⟨?_, ?_⟩ s₁ hs₁⟩
    · have := Int.lt_floor_add_one (A / (2 * Real.pi))
      rw [div_lt_iff₀' hπ] at this
      simpa [k] using this
    · have := Int.floor_le (A / (2 * Real.pi))
      rw [le_div_iff₀' hπ] at this
      simp only [k]
      push_cast
      linarith
  have hmove : ∀ {u v : Set (S × ℝ)}, IsOpen u → IsOpen v → ladder g A B ⊆ u ∪ v →
      ladder g A B ∩ (u ∩ v) = ∅ → ∀ {k m : ℤ} {x : ℝ} {s : S}, (s, x) ∈ ladder g A B ∩ u →
      x ∈ Ioo (2 * Real.pi * k) (2 * Real.pi * (k + 1)) → m = k ∨ m = k + 1 →
      2 * Real.pi * m ∈ Ioo A B → ∃ s', (s', 2 * Real.pi * (m : ℝ)) ∈ ladder g A B ∩ u := by
    intro u v hu hv huv hd k m x s hs hx hm hmAB
    refine exists_mem_ladder hg.contMDiff hg.norm_eq_one hg.mfderiv_ne_zero hu hv huv hd hs.1.1 hmAB
      (fun r hr => exp_ne_one (k := k) ?_) hs
    have h1 : 0 < 1 - r := sub_pos.2 hr.2
    rcases hm with rfl | rfl
    · constructor <;> nlinarith [hx.1, hx.2, hr.1]
    · push_cast
      constructor <;> nlinarith [hx.1, hx.2, hr.1]
  have hall : ∀ {u v : Set (S × ℝ)}, IsOpen u → IsOpen v → ladder g A B ⊆ u ∪ v →
      ladder g A B ∩ (u ∩ v) = ∅ → ∀ {k : ℤ} {s : S},
      (s, 2 * Real.pi * (k : ℝ)) ∈ ladder g A B ∩ u → ∀ s', g s' = 1 →
      (s', 2 * Real.pi * (k : ℝ)) ∈ u := by
    intro u v hu hv huv hd k s hs s' hs'
    have hcont : Continuous fun s : S => (s, 2 * Real.pi * (k : ℝ)) := by fun_prop
    rcases isPreconnected_iff_subset_of_disjoint.1 hg.isConnected.isPreconnected _ _
      (hu.preimage hcont) (hv.preimage hcont) (fun s' hs' => huv (hsheet hs.1.1 s' hs'))
      (eq_empty_of_forall_notMem fun s' h => hd.subset ⟨hsheet hs.1.1 s' h.1, h.2⟩) with h | h
    · exact h hs'
    · exact (hd.subset ⟨hs.1, hs.2, h (hmem hs.1)⟩).elim
  have hclimb : ∀ {u v : Set (S × ℝ)}, IsOpen u → IsOpen v → ladder g A B ⊆ u ∪ v →
      ladder g A B ∩ (u ∩ v) = ∅ → ∀ {k l : ℤ}, k ≤ l → 2 * Real.pi * l ∈ Ioo A B → ∀ {s : S},
      (s, 2 * Real.pi * (k : ℝ)) ∈ ladder g A B ∩ u → ∀ s', g s' = 1 →
      (s', 2 * Real.pi * (l : ℝ)) ∈ u := by
    intro u v hu hv huv hd k l hkl hl s hs
    induction l, hkl using Int.leInduction with
    | base => exact hall hu hv huv hd hs
    | succ l hkl ih =>
      push_cast at hl
      have hl' : 2 * Real.pi * l ∈ Ioo A B := ⟨hs.1.1.1.trans_le
        (mul_le_mul_of_nonneg_left (by exact_mod_cast hkl) hπ.le), by linarith [hl.2]⟩
      have hz : (c 0, 2 * Real.pi * l + Real.pi) ∈ ladder g A B := by
        refine ⟨⟨by linarith [hl'.1, Real.pi_pos], by linarith [hl.2, Real.pi_pos]⟩, ?_⟩
        simp only
        rw [show g (c 0) = -1 from hc.mem 0, ofReal_add, add_mul, exp_add, hexp, exp_pi_mul_I]
        norm_num
      have hzl : 2 * Real.pi * l + Real.pi ∈ Ioo (2 * Real.pi * l) (2 * Real.pi * (l + 1)) :=
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      rcases huv hz with h | h
      · obtain ⟨s', hs'⟩ := hmove hu hv huv hd ⟨hz, h⟩ hzl (Or.inr rfl) (by push_cast; exact hl)
        exact hall hu hv huv hd hs'
      · obtain ⟨s', hs'⟩ := hmove hv hu (union_comm u v ▸ huv) (inter_comm u v ▸ hd) ⟨hz, h⟩ hzl
          (Or.inl rfl) hl'
        exact (hd.subset ⟨hs'.1, ih hl' s' (hmem hs'.1), hs'.2⟩).elim
  have hreach : ∀ {u v : Set (S × ℝ)}, IsOpen u → IsOpen v → ladder g A B ⊆ u ∪ v →
      ladder g A B ∩ (u ∩ v) = ∅ → ∀ {p : S × ℝ}, p ∈ ladder g A B ∩ u →
      ∃ (k : ℤ) (s : S), (s, 2 * Real.pi * (k : ℝ)) ∈ ladder g A B ∩ u := by
    rintro u v hu hv huv hd ⟨s, x⟩ hp
    let k : ℤ := ⌊x / (2 * Real.pi)⌋
    have h1 : 2 * Real.pi * k ≤ x := (le_div_iff₀' hπ).1 (Int.floor_le _)
    have h2 : x < 2 * Real.pi * (k + 1) := (div_lt_iff₀' hπ).1 (Int.lt_floor_add_one _)
    rcases h1.eq_or_lt with h3 | h3
    · exact ⟨k, s, h3 ▸ hp⟩
    · by_cases h4 : A < 2 * Real.pi * k
      · exact ⟨k, hmove hu hv huv hd hp ⟨h3, h2⟩ (Or.inl rfl) ⟨h4, h1.trans_lt hp.1.1.2⟩⟩
      · refine ⟨k + 1, hmove hu hv huv hd hp ⟨h3, h2⟩ (Or.inr rfl) ?_⟩
        push_cast
        exact ⟨hp.1.1.1.trans h2, by linarith⟩
  by_contra! h
  obtain ⟨⟨p, hp, hpu⟩, q, hq, hqv⟩ := And.imp not_subset.1 not_subset.1 h
  have huv' := union_comm u v ▸ huv
  have hd' := inter_comm u v ▸ hd
  obtain ⟨k, s, hs⟩ := hreach hu hv huv hd ⟨hq, (huv hq).resolve_right hqv⟩
  obtain ⟨l, s', hs'⟩ := hreach hv hu huv' hd' ⟨hp, (huv hp).resolve_left hpu⟩
  rcases le_total k l with hkl | hkl
  · exact hd.subset ⟨hs'.1, hclimb hu hv huv hd hkl hs'.1.1 hs s' (hmem hs'.1), hs'.2⟩
  · exact hd.subset ⟨hs.1, hs.2, hclimb hv hu huv' hd' hkl hs.1.1 hs' s (hmem hs.1)⟩

end FurtherProofs.PropertyP
