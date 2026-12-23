/-
Thin neighbourhoods of the lattice lines of the plane on which periodic maps are injective.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.TwoHandles.TorusSwap

/-!
# Neighbourhoods of the lattice lines

The angle in `[-π, π)` congruent to a given one is smooth away from the odd half turns, so a
smooth function that vanishes near them may be continued periodically.  A map of the plane with
the lattice as periods that is injective modulo the lattice on the lattice lines and injective
near each of their points is injective modulo the lattice on a thin neighbourhood of the lines.

## Main definitions

* `FloerTheory.AbsoluteGrading.centred`: the centred angle.
* `FloerTheory.AbsoluteGrading.latticeLines`: the lines.

## Main results

* `FloerTheory.AbsoluteGrading.contDiff_comp_centred`: periodic continuation.
* `FloerTheory.AbsoluteGrading.exists_cross_subset`: thin neighbourhoods in an open set.
* `FloerTheory.AbsoluteGrading.exists_cross_injective`: injectivity near the lines.
-/

open scoped ContDiff Topology Real
open Set Function Filter

noncomputable section

namespace FloerTheory.AbsoluteGrading

/-- The angle in `[-π, π)` congruent to the given one. -/
def centred (x : ℝ) : ℝ :=
  toIcoMod Real.two_pi_pos (-π) x

/-- It differs from the angle by whole turns. -/
theorem exists_centred_add (x : ℝ) : ∃ m : ℤ, x = centred x + m * (2 * π) :=
  ⟨toIcoDiv Real.two_pi_pos (-π) x, by
    rw [← zsmul_eq_mul, centred, toIcoMod_add_toIcoDiv_zsmul]⟩

/-- It lies within half a turn of zero. -/
theorem centred_mem (x : ℝ) : -π ≤ centred x ∧ centred x < π := by
  have h := toIcoMod_mem_Ico Real.two_pi_pos (-π) x
  exact ⟨h.1, h.2.trans_le (by linarith)⟩

/-- It has a whole turn as period. -/
@[simp] theorem centred_add_turns (x : ℝ) (m : ℤ) : centred (x + m * (2 * π)) = centred x := by
  simp [centred, ← zsmul_eq_mul]

/-- An angle within half a turn of zero is centred. -/
theorem centred_of_mem {x : ℝ} (h : -π ≤ x ∧ x < π) : centred x = x :=
  (toIcoMod_eq_self Real.two_pi_pos).2 ⟨h.1, by linarith [h.2]⟩

/-- It does not change the sine of the half up to sign. -/
theorem abs_sin_half_centred (x : ℝ) :
    |Real.sin (centred x / 2)| = |Real.sin (x / 2)| := by
  obtain ⟨m, hm⟩ := exists_centred_add x
  conv_rhs => rw [hm, show (centred x + m * (2 * π)) / 2 = centred x / 2 + (m : ℤ) * π by ring,
    Real.sin_add_int_mul_pi, abs_mul, abs_neg_one_zpow, one_mul]

/-- Away from the odd half turns it is locally a translation. -/
theorem eventually_centred_eq {x : ℝ} (hx : centred x ≠ -π) :
    ∃ m : ℤ, ∀ᶠ y in 𝓝 x, centred y = y - m * (2 * π) := by
  obtain ⟨m, hm⟩ := exists_centred_add x
  refine ⟨m, ?_⟩
  obtain ⟨h1, h2⟩ := centred_mem x
  have h1' : -π < centred x := h1.lt_of_ne (Ne.symm hx)
  filter_upwards [Ioo_mem_nhds (show (m : ℝ) * (2 * π) - π < x by linarith)
    (show x < (m : ℝ) * (2 * π) + π by linarith)] with y hy
  have := centred_add_turns (y - m * (2 * π)) m
  rw [sub_add_cancel] at this
  rw [this, centred_of_mem ⟨by linarith [hy.1], by linarith [hy.2]⟩]

/-- Near the odd half turns it is nearly a half turn. -/
theorem eventually_le_abs_centred {x : ℝ} (hx : centred x = -π) :
    ∀ᶠ y in 𝓝 x, π - 1 ≤ |centred y| := by
  obtain ⟨m, hm⟩ := exists_centred_add x
  rw [hx] at hm
  have hπ := Real.pi_gt_three
  filter_upwards [Ioo_mem_nhds (show x - 1 < x by linarith) (show x < x + 1 by linarith)] with y hy
  rcases le_or_gt x y with h | h
  · have := centred_add_turns (y - m * (2 * π)) m
    rw [sub_add_cancel] at this
    rw [this, centred_of_mem ⟨by linarith, by linarith [hy.2]⟩,
      abs_of_nonpos (by linarith [hy.2])]
    linarith [hy.2]
  · have := centred_add_turns (y - (m - 1 : ℤ) * (2 * π)) (m - 1)
    rw [sub_add_cancel] at this
    push_cast at this
    rw [this, centred_of_mem ⟨by linarith [hy.1], by linarith⟩,
      abs_of_nonneg (by linarith [hy.1])]
    linarith [hy.1]

/-- **Periodic continuation.**  A smooth function that vanishes where the first coordinate is
nearly a half turn is smooth after centring this coordinate. -/
theorem contDiff_comp_centred {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ × ℝ → E} (hf : ContDiff ℝ ∞ f) (h0 : ∀ p : ℝ × ℝ, π - 1 ≤ |p.1| → f p = 0) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => f (centred p.1, p.2) := by
  rw [contDiff_iff_contDiffAt]
  intro p
  by_cases h : centred p.1 = -π
  · refine (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq ?_
    filter_upwards [continuous_fst.continuousAt.tendsto.eventually (eventually_le_abs_centred h)]
      with q hq
    exact h0 _ hq
  · obtain ⟨m, hm⟩ := eventually_centred_eq h
    refine ((hf.comp ((contDiff_fst.sub contDiff_const (g := fun _ => (m : ℝ) * (2 * π))).prodMk
      contDiff_snd)).contDiffAt).congr_of_eventuallyEq ?_
    filter_upwards [continuous_fst.continuousAt.tendsto.eventually hm] with q hq
    simp [hq]

/-- The two families of lattice lines. -/
def latticeLines : Set (ℝ × ℝ) :=
  {p | (∃ m : ℤ, p.1 = m * (2 * π)) ∨ ∃ n : ℤ, p.2 = n * (2 * π)}

/-- The lines are where the sine of a half coordinate vanishes. -/
theorem sin_half_eq_zero_iff (x : ℝ) : Real.sin (x / 2) = 0 ↔ ∃ m : ℤ, x = m * (2 * π) := by
  rw [Real.sin_eq_zero_iff]
  exact exists_congr fun m => ⟨fun h => by linarith, fun h => by linarith⟩

/-- The plane point with both coordinates centred differs by a lattice vector. -/
theorem isLatticeVector_sub_centred (p : ℝ × ℝ) :
    IsLatticeVector (p - (centred p.1, centred p.2)) := by
  obtain ⟨m, hm⟩ := exists_centred_add p.1
  obtain ⟨n, hn⟩ := exists_centred_add p.2
  exact ⟨m, n, Prod.ext (by simp only [Prod.fst_sub]; linarith)
    (by simp only [Prod.snd_sub]; linarith)⟩

/-- Lattice vectors add. -/
theorem IsLatticeVector.add {v w : ℝ × ℝ} (hv : IsLatticeVector v) (hw : IsLatticeVector w) :
    IsLatticeVector (v + w) := by
  obtain ⟨m, n, rfl⟩ := hv
  obtain ⟨m', n', rfl⟩ := hw
  exact ⟨m + m', n + n', Prod.ext (by simp; ring) (by simp; ring)⟩

/-- The opposite of a lattice vector is one. -/
theorem IsLatticeVector.neg {v : ℝ × ℝ} (hv : IsLatticeVector v) : IsLatticeVector (-v) := by
  obtain ⟨m, n, rfl⟩ := hv
  exact ⟨-m, -n, Prod.ext (by simp) (by simp)⟩

/-- A neighbourhood of the lines has the lattice as periods. -/
theorem mem_cross_iff_add {ε : ℝ} {v : ℝ × ℝ} (hv : IsLatticeVector v) (p : ℝ × ℝ) :
    p + v ∈ cross ε ↔ p ∈ cross ε := by
  obtain ⟨m, n, rfl⟩ := hv
  simp only [cross, mem_ofPred_eq, Prod.fst_add, Prod.snd_add]
  rw [← abs_sin_half_centred (p.1 + _), ← abs_sin_half_centred (p.2 + _), centred_add_turns,
    centred_add_turns, abs_sin_half_centred, abs_sin_half_centred]

/-- Every open set with the lattice as periods that holds the lines holds a thin neighbourhood
of them. -/
theorem exists_cross_subset {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hlU : latticeLines ⊆ U)
    (hper : ∀ p v, IsLatticeVector v → p ∈ U → p + v ∈ U) :
    ∃ ε : ℝ, 0 < ε ∧ cross ε ⊆ U := by
  set B : Set (ℝ × ℝ) := Icc (-π) π ×ˢ Icc (-π) π with hB
  have hBc : IsCompact B := isCompact_Icc.prod isCompact_Icc
  have hlines : latticeLines = {p | Real.sin (p.1 / 2) = 0} ∪ {p | Real.sin (p.2 / 2) = 0} := by
    ext p
    simp only [latticeLines, mem_ofPred_eq, mem_union, sin_half_eq_zero_iff]
  set m : ℝ × ℝ → ℝ := fun p => min |Real.sin (p.1 / 2)| |Real.sin (p.2 / 2)|
  have hm : Continuous m := by fun_prop
  obtain ⟨ε, hε, hεK⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ p ∈ B \ (U), ε ≤ m p := by
    rcases (B \ (U)).eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, fun p hp => by simp [h] at hp⟩
    obtain ⟨p₀, hp₀, hmin⟩ :=
      (hBc.diff hU).exists_isMinOn h hm.continuousOn
    refine ⟨m p₀, lt_of_le_of_ne (le_min (abs_nonneg _) (abs_nonneg _)) fun h0 => hp₀.2 ?_,
      fun p hp => hmin hp⟩
    have hl : p₀ ∈ latticeLines := by
      rw [hlines]
      rcases min_choice |Real.sin (p₀.1 / 2)| |Real.sin (p₀.2 / 2)| with e | e
      · exact Or.inl (abs_eq_zero.1 (e ▸ h0.symm))
      · exact Or.inr (abs_eq_zero.1 (e ▸ h0.symm))
    exact hlU hl
  have hin : ∀ p ∈ cross ε, (centred p.1, centred p.2) ∈ U := fun p hp => by
    by_contra h
    have hb : (centred p.1, centred p.2) ∈ B :=
      ⟨⟨(centred_mem _).1, (centred_mem _).2.le⟩, (centred_mem _).1, (centred_mem _).2.le⟩
    have := hεK _ ⟨hb, h⟩
    simp only [m, abs_sin_half_centred, le_min_iff] at this
    rcases hp with hp | hp <;> linarith [this.1, this.2]
  refine ⟨ε, hε, fun p hp => ?_⟩
  have := hper _ _ (isLatticeVector_sub_centred p) (hin p hp)
  rwa [add_sub_cancel] at this

/-- **Injectivity near the lines.**  A periodic map that is injective modulo the lattice on the
lines and injective near each point of theirs is so on a thin neighbourhood of them. -/
theorem exists_cross_injective {X : Type*} [TopologicalSpace X] [T2Space X] {Ψ : ℝ × ℝ → X}
    (hper : ∀ p v, IsLatticeVector v → Ψ (p + v) = Ψ p)
    (hcont : ∀ p ∈ latticeLines, ContinuousAt Ψ p)
    (hloc : ∀ p ∈ latticeLines, ∃ U ∈ 𝓝 p, InjOn Ψ U)
    (hinj : ∀ p ∈ latticeLines, ∀ q ∈ latticeLines, Ψ p = Ψ q → IsLatticeVector (q - p)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ p ∈ cross ε, ∀ q ∈ cross ε, Ψ p = Ψ q → IsLatticeVector (q - p) := by
  set B : Set (ℝ × ℝ) := Icc (-π) π ×ˢ Icc (-π) π with hB
  have hBc : IsCompact B := isCompact_Icc.prod isCompact_Icc
  have hlines : latticeLines = {p | Real.sin (p.1 / 2) = 0} ∪ {p | Real.sin (p.2 / 2) = 0} := by
    ext p
    simp only [latticeLines, mem_ofPred_eq, mem_union, sin_half_eq_zero_iff]
  have hKc : IsCompact (B ∩ latticeLines) := hBc.inter_right <| by
    rw [hlines]
    exact (isClosed_eq (by fun_prop) continuous_const).union
      (isClosed_eq (by fun_prop) continuous_const)
  set O : Set ((ℝ × ℝ) × (ℝ × ℝ)) :=
    {r | Ψ r.1 = Ψ r.2 → IsLatticeVector (r.2 - r.1)} with hO
  have hnhd : ∀ r ∈ (B ∩ latticeLines) ×ˢ (B ∩ latticeLines), r ∈ interior O := by
    rintro ⟨p, q⟩ ⟨⟨-, hp⟩, -, hq⟩
    rw [mem_interior_iff_mem_nhds, nhds_prod_eq]
    by_cases he : Ψ p = Ψ q
    · obtain ⟨U, hU, hUi⟩ := hloc p hp
      have hv := hinj p hp q hq he
      have hsub : Tendsto (fun y : ℝ × ℝ => y - (q - p)) (𝓝 q) (𝓝 p) := by
        have : Continuous fun y : ℝ × ℝ => y - (q - p) := by fun_prop
        simpa using this.tendsto q
      refine mem_of_superset (prod_mem_prod hU (hsub hU)) ?_
      rintro ⟨a, b⟩ ⟨ha, hb⟩ hab
      have e : Ψ (b - (q - p)) = Ψ b := by
        rw [← hper (b - (q - p)) (q - p) hv, sub_add_cancel]
      have := hUi ha hb (hab.trans e.symm)
      simp only at this ⊢
      rw [this, sub_sub_cancel]
      exact hv
    · obtain ⟨U, V, hU, hV, hpU, hqV, hd⟩ := t2_separation he
      refine mem_of_superset (prod_mem_prod ((hcont p hp).preimage_mem_nhds (hU.mem_nhds hpU))
        ((hcont q hq).preimage_mem_nhds (hV.mem_nhds hqV))) ?_
      rintro ⟨a, b⟩ ⟨ha, hb⟩ hab
      exact absurd hb (fun h => disjoint_left.1 hd ha (show Ψ a ∈ V from hab ▸ h))
  obtain ⟨u, v, hu, hv, hKu, hKv, huv⟩ :=
    generalized_tube_lemma hKc hKc isOpen_interior hnhd
  -- a thin neighbourhood lies in the open sets
  obtain ⟨ε, hε, hεU⟩ := exists_cross_subset
    (U := ⋃ (w : ℝ × ℝ) (_ : IsLatticeVector w), (fun p => p + w) ⁻¹' (u ∩ v))
    (isOpen_iUnion fun w => isOpen_iUnion fun _ => (hu.inter hv).preimage (by fun_prop))
    (fun p hp => by
      refine mem_iUnion₂.2 ⟨_, (isLatticeVector_sub_centred p).neg, ?_⟩
      have hp' : (centred p.1, centred p.2) ∈ B ∩ latticeLines := by
        refine ⟨⟨⟨(centred_mem _).1, (centred_mem _).2.le⟩, (centred_mem _).1,
          (centred_mem _).2.le⟩, ?_⟩
        rw [hlines] at hp ⊢
        exact hp.imp (fun h => abs_eq_zero.1 ((abs_sin_half_centred _).trans (abs_eq_zero.2 h)))
          fun h => abs_eq_zero.1 ((abs_sin_half_centred _).trans (abs_eq_zero.2 h))
      simpa using (⟨hKu hp', hKv hp'⟩ : (centred p.1, centred p.2) ∈ u ∩ v))
    fun p w hw hp => by
      obtain ⟨w', hw', hp⟩ := mem_iUnion₂.1 hp
      refine mem_iUnion₂.2 ⟨w' + -w, hw'.add hw.neg, ?_⟩
      show p + w + (w' + -w) ∈ u ∩ v
      rwa [show p + w + (w' + -w) = p + w' by abel]
  refine ⟨ε, hε, fun p hp q hq hpq => ?_⟩
  obtain ⟨wp, hwp, hp⟩ := mem_iUnion₂.1 (hεU hp)
  obtain ⟨wq, hwq, hq⟩ := mem_iUnion₂.1 (hεU hq)
  have key := interior_subset (huv (mk_mem_prod hp.1 hq.2)) (by
    show Ψ (p + wp) = Ψ (q + wq)
    rw [hper p wp hwp, hper q wq hwq]
    exact hpq)
  rw [show q - p = q + wq - (p + wp) + (wp + -wq) by abel]
  exact IsLatticeVector.add key (hwp.add hwq.neg)

end FloerTheory.AbsoluteGrading
