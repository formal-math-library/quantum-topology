/-
Lemmas only: the closed strands of closing data over one period are the arcs of the tangle.
-/
import Canon.Lemmas.Knot.TangleClosure.Closing
import Canon.Lemmas.Knot.TangleClosure.Existence

/-!
# The arcs of a tangle as segments of its closed strands

If closing data has the arcs of an upward string link at time `0`, its strands meet the slab
between the heights `0` and `1` in those arcs only, run upwards.

## Main results

* `FloerLinks.GrigsbyNi.curve_zero_eq_arc`
* `FloerLinks.GrigsbyNi.mem_Icc_of_height_mem`
* `FloerLinks.GrigsbyNi.exists_strand_param`
-/

noncomputable section

open Set Knot
open scoped ContDiff

namespace FloerLinks.GrigsbyNi

variable {n : ℕ} (D : ClosingData n)

/-- Over one period a closed strand at time `0` is its arc. -/
theorem curve_zero_eq_arc (i : Fin n) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    D.strandFamily.curve 0 i s = D.family.arc 0 i s := by
  have he := D.margins.eps_pos
  have heζ := D.margins.eps_lt
  have hζ := D.margins.zeta_lt
  have hw : ClosingData.mainTime 0 = 0 := by
    simp [ClosingData.mainTime, Real.smoothTransition.zero_of_nonpos]
  have hq : D.lineSlope 0 = D.slope := by
    simp [ClosingData.lineSlope, Real.smoothTransition.zero]
  have hb : ∀ j, ∀ r ∈ Icc (0 : ℝ) 1, D.block 0 j r = D.family.arc 0 j r := by
    intro j r hr
    have ht : D.time 0 r = 0 := by simp [ClosingData.time, hw]
    refine Prod.ext (by simp [ClosingData.block, ht]) ?_
    have hZ := D.slopeZone 0 j
    rw [hw, hq] at hZ
    simp only [ClosingData.block, hw, hq]
    rcases le_or_gt r (3 * D.eps) with h | h
    · rw [hZ.blend_of_le_half (by linarith [D.linear.zone_le]),
        D.linear.bottom j r ⟨hr.1, by linarith⟩]
      ring
    rcases le_or_gt (1 - 3 * D.eps) r with h' | h'
    · have hf := hZ.flip.blend_of_le_half (s := 1 - r) (by linarith [D.linear.zone_le])
      rw [blendHeight_reflectHeight, reflectHeight, sub_sub_cancel,
        D.linear.top j r ⟨by linarith, hr.2⟩] at hf
      rw [D.linear.top j r ⟨by linarith, hr.2⟩]
      linarith
    · exact hZ.blend_of_mem h.le h'.le
  change D.curve 0 i s = _
  rcases hs.2.eq_or_lt with rfl | h1
  · have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
    simp only [ClosingData.curve, Int.floor_one, Int.fract_one, zpow_one, hb _ 0 h0]
    exact Prod.ext (D.feet i).symm (by simp [D.family.height_zero, D.family.height_one])
  · simp [ClosingData.curve, Int.floor_eq_zero_iff.2 ⟨hs.1, h1⟩,
      Int.fract_eq_self.2 ⟨hs.1, h1⟩, hb i s hs]

/-- A closed strand is in the slab only during the period `[0, 1]`. -/
theorem mem_Icc_of_height_mem (i : Fin n) {u : ℝ}
    (h : (D.strandFamily.curve 0 i u).2 ∈ Icc (0 : ℝ) 1) : u ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨j, hj⟩ : ∃ j, D.strandFamily.curve 0 i u =
      ((D.strandFamily.curve 0 j (Int.fract u)).1,
        (D.strandFamily.curve 0 j (Int.fract u)).2 + ⌊u⌋) := by
    refine ⟨(D.strandFamily.next ^ ⌊u⌋) i, ?_⟩
    rw [← D.strandFamily.curve_add_int 0 ⌊u⌋ i (Int.fract u), Int.fract_add_floor]
  have hr : Int.fract u ∈ Ico (0 : ℝ) 1 := ⟨Int.fract_nonneg u, Int.fract_lt_one u⟩
  have hbd := D.strandFamily.height_mem 0 j _ hr
  rw [hj] at h
  obtain ⟨h0, h1⟩ := h
  simp only at h0 h1
  have hk0 : 0 ≤ ⌊u⌋ := by
    by_contra hk
    have : (⌊u⌋ : ℝ) ≤ -1 := by exact_mod_cast (show ⌊u⌋ ≤ -1 by omega)
    linarith [hbd.2]
  refine ⟨le_trans (Int.cast_nonneg hk0) (Int.floor_le u), ?_⟩
  rcases hk0.eq_or_lt with hk | hk
  · have := Int.lt_floor_add_one u
    rw [← hk] at this
    push_cast at this
    linarith
  · have hk1 : (1 : ℝ) ≤ (⌊u⌋ : ℝ) := by exact_mod_cast hk
    have hfl : (⌊u⌋ : ℝ) = 1 := by linarith [hbd.1]
    have hh : (D.strandFamily.curve 0 j (Int.fract u)).2 = 0 := by linarith [hbd.1]
    rcases hr.1.eq_or_lt with hf | hf
    · linarith [Int.fract_add_floor u]
    · rw [curve_zero_eq_arc D j ⟨hf.le, hr.2.le⟩] at hh
      exact absurd hh (D.family.isArcMotion.mem_openCylinder 0 j _ ⟨hf, hr.2⟩).2.1.ne'

/-- **The arcs are segments of the strands.** -/
theorem exists_strand_param (T : BalancedTangle n 0) (hT : T.IsUpwardOriented)
    (hD : D.family.carrier 0 = T.carrier) :
    ∃ (σ : Equiv.Perm (Fin n)) (φ : Fin n → ℝ → ℝ), ∀ i,
      ContDiffOn ℝ ∞ (φ i) (Icc 0 1) ∧ MapsTo (φ i) (Icc 0 1) (Icc 0 1) ∧ φ i 0 = 0 ∧ φ i 1 = 1 ∧
      (∀ t ∈ Icc (0 : ℝ) 1, 0 < derivWithin (φ i) (Icc 0 1) t) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, T.arc i t = D.strandFamily.curve 0 (σ i) (φ i t) := by
  classical
  set E := D.strandFamily
  set K : Fin n → Set (ℂ × ℝ) := fun j => E.curve 0 j '' Icc (0 : ℝ) 1
  have hKarc : ∀ j, K j = D.family.arc 0 j '' Icc (0 : ℝ) 1 := fun j =>
    image_congr fun s hs => curve_zero_eq_arc D j hs
  have hKc : ∀ j, IsClosed (K j) := fun j =>
    (isCompact_Icc.image (E.contDiff_curve 0 j).continuous).isClosed
  have hKdisj : Pairwise fun a b => Disjoint (K a) (K b) := by
    intro a b hab
    rw [hKarc, hKarc, disjoint_left]
    rintro _ ⟨s, hs, rfl⟩ ⟨r, hr, he⟩
    exact hab (D.family.isArcMotion.injective 0 b a r hr s hs he).1.symm
  have hcov : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ∃ j, T.arc i t ∈ K j := fun i t ht => by
    have hmem : T.arc i t ∈ D.family.carrier 0 := by
      rw [hD]
      exact Or.inl (mem_iUnion.2 ⟨i, t, ht, rfl⟩)
    obtain ⟨j, hj⟩ := mem_iUnion.1 hmem
    exact ⟨j, (hKarc j).symm ▸ hj⟩
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  choose σ hσ using fun i => hcov i 0 h0
  have himg : ∀ i, MapsTo (T.arc i) (Icc 0 1) (K (σ i)) := fun i t ht => by
    by_contra hne
    obtain ⟨j, hj⟩ := hcov i t ht
    have hsplit := (isPreconnected_Icc (a := (0 : ℝ)) (b := 1)).image (T.arc i)
      (T.arc_contDiff i).continuous.continuousOn
    rw [isPreconnected_closed_iff] at hsplit
    obtain ⟨x, -, hx, hx'⟩ := hsplit (K (σ i)) (⋃ a ∈ {a | a ≠ σ i}, K a) (hKc _)
      ((toFinite _).isClosed_biUnion fun a _ => hKc a)
      (by
        rintro _ ⟨r, hr, rfl⟩
        obtain ⟨a, ha⟩ := hcov i r hr
        rcases eq_or_ne a (σ i) with rfl | hne'
        · exact Or.inl ha
        · exact Or.inr (mem_biUnion hne' ha))
      ⟨_, mem_image_of_mem _ h0, hσ i⟩
      ⟨_, mem_image_of_mem _ ht, mem_biUnion (show j ≠ σ i from fun e => hne (e ▸ hj)) hj⟩
    obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.1 hx'
    exact disjoint_left.1 (hKdisj ha) hxa hx
  have hcinj : ∀ j, InjOn (E.curve 0 j) (Icc 0 1) := fun j s hs r hr he => by
    rw [curve_zero_eq_arc D j hs, curve_zero_eq_arc D j hr] at he
    exact (D.family.isArcMotion.injective 0 j j s hs r hr he).2
  -- an arc runs between the ends of its strand, upwards
  have hends : ∀ i, T.arc i 0 = E.curve 0 (σ i) 0 ∧ T.arc i 1 = E.curve 0 (σ i) 1 := fun i => by
    have hend : ∀ t ∈ Icc (0 : ℝ) 1, (T.arc i t).2 = 0 ∧ T.arc i t = E.curve 0 (σ i) 0 ∨
        (T.arc i t).2 = 1 ∧ T.arc i t = E.curve 0 (σ i) 1 ∨
        (T.arc i t).2 ≠ 0 ∧ (T.arc i t).2 ≠ 1 := fun t ht => by
      obtain ⟨s, hs, he⟩ := himg i ht
      rw [← he, curve_zero_eq_arc D _ hs]
      rcases hs.1.eq_or_lt with rfl | hs0
      · exact Or.inl ⟨D.family.height_zero 0 _, (curve_zero_eq_arc D _ hs).symm⟩
      rcases hs.2.eq_or_lt with rfl | hs1
      · exact Or.inr (Or.inl ⟨D.family.height_one 0 _, (curve_zero_eq_arc D _ hs).symm⟩)
      have hmem := (D.family.isArcMotion.mem_openCylinder 0 (σ i) s ⟨hs0, hs1⟩).2
      exact Or.inr (Or.inr ⟨hmem.1.ne', hmem.2.ne⟩)
    constructor
    · rcases hend 0 h0 with ⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩
      · exact h
      · rw [(hT i).1] at h; exact absurd h zero_ne_one
      · exact absurd (hT i).1 h
    · rcases hend 1 h1 with ⟨h, -⟩ | ⟨-, h⟩ | ⟨-, h⟩
      · rw [(hT i).2] at h; exact absurd h one_ne_zero
      · exact h
      · exact absurd (hT i).2 h
  have hσinj : Function.Injective σ := fun i i' h =>
    (T.arc_injective i i' 0 h0 0 h0 ((hends i).1.trans (h ▸ (hends i').1.symm))).1
  have hd : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, derivWithin (T.arc i) (Icc 0 1) t ≠ 0 := fun i t ht => by
    rw [((T.arc_contDiff i).differentiable (by simp) t).derivWithin
      (uniqueDiffOn_Icc zero_lt_one t ht)]
    exact T.arc_deriv_ne_zero i t ht
  choose φ hφ hφm hφe hφd hφs hφends using fun i =>
    exists_reparam_arc (E.contDiff_curve 0 (σ i)) (fun t _ => E.deriv_ne_zero 0 (σ i) t)
      (hcinj (σ i)) (T.arc_contDiff i).contDiffOn (hd i) (himg i) (Or.inl (hends i))
  refine ⟨Equiv.ofBijective σ (Finite.injective_iff_bijective.1 hσinj), φ, fun i => ?_⟩
  have hinj : InjOn (φ i) (Icc 0 1) := fun t ht t' ht' h => (T.arc_injective i i t ht t' ht'
    (by rw [hφe i t ht, hφe i t' ht', h])).2
  have hval : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, T.arc i t = E.curve 0 (σ i) s → φ i t = s :=
    fun t ht s hs h => hcinj (σ i) (hφm i ht) hs ((hφe i t ht).symm.trans h)
  have e0 := hval 0 h0 0 h0 (hends i).1
  have e1 := hval 1 h1 1 h1 (hends i).2
  have hmono := (hφ i).continuousOn.strictMonoOn_of_injOn_Icc zero_le_one
    (by rw [e0, e1]; exact zero_le_one) hinj
  exact ⟨hφ i, hφm i, e0, e1, fun t ht => lt_of_le_of_ne hmono.monotoneOn.derivWithin_nonneg
    (hφd i t ht).symm, hφe i⟩

end FloerLinks.GrigsbyNi

end
