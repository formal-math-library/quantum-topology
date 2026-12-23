/-
Changes of trivialisation over a neck come from both halves.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Charge.Match
import Canon.Lemmas.FurtherProofs.PropertyP.Count.FreePart
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.Reframe

/-!
# Changes of trivialisation over the neck of a union

Two halves are joined along a neck, and the union is connected.  Then every gauge transformation of
the slice is the quotient of two such transformations which extend over the halves, so that they do
not depend on the time on the necks.

## Main results

* `FurtherProofs.PropertyP.TwistedHalf.IsUnion.exists_eq_mul`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [MulAction (Fin 2 → ℤˣ) N]
  {f f' : Fin 3 → (y : N) → TangentSpace J y} {A A' : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]}

/-- A half is mapped to itself so that its neck after the time `1` goes to the slice at the time
`T`. -/
theorem TwistedHalf.exists_collapse (L : TwistedHalf f A c) {T : ℝ} (hT : 1 ≤ T) :
    ∃ S : L.toPiece → L.toPiece, ContMDiff (𝓡 4) (𝓡 4) ∞ S ∧
      (∀ (a : Fin 2 → ℤˣ) x, S (a • x) = a • S x) ∧ (∀ x, L.neckTime (S x) ≤ T) ∧
      ∀ t y, 1 ≤ t → S (L.neck (t, y)) = L.neck (T, y) := by
  have h := L.isProductEnd
  have hs : ContMDiff (𝓡 4) 𝓘(ℝ) ∞ L.neckTime := L.isNeckTimeFunction.contMDiff
  let ψ : ℝ → ℝ := fun t => t + Real.smoothTransition (2 * t - 1) * (T - t)
  have hψ : ContDiff ℝ ∞ ψ := contDiff_id.add ((Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const)).mul (contDiff_const.sub contDiff_id))
  have hψ0 : ∀ t ≤ 1 / 2, ψ t = t := fun t ht => by
    simp [ψ, Real.smoothTransition.zero_of_nonpos (x := 2 * t - 1) (by linarith)]
  have hψ1 : ∀ t, 1 ≤ t → ψ t = T := fun t ht => by
    simp [ψ, Real.smoothTransition.one_of_one_le (x := 2 * t - 1) (by linarith)]
  have hψ2 : ∀ t, 0 < t → 0 < ψ t ∧ ψ t ≤ T := fun t ht => by
    rcases le_total 1 t with h1 | h1
    · rw [hψ1 t h1]
      exact ⟨by linarith, le_rfl⟩
    · have h2 := Real.smoothTransition.nonneg (2 * t - 1)
      have h3 := Real.smoothTransition.le_one (2 * t - 1)
      have h4 : 0 ≤ T - t := by linarith
      exact ⟨add_pos_of_pos_of_nonneg ht (mul_nonneg h2 h4), by
        linarith [mul_le_of_le_one_left h4 h3]⟩
  let S : L.toPiece → L.toPiece := fun x =>
    if 0 < L.neckTime x then L.neck (ψ (L.neckTime x), (L.neck.symm x).2) else x
  have hS : ∀ t y, 0 < t → S (L.neck (t, y)) = L.neck (ψ t, y) := fun t y ht => by
    have h1 : L.neckTime (L.neck (t, y)) = t := h.height (t, y) ht
    simp only [S, h1, if_pos ht, L.neck.left_inv (h.mem_source (p := (t, y)) ht)]
  have hS0 : ∀ x, L.neckTime x ≤ 1 / 2 → S x = x := fun x hx => by
    rcases lt_or_ge 0 (L.neckTime x) with h1 | h1
    · obtain ⟨y, hy⟩ := h.isNeckEnd.exists_eq x h1
      rw [← hy, hS _ y h1, hψ0 _ hx]
    · exact if_neg h1.not_gt
  refine ⟨S, fun x => ?_, fun a x => ?_, fun x => ?_, fun t y ht => ?_⟩
  · rcases lt_or_ge (L.neckTime x) (1 / 2) with h1 | h1
    · refine contMDiffAt_id.congr_of_eventuallyEq ?_
      filter_upwards [hs.continuous.continuousAt.eventually_lt_const h1] with y hy
      exact hS0 y hy.le
    · have h0 : 0 < L.neckTime x := by linarith
      have h2 : x ∈ L.neck.target := by
        rw [h.target_eq]
        exact h0
      have h3 : ContMDiffAt (𝓡 4) (𝓡 4) ∞
          (fun x => L.neck (ψ (L.neckTime x), (L.neck.symm x).2)) x :=
        (h.contMDiffAt (p := (ψ (L.neckTime x), (L.neck.symm x).2)) (hψ2 _ h0).1).comp x
          ((hψ.comp_contMDiff hs x).prodMk (contMDiffAt_snd.comp x
            (h.contMDiffOn_symm.contMDiffAt (L.neck.open_target.mem_nhds h2))))
      refine h3.congr_of_eventuallyEq ?_
      filter_upwards [hs.continuous.continuousAt.eventually_const_lt h0] with y hy using if_pos hy
  · rcases lt_or_ge 0 (L.neckTime x) with h1 | h1
    · obtain ⟨y, hy⟩ := h.isNeckEnd.exists_eq x h1
      rw [← hy, ← h.smul a _ y h1, hS _ _ h1, hS _ _ h1, h.smul a _ y (hψ2 _ h1).1]
    · rw [hS0 x (by linarith), hS0 _ (by rw [L.isNeckTimeFunction.smul]; linarith)]
  · rcases lt_or_ge 0 (L.neckTime x) with h1 | h1
    · obtain ⟨y, hy⟩ := h.isNeckEnd.exists_eq x h1
      rw [← hy, hS _ _ h1]
      exact (h.height _ (hψ2 _ h1).1).trans_le (hψ2 _ h1).2
    · rw [hS0 x (by linarith)]
      linarith
  · rw [hS t y (by linarith), hψ1 t ht]

/-- A function on a neighbourhood of one side of the neck gives a gauge transformation of the half,
which does not depend on the time on the neck. -/
theorem TwistedHalf.exists_mem_gaugeGroup (L : TwistedHalf f A c) {X : TwistedSpace}
    {i : OpenPartialHomeomorph L.toPiece X} {σ : X → ℝ} {T : ℝ} (hT : 1 ≤ T)
    (hi : IsNeckHalf (Fin 2 → ℤˣ) L.toPiece.frame X.frame i L.neckTime σ T) {u : X → ℍ[ℝ]}
    (hu : ∀ x, σ x < 1 / 2 → ContMDiffAt (𝓡 4) 𝓘(ℝ, ℍ[ℝ]) ∞ u x ∧ ‖u x‖ = 1 ∧
      ∀ a : Fin 2 → ℤˣ, u (a • x) * pairTwist a = pairTwist a * u x) :
    ∃ w ∈ gaugeGroup (𝓡 4) pairTwist, ∀ t y, 1 ≤ t →
      w (L.neck (t, y)) = u (i (L.neck (T, y))) := by
  obtain ⟨S, hS, hSG, hST, hS1⟩ := L.exists_collapse hT
  have h1 : ∀ x, L.neckTime (S x) < 2 * T := fun x => (hST x).trans_lt (by linarith)
  have h2 : ∀ x, S x ∈ i.source := fun x => by
    rw [hi.source_eq]
    exact h1 x
  have h3 : ∀ x, σ (i (S x)) < 1 / 2 := fun x => by
    rw [hi.apply_eq _ (h1 x)]
    linarith [hST x]
  refine ⟨fun x => u (i (S x)), ⟨fun x => (hu _ (h3 x)).1.comp x
    ((hi.identification.contMDiffOn.contMDiffAt (i.open_source.mem_nhds (h2 x))).comp x (hS x)),
    fun x => (hu _ (h3 x)).2.1, fun a x => ?_⟩,
    fun t y ht => congrArg (fun z => u (i z)) (hS1 t y ht)⟩
  show u (i (S (a • x))) * pairTwist a = _
  rw [hSG, hi.map_smul a _ (h1 x)]
  exact (hu _ (h3 x)).2.2 a

/-- The neck of a half is compact up to each time. -/
theorem TwistedHalf.isCompact_neckTime_mem (L : TwistedHalf f A c) {T : ℝ} (hT : 0 ≤ T) :
    IsCompact {x | L.neckTime x ∈ Icc 0 T} := by
  refine (L.isCompact_le T).of_isClosed_subset
    (isClosed_Icc.preimage L.isNeckTimeFunction.contMDiff.continuous) fun x hx => ⟨?_, hx.2⟩
  by_contra h1
  have h2 := L.neckTime_eq_of_time x (hT.trans_lt (not_le.1 h1))
  linarith [hx.1]

/-- **A change of trivialisation over the neck** of a connected union is a quotient of such changes
which extend over the halves. -/
theorem TwistedHalf.IsUnion.exists_eq_mul {L : TwistedHalf f A c}
    {R : TwistedHalf f' A' c} {X : TwistedSpace} {i : OpenPartialHomeomorph L.toPiece X}
    {k : OpenPartialHomeomorph R.toPiece X} {T : ℝ} (h : TwistedHalf.IsUnion L R X i k T)
    (hX : X.IsConnected) {g : N → ℍ[ℝ]} (hg : g ∈ gaugeGroup J pairTwist) :
    ∃ u ∈ gaugeGroup (𝓡 4) pairTwist, ∃ v ∈ gaugeGroup (𝓡 4) pairTwist,
      ∃ w ∈ gaugeGroup J pairTwist, ∀ t y, 1 ≤ t →
        u (L.neck (t, y)) = g y * w y ∧ v (R.neck (t, y)) = w y := by
  have := hX.preconnectedSpace_carrier
  have : Nonempty (Fin X.card) := ⟨⟨0, hX.1⟩⟩
  have hT := h.one_le
  obtain ⟨σ, hσ⟩ := h.exists_isLongNeck
  have hiS : ∀ x, L.neckTime x < 2 * T → x ∈ i.source := fun x hx => by
    rwa [hσ.left.source_eq]
  have hkS : ∀ x, R.neckTime x < 2 * T → x ∈ k.source := fun x hx => by
    rwa [hσ.right.source_eq]
  have hLt : ∀ t y, 0 < t → L.neckTime (L.neck (t, y)) = t := fun t y =>
    L.isProductEnd.height (t, y)
  have hRt : ∀ t y, 0 < t → R.neckTime (R.neck (t, y)) = t := fun t y =>
    R.isProductEnd.height (t, y)
  have hneck : ∀ x, |σ x| < T → ∃ t, 0 < t ∧ t < 2 * T ∧ ∃ y, i (L.neck (t, y)) = x :=
    fun x hx => by
      have h1 : x ∈ i.target := by
        rw [hσ.left.target_eq]
        exact (abs_lt.1 hx).2
      have h2 := i.map_target h1
      rw [hσ.left.source_eq] at h2
      have h3 := hσ.left.apply_eq _ h2
      rw [i.right_inv h1] at h3
      have h4 : 0 < L.neckTime (i.symm x) := by linarith [(abs_lt.1 hx).1]
      obtain ⟨y, hy⟩ := L.isProductEnd.isNeckEnd.exists_eq _ h4
      exact ⟨_, h4, h2, y, by rw [hy, i.right_inv h1]⟩
  -- the time of the ends starts after the neck
  obtain ⟨τ, Φ, hΦ, hτ⟩ : ∃ (τ : X → ℝ) (Φ : Fin X.card → TorusEnd X.frame (Fin 2 → ℤˣ)),
      IsEndSystem τ Φ ∧ ∀ x, 0 < τ x → 1 ≤ |σ x| := by
    obtain ⟨r, hr⟩ := ((((L.isCompact_neckTime_mem (T := T) (by linarith)).image_of_continuousOn
      (i.continuousOn.mono fun x hx => hiS x (hx.2.trans_lt (by linarith)))).union
      ((R.isCompact_neckTime_mem (T := T) (by linarith)).image_of_continuousOn
      (k.continuousOn.mono fun x hx => hkS x (hx.2.trans_lt (by linarith))))).image
        X.isEndSystem.contMDiff.continuous).bddAbove
    refine ⟨_, _, (X.reframe X.isLocalFrameOn X.isTwist (le_max_right r 0)
      fun _ _ _ => rfl).isEndSystem, fun x hx => not_lt.1 fun h1 => ?_⟩
    have h2 : X.time x ≤ r := by
      obtain ⟨t, ht, ht', y, rfl⟩ := hneck x (h1.trans_le hT)
      refine hr ⟨_, ?_, rfl⟩
      rcases le_total t T with h3 | h3
      · exact Or.inl ⟨_, ⟨(hLt t y ht).symm ▸ ht.le, (hLt t y ht).symm ▸ h3⟩, rfl⟩
      · have h4 : 0 < 2 * T - t := by linarith
        rw [h.apply_neck t y ht ht']
        exact Or.inr ⟨_, ⟨(hRt _ y h4).symm ▸ h4.le, (hRt _ y h4).symm ▸ (by linarith)⟩, rfl⟩
    linarith [lateTime_pos_iff.1 hx, le_max_left r 0]
  let g₀ : X → ℍ[ℝ] := fun x => g (L.neck.symm (i.symm x)).2
  have hg₀ : ∀ t y, 0 < t → t < 2 * T → g₀ (i (L.neck (t, y))) = g y := fun t y ht ht' => by
    simp only [g₀, i.left_inv (hiS _ ((hLt t y ht).trans_lt ht')),
      L.neck.left_inv (L.isProductEnd.mem_source (p := (t, y)) ht)]
  obtain ⟨u, v, hu, hv, huv⟩ := hΦ.exists_eq_mul (g := g₀) X.isLocalFrameOn
    X.isTwist hσ.time.contMDiff hσ.time.smul hτ fun x hx => by
      obtain ⟨t, ht, ht', y, rfl⟩ := hneck x (hx.trans_le hT)
      have h1 := hiS _ ((hLt t y ht).trans_lt ht')
      have h2 := L.isProductEnd.mem_source (p := (t, y)) ht
      refine ⟨?_, hg.2.1 _, fun a => ?_⟩
      · have h3 := hσ.left.identification.contMDiffOn_symm.contMDiffAt
          (i.open_target.mem_nhds (i.map_source h1))
        have h4 := L.isProductEnd.contMDiffOn_symm.contMDiffAt
          (L.neck.open_target.mem_nhds (L.neck.map_source h2))
        rw [← i.left_inv h1] at h4
        exact (hg.1 _).comp _ (contMDiffAt_snd.comp _ (h4.comp _ h3))
      · rw [← hσ.left.map_smul a _ ((hLt t y ht).trans_lt ht'), ← L.isProductEnd.smul a t y ht,
          hg₀ t _ ht ht', hg₀ t _ ht ht', hg.2.2]
  obtain ⟨u', hu', hu'1⟩ := L.exists_mem_gaugeGroup hT hσ.left hu
  obtain ⟨v', hv', hv'1⟩ := R.exists_mem_gaugeGroup hT hσ.right fun x hx => hv x (by linarith)
  refine ⟨u', hu', v', hv', fun y => v' (R.neck (1, y)), ⟨fun y => (hv'.1 _).comp y
    ((R.isProductEnd.contMDiffAt (p := (1, y)) one_pos).comp y
      (contMDiffAt_const.prodMk contMDiffAt_id)), fun y => hv'.2.1 _, fun a y => ?_⟩,
    fun t y ht => ⟨?_, (hv'1 t y ht).trans (hv'1 1 y le_rfl).symm⟩⟩
  · show v' (R.neck (1, a • y)) * pairTwist a = _
    rw [R.isProductEnd.smul a 1 y one_pos]
    exact hv'.2.2 a _
  · have h1 : σ (i (L.neck (T, y))) = 0 := by
      rw [hσ.left.apply_eq _ (by rw [hLt T y (by linarith)]; linarith), hLt T y (by linarith),
        sub_self]
    show _ = g y * v' (R.neck (1, y))
    rw [hu'1 t y ht, huv _ (by rw [h1, abs_zero]; norm_num), hg₀ T y (by linarith) (by linarith),
      hv'1 1 y le_rfl, h.apply_neck T y (by linarith) (by linarith), two_mul, add_sub_cancel_right]

end FurtherProofs.PropertyP
