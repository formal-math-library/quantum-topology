/-
The closed braid of a word is isotopic to a Morse link presented by the parallel plat datum.
-/
import Canon.Lemmas.Kontsevich.Plat.ParallelTrack
import Canon.Lemmas.Kontsevich.Plat.PictureBlocks
import Canon.Lemmas.Kontsevich.Plat.PlatTrack
import Canon.Lemmas.Kontsevich.Plat.RoundHeight

/-!
# The plat of a closed braid

The closed braid of a word `w`, with its axis laid horizontally and its strands drawn along the
track of a plat, is a Morse link, and the picture of the parallel plat datum of `w` with the
linear clock presents it: the component through the base slot `f i` turns `N` times round the
axis, `N` being the number of slots of its cycle, its critical parameters are the multiples of
`π / N`, and its arcs are in turn the ascending strands from the slots of the cycle and the
descending strands that stand at these slots.

## Main statements

* `Kontsevich.Plat.block_presents_platTrack`: the picture of a component of the parallel plat
  datum presents the corresponding closed curve of the track.
* `Kontsevich.Plat.exists_isotopicB_presents_parallel`: the closed braid of a word is isotopic
  to a Morse link presented by the picture of the parallel plat datum of the word.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Kontsevich

namespace Plat

open Braid StrandChord.Plat LinkInvariance Invariance

variable {n : ℕ}

/-- Along the plat of the permutation of the places induced by `σ`, the pair after a pair is its
image under `σ`. -/
theorem rho_evenPerm (σ : Equiv.Perm (Fin n)) : rho (evenPerm σ) = ⇑σ := by
  rw [← coe_slotPerm (evenPerm_mod_two σ), slotPerm_evenPerm]

/-- The number of pairs on a closed curve of the plat of the permutation of the places induced by
`σ` is the length of the cycle of `σ` through the base pair. -/
theorem period_evenPerm {k : ℕ} (σ : Equiv.Perm (Fin n)) (f : Fin k → Fin n) (i : Fin k) :
    period (evenPerm σ) f i = Function.minimalPeriod σ (f i) := by
  unfold period
  rw [rho_evenPerm]

/-- The edge number `2 q` of a closed curve of the plat of the permutation of the places induced
by `σ` is the ascending strand from the `q`-th pair of the cycle. -/
theorem get_edgeOrder_evenPerm_even {k : ℕ} (σ : Equiv.Perm (Fin n)) (f : Fin k → Fin n)
    (i : Fin k) (e : Fin (edgeOrder (evenPerm σ) f i).length) {q : ℕ} (hq : (e : ℕ) = 2 * q) :
    (edgeOrder (evenPerm σ) f i).get e = even ((σ ^ q) (f i)) := by
  obtain ⟨j, hj⟩ := e
  simp only at hq
  subst hq
  have hlt : q < period (evenPerm σ) f i := by
    rw [length_edgeOrder] at hj
    omega
  rw [List.get_eq_getElem, getElem_edgeOrder_even _ _ _ _ hlt, rho_evenPerm,
    Equiv.Perm.iterate_eq_pow]

/-- The edge number `2 q + 1` of a closed curve of the plat of the permutation of the places
induced by `σ` is the descending strand that stands at the `q + 1`-st pair of the cycle. -/
theorem get_edgeOrder_evenPerm_odd {k : ℕ} (σ : Equiv.Perm (Fin n)) (f : Fin k → Fin n)
    (i : Fin k) (e : Fin (edgeOrder (evenPerm σ) f i).length) {q : ℕ}
    (hq : (e : ℕ) = 2 * q + 1) :
    (edgeOrder (evenPerm σ) f i).get e = odd ((σ ^ (q + 1)) (f i)) := by
  obtain ⟨j, hj⟩ := e
  simp only at hq
  subst hq
  have hlt : q < period (evenPerm σ) f i := by
    rw [length_edgeOrder] at hj
    omega
  rw [List.get_eq_getElem, getElem_edgeOrder_odd _ _ _ _ hlt, rho_evenPerm,
    Equiv.Perm.iterate_eq_pow]

/-- The track of a round turn does not change when the angle is moved back by full turns. -/
theorem capTrack_sub_nat_mul_two_pi (θ : ℝ) (q : ℕ) :
    capTrack (θ - q * (2 * Real.pi)) = capTrack θ :=
  Function.Periodic.sub_nat_mul_eq capTrack_add_two_pi q

/-- **The picture of a component of the parallel plat datum presents the closed curve of the
track.** Let `K` be the closed curve that follows, for as many turns `N` as the cycle of the slot
`f i` has slots, the strand of the round closed braid of `w` from the slot `f i`, drawn along
the track of a plat with tips at the heights `±2`. Then the picture of the component `i` of the
parallel plat datum of `w` with the linear clock presents `K`, with the critical parameters
`j π / N`. -/
theorem block_presents_platTrack {m : ℕ} (w : List (Fin (n - 1) × Bool)) (f : Fin m → Fin n)
    (g : Fin n → Fin m) (i : Fin m) {K : Knot3}
    (hK : ∀ t, K 0 t =
      !₂[(roundStrand w 2 (f i) (Function.minimalPeriod (strandPerm w) (f i) * t)).re,
        -(2 * capTrack (Function.minimalPeriod (strandPerm w) (f i) * t) +
          (roundStrand w 2 (f i) (Function.minimalPeriod (strandPerm w) (f i) * t)).im),
        -(2 * Real.cos (Function.minimalPeriod (strandPerm w) (f i) * t))]) :
    (((parallelDatum w (linearClock w.length)).picture f g).block i).Presents K := by
  have hN : 0 < Function.minimalPeriod (strandPerm w) (f i) :=
    ClosedBraid.minimalPeriod_pos (strandPerm w) (f i)
  generalize hNdef : Function.minimalPeriod (strandPerm w) (f i) = N at hK hN
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hpi := Real.pi_pos
  have hc : (((parallelDatum w (linearClock w.length)).picture f g).block i).c = 2 * N := by
    show (edgeOrder (evenPerm (strandPerm w)) f i).length = 2 * N
    rw [length_edgeOrder, period_evenPerm, hNdef]
  have hheight : ∀ x, K.height 0 x = -(2 * Real.cos (N * x)) := fun x => by
    show K 0 x 2 = _
    rw [hK]
    rfl
  have hplanar : ∀ x, integral.planar K 0 x =
      ⟨(roundStrand w 2 (f i) (N * x)).re,
        -(2 * capTrack (N * x) + (roundStrand w 2 (f i) (N * x)).im)⟩ := fun x => by
    unfold integral.planar
    rw [hK]
    rfl
  have hcos : ∀ j : ℕ, Real.cos (N * ((j : ℝ) * (Real.pi / N))) = (-1) ^ j := fun j => by
    rw [show (N : ℝ) * ((j : ℝ) * (Real.pi / N)) = j * Real.pi by field_simp]
    exact Real.cos_nat_mul_pi j
  refine ⟨fun j => ((j : ℕ) : ℝ) * (Real.pi / N), ?_, ?_, ?_, ?_⟩
  · intro a b hab
    have h : ((a : ℕ) : ℝ) < ((b : ℕ) : ℝ) := by exact_mod_cast hab
    exact mul_lt_mul_of_pos_right h (div_pos hpi hNR)
  · simp only [Fin.val_last, Fin.val_zero, Nat.cast_zero, zero_mul, zero_add]
    rw [hc]
    push_cast
    field_simp
  · intro x
    rw [deriv_height_eq_zero_iff hN hc (fun t => by rw [hK]; rfl) x]
    rfl
  · intro e
    have he : (e : ℕ) < 2 * N := by
      have := e.2
      omega
    simp only [Fin.val_castSucc, Fin.val_succ]
    obtain ⟨q, hq | hq⟩ := Nat.even_or_odd' (e : ℕ)
    · -- an ascending strand
      have hedge : (edgeOrder (evenPerm (strandPerm w)) f i).get e =
          even ((strandPerm w ^ q) (f i)) :=
        get_edgeOrder_evenPerm_even _ f i e hq
      have h0 : K.height 0 (((e : ℕ) : ℝ) * (Real.pi / N)) = -2 := by
        rw [hheight, hcos, hq, pow_mul]
        norm_num
      have h1 : K.height 0 ((((e : ℕ) + 1 : ℕ) : ℝ) * (Real.pi / N)) = 2 := by
        rw [hheight, hcos, hq, pow_succ, pow_mul]
        norm_num
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [h0, h1]
        have : (((parallelDatum w (linearClock w.length)).picture f g).block i).up e = true := by
          show isUp ((edgeOrder (evenPerm (strandPerm w)) f i).get e) = true
          rw [hedge]
          simp [isUp, val_even]
        simp [this]
      · rw [h0, h1]
        show -(2 : ℝ) = _
        norm_num
      · rw [h0, h1]
        show (2 : ℝ) = _
        norm_num
      · intro x hx
        have hx0 : (2 * q : ℝ) * Real.pi < N * x := by
          have := hx.1
          rw [hq] at this
          push_cast at this
          have h3 : (N : ℝ) * (2 * (q : ℝ) * (Real.pi / N)) = 2 * q * Real.pi := by field_simp
          nlinarith [mul_lt_mul_of_pos_left this hNR]
        have hx1 : (N : ℝ) * x < (2 * q + 1 : ℝ) * Real.pi := by
          have := hx.2
          rw [hq] at this
          push_cast at this
          have h3 : (N : ℝ) * ((2 * (q : ℝ) + 1) * (Real.pi / N)) = (2 * q + 1) * Real.pi := by
            field_simp
          nlinarith [mul_lt_mul_of_pos_left this hNR]
        have hrs := roundStrand_of_asc w (le_refl (2 : ℝ)) (f i) (q : ℤ) (θ := N * x)
          (by push_cast; linarith) (by push_cast; linarith)
        rw [zpow_natCast] at hrs
        have hpos := parallelDatum_pos_even w (linearClock w.length) ((strandPerm w ^ q) (f i))
          (θ := N * x - q * (2 * Real.pi)) ⟨by linarith, by linarith⟩
        rw [Real.cos_sub_nat_mul_two_pi, capTrack_sub_nat_mul_two_pi] at hpos
        show (parallelDatum w (linearClock w.length)).pos
          ((edgeOrder (evenPerm (strandPerm w)) f i).get e) (K.height 0 x) = _
        rw [hedge, hheight, hpos, hplanar, hrs]
        have hclock : linearClock w.length (-(2 * Real.cos (N * x))) =
            w.length * (1 - 2 * Real.cos (N * x)) / 2 := by
          unfold linearClock
          ring
        rw [hclock]
        apply Complex.ext <;> simp
        ring
    · -- a descending strand
      have hedge : (edgeOrder (evenPerm (strandPerm w)) f i).get e =
          odd ((strandPerm w ^ (q + 1)) (f i)) :=
        get_edgeOrder_evenPerm_odd _ f i e hq
      have h0 : K.height 0 (((e : ℕ) : ℝ) * (Real.pi / N)) = 2 := by
        rw [hheight, hcos, hq, pow_succ, pow_mul]
        norm_num
      have h1 : K.height 0 ((((e : ℕ) + 1 : ℕ) : ℝ) * (Real.pi / N)) = -2 := by
        rw [hheight, hcos, hq, show 2 * q + 1 + 1 = 2 * (q + 1) by ring, pow_mul]
        norm_num
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [h0, h1]
        have : (((parallelDatum w (linearClock w.length)).picture f g).block i).up e = false := by
          show isUp ((edgeOrder (evenPerm (strandPerm w)) f i).get e) = false
          rw [hedge]
          simp [isUp, val_odd]
        simp [this]
      · rw [h0, h1]
        show -(2 : ℝ) = _
        norm_num
      · rw [h0, h1]
        show (2 : ℝ) = _
        norm_num
      · intro x hx
        have hx0 : (2 * q + 1 : ℝ) * Real.pi < N * x := by
          have := hx.1
          rw [hq] at this
          push_cast at this
          have h3 : (N : ℝ) * ((2 * (q : ℝ) + 1) * (Real.pi / N)) = (2 * q + 1) * Real.pi := by
            field_simp
          nlinarith [mul_lt_mul_of_pos_left this hNR]
        have hx1 : (N : ℝ) * x < (2 * q + 2 : ℝ) * Real.pi := by
          have := hx.2
          rw [hq] at this
          push_cast at this
          have h3 : (N : ℝ) * ((2 * (q : ℝ) + 1 + 1) * (Real.pi / N)) =
              (2 * q + 2) * Real.pi := by
            field_simp
            ring
          nlinarith [mul_lt_mul_of_pos_left this hNR]
        have hrs := roundStrand_of_desc w (le_refl (2 : ℝ)) (f i) (q : ℤ) (θ := N * x)
          (by push_cast; linarith) (by push_cast; linarith)
        rw [show (q : ℤ) + 1 = ((q + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast] at hrs
        have hpos := parallelDatum_pos_odd w (linearClock w.length)
          ((strandPerm w ^ (q + 1)) (f i)) (θ := N * x - q * (2 * Real.pi))
          ⟨by linarith, by linarith⟩
        rw [Real.cos_sub_nat_mul_two_pi, capTrack_sub_nat_mul_two_pi] at hpos
        show (parallelDatum w (linearClock w.length)).pos
          ((edgeOrder (evenPerm (strandPerm w)) f i).get e) (K.height 0 x) = _
        rw [hedge, hheight, hpos, hplanar, hrs]
        apply Complex.ext <;> simp

/-- **The closed braid of a word is isotopic to a Morse link in plat position** presented by
the picture of the parallel plat datum of the word with the linear clock, for the base slots of
the closed braid and any component map of the plat. -/
theorem exists_isotopicB_presents_parallel {m : ℕ} {w : List (Fin (n - 1) × Bool)}
    {f : Fin m → Fin n} {g : Fin n → Fin m} {L : Link3 m} (hL : IsClosedBraidFrom w f L)
    (hg : IsBase (evenPerm (strandPerm w)) f g) :
    ∃ Λ : Link3 m, L.IsotopicB Λ ∧ Λ.IsMorse ∧
      ((parallelDatum w (linearClock w.length)).picture f g).Presents Λ := by
  obtain ⟨Λ, hiso, hΛ⟩ := exists_isotopicB_platTrack hL
  have hD : (parallelDatum w (linearClock w.length)).IsPlat :=
    isPlat_parallelDatum w (contDiff_linearClock _) (fun t ht => linearClock_nonpos _ ht)
      (fun t ht => le_linearClock _ ht)
  refine ⟨Λ, hiso, ?_, ?_⟩
  · exact isMorse_of_height_eq (N := fun i => Function.minimalPeriod (strandPerm w) (f i))
      (fun i => ClosedBraid.minimalPeriod_pos _ _) (fun i t => by rw [hΛ]; rfl)
  · refine LinkPicture.presents_of_block (Datum.nodup_picture_order _ hD hg)
      (fun e i => Datum.mem_picture_order _ hD hg e i) (fun i => ?_)
    exact block_presents_platTrack w f g i fun t => by rw [Knot.Link.component_apply, hΛ]

end Plat

end Kontsevich

end
