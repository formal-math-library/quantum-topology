/-
Straightening all the arcs of a subdivided closed curve at once: the composite family of
homeomorphisms maps the curve onto a simple closed polygon.
-/
import Canon.Knot.Polygonal
import Canon.Lemmas.Knot.ArcStraightening
import Canon.Lemmas.Topology.HomeomorphFamily

/-!
# From a subdivided closed curve to its inscribed polygon

Let `γ` be a bounded curve of period `L > 0` without double points modulo `L`, cut into `n + 1`
arcs `γ '' [i h, (i + 1) h]`, `h = L / (n + 1)`, each with a family of homeomorphisms that
straightens it onto its chord (`Knot.IsArcStraightening`), the window of the families being
twice a number `w ≥ h` and their distance `ρ` being at most half of a distance `ε` at which the
curve does not come back to itself outside the window `w`.  Then the composite of the families
is a family of homeomorphisms with bounded support that maps the curve onto the closed polygon
through the points `γ (i h)`, and this polygon passes through no point twice; the composite moves
no point at distance at least `ρ` from the curve.

* `Knot.exists_family_of_arc_subdivision`: the composite family and the polygon.
-/

namespace Knot

/-- Let `γ : ℝ → E` be bounded, of period `L > 0`, with `γ s = γ t` only if `s - t` is an integer
multiple of `L`; let `h = L / (n + 1) ≤ w`, `0 < ρ`, `2 ρ ≤ ε`, and let two points `γ s`, `γ t`
at distance less than `ε` have parameters with `|s - t - k L| < w` for some integer `k`; for
every `i ≤ n` let `Φ i` straighten the arc `γ '' [i h, (i + 1) h]` with the window `2 w` and the
distance `ρ`.  Then there are points `v 0, …, v n` and a jointly continuous family `Ψ t`,
`0 ≤ t ≤ 1`, of homeomorphisms, with `Ψ 0` the identity and none moving a point of large norm or
a point at distance at least `ρ` from every point of the curve, such that the closed polygonal
path through the `v i` passes through no point twice and `Ψ 1` maps the image of `γ` onto it. -/
theorem exists_family_of_arc_subdivision {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {γ : ℝ → E} {L : ℝ} (hL : 0 < L) (hper : Function.Periodic γ L)
    (hinj : ∀ s t, γ s = γ t → ∃ k : ℤ, s - t = k * L) (hbdd : ∃ M : ℝ, ∀ t, ‖γ t‖ ≤ M)
    {n : ℕ} {w ε ρ : ℝ} (hw : 0 < w) (hn : L / (n + 1) ≤ w) (hρ : 0 < ρ) (hρε : 2 * ρ ≤ ε)
    (hloc : ∀ s t, dist (γ s) (γ t) < ε → ∃ k : ℤ, |s - t - k * L| < w)
    (e : Fin (n + 1) → E) (ℓ : Fin (n + 1) → ℝ) (Φ : Fin (n + 1) → unitInterval → E ≃ₜ E)
    (hΦ : ∀ i : Fin (n + 1), IsArcStraightening γ ((i : ℕ) * (L / (n + 1)))
      (((i : ℕ) + 1) * (L / (n + 1))) (2 * w) ρ (e i) (ℓ i) (Φ i)) :
    ∃ (v : Fin (n + 1) → E) (Ψ : unitInterval → E ≃ₜ E),
      Set.InjOn (polygonPath v) (Set.univ ×ˢ Set.Ico (0 : ℝ) 1) ∧
      Continuous (fun q : unitInterval × E => Ψ q.1 q.2) ∧ Ψ 0 = Homeomorph.refl E ∧
      (∃ R : ℝ, ∀ (t : unitInterval) (x : E), R ≤ ‖x‖ → Ψ t x = x) ∧
      (∀ (t : unitInterval) (x : E), (∀ s, ρ ≤ ‖x - γ s‖) → Ψ t x = x) ∧
      Ψ 1 '' Set.range γ = polygonPath v '' (Set.univ ×ˢ Set.Ico (0 : ℝ) 1) := by
  obtain ⟨M, hM⟩ := hbdd
  obtain ⟨h, hh⟩ : ∃ h : ℝ, h = L / (n + 1) := ⟨_, rfl⟩
  have hn1 : (0 : ℝ) < n + 1 := by positivity
  have hhpos : 0 < h := by rw [hh]; positivity
  have hhL : ((n : ℝ) + 1) * h = L := by rw [hh]; field_simp
  simp only [← hh] at hΦ
  rw [← hh] at hn
  -- the fields of the straightening families
  have he : ∀ i, ‖e i‖ = 1 := fun i => (hΦ i).1
  have hℓ : ∀ i, 0 < ℓ i := fun i => (hΦ i).2.1
  have hchord : ∀ i : Fin (n + 1),
      γ (((i : ℕ) + 1) * h) = γ ((i : ℕ) * h) + ℓ i • e i := fun i => (hΦ i).2.2.1
  have hmono : ∀ i : Fin (n + 1), StrictMonoOn (fun t => inner ℝ (γ t - γ ((i : ℕ) * h)) (e i))
      (Set.Icc ((i : ℕ) * h - 2 * w) (((i : ℕ) + 1) * h + 2 * w)) := fun i => (hΦ i).2.2.2.1
  have hΦc : ∀ i, Continuous fun q : unitInterval × E => Φ i q.1 q.2 :=
    fun i => (hΦ i).2.2.2.2.1
  have hΦ0 : ∀ i, Φ i 0 = Homeomorph.refl E := fun i => (hΦ i).2.2.2.2.2.1
  have hone : ∀ i : Fin (n + 1), ∀ t ∈ Set.Icc ((i : ℕ) * h) (((i : ℕ) + 1) * h),
      Φ i 1 (γ t) = γ ((i : ℕ) * h) + inner ℝ (γ t - γ ((i : ℕ) * h)) (e i) • e i :=
    fun i => (hΦ i).2.2.2.2.2.2.1
  have hex : ∀ i : Fin (n + 1), ∀ x ∈ Set.Icc 0 (ℓ i),
      ∃ t ∈ Set.Icc ((i : ℕ) * h) (((i : ℕ) + 1) * h),
        inner ℝ (γ t - γ ((i : ℕ) * h)) (e i) = x := fun i => (hΦ i).2.2.2.2.2.2.2.1
  have hmove : ∀ (i : Fin (n + 1)) (τ : unitInterval) (p : E), ‖Φ i τ p - p‖ ≤ ρ / 16 :=
    fun i => (hΦ i).2.2.2.2.2.2.2.2.1
  have hsupp : ∀ (i : Fin (n + 1)) (τ : unitInterval) (p : E), Φ i τ p ≠ p →
      ∃ s ∈ Set.Ioo ((i : ℕ) * h) (((i : ℕ) + 1) * h), ‖p - γ s‖ < ρ ∧
        inner ℝ (p - γ ((i : ℕ) * h)) (e i) = inner ℝ (γ s - γ ((i : ℕ) * h)) (e i) :=
    fun i => (hΦ i).2.2.2.2.2.2.2.2.2
  -- the grid lies in one period
  have ha0 : ∀ i : Fin (n + 1), 0 ≤ ((i : ℕ) : ℝ) * h := fun i => by positivity
  have hbL : ∀ i : Fin (n + 1), (((i : ℕ) : ℝ) + 1) * h ≤ L := by
    intro i
    rw [← hhL]
    have h1 : ((i : ℕ) : ℝ) + 1 ≤ n + 1 := by exact_mod_cast Nat.succ_le_of_lt i.isLt
    exact mul_le_mul_of_nonneg_right h1 hhpos.le
  -- the coordinate of the end point of an arc
  have hφb : ∀ j : Fin (n + 1),
      inner ℝ (γ (((j : ℕ) + 1) * h) - γ ((j : ℕ) * h)) (e j) = ℓ j := by
    intro j
    rw [hchord j, add_sub_cancel_left, inner_smul_left, real_inner_self_eq_norm_sq, he j]
    simp
  -- the window of an arc contains the arc
  have hwin : ∀ (j : Fin (n + 1)) (t : ℝ), ((j : ℕ) : ℝ) * h - w ≤ t →
      t ≤ (((j : ℕ) : ℝ) + 1) * h + w →
      t ∈ Set.Icc (((j : ℕ) : ℝ) * h - 2 * w) ((((j : ℕ) : ℝ) + 1) * h + 2 * w) :=
    fun j t h1 h2 => ⟨by linarith, by linarith⟩
  obtain ⟨Ψ, hΨc, hΨ0, hΨfix, hΨone⟩ := Homeomorph.exists_family_comp (n + 1) Φ hΦc hΦ0
  -- (C3) a point of the curve that the family of the arc `j` moves lies on the open arc `j`
  have hC3 : ∀ (j : Fin (n + 1)) (τ : unitInterval) (t : ℝ), Φ j τ (γ t) ≠ γ t →
      ∃ k : ℤ, t - k * L ∈ Set.Ioo (((j : ℕ) : ℝ) * h) ((((j : ℕ) : ℝ) + 1) * h) := by
    intro j τ t hne
    obtain ⟨s, hs, hdist, hin⟩ := hsupp j τ (γ t) hne
    obtain ⟨k, hk⟩ := hloc t s (by rw [dist_eq_norm]; linarith)
    have hk' := abs_lt.1 hk
    have heq : t - k * L = s :=
      (hmono j).injOn (hwin j _ (by linarith [hs.1]) (by linarith [hs.2]))
        (hwin j _ (by linarith [hs.1]) (by linarith [hs.2]))
        (by
          show inner ℝ (γ (t - k * L) - γ ((j : ℕ) * h)) (e j) =
            inner ℝ (γ s - γ ((j : ℕ) * h)) (e j)
          rw [hper.sub_int_mul_eq k]
          exact hin)
    exact ⟨k, heq ▸ hs⟩
  -- the families of the other arcs do not move the points of the arc `i`
  have hfixarc : ∀ i j : Fin (n + 1), j ≠ i →
      ∀ t ∈ Set.Icc (((i : ℕ) : ℝ) * h) ((((i : ℕ) : ℝ) + 1) * h), Φ j 1 (γ t) = γ t := by
    intro i j hji t ht
    by_contra hne
    obtain ⟨k, hk1, hk2⟩ := hC3 j 1 t hne
    have h1 := ha0 j
    have h2 := hbL j
    have h3 := ha0 i
    have h4 := hbL i
    have hk0 : k = 0 := by
      have hlt : (k : ℝ) * L < 1 * L := by linarith [ht.2]
      have hgt : (-1 : ℝ) * L < k * L := by linarith [ht.1]
      have hk1' : (k : ℝ) < 1 := lt_of_mul_lt_mul_right hlt hL.le
      have hk2' : (-1 : ℝ) < k := lt_of_mul_lt_mul_right hgt hL.le
      have h5 : k < 1 := by exact_mod_cast hk1'
      have h6 : -1 < k := by exact_mod_cast hk2'
      omega
    rw [hk0, Int.cast_zero, zero_mul, sub_zero] at hk1 hk2
    have hij : (i : ℕ) ≠ j := fun h => hji (Fin.ext h.symm)
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have h5 : ((i : ℕ) : ℝ) + 1 ≤ (j : ℕ) := by exact_mod_cast hlt
      have h6 := mul_le_mul_of_nonneg_right h5 hhpos.le
      linarith [ht.2]
    · have h5 : ((j : ℕ) : ℝ) + 1 ≤ (i : ℕ) := by exact_mod_cast hgt
      have h6 := mul_le_mul_of_nonneg_right h5 hhpos.le
      linarith [ht.1]
  -- (C4) the families of the other arcs do not move the points of the chord `i`
  have hfixchord : ∀ i j : Fin (n + 1), j ≠ i → ∀ x ∈ Set.Icc 0 (ℓ i), ∀ τ : unitInterval,
      Φ j τ (γ ((i : ℕ) * h) + x • e i) = γ ((i : ℕ) * h) + x • e i := by
    intro i j hji x hx τ
    by_contra hne
    obtain ⟨s', hs', hxs'⟩ := hex i x hx
    have hp : Φ i 1 (γ s') = γ ((i : ℕ) * h) + x • e i := by rw [hone i s' hs', hxs']
    have hps' : ‖γ ((i : ℕ) * h) + x • e i - γ s'‖ ≤ ρ / 16 := by
      rw [← hp]
      exact hmove i 1 (γ s')
    obtain ⟨s, hs, hdist, hin⟩ := hsupp j τ _ hne
    obtain ⟨k, hk⟩ := hloc s' s (by
      rw [dist_eq_norm]
      have h1 : γ s' - γ s = (γ ((i : ℕ) * h) + x • e i - γ s) -
          (γ ((i : ℕ) * h) + x • e i - γ s') := by abel
      rw [h1]
      have h2 := norm_sub_le (γ ((i : ℕ) * h) + x • e i - γ s)
        (γ ((i : ℕ) * h) + x • e i - γ s')
      linarith)
    have hk' := abs_lt.1 hk
    have hA : γ ((i : ℕ) * h - k * L) = γ ((i : ℕ) * h) := hper.sub_int_mul_eq k
    have hB : γ (((i : ℕ) + 1) * h - k * L) = γ (((i : ℕ) + 1) * h) := hper.sub_int_mul_eq k
    have hlam0 : 0 ≤ x / ℓ i := div_nonneg hx.1 (hℓ i).le
    have hlam1 : x / ℓ i ≤ 1 := (div_le_one (hℓ i)).2 hx.2
    -- the coordinate of the chord point is a mean of the coordinates of the two end points
    have hcomb : inner ℝ (γ ((i : ℕ) * h) + x • e i - γ ((j : ℕ) * h)) (e j) =
        (1 - x / ℓ i) * inner ℝ (γ ((i : ℕ) * h - k * L) - γ ((j : ℕ) * h)) (e j) +
          x / ℓ i * inner ℝ (γ (((i : ℕ) + 1) * h - k * L) - γ ((j : ℕ) * h)) (e j) := by
      rw [hA, hB, hchord i]
      have h1 : γ ((i : ℕ) * h) + x • e i - γ ((j : ℕ) * h) =
          (1 - x / ℓ i) • (γ ((i : ℕ) * h) - γ ((j : ℕ) * h)) +
            (x / ℓ i) • (γ ((i : ℕ) * h) + ℓ i • e i - γ ((j : ℕ) * h)) := by
        have h2 : x • e i = (x / ℓ i) • ℓ i • e i := by
          rw [smul_smul, div_mul_cancel₀ _ (hℓ i).ne']
        rw [h2]
        module
      rw [h1, inner_add_left, inner_smul_left, inner_smul_left]
      simp
    rw [hcomb] at hin
    -- the shifted arc is the arc of an integer different from `j`
    have hint : ((i : ℕ) : ℤ) - k * ((n : ℤ) + 1) ≠ ((j : ℕ) : ℤ) := by
      intro heq
      have hi := i.isLt
      have hj := j.isLt
      have hk0 : k = 0 := by
        by_contra hk0
        rcases lt_or_gt_of_ne hk0 with hneg | hpos
        · nlinarith
        · nlinarith
      rw [hk0] at heq
      simp only [zero_mul, sub_zero, Nat.cast_inj] at heq
      exact hji (Fin.ext heq.symm)
    have ha' : ((i : ℕ) : ℝ) * h - k * L =
        ((((i : ℕ) : ℤ) - k * ((n : ℤ) + 1) : ℤ) : ℝ) * h := by
      push_cast
      rw [← hhL]
      ring
    have hb' : (((i : ℕ) : ℝ) + 1) * h - k * L =
        ((((i : ℕ) : ℤ) - k * ((n : ℤ) + 1) : ℤ) : ℝ) * h + h := by
      push_cast
      rw [← hhL]
      ring
    have hwj : ((j : ℕ) : ℝ) * h ∈ Set.Icc (((j : ℕ) : ℝ) * h - 2 * w)
        ((((j : ℕ) : ℝ) + 1) * h + 2 * w) := hwin j _ (by linarith) (by linarith)
    have hwj' : (((j : ℕ) : ℝ) + 1) * h ∈ Set.Icc (((j : ℕ) : ℝ) * h - 2 * w)
        ((((j : ℕ) : ℝ) + 1) * h + 2 * w) := hwin j _ (by linarith) (by linarith)
    have hws : s ∈ Set.Icc (((j : ℕ) : ℝ) * h - 2 * w) ((((j : ℕ) : ℝ) + 1) * h + 2 * w) :=
      hwin j _ (by linarith [hs.1]) (by linarith [hs.2])
    rcases lt_or_gt_of_ne hint with hlt | hgt
    · -- the shifted arc lies before the arc `j`
      have h1 : ((((i : ℕ) : ℤ) - k * ((n : ℤ) + 1) : ℤ) : ℝ) + 1 ≤ ((j : ℕ) : ℝ) := by
        exact_mod_cast Int.add_one_le_iff.2 hlt
      have h2 := mul_le_mul_of_nonneg_right h1 hhpos.le
      have hble : (((i : ℕ) : ℝ) + 1) * h - k * L ≤ ((j : ℕ) : ℝ) * h := by
        rw [hb']
        linarith
      have hwa : ((i : ℕ) : ℝ) * h - k * L ∈ Set.Icc (((j : ℕ) : ℝ) * h - 2 * w)
          ((((j : ℕ) : ℝ) + 1) * h + 2 * w) :=
        ⟨by linarith [hs'.2, hs.1], by linarith⟩
      have hwb : (((i : ℕ) : ℝ) + 1) * h - k * L ∈ Set.Icc (((j : ℕ) : ℝ) * h - 2 * w)
          ((((j : ℕ) : ℝ) + 1) * h + 2 * w) :=
        ⟨by linarith [hs'.2, hs.1], by linarith⟩
      have m1 := (hmono j).monotoneOn hwa hwj (by linarith)
      have m2 := (hmono j).monotoneOn hwb hwj hble
      have m3 := hmono j hwj hws hs.1
      simp only [sub_self, inner_zero_left] at m1 m2 m3
      have m4 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hlam1) m1
      have m5 := mul_nonpos_of_nonneg_of_nonpos hlam0 m2
      linarith
    · -- the shifted arc lies after the arc `j`
      have h1 : ((j : ℕ) : ℝ) + 1 ≤ ((((i : ℕ) : ℤ) - k * ((n : ℤ) + 1) : ℤ) : ℝ) := by
        exact_mod_cast Int.add_one_le_iff.2 hgt
      have h2 := mul_le_mul_of_nonneg_right h1 hhpos.le
      have hale : (((j : ℕ) : ℝ) + 1) * h ≤ ((i : ℕ) : ℝ) * h - k * L := by
        rw [ha']
        linarith
      have hwa : ((i : ℕ) : ℝ) * h - k * L ∈ Set.Icc (((j : ℕ) : ℝ) * h - 2 * w)
          ((((j : ℕ) : ℝ) + 1) * h + 2 * w) :=
        ⟨by linarith, by linarith [hs'.1, hs.2]⟩
      have hwb : (((i : ℕ) : ℝ) + 1) * h - k * L ∈ Set.Icc (((j : ℕ) : ℝ) * h - 2 * w)
          ((((j : ℕ) : ℝ) + 1) * h + 2 * w) :=
        ⟨by linarith, by linarith [hs'.1, hs.2]⟩
      have m1 := (hmono j).monotoneOn hwj' hwa hale
      have m2 := (hmono j).monotoneOn hwj' hwb (by linarith)
      have m3 := hmono j hws hwj' hs.2
      have m4 := mul_nonneg (sub_nonneg.2 hlam1) (sub_nonneg.2 m1)
      have m5 := mul_nonneg hlam0 (sub_nonneg.2 m2)
      nlinarith
  -- (C5) the composite family maps the arc `i` onto the chord `i`
  have hC5 : ∀ i : Fin (n + 1), ∀ t ∈ Set.Icc (((i : ℕ) : ℝ) * h) ((((i : ℕ) : ℝ) + 1) * h),
      Ψ 1 (γ t) = γ ((i : ℕ) * h) + inner ℝ (γ t - γ ((i : ℕ) * h)) (e i) • e i := by
    intro i t ht
    have hwa : ((i : ℕ) : ℝ) * h ∈ Set.Icc (((i : ℕ) : ℝ) * h - 2 * w)
        ((((i : ℕ) : ℝ) + 1) * h + 2 * w) := hwin i _ (by linarith) (by linarith)
    have hwb : (((i : ℕ) : ℝ) + 1) * h ∈ Set.Icc (((i : ℕ) : ℝ) * h - 2 * w)
        ((((i : ℕ) : ℝ) + 1) * h + 2 * w) := hwin i _ (by linarith) (by linarith)
    have hwt : t ∈ Set.Icc (((i : ℕ) : ℝ) * h - 2 * w) ((((i : ℕ) : ℝ) + 1) * h + 2 * w) :=
      hwin i _ (by linarith [ht.1]) (by linarith [ht.2])
    have m1 := (hmono i).monotoneOn hwa hwt ht.1
    have m2 := (hmono i).monotoneOn hwt hwb ht.2
    simp only [sub_self, inner_zero_left] at m1
    rw [hφb i] at m2
    rw [hΨone i (γ t) (fun j hj => hfixarc i j hj t ht) (fun j hj => ?_), hone i t ht]
    rw [hone i t ht]
    exact hfixchord i j hj _ ⟨m1, m2⟩ 1
  -- the vertices of the polygon
  obtain ⟨v, hv⟩ : ∃ v : Fin (n + 1) → E, ∀ i, v i = γ ((i : ℕ) * h) := ⟨_, fun _ => rfl⟩
  have hv1 : ∀ i : Fin (n + 1), v (i + 1) = γ (((i : ℕ) + 1) * h) := by
    intro i
    rw [hv]
    rcases eq_or_lt_of_le (Fin.le_last i) with hlast | hlt
    · rw [hlast, Fin.last_add_one, Fin.val_zero, Fin.val_last, Nat.cast_zero, zero_mul, hhL]
      have h1 := hper 0
      rw [zero_add] at h1
      exact h1.symm
    · rw [Fin.val_add_one_of_lt hlt]
      push_cast
      rfl
  have hpoly : ∀ (i : Fin (n + 1)) (s : ℝ),
      polygonPath v (i, s) = γ ((i : ℕ) * h) + (s * ℓ i) • e i := by
    intro i s
    show AffineMap.lineMap (v i) (v (i + 1)) s = _
    rw [AffineMap.lineMap_apply_module, hv1, hv, hchord i]
    module
  -- the parameter of a point of the polygon
  have hparam : ∀ (i : Fin (n + 1)) (s : ℝ), 0 ≤ s → s < 1 →
      ∃ t, ((i : ℕ) : ℝ) * h ≤ t ∧ t < (((i : ℕ) : ℝ) + 1) * h ∧
        Ψ 1 (γ t) = polygonPath v (i, s) := by
    intro i s hs0 hs1
    obtain ⟨t, ht, hxt⟩ := hex i (s * ℓ i)
      ⟨mul_nonneg hs0 (hℓ i).le, by nlinarith [hℓ i]⟩
    refine ⟨t, ht.1, ?_, by rw [hC5 i t ht, hxt, hpoly]⟩
    rcases eq_or_lt_of_le ht.2 with heq | hlt
    · exfalso
      rw [heq, hφb i] at hxt
      nlinarith [hℓ i]
    · exact hlt
  refine ⟨v, Ψ, ?_, hΨc, hΨ0, ⟨M + ρ + 1, fun t x hx => hΨfix t x fun i => ?_⟩,
    fun t x hx => hΨfix t x fun i => ?_, ?_⟩
  · -- the polygon passes through no point twice
    rintro ⟨i, s⟩ ⟨-, hs0, hs1⟩ ⟨i', s'⟩ ⟨-, hs0', hs1'⟩ heq
    obtain ⟨t, ht1, ht2, hts⟩ := hparam i s hs0 hs1
    obtain ⟨t', ht1', ht2', hts'⟩ := hparam i' s' hs0' hs1'
    have e1 : γ t = γ t' := (Ψ 1).injective (by rw [hts, hts']; exact heq)
    obtain ⟨k, hk⟩ := hinj t t' e1
    have h1 := ha0 i
    have h2 := hbL i
    have h3 := ha0 i'
    have h4 := hbL i'
    have hk0 : k = 0 := by
      have hlt : (k : ℝ) * L < 1 * L := by linarith
      have hgt : (-1 : ℝ) * L < k * L := by linarith
      have hk1' : (k : ℝ) < 1 := lt_of_mul_lt_mul_right hlt hL.le
      have hk2' : (-1 : ℝ) < k := lt_of_mul_lt_mul_right hgt hL.le
      have h5 : k < 1 := by exact_mod_cast hk1'
      have h6 : -1 < k := by exact_mod_cast hk2'
      omega
    rw [hk0, Int.cast_zero, zero_mul, sub_eq_zero] at hk
    subst hk
    have hii : i = i' := by
      by_contra hne
      have hne' : (i : ℕ) ≠ i' := fun h => hne (Fin.ext h)
      rcases lt_or_gt_of_ne hne' with hlt | hgt
      · have h5 : ((i : ℕ) : ℝ) + 1 ≤ (i' : ℕ) := by exact_mod_cast hlt
        have h6 := mul_le_mul_of_nonneg_right h5 hhpos.le
        linarith
      · have h5 : ((i' : ℕ) : ℝ) + 1 ≤ (i : ℕ) := by exact_mod_cast hgt
        have h6 := mul_le_mul_of_nonneg_right h5 hhpos.le
        linarith
    subst hii
    have h5 : γ ((i : ℕ) * h) + (s * ℓ i) • e i = γ ((i : ℕ) * h) + (s' * ℓ i) • e i := by
      rw [← hpoly, ← hpoly]
      exact heq
    have h6 : (s * ℓ i - s' * ℓ i) • e i = 0 := by
      rw [sub_smul, sub_eq_zero]
      exact add_left_cancel h5
    have he0 : e i ≠ 0 := fun h0 => by
      have h7 := he i
      rw [h0, norm_zero] at h7
      exact zero_ne_one h7
    have h7 : s * ℓ i - s' * ℓ i = 0 := (smul_eq_zero.1 h6).resolve_right he0
    have h8 : s = s' := mul_right_cancel₀ (hℓ i).ne' (sub_eq_zero.1 h7)
    rw [h8]
  · -- far from the curve nothing moves
    by_contra hne
    obtain ⟨s, -, hdist, -⟩ := hsupp i t x hne
    have h1 := norm_sub_norm_le x (γ s)
    linarith [hM s]
  · -- at distance at least `ρ` from the curve nothing moves
    by_contra hne
    obtain ⟨s, -, hdist, -⟩ := hsupp i t x hne
    exact absurd hdist (not_lt.2 (hx s))
  · -- the image of the curve is the polygon
    ext y
    constructor
    · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
      obtain ⟨t₀, ht₀, hγt⟩ : ∃ t₀, t₀ ∈ Set.Ico 0 L ∧ γ t₀ = γ t := by
        refine ⟨t - ⌊t / L⌋ * L, ⟨sub_nonneg.2 ?_, ?_⟩, hper.sub_int_mul_eq _⟩
        · exact (le_div_iff₀ hL).1 (Int.floor_le (t / L))
        · have h1 := (div_lt_iff₀ hL).1 (Int.lt_floor_add_one (t / L))
          linarith
      obtain ⟨i, hi1, hi2⟩ : ∃ i : Fin (n + 1), ((i : ℕ) : ℝ) * h ≤ t₀ ∧
          t₀ < (((i : ℕ) : ℝ) + 1) * h := by
        have hq0 : 0 ≤ t₀ / h := div_nonneg ht₀.1 hhpos.le
        have hq : t₀ / h < ((n + 1 : ℕ) : ℝ) := by
          rw [div_lt_iff₀ hhpos]
          push_cast
          rw [hhL]
          exact ht₀.2
        exact ⟨⟨⌊t₀ / h⌋₊, (Nat.floor_lt hq0).2 hq⟩, (le_div_iff₀ hhpos).1 (Nat.floor_le hq0),
          (div_lt_iff₀ hhpos).1 (Nat.lt_floor_add_one (t₀ / h))⟩
      have hwa : ((i : ℕ) : ℝ) * h ∈ Set.Icc (((i : ℕ) : ℝ) * h - 2 * w)
          ((((i : ℕ) : ℝ) + 1) * h + 2 * w) := hwin i _ (by linarith) (by linarith)
      have hwb : (((i : ℕ) : ℝ) + 1) * h ∈ Set.Icc (((i : ℕ) : ℝ) * h - 2 * w)
          ((((i : ℕ) : ℝ) + 1) * h + 2 * w) := hwin i _ (by linarith) (by linarith)
      have hwt : t₀ ∈ Set.Icc (((i : ℕ) : ℝ) * h - 2 * w) ((((i : ℕ) : ℝ) + 1) * h + 2 * w) :=
        hwin i _ (by linarith) (by linarith)
      have m1 := (hmono i).monotoneOn hwa hwt hi1
      have m2 : inner ℝ (γ t₀ - γ ((i : ℕ) * h)) (e i) <
          inner ℝ (γ (((i : ℕ) + 1) * h) - γ ((i : ℕ) * h)) (e i) := hmono i hwt hwb hi2
      simp only [sub_self, inner_zero_left] at m1
      rw [hφb i] at m2
      rw [← hγt, hC5 i t₀ ⟨hi1, hi2.le⟩]
      refine ⟨(i, inner ℝ (γ t₀ - γ ((i : ℕ) * h)) (e i) / ℓ i),
        ⟨Set.mem_univ _, div_nonneg m1 (hℓ i).le, (div_lt_one (hℓ i)).2 m2⟩, ?_⟩
      rw [hpoly, div_mul_cancel₀ _ (hℓ i).ne']
    · rintro ⟨⟨i, s⟩, ⟨-, hs0, hs1⟩, rfl⟩
      obtain ⟨t, -, -, hts⟩ := hparam i s hs0 hs1
      exact ⟨γ t, ⟨t, rfl⟩, hts⟩

end Knot
