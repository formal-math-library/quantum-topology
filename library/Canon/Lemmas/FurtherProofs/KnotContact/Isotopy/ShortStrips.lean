/-
Discs of cobordisms near the trivial one with a letter that is hardly shorter than the top.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.NearbyChords
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.NearCylinders
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.NearStrips

/-!
# Short discs of cobordisms near the trivial one

By the energy of its discs such a cobordism has no room for a second letter beside one that is
hardly shorter than the chord at infinity.  So these discs are strips of small energy, near the
cylinder over a chord of the limit, and their ends are near those of this chord.

## Main result

* `KnotContact.IsNearTrivial.exists_eventually_strip`: a disc with a letter that is hardly shorter
  than the chord at infinity is a strip near the cylinder over one chord of the limit.
-/

open Filter Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace KnotContact

open Compactness

variable {K K' : ℕ → SpaceKnot} {K₀ : SpaceKnot} {p p' : ℕ → Space} {p₀ : Space}
  {J J' : ℕ → Phase → Phase →L[ℝ] Phase} {J₀ : Phase → Phase →L[ℝ] Phase}
  {C : ∀ n, Cobordism (K n) (p n) (J n) (K' n) (p' n) (J' n)}

/-- The lengths of the chords of knots and points that converge are bounded from both sides. -/
theorem exists_eventually_length (hK : KnotTendsto K K₀) (hp : Tendsto p atTop (𝓝 p₀))
    (h₀ : ∀ s, K₀ 0 s ≠ p₀) [Finite (LinkChord K₀ p₀)] :
    ∃ a > 0, ∃ M : ℝ, ∀ᶠ n in atTop, ∀ x : LinkChord (K n) (p n), a ≤ x.length ∧ x.length ≤ M := by
  obtain ⟨a, ha, ha0⟩ := (((eventually_all.2 fun c : LinkChord K₀ p₀ =>
    eventually_lt_nhds c.length_pos).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  obtain ⟨M, hM⟩ := Finite.bddAbove_range fun c : LinkChord K₀ p₀ => c.length
  refine ⟨a, ha0, M + 1, eventually_forall_linkChord hK hp h₀ fun c V _ hc _ => ?_⟩
  filter_upwards [hc.snd_nhds.eventually_const_lt (ha c), hc.snd_nhds.eventually_lt_const
    (lt_add_of_le_of_pos (hM (mem_range_self c)) one_pos)] with i h1 h2 using ⟨h1.le, h2.le⟩

variable {φ : ℕ → Space ≃ₘ⟮𝓘(ℝ, Space), 𝓘(ℝ, Space)⟯ Space} {f : ℕ → Phase → ℝ} {κ : ℕ → ℝ}
  {𝒯 : Set Target} {R : ℝ}

/-- A map that is near translates of the cylinder over a chord is at each point near a multiple of a
point of the chord. -/
theorem exists_relDist_reebFlow_le {L : Set Phase} {c : Chord L} {u : ℂ → Phase} {q η : ℝ}
    (h : ∀ t > 0, IsNearTranslate ((chordCylinders L).map (c, false)) η u q t (2 * t)) {z : ℂ}
    (hz : z ∈ upperHalf) (hzq : z ≠ q) :
    ∃ s > 0, relDist (u z)
      (scaleFibre s (reebFlow ((z - q).arg / Real.pi * c.length) c.start)) ≤ η := by
  have h0 : z - q ≠ 0 := sub_ne_zero.2 hzq
  obtain ⟨s, hs, h1⟩ := h ‖z - q‖ (norm_pos_iff.2 h0)
  refine ⟨s * Real.exp (c.length / Real.pi * (halfLog (z - q)).re),
    mul_pos hs (Real.exp_pos _), ?_⟩
  rw [← Complex.log_im, ← halfLog_eq_log (by simpa [upperHalf] using hz) h0,
    ← scaleFibre_scaleFibre]
  exact h1 z hz le_rfl (by linarith [norm_nonneg (z - q)])

/-- The lengths of chords with near ends are near. -/
theorem abs_length_sub_le {x y : Phase} {A B : ℝ} (hx : ‖x.2‖ = 1) (hy : ‖y.2‖ = 1) (hA : 0 ≤ A)
    (hB : 0 ≤ B) : |A - B| ≤ ‖reebFlow A x - reebFlow B y‖ + ‖x - y‖ := by
  have h1 : A • x.2 - B • y.2 = (reebFlow A x - reebFlow B y).1 - (x - y).1 := by
    simp only [reebFlow, Prod.fst_sub]
    abel
  have h2 := abs_norm_sub_norm_le (A • x.2) (B • y.2)
  rw [norm_smul, norm_smul, hx, hy, mul_one, mul_one, Real.norm_of_nonneg hA,
    Real.norm_of_nonneg hB, h1] at h2
  exact h2.trans ((norm_sub_le _ _).trans (add_le_add (norm_fst_le _) (norm_fst_le _)))

/-- The same for cobordisms on the cone of the limit. -/
private theorem IsLimitFamily.exists_eventually_strip (h : IsNearTrivial C R J₀)
    (hC : IsLimitFamily C K₀ p₀ J₀ φ f κ 𝒯) (hK : KnotTendsto K K₀) (hK' : KnotTendsto K' K₀)
    (hp : Tendsto p atTop (𝓝 p₀)) (hp' : Tendsto p' atTop (𝓝 p₀)) (h₀ : ∀ s, K₀ 0 s ≠ p₀)
    (hfin : Finite (LinkChord K₀ p₀)) (hJ₀ : IsCylindrical J₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ᶠ n in atTop, ∀ (D : (C n).Disc) (b : Fin D.arity → LinkChord (K n) (p n)),
      (∀ i, D.chord i = .inl (b i)) → ∀ i, D.top.length ≤ (b i).length + δ →
        D.arity = 1 ∧ ∃ c : LinkChord K₀ p₀,
          ‖D.top.start - c.start‖ < ε ∧ |D.top.length - c.length| < ε ∧
          ‖(b i).start - c.start‖ < ε ∧ |(b i).length - c.length| < ε ∧
          ∀ z ∈ puncturedHalf D.puncture, ∃ s : ℝ, 0 < s ∧ ∃ t ∈ Icc 0 c.length,
            relDist (D.toFun z) (scaleFibre s (reebFlow t c.start)) < ε := by
  obtain ⟨ℓ, hℓ, _, hb⟩ := exists_eventually_length hK hp h₀
  obtain ⟨_, _, M, ht⟩ := exists_eventually_length hK' hp' h₀
  obtain ⟨B, hB⟩ := Finite.bddAbove_range fun c : LinkChord K₀ p₀ => ‖c.start.1‖ + c.length
  obtain ⟨R', hR'⟩ := h.exists_isBoundedCurve hC
  have hη : 0 < ε / 20 := by positivity
  obtain ⟨δ₀, hδ₀, hnear⟩ := h.exists_isNearTranslate hC h₀ hfin hJ₀ hℓ hη
  obtain ⟨δ, hδ, hδℓ, hδδ⟩ : ∃ δ > 0, 2 * δ < ℓ ∧ 2 * δ ≤ δ₀ :=
    ⟨min (ℓ / 3) (δ₀ / 2), by positivity, by linarith [min_le_left (ℓ / 3) (δ₀ / 2)],
      by linarith [min_le_right (ℓ / 3) (δ₀ / 2)]⟩
  have hκ : ∀ᶠ n in atTop, |κ n - 1| * |M| < δ := by
    have h1 := ((hC.tendsto_factor.sub_const 1).abs.mul_const |M|)
    rw [sub_self, abs_zero, zero_mul] at h1
    exact h1.eventually_lt_const hδ
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [hb, ht, hnear, hκ, eventually_relDist_cotangentLift hC.tendsto_map B hη,
    eventually_relDist_cotangentLift h.tendsto_map B (mul_pos two_pos hη)]
    with n hb ht hnear hκ hφ hψ D b hD i hi
  have htop : κ n * D.top.length ≤ (b i).length + 2 * δ := by
    have h1 : (κ n - 1) * D.top.length ≤ |κ n - 1| * |M| :=
      (le_abs_self _).trans_eq (abs_mul _ _) |>.trans (mul_le_mul_of_nonneg_left
        (abs_le_abs_of_nonneg D.top.length_pos.le (ht _).2) (abs_nonneg _))
    linarith
  have hone (j : Fin D.arity) : j = i := by
    by_contra hij
    have h1 := (hC.energy_disc h₀ (hR' n D) hD).1
    have h2 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i => (b i).length)
      (Finset.subset_univ {j, i}) fun k _ _ => (b k).length_pos.le
    rw [Finset.sum_pair hij] at h2
    linarith [(hb (b j)).1]
  have harity : D.arity = 1 := by
    rw [← Fintype.card_fin D.arity]
    exact Fintype.card_eq_one_iff.2 ⟨i, hone⟩
  refine ⟨harity, ?_⟩
  obtain ⟨c, hc⟩ := hnear D D.top (b i) ⟨rfl, harity, fun j => hone j ▸ hD i⟩ (hb _).1
    (htop.trans (by linarith))
  set c' : LinkChord K₀ p₀ := Chord.linkEquiv.symm c
  set q := D.puncture i with hq
  have hc1 : ‖c.start.2‖ = 1 := c.norm_start
  -- the points of the chord
  have hpt {z : ℂ} (hz : z ∈ upperHalf) :
      (z - q).arg / Real.pi * c.length ∈ Icc 0 c.length := by
    have h1 : 0 ≤ (z - q).arg := Complex.arg_nonneg_iff.2 (by simpa [upperHalf] using hz)
    have h2 := (div_le_one Real.pi_pos).2 (Complex.arg_le_pi (z - q))
    exact ⟨mul_nonneg (div_nonneg h1 Real.pi_pos.le) c.length_pos.le,
      mul_le_of_le_one_left c.length_pos.le h2⟩
  have hBc {t : ℝ} (ht : t ∈ Icc 0 c.length) : ‖(reebFlow t c.start).1‖ ≤ B := by
    have h1 : ‖t • c.start.2‖ ≤ c.length := by
      rw [norm_smul, hc1, mul_one, Real.norm_of_nonneg ht.1]
      exact ht.2
    have h2 : ‖c.start.1‖ + c.length ≤ B := hB (mem_range_self c')
    exact (norm_add_le _ _).trans (by linarith)
  have hD1 {z : ℂ} (hz : z ∈ upperHalf) (hzq : z ≠ q) : ∃ s > 0, relDist (D.toFun z)
      (scaleFibre s (reebFlow ((z - q).arg / Real.pi * c.length) c.start)) ≤ 2 * (ε / 20) := by
    obtain ⟨s, hs, h1⟩ := exists_relDist_reebFlow_le (hc i) hz hzq
    have h2 := hφ _ (reebFlow ((z - q).arg / Real.pi * c.length) c.start) s hs (hBc (hpt hz)) hc1 h1
    rw [cotangentLift_apply_symm] at h2
    exact ⟨s, hs, h2⟩
  have hD2 {z : ℂ} (hz : z ∈ upperHalf) (hzq : z ≠ q) : ∃ s > 0,
      relDist (cotangentLift (C n).map (D.toFun z))
        (scaleFibre s (reebFlow ((z - q).arg / Real.pi * c.length) c.start)) ≤
          2 * (2 * (ε / 20)) := by
    obtain ⟨s, hs, h1⟩ := hD1 hz hzq
    exact ⟨s, hs, hψ _ (reebFlow ((z - q).arg / Real.pi * c.length) c.start) s hs (hBc (hpt hz))
      hc1 h1⟩
  -- the real line
  have hreal (t : ℝ) : (t : ℂ) ∈ upperHalf := by simp [upperHalf]
  have hright {t : ℝ} (ht : q < t) :
      reebFlow (((t : ℂ) - q).arg / Real.pi * c.length) c.start = c.start := by
    rw [← Complex.ofReal_sub, Complex.arg_ofReal_of_nonneg (sub_pos.2 ht).le]
    simp [reebFlow]
  have hleft {t : ℝ} (ht : t < q) :
      reebFlow (((t : ℂ) - q).arg / Real.pi * c.length) c.start = reebFlow c.length c.start := by
    rw [← Complex.ofReal_sub, Complex.arg_ofReal_of_neg (sub_neg.2 ht), div_self Real.pi_ne_zero,
      one_mul]
  -- the letter
  have hbi : IsAsymptoticToCylinder D.toFun q (-1) (flowCylinder (b i).start (b i).length) := by
    have h1 := D.isDisc.asymptotic i
    rw [hD i] at h1
    exact h1
  obtain ⟨h1, h2⟩ := hbi.norm_sub_le (b i).norm_start (.inr ⟨rfl, rfl⟩) hc1
    (y' := reebFlow c.length c.start) hc1
    (fun t ht => hright ht ▸ hD1 (hreal t) (by exact_mod_cast ht.ne'))
    (fun t ht => hleft ht ▸ hD1 (hreal t) (by exact_mod_cast ht.ne))
  -- the chord at infinity
  obtain ⟨h3, h4⟩ := IsAsymptoticToCylinder.norm_sub_le (q := q) (y := c.start)
    (y' := reebFlow c.length c.start) D.isAsymptoticToCylinder_top D.top.norm_start (.inl rfl) hc1
    hc1
    (fun t ht => hright ht ▸ hD2 (hreal t) (by exact_mod_cast ht.ne'))
    (fun t ht => hleft ht ▸ hD2 (hreal t) (by exact_mod_cast ht.ne))
  have h5 := abs_length_sub_le (b i).norm_start hc1 (b i).length_pos.le c.length_pos.le
  have h6 := abs_length_sub_le D.top.norm_start hc1 D.top.length_pos.le c.length_pos.le
  refine ⟨c', by change ‖_ - c.start‖ < ε; linarith, by change |_ - c.length| < ε; linarith,
    by change ‖_ - c.start‖ < ε; linarith, by change |_ - c.length| < ε; linarith, fun z hz => ?_⟩
  obtain ⟨s, hs, h7⟩ := hD1 hz.1 (hz.2 i)
  exact ⟨s, hs, _, hpt hz.1, h7.trans_lt (by linarith)⟩

/-- **Short discs are strips.**  Let the data below and above a sequence of cobordisms have one
limit, with finitely many chords.  For large `n` a disc that has a letter hardly shorter than the
chord at infinity has no other letter, and it is near the cylinder over one chord of the limit. -/
theorem IsNearTrivial.exists_eventually_strip (h : IsNearTrivial C R J₀) (hK : KnotTendsto K K₀)
    (hK' : KnotTendsto K' K₀) (hp : Tendsto p atTop (𝓝 p₀)) (hp' : Tendsto p' atTop (𝓝 p₀))
    (h₀ : ∀ s, K₀ 0 s ≠ p₀) (hfin : Finite (LinkChord K₀ p₀)) (hJ : ∀ n, IsCylindrical (J n))
    (hJ' : ∀ n, IsCylindrical (J' n)) (hJ₀ : IsCylindrical J₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ᶠ n in atTop, ∀ (D : (C n).Disc) (b : Fin D.arity → LinkChord (K n) (p n)),
      (∀ i, D.chord i = .inl (b i)) → ∀ i, D.top.length ≤ (b i).length + δ →
        D.arity = 1 ∧ ∃ c : LinkChord K₀ p₀,
          ‖D.top.start - c.start‖ < ε ∧ |D.top.length - c.length| < ε ∧
          ‖(b i).start - c.start‖ < ε ∧ |(b i).length - c.length| < ε ∧
          ∀ z ∈ puncturedHalf D.puncture, ∃ s : ℝ, 0 < s ∧ ∃ t ∈ Icc 0 c.length,
            relDist (D.toFun z) (scaleFibre s (reebFlow t c.start)) < ε := by
  obtain ⟨N, φ, f, κ, 𝒯, hC⟩ := h.exists_isLimitFamily hK hp h₀ hJ hJ' hJ₀
  have hN := tendsto_add_atTop_nat N
  obtain ⟨δ, hδ, h1⟩ := hC.exists_eventually_strip (h.comp_add N)
    (fun m U hU => hN.eventually (hK m U hU)) (fun m U hU => hN.eventually (hK' m U hU))
    (hp.comp hN) (hp'.comp hN) h₀ hfin hJ₀ hε
  refine ⟨δ, hδ, ?_⟩
  rw [← map_add_atTop_eq_nat N]
  exact eventually_map.2 h1

end KnotContact

end
