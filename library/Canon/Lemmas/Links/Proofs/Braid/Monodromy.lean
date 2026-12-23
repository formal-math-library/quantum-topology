import Canon.Braid.PlaneBraid
import Canon.Lemmas.Agreement.Braid.HalfTwistExistence
import Canon.Lemmas.Braid.Basic
import Canon.Lemmas.Braid.PointFamily.Basic
import Canon.Lemmas.ConfigurationSpace.GeometricBraidLoops
import Canon.Published.Braid.Monodromy

/-!
# The braid of a family of point sets along a path

When a set of `m + 1` points of the plane depends on a complex parameter, its points move along a
path of parameters as strands of a braid. `Braid.PathBraid` reads this braid off the strands: it
follows the order of their imaginary parts and records the crossings, and the path may begin and end
over any point sets. `Published.Braid.IsMonodromyAlong` takes the homotopy class of the loop of
configurations, and so the path begins and ends over `{1, …, m + 1}`. For such paths the two notions
agree under the isomorphism of the braid groups that sends the generators to the half twists.

## Main definitions

* `Published.Links.BraidMonodromy.StrandBraid`: the braid of continuous strands.
* `Published.Links.BraidMonodromy.LoopBraid`: the braid of the strands of a loop of configurations.

## Main results

* `Published.Links.BraidMonodromy.strandBraid_square`: the braids around a square of configurations.
* `Published.Links.BraidMonodromy.loopBraid_iff`: the braid of a loop of configurations is its
  class.
* `Published.Links.BraidMonodromy.exists_mulEquiv_pathBraid`: the two notions agree.
-/

open Set
open scoped unitInterval

namespace Published.Links.BraidMonodromy

open _root_.Braid

variable {m : ℕ}

/-! ### Nearby paths of configurations -/

/-- Let two paths of configurations have the same pattern at nearby times. Then the braid of the
first path followed by the braid from its last configuration to the last configuration of the second
path is the braid between the first configurations followed by the braid of the second path. -/
theorem holonomy_mul_transport {r z r' z' : Fin (m + 1) → ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ) {β : ℝ}
    (N : ℕ) {α : ℝ} (hN : β - α ≤ N * (δ / 2))
    (hp : ∀ s ∈ Icc α β, ∀ t ∈ Icc α β, |s - t| < δ →
      SamePattern (r · s) (z · s) (r · t) (z · t) ∧ SamePattern (r · s) (z · s) (r' · t) (z' · t) ∧
        SamePattern (r' · s) (z' · s) (r' · t) (z' · t))
    {g g' : BraidGroup (m + 1)} (h : Holonomy r z α β g) (h' : Holonomy r' z' α β g') :
    g * transport (r · β) (z · β) (r' · β) (z' · β) =
      transport (r · α) (z · α) (r' · α) (z' · α) * g' := by
  induction N generalizing α g g' with
  | zero =>
    obtain rfl : α = β := le_antisymm h.le (by simpa using hN)
    have hs : ∀ s ∈ Icc α α, s = α := fun s hs => le_antisymm hs.2 hs.1
    have hα : α ∈ Icc α α := ⟨le_rfl, le_rfl⟩
    have h0 := hp α hα α hα (by simpa using hδ)
    rw [h.eq_transportAt fun s hs' t ht => by rw [hs s hs', hs t ht]; exact h0.1,
      h'.eq_transportAt fun s hs' t ht => by rw [hs s hs', hs t ht]; exact h0.2.2, transportAt,
      transportAt, transport_self, transport_self, one_mul, mul_one]
  | succ N ih =>
    obtain ⟨γ, hγ, hγ1, hγ2⟩ : ∃ γ ∈ Icc α β, γ - α ≤ δ / 2 ∧ β - γ ≤ N * (δ / 2) := by
      rcases le_total (α + δ / 2) β with hle | hle
      · refine ⟨α + δ / 2, ⟨by linarith, hle⟩, by linarith, ?_⟩
        push_cast at hN
        linarith
      · exact ⟨β, ⟨h.le, le_rfl⟩, by linarith, by rw [sub_self]; positivity⟩
    obtain ⟨g₁, g₂, h₁, h₂, rfl⟩ := h.split hγ
    obtain ⟨g₁', g₂', h₁', h₂', rfl⟩ := h'.split hγ
    have hnear : ∀ s ∈ Icc α γ, ∀ t ∈ Icc α γ, |s - t| < δ := fun s hs t ht =>
      abs_lt.2 ⟨by linarith [hs.1, ht.2], by linarith [ht.1, hs.2]⟩
    have hsub : ∀ s ∈ Icc α γ, s ∈ Icc α β := fun s hs => ⟨hs.1, hs.2.trans hγ.2⟩
    have hp' := fun s hs t ht => hp s (hsub s hs) t (hsub t ht) (hnear s hs t ht)
    have mα : α ∈ Icc α γ := ⟨le_rfl, hγ.1⟩
    have mγ : γ ∈ Icc α γ := ⟨hγ.1, le_rfl⟩
    have key : g₁ * transport (r · γ) (z · γ) (r' · γ) (z' · γ) =
        transport (r · α) (z · α) (r' · α) (z' · α) * g₁' := by
      rw [h₁.eq_transportAt fun s hs t ht => (hp' s hs t ht).1,
        h₁'.eq_transportAt fun s hs t ht => (hp' s hs t ht).2.2]
      exact (transport_mul_transport (hp' _ mα _ mγ).1 (hp' _ mγ _ mγ).2.1
        (hp' _ mα _ mγ).2.1).trans (transport_mul_transport (hp' _ mα _ mα).2.1
          (hp' _ mα _ mγ).2.2 (hp' _ mα _ mγ).2.1).symm
    rw [mul_assoc, ih hγ2 (fun s hs t ht => hp s ⟨hγ.1.trans hs.1, hs.2⟩ t ⟨hγ.1.trans ht.1, ht.2⟩)
      h₂ h₂', ← mul_assoc, key, mul_assoc]

/-- The braids around a square of configurations, for a family with the same pattern at nearby
parameters. -/
theorem holonomy_square_of_samePattern {R Z : ℝ → Fin (m + 1) → ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hp : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      |u - v| < δ → |s - t| < δ → SamePattern (R u · s) (Z u · s) (R v · t) (Z v · t))
    (hex : ∀ u ∈ Icc (0 : ℝ) 1, ∃ g, Holonomy (R u) (Z u) 0 1 g) (N : ℕ) {v : ℝ}
    (hv : v ∈ Icc (0 : ℝ) 1) (hN : v ≤ N * (δ / 2)) {g g' a b : BraidGroup (m + 1)}
    (hg : Holonomy (R 0) (Z 0) 0 1 g) (hg' : Holonomy (R v) (Z v) 0 1 g')
    (ha : Holonomy (fun k u => R u k 0) (fun k u => Z u k 0) 0 v a)
    (hb : Holonomy (fun k u => R u k 1) (fun k u => Z u k 1) 0 v b) : g * b = a * g' := by
  have h0 : ∀ x : ℝ, |x - x| < δ := fun x => by simpa using hδ
  have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have m1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  induction N generalizing v g' a b with
  | zero =>
    obtain rfl : v = 0 := le_antisymm (by simpa using hN) hv.1
    have hs : ∀ s ∈ Icc (0 : ℝ) 0, s = 0 := fun s hs => le_antisymm hs.2 hs.1
    rw [ha.eq_transportAt fun s hs' t ht => by
        rw [hs s hs', hs t ht]; exact hp 0 m0 0 m0 0 m0 0 m0 (h0 0) (h0 0),
      hb.eq_transportAt fun s hs' t ht => by
        rw [hs s hs', hs t ht]; exact hp 0 m0 0 m0 1 m1 1 m1 (h0 0) (h0 1), transportAt,
      transportAt, transport_self, transport_self, one_mul, mul_one, hg.unique hg']
  | succ N ih =>
    obtain ⟨w, hw, hw1, hw2⟩ : ∃ w ∈ Icc 0 v, v - w ≤ δ / 2 ∧ w ≤ N * (δ / 2) := by
      rcases le_total (δ / 2) v with hle | hle
      · refine ⟨v - δ / 2, ⟨by linarith, by linarith⟩, by linarith, ?_⟩
        push_cast at hN
        linarith
      · exact ⟨0, ⟨le_rfl, hv.1⟩, by linarith, by positivity⟩
    have hw' : w ∈ Icc (0 : ℝ) 1 := ⟨hw.1, hw.2.trans hv.2⟩
    obtain ⟨a₁, a₂, ha₁, ha₂, rfl⟩ := ha.split hw
    obtain ⟨b₁, b₂, hb₁, hb₂, rfl⟩ := hb.split hw
    obtain ⟨k, hk⟩ := hex w hw'
    have hnear : ∀ s ∈ Icc w v, ∀ t ∈ Icc w v, |s - t| < δ := fun s hs t ht =>
      abs_lt.2 ⟨by linarith [hs.1, ht.2], by linarith [ht.1, hs.2]⟩
    have hsub : ∀ s ∈ Icc w v, s ∈ Icc (0 : ℝ) 1 := fun s hs => ⟨hw.1.trans hs.1, hs.2.trans hv.2⟩
    have mw : w ∈ Icc w v := ⟨le_rfl, hw.2⟩
    have mv : v ∈ Icc w v := ⟨hw.2, le_rfl⟩
    obtain ⟨M, hM⟩ := exists_nat_ge (1 / (δ / 2))
    have key := holonomy_mul_transport hδ M
      (by rw [sub_zero]; exact (div_le_iff₀ (by positivity)).1 hM)
      (fun s hs t ht hst => ⟨hp w hw' w hw' s hs t ht (h0 w) hst,
        hp w hw' v hv s hs t ht (hnear w mw v mv) hst, hp v hv v hv s hs t ht (h0 v) hst⟩) hk hg'
    rw [ha₂.eq_transportAt fun s hs t ht =>
        hp s (hsub s hs) t (hsub t ht) 0 m0 0 m0 (hnear s hs t ht) (h0 0),
      hb₂.eq_transportAt fun s hs t ht =>
        hp s (hsub s hs) t (hsub t ht) 1 m1 1 m1 (hnear s hs t ht) (h0 1), ← mul_assoc,
      ih hw' hw2 hk ha₁ hb₁, mul_assoc, mul_assoc]
    exact congrArg _ key

/-! ### The braid of continuous strands -/

/-- The braid `g` is the holonomy of the strands `e` over the interval from `α` to `β`, the
imaginary part being the radius and the real part the height. -/
def StrandBraid (e : Fin (m + 1) → ℝ → ℂ) (α β : ℝ) (g : BraidGroup (m + 1)) : Prop :=
  Holonomy (fun a t => (e a t).im) (fun a t => (e a t).re) α β g

/-- Continuous strands that stay apart have a braid. -/
theorem exists_strandBraid {e : Fin (m + 1) → ℝ → ℂ} {α β : ℝ} (hαβ : α ≤ β)
    (he : ∀ a, ContinuousOn (e a) (Icc α β)) (hinj : ∀ t ∈ Icc α β, Function.Injective (e · t)) :
    ∃ g, StrandBraid e α β g :=
  IsLiftOn.exists_holonomy (E := fun w => range (e · w.re)) (γ := fun t : ℝ => (t : ℂ)) hαβ
    ⟨he, hinj, fun _ _ => rfl⟩

/-- **The braids around a square.** In a square of configurations the braid of the lower side
followed by that of the right side is the braid of the left side followed by that of the upper
side. -/
theorem strandBraid_square {G : Fin (m + 1) → ℝ → ℝ → ℂ}
    (hG : ∀ a, Continuous fun p : ℝ × ℝ => G a p.1 p.2)
    (hinj : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, Function.Injective (G · u t))
    {g g' a b : BraidGroup (m + 1)} (hg : StrandBraid (G · 0) 0 1 g)
    (hg' : StrandBraid (G · 1) 0 1 g') (ha : StrandBraid (fun k u => G k u 0) 0 1 a)
    (hb : StrandBraid (fun k u => G k u 1) 0 1 b) : g * b = a * g' := by
  have hπ := Real.two_pi_pos
  have hscale (t : ℝ) : 2 * Real.pi * t / (2 * Real.pi) = t := mul_div_cancel_left₀ t hπ.ne'
  have hunit : ∀ θ ∈ Icc 0 (2 * Real.pi), θ / (2 * Real.pi) ∈ Icc (0 : ℝ) 1 := fun θ hθ =>
    ⟨div_nonneg hθ.1 hπ.le, (div_le_one hπ).2 hθ.2⟩
  have hc (k : Fin (m + 1)) : Continuous fun p : ℝ × ℝ => G k p.1 (p.2 / (2 * Real.pi)) :=
    (hG k).comp (by fun_prop : Continuous fun p : ℝ × ℝ => (p.1, p.2 / (2 * Real.pi)))
  obtain ⟨δ, hδ, hp⟩ := exists_pos_samePattern
    (R := fun u k θ => (G k u (θ / (2 * Real.pi))).im)
    (Z := fun u k θ => (G k u (θ / (2 * Real.pi))).re)
    (fun k => Complex.continuous_im.comp (hc k)) (fun k => Complex.continuous_re.comp (hc k))
    fun u hu θ hθ k l hkl => by
      by_contra! h
      exact hkl (hinj u hu _ (hunit θ hθ) (Complex.ext h.2 h.1))
  have hδ' : 0 < min δ (δ / (2 * Real.pi)) := lt_min hδ (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_ge (1 / (min δ (δ / (2 * Real.pi)) / 2))
  refine holonomy_square_of_samePattern (R := fun u k t => (G k u t).im)
    (Z := fun u k t => (G k u t).re) hδ' (fun u hu v hv s hs t ht huv hst => ?_)
    (fun u hu => exists_strandBraid zero_le_one
      (fun k => ((hG k).comp (Continuous.prodMk_right u)).continuousOn) (hinj u hu)) N
    ⟨zero_le_one, le_rfl⟩ ((div_le_iff₀ (by positivity)).1 hN) hg hg' ha hb
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, 2 * Real.pi * t ∈ Icc 0 (2 * Real.pi) := fun t ht =>
    ⟨mul_nonneg hπ.le ht.1, mul_le_of_le_one_right hπ.le ht.2⟩
  have h := hp u hu v hv _ (hmem s hs) _ (hmem t ht) (huv.trans_le (min_le_left _ _)) (by
    rw [← mul_sub, abs_mul, abs_of_pos hπ, mul_comm]
    exact (lt_div_iff₀ hπ).1 (hst.trans_le (min_le_right _ _)))
  simpa only [hscale] using h

/-! ### The half twist -/

/-- The real parts of the points of the half twist. -/
theorem re_halfTwistPoints (j : Fin m) (t : ℝ) (k : Fin (m + 1)) :
    (halfTwistPoints (n := m + 1) j t k).re =
      if k.val = j.val then j.val + 3 / 2 - Real.cos (Real.pi * t) / 2
      else if k.val = j.val + 1 then j.val + 3 / 2 + Real.cos (Real.pi * t) / 2 else k.val + 1 := by
  have h := Complex.exp_ofReal_mul_I_re (Real.pi * t)
  push_cast at h
  unfold halfTwistPoints
  split_ifs <;> simp [slot, h] <;> ring

/-- The imaginary parts of the points of the half twist. -/
theorem im_halfTwistPoints (j : Fin m) (t : ℝ) (k : Fin (m + 1)) :
    (halfTwistPoints (n := m + 1) j t k).im =
      if k.val = j.val then -Real.sin (Real.pi * t) / 2
      else if k.val = j.val + 1 then Real.sin (Real.pi * t) / 2 else 0 := by
  have h := Complex.exp_ofReal_mul_I_im (Real.pi * t)
  push_cast at h
  unfold halfTwistPoints
  split_ifs <;> simp [slot, h] <;> ring

/-- The radii of the points of the half twist after a shear: the two moving points are at the
distance `d` from each other and between their neighbours. -/
noncomputable def shearRadius (j : Fin m) (d : ℝ) (k : Fin (m + 1)) : ℝ :=
  if k.val = j.val then -(j.val + 3 / 2) + d / 2
  else if k.val = j.val + 1 then -(j.val + 3 / 2) - d / 2 else -(k.val + 1)

theorem shearRadius_lt (j : Fin m) {d : ℝ} (hd : |d| < 3 / 2) {a b : Fin (m + 1)} (hab : a < b)
    (h0 : a.val = j.val → b.val = j.val + 1 → 0 < d) : shearRadius j d b < shearRadius j d a := by
  have cast {x y : ℕ} (h : x ≤ y) : (x : ℝ) ≤ y := Nat.cast_le.2 h
  have hab' : a.val < b.val := hab
  obtain ⟨h1, h2⟩ := abs_lt.1 hd
  unfold shearRadius
  split_ifs with hb ha ha' hb' ha ha' ha ha'
  · omega
  · omega
  · have := cast (show a.val + 1 ≤ j.val by omega)
    push_cast at this
    linarith
  · linarith [h0 ha hb']
  · omega
  · have := cast (show a.val + 1 ≤ j.val by omega)
    push_cast at this
    linarith
  · have := cast (show j.val + 2 ≤ b.val by omega)
    push_cast at this
    linarith
  · have := cast (show j.val + 2 ≤ b.val by omega)
    push_cast at this
    linarith
  · have := cast (show a.val + 1 ≤ b.val by omega)
    push_cast at this
    linarith

/-- Exchanging the two moving points changes the sign of their distance. -/
theorem shearRadius_slotSwap (j : Fin m) (d : ℝ) (k : Fin (m + 1)) :
    shearRadius j d (slotSwap (N := m + 1) j k) = shearRadius j (-d) k := by
  unfold shearRadius slotSwap
  rw [Equiv.swap_apply_def]
  simp only [Fin.ext_iff]
  split_ifs <;> simp_all <;> ring

/-- If the moving points are in the other order, the slots of the two are exchanged. -/
theorem shearRadius_lt_of_slotSwap (j : Fin m) {d : ℝ} (hd : |d| < 3 / 2) (h0 : d < 0)
    {a b : Fin (m + 1)} (hab : slotSwap (N := m + 1) j a < slotSwap (N := m + 1) j b) :
    shearRadius j d b < shearRadius j d a := by
  have h := shearRadius_lt j (d := -d) (by rwa [abs_neg]) hab fun _ _ => neg_pos.2 h0
  rwa [shearRadius_slotSwap, shearRadius_slotSwap, neg_neg] at h

/-- Two configurations whose points are in the same order of the keys have the same slots. -/
theorem slotPerm_eq_of_iff {r z r' z' : Fin (m + 1) → ℝ}
    (h : ∀ a b, radialKey r z a < radialKey r z b ↔ radialKey r' z' a < radialKey r' z' b) :
    slotPerm r z = slotPerm r' z' := by
  refine Tuple.eq_sort_iff.2 ⟨fun i k hik => ?_, fun i k hik he => ?_⟩
  · exact not_lt.1 fun hlt => (Tuple.monotone_sort (radialKey r z) hik).not_gt ((h _ _).2 hlt)
  · refine (Tuple.eq_sort_iff.1 (rfl : slotPerm r z = _)).2 i k hik (le_antisymm ?_ ?_)
    · exact not_lt.1 fun hlt => ((h _ _).1 hlt).ne he.symm
    · exact not_lt.1 fun hlt => ((h _ _).1 hlt).ne he

/-- A shear of distinct points on the real line has the trivial braid. -/
theorem strandBraid_shear {p : Fin (m + 1) → ℝ} (hp : Function.Injective p) :
    StrandBraid (fun k u => (p k - u * p k * Complex.I : ℂ)) 0 1 1 := by
  have hpat : PatternOn (fun k u => (p k - u * p k * Complex.I : ℂ).im)
      (fun k u => (p k - u * p k * Complex.I : ℂ).re) 0 1 := fun s _ t _ a b hab =>
    Or.inr (by simpa using mul_self_pos.2 (sub_ne_zero.2 (hp.ne hab)))
  have h := Holonomy.piece zero_le_one hpat
  rwa [transportAt, transport_eq_one_of_slotPerm_eq (slotPerm_eq_of_iff fun a b => ?_)] at h
  rw [radialKey_lt_iff, radialKey_lt_iff]
  simp only [Complex.sub_im, Complex.sub_re, Complex.ofReal_im, Complex.ofReal_re]
  simp

/-- **The half twist.** Its strands have the generator as their braid. -/
theorem strandBraid_halfTwistPoints (j : Fin m) :
    StrandBraid (fun k t => halfTwistPoints (n := m + 1) j t k) 0 1
      (BraidGroup.σ (n := m + 1) j) := by
  have hc (k : Fin (m + 1)) : Continuous fun t : ℝ => halfTwistPoints (n := m + 1) j t k := by
    unfold halfTwistPoints
    split_ifs <;> fun_prop
  -- the shear of the configurations of the half twist
  set G : Fin (m + 1) → ℝ → ℝ → ℂ := fun k u t => halfTwistPoints (n := m + 1) j t k -
    u * (halfTwistPoints (n := m + 1) j t k).re * Complex.I with hG
  have hGc (k : Fin (m + 1)) : Continuous fun p : ℝ × ℝ => G k p.1 p.2 := by
    have h1 := (hc k).comp (continuous_snd (X := ℝ) (Y := ℝ))
    exact h1.sub (((Complex.continuous_ofReal.comp continuous_fst).mul
      (Complex.continuous_ofReal.comp (Complex.continuous_re.comp h1))).mul continuous_const)
  have hGi (u t : ℝ) : Function.Injective (G · u t) := fun k l hkl => by
    have hre : (halfTwistPoints (n := m + 1) j t k).re =
        (halfTwistPoints (n := m + 1) j t l).re := by
      simpa [hG] using congrArg Complex.re hkl
    refine halfTwistPoints_injective (n := m + 1) j t ?_
    simpa [hG, hre] using hkl
  obtain ⟨g, hg⟩ := exists_strandBraid zero_le_one
    (fun k => (hc k).continuousOn (s := Icc 0 1))
    fun t _ => halfTwistPoints_injective (n := m + 1) j t
  have hg0 : StrandBraid (G · 0) 0 1 g := by simpa [hG] using hg
  have hends (t : ℝ) (ht : Real.sin (Real.pi * t) = 0) :
      StrandBraid (fun k u => G k u t) 0 1 1 := by
    have h1 (k : Fin (m + 1)) : halfTwistPoints (n := m + 1) j t k =
        ((halfTwistPoints (n := m + 1) j t k).re : ℂ) :=
      Complex.ext rfl (by rw [im_halfTwistPoints, ht, Complex.ofReal_im]; simp)
    have h2 := strandBraid_shear (p := fun k => (halfTwistPoints (n := m + 1) j t k).re)
      fun k l hkl => halfTwistPoints_injective (n := m + 1) j t (by
        show halfTwistPoints (n := m + 1) j t k = halfTwistPoints (n := m + 1) j t l
        rw [h1 k, h1 l]
        exact congrArg _ hkl)
    have h3 : (fun k (u : ℝ) => G k u t) = fun k (u : ℝ) =>
        (((halfTwistPoints (n := m + 1) j t k).re : ℂ) -
          u * (halfTwistPoints (n := m + 1) j t k).re * Complex.I) :=
      funext fun k => funext fun u => congrArg (· - _) (h1 k)
    rwa [h3]
  -- the sheared half twist has one crossing
  have hg1 : StrandBraid (G · 1) 0 1 (BraidGroup.σ (n := m + 1) j) := by
    set d : ℝ → ℝ := fun t => Real.cos (Real.pi * t) - Real.sin (Real.pi * t) with hd
    have him (k : Fin (m + 1)) (t : ℝ) : (G k 1 t).im = shearRadius j (d t) k := by
      have h1 : (G k 1 t).im = (halfTwistPoints (n := m + 1) j t k).im -
          (halfTwistPoints (n := m + 1) j t k).re := by simp [hG]
      rw [h1, re_halfTwistPoints, im_halfTwistPoints, shearRadius]
      split_ifs <;> ring
    have hre (k : Fin (m + 1)) (t : ℝ) :
        (G k 1 t).re = (halfTwistPoints (n := m + 1) j t k).re := by
      simp [hG]
    have hd1 (t : ℝ) : |d t| < 3 / 2 := abs_lt_of_sq_lt_sq (by
      nlinarith [Real.sin_sq_add_cos_sq (Real.pi * t),
        sq_nonneg (Real.cos (Real.pi * t) + Real.sin (Real.pi * t))]) (by norm_num)
    have hpos : ∀ t ∈ Icc (0 : ℝ) (1 / 3), 0 < Real.cos (Real.pi * t) := fun t ht =>
      Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos, ht.1], by nlinarith [Real.pi_pos, ht.2]⟩
    have hneg : ∀ t ∈ Icc (1 / 3 : ℝ) 1, d t < 0 := fun t ht => by
      have h1 : Real.cos (Real.pi * t) ≤ 1 / 2 := by
        rw [← Real.cos_pi_div_three]
        exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos, ht.2])
          (by nlinarith [Real.pi_pos, ht.1])
      have h2 : 0 ≤ Real.sin (Real.pi * t) := Real.sin_nonneg_of_nonneg_of_le_pi
        (by nlinarith [Real.pi_pos, ht.1]) (by nlinarith [Real.pi_pos, ht.2])
      by_contra h
      nlinarith [Real.sin_sq_add_cos_sq (Real.pi * t), not_lt.1 h]
    have h1 : PatternOn (fun k t => (G k 1 t).im) (fun k t => (G k 1 t).re) 0 (1 / 3) := by
      intro s hs t ht a b hab
      have hlt : ∀ a b : Fin (m + 1), a < b →
          0 < ((G a 1 s).im - (G b 1 s).im) * ((G a 1 t).im - (G b 1 t).im) ∨
            0 < ((G a 1 s).re - (G b 1 s).re) * ((G a 1 t).re - (G b 1 t).re) := fun a b hab => by
        by_cases hm : a.val = j.val ∧ b.val = j.val + 1
        · right
          have := mul_pos (hpos s hs) (hpos t ht)
          simp only [hre, re_halfTwistPoints, hm, if_true, Nat.succ_ne_self, if_false]
          ring_nf
          linarith
        · left
          simp only [him]
          exact mul_pos (sub_pos.2 (shearRadius_lt j (hd1 s) hab fun h h' => absurd ⟨h, h'⟩ hm))
            (sub_pos.2 (shearRadius_lt j (hd1 t) hab fun h h' => absurd ⟨h, h'⟩ hm))
      rcases lt_or_gt_of_ne hab with h | h
      · exact hlt a b h
      · have h2 := hlt b a h
        rwa [← neg_mul_neg, neg_sub, neg_sub, ← neg_mul_neg ((G b 1 s).re - _), neg_sub,
          neg_sub] at h2
    have hidle : IdleOn (fun k t => (G k 1 t).im) (slotSwap (N := m + 1) j) (1 / 3) 1 :=
      fun t ht a b hab => by
        simp only [him]
        exact shearRadius_lt_of_slotSwap j (hd1 t) (hneg t ht) hab
    have key := (Holonomy.piece (by norm_num) h1).trans
      (Holonomy.piece (by norm_num) (hidle.patternOn fun k t => (G k 1 t).re))
    have m1 : (1 / 3 : ℝ) ∈ Icc (1 / 3 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
    have m2 : (1 : ℝ) ∈ Icc (1 / 3 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
    have hcross := (transport_of_cross (r := fun k => (G k 1 0).im) (z := fun k => (G k 1 0).re)
      (r' := fun k => (G k 1 (1 / 3)).im) (z' := fun k => (G k 1 (1 / 3)).re) (e := Equiv.refl _) j
      (fun a b hab => by
        simp only [him]
        exact shearRadius_lt j (hd1 0) hab fun _ _ => by simp [hd])
      (hidle _ m1)).1 (by
        simp only [hre, re_halfTwistPoints]
        norm_num
        linarith)
    rw [transportAt, hcross, transportAt, transport_eq_one_of_idle (hidle _ m1) (hidle _ m2),
      mul_one] at key
    exact key
  have h := strandBraid_square hGc (fun u _ t _ => hGi u t) hg0 hg1 (hends 0 (by simp))
    (hends 1 (by simp))
  rw [mul_one, one_mul] at h
  rwa [← h]

/-! ### The braids of loops of configurations -/

/-- The points of a loop of configurations at every time. -/
def loopFamily (γ : Path (planeBase (m + 1)) (planeBase (m + 1))) (w : ℂ) : Set ℂ :=
  UnorderedConfigurationSpace.points (γ (projIcc 0 1 zero_le_one w.re))

/-- The strands of the loop `γ` of configurations have the braid `g`. -/
def LoopBraid (γ : Path (planeBase (m + 1)) (planeBase (m + 1))) (g : BraidGroup (m + 1)) : Prop :=
  PathBraid (loopFamily γ) (fun t => (t : ℂ)) 0 1 g

theorem loopFamily_ofReal (γ : Path (planeBase (m + 1)) (planeBase (m + 1))) (t : I) :
    loopFamily γ (t : ℝ) = UnorderedConfigurationSpace.points (γ t) := by
  rw [loopFamily, Complex.ofReal_re, projIcc_val]

/-- The braid of a loop is that of any strands for it. -/
theorem LoopBraid.of_strands {γ : Path (planeBase (m + 1)) (planeBase (m + 1))}
    {e : Fin (m + 1) → ℝ → ℂ} (he : ∀ a, ContinuousOn (e a) (Icc 0 1))
    (hinj : ∀ t ∈ Icc (0 : ℝ) 1, Function.Injective (e · t))
    (hγ : ∀ t : I, UnorderedConfigurationSpace.points (γ t) = range (e · t))
    {g : BraidGroup (m + 1)} (hg : StrandBraid e 0 1 g) : LoopBraid γ g :=
  ⟨e, ⟨he, hinj, fun t ht => ((loopFamily_ofReal γ ⟨t, ht⟩).trans (hγ ⟨t, ht⟩)).symm⟩, hg⟩

/-- Every loop of configurations has a braid. -/
theorem exists_loopBraid (γ : Path (planeBase (m + 1)) (planeBase (m + 1))) :
    ∃ g, LoopBraid γ g := by
  obtain ⟨f, hf, -, -, hp⟩ := UnorderedConfigurationSpace.exists_strands γ
    (w₀ := orderedBase (m + 1)) rfl
  have hc (a : Fin (m + 1)) : Continuous fun t : ℝ => f a (projIcc 0 1 zero_le_one t) :=
    (f a).continuous.comp continuous_projIcc
  obtain ⟨g, hg⟩ := exists_strandBraid zero_le_one (fun a => (hc a).continuousOn) fun t _ =>
    hf (projIcc 0 1 zero_le_one t)
  exact ⟨g, .of_strands (fun a => (hc a).continuousOn) (fun t _ => hf _)
    (fun t => by simpa only [projIcc_val] using hp t) hg⟩

/-- The braid of the half twist loop. -/
theorem loopBraid_halfTwistLoop (j : Fin m) :
    LoopBraid (halfTwistLoop (n := m + 1) j) (BraidGroup.σ (n := m + 1) j) := by
  refine .of_strands (fun a => ?_) (fun t _ => halfTwistPoints_injective (n := m + 1) j t)
    (fun t => rfl) (strandBraid_halfTwistPoints j)
  unfold halfTwistPoints
  split_ifs <;> fun_prop

/-- The braid of a product of loops. -/
theorem LoopBraid.trans {γ γ' : Path (planeBase (m + 1)) (planeBase (m + 1))}
    {g g' : BraidGroup (m + 1)} (h : LoopBraid γ g) (h' : LoopBraid γ' g') :
    LoopBraid (γ.trans γ') (g * g') := by
  obtain ⟨G, hG⟩ := exists_loopBraid (γ.trans γ')
  have hG' := hG
  obtain ⟨e, he, hb⟩ := hG'
  have hmid : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨g₁, g₂, h₁, h₂, rfl⟩ := hb.split hmid
  have hpts (t : I) : UnorderedConfigurationSpace.points (γ.trans γ' t) = range (e · t) :=
    (loopFamily_ofReal _ t).symm.trans (he.range_eq t t.2).symm
  have m₁ : ∀ t ∈ Icc (0 : ℝ) 1, t / 2 ∈ Icc (0 : ℝ) 1 := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have m₂ : ∀ t ∈ Icc (0 : ℝ) 1, (t + 1) / 2 ∈ Icc (0 : ℝ) 1 := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have k₁ : LoopBraid γ g₁ := by
    refine .of_strands (fun a => (he.continuousOn a).comp (by fun_prop) m₁)
      (fun t ht => he.injective _ (m₁ t ht)) (fun t => ?_)
      (h₁.comp_monotone (φ := fun t => t / 2) (by fun_prop)
        (fun s t hst => div_le_div_of_nonneg_right hst (by norm_num)) zero_le_one (by norm_num) rfl)
    have h := hpts ⟨t / 2, m₁ t t.2⟩
    rw [Path.trans_apply, dif_pos (by linarith [t.2.2])] at h
    exact (congrArg (fun s => (γ s).points) (Subtype.ext (by simp; ring))).trans h
  have k₂ : LoopBraid γ' g₂ := by
    refine .of_strands (fun a => (he.continuousOn a).comp (by fun_prop) m₂)
      (fun t ht => he.injective _ (m₂ t ht)) (fun t => ?_)
      (h₂.comp_monotone (φ := fun t => (t + 1) / 2) (by fun_prop)
        (fun s t hst => div_le_div_of_nonneg_right (by linarith) (by norm_num)) zero_le_one
        (by norm_num) (by norm_num))
    have h := hpts ⟨(t + 1) / 2, m₂ t t.2⟩
    rw [Path.trans_apply] at h
    split_ifs at h with ht
    · have ht0 : (t : ℝ) = 0 := le_antisymm (by simp at ht; linarith) t.2.1
      refine (congrArg UnorderedConfigurationSpace.points ?_).trans h
      exact (congrArg γ' (Subtype.ext ht0 : t = 0)).trans (γ'.source.trans (γ.target.symm.trans
        (congrArg γ (Subtype.ext (by simp [ht0])))))
    · exact (congrArg (fun s => (γ' s).points) (Subtype.ext (by simp; ring))).trans h
  rwa [PathBraid.unique h k₁, PathBraid.unique h' k₂]

/-- The braid of the inverse loop. -/
theorem LoopBraid.symm {γ : Path (planeBase (m + 1)) (planeBase (m + 1))} {g : BraidGroup (m + 1)}
    (h : LoopBraid γ g) : LoopBraid γ.symm g⁻¹ := by
  obtain ⟨e, he, hb⟩ := h
  have hm : ∀ t ∈ Icc (0 : ℝ) 1, 1 - t ∈ Icc (0 : ℝ) 1 := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  exact .of_strands (fun a => (he.continuousOn a).comp (by fun_prop) hm)
    (fun t ht => he.injective _ (hm t ht))
    (fun t => (loopFamily_ofReal γ (unitInterval.symm t)).symm.trans
      (he.range_eq _ (hm t t.2)).symm)
    (hb.comp_antitone (φ := fun t => 1 - t) (by fun_prop) (fun s _ t _ hst => by linarith)
      zero_le_one (by norm_num) (by norm_num))

/-- Constant strands have the trivial braid. -/
theorem StrandBraid.eq_one {e : Fin (m + 1) → ℝ → ℂ} {c : Fin (m + 1) → ℂ}
    (hc : Function.Injective c) (he : ∀ a, ∀ t ∈ Icc (0 : ℝ) 1, e a t = c a)
    {g : BraidGroup (m + 1)} (hg : StrandBraid e 0 1 g) : g = 1 := by
  have h : PathBraid (fun _ => range c) (fun _ => 0) 0 1 g :=
    ⟨e, ⟨fun a => (continuousOn_const (c := c a)).congr (he a),
      fun t ht => by simpa only [he _ t ht], fun t ht => by simp only [he _ t ht]⟩, hg⟩
  exact h.eq_one_of_const

/-- The braid of the constant loop. -/
theorem loopBraid_refl : LoopBraid (Path.refl (planeBase (m + 1))) 1 := by
  have hinj := (orderedBase (m + 1)).2
  obtain ⟨g, hg⟩ := exists_strandBraid (e := fun a (_ : ℝ) => (orderedBase (m + 1)).1 a) zero_le_one
    (fun a => continuousOn_const) fun _ _ => hinj
  exact hg.eq_one hinj (fun _ _ _ => rfl) ▸
    .of_strands (fun a => continuousOn_const) (fun _ _ => hinj) (fun _ => rfl) hg

/-- Homotopic loops have the same braid. -/
theorem LoopBraid.eq_of_homotopic {γ γ' : Path (planeBase (m + 1)) (planeBase (m + 1))}
    {g g' : BraidGroup (m + 1)} (h : LoopBraid γ g) (h' : LoopBraid γ' g') (hγ : γ.Homotopic γ') :
    g = g' := by
  obtain ⟨G, hG, hends, h0, h1⟩ := (UnorderedConfigurationSpace.homotopic_iff_exists_deformation
    (w₀ := orderedBase (m + 1)) γ γ').1 hγ
  let p (t : ℝ) : I := projIcc 0 1 zero_le_one t
  have hp : Continuous p := continuous_projIcc
  have hc (k : Fin (m + 1)) : Continuous fun q : ℝ × ℝ => G k (p q.1, p q.2) :=
    (G k).continuous.comp ((hp.comp continuous_fst).prodMk (hp.comp continuous_snd))
  -- the ends of the strands do not move
  have hconst (s : I) (hs : ∀ u k, G k (u, s) ∈ range (orderedBase (m + 1)).1) (k : Fin (m + 1))
      (u : I) : G k (u, s) = G k (0, s) := by
    obtain ⟨c, -, hc'⟩ := (isPreconnected_univ (α := I)).eqOn_const_of_mapsTo
      (f := fun u => G k (u, s)) (T := range (orderedBase (m + 1)).1) (finite_range _).isDiscrete
      ((G k).continuous.comp (Continuous.prodMk_left s)).continuousOn (fun u _ => hs u k)
      (range_nonempty _)
    exact (hc' (mem_univ u)).trans (hc' (mem_univ 0)).symm
  have hrow (s : I) (δ : Path (planeBase (m + 1)) (planeBase (m + 1)))
      (hδ : UnorderedConfigurationSpace.graph
        (u := UnorderedConfigurationSpace.mk (orderedBase (m + 1)))
        (u' := UnorderedConfigurationSpace.mk (orderedBase (m + 1))) δ =
          {q : ℂ × I | ∃ i, G i (s, q.2) = q.1}) {b : BraidGroup (m + 1)} (hb : LoopBraid δ b) :
      StrandBraid (fun k t => G k (s, p t)) 0 1 b := by
    have hc' (k : Fin (m + 1)) : Continuous fun t => G k (s, p t) :=
      (G k).continuous.comp (continuous_const.prodMk hp)
    obtain ⟨b', hb'⟩ := exists_strandBraid zero_le_one (fun k => (hc' k).continuousOn)
      fun t _ => hG (s, p t)
    have : LoopBraid δ b' := .of_strands (fun k => (hc' k).continuousOn) (fun t _ => hG _)
      (fun t => Set.ext fun z => by
        have := Set.ext_iff.1 hδ (z, t)
        simp only [p, projIcc_val]
        exact this) hb'
    rwa [PathBraid.unique hb this]
  have hcol (s : ℝ) (hs : ∀ u k, G k (u, p s) ∈ range (orderedBase (m + 1)).1) :
      StrandBraid (fun k u => G k (p u, p s)) 0 1 1 := by
    obtain ⟨b, hb⟩ := exists_strandBraid zero_le_one
      (fun k => ((hc k).comp (Continuous.prodMk_left s)).continuousOn) fun u _ => hG (p u, p s)
    rwa [← hb.eq_one (hG (0, p s)) fun k u _ => hconst (p s) hs k (p u)]
  have p0 : p 0 = 0 := projIcc_left zero_le_one
  have p1 : p 1 = 1 := projIcc_right zero_le_one
  have key := strandBraid_square hc (fun u _ t _ => hG (p u, p t)) (p0 ▸ hrow 0 γ h0 h)
    (p1 ▸ hrow 1 γ' h1 h') (hcol 0 fun u k => p0 ▸ (hends u k).1)
    (hcol 1 fun u k => p1 ▸ (hends u k).2)
  rwa [mul_one, one_mul] at key

/-- **The braid of a loop of configurations is its class.** Under the isomorphism that sends the
generators to the half twists, the braid of the strands of a loop corresponds to its class. -/
theorem loopBraid_iff (Φ : BraidGroup (m + 1) ≃* ConfigBraidGroup (m + 1))
    (hΦ : ∀ j : Fin m, Φ (BraidGroup.σ (n := m + 1) j) = halfTwistClass (n := m + 1) j)
    (γ : Path (planeBase (m + 1)) (planeBase (m + 1))) (g : BraidGroup (m + 1)) :
    LoopBraid γ g ↔
      Φ g = MulOpposite.op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) := by
  have key (g : BraidGroup (m + 1)) : ∃ γ : Path (planeBase (m + 1)) (planeBase (m + 1)),
      Φ g = MulOpposite.op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) ∧
        LoopBraid γ g := by
    have hg : g ∈ Subgroup.closure (range (BraidGroup.σ (n := m + 1))) := by
      rw [BraidGroup.closure_range_σ]
      trivial
    induction hg using Subgroup.closure_induction with
    | mem _ h =>
      obtain ⟨j, rfl⟩ := h
      exact ⟨halfTwistLoop j, hΦ j, loopBraid_halfTwistLoop j⟩
    | one => exact ⟨_, map_one Φ, loopBraid_refl⟩
    | mul g g' _ _ h h' =>
      obtain ⟨γ, h1, h2⟩ := h
      obtain ⟨γ', h1', h2'⟩ := h'
      exact ⟨γ.trans γ', by rw [map_mul, h1, h1']; rfl, h2.trans h2'⟩
    | inv g _ h =>
      obtain ⟨γ, h1, h2⟩ := h
      exact ⟨γ.symm, by rw [map_inv, h1]; rfl, h2.symm⟩
  have hop {γ γ' : Path (planeBase (m + 1)) (planeBase (m + 1))}
      (h : MulOpposite.op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
        MulOpposite.op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ'))) :
      γ.Homotopic γ' := Path.Homotopic.Quotient.exact (MulOpposite.op_injective h)
  constructor
  · intro h
    obtain ⟨δ, h1, h2⟩ := key (Φ.symm (MulOpposite.op (FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk γ))))
    rw [Φ.apply_symm_apply] at h1
    rw [h.eq_of_homotopic h2 (hop h1), Φ.apply_symm_apply]
  · intro h
    obtain ⟨δ, h1, h2⟩ := key g
    obtain ⟨g', hg'⟩ := exists_loopBraid γ
    rwa [← hg'.eq_of_homotopic h2 (hop (h.symm.trans h1))]

/-! ### The two notions -/

/-- The two notions over the unit interval. -/
theorem isMonodromyAlong_iff_pathBraid_extend (Φ : BraidGroup (m + 1) ≃* ConfigBraidGroup (m + 1))
    (hΦ : ∀ j : Fin m, Φ (BraidGroup.σ (n := m + 1) j) = halfTwistClass (n := m + 1) j)
    (E : ℂ → Set ℂ) {x y : ℂ} (a : Path x y) (g : BraidGroup (m + 1)) :
    Published.Braid.IsMonodromyAlong E a (Φ g) ↔
      PathBraid E a.extend 0 1 g ∧ E x = braidEnds (m + 1) ∧ E y = braidEnds (m + 1) := by
  constructor
  · rintro ⟨γ, hγ, hb⟩
    have hp (t : I) : UnorderedConfigurationSpace.points (γ t) = E (a t) :=
      Set.ext fun z => Set.ext_iff.1 hγ (z, t)
    obtain ⟨e, he, hg⟩ := (loopBraid_iff Φ hΦ γ g).2 hb
    refine ⟨⟨e, ⟨he.continuousOn, he.injective, fun t ht => ?_⟩, hg⟩, ?_, ?_⟩
    · rw [he.range_eq t ht, a.extend_apply ht]
      exact (loopFamily_ofReal γ ⟨t, ht⟩).trans (hp ⟨t, ht⟩)
    · have h := hp 0
      rw [γ.source, a.source] at h
      exact h.symm
    · have h := hp 1
      rw [γ.target, a.target] at h
      exact h.symm
  · rintro ⟨⟨e, he, hg⟩, hx, hy⟩
    have hr (t : I) : range (e · t) = E (a t) := by
      rw [he.range_eq t t.2, a.extend_apply t.2]
    let γ : Path (planeBase (m + 1)) (planeBase (m + 1)) :=
      UnorderedConfigurationSpace.strandPath (w₀ := orderedBase (m + 1))
        (fun i => ⟨fun t => e i t, (he.continuousOn i).comp_continuous continuous_subtype_val
          fun t => t.2⟩) (fun t => he.injective t t.2)
        (fun i => ((hr 0).trans ((congrArg E a.source).trans hx)).subset (mem_range_self i))
        (fun i => ((hr 1).trans ((congrArg E a.target).trans hy)).subset (mem_range_self i))
    refine ⟨γ, Set.ext fun p => ?_, (loopBraid_iff Φ hΦ γ g).1
      (.of_strands he.continuousOn he.injective (fun t => rfl) hg)⟩
    rw [mem_ofPred_eq, ← hr]
    exact Iff.rfl

/-- The two notions over any interval. -/
theorem isMonodromyAlong_iff_pathBraid (Φ : BraidGroup (m + 1) ≃* ConfigBraidGroup (m + 1))
    (hΦ : ∀ j : Fin m, Φ (BraidGroup.σ (n := m + 1) j) = halfTwistClass (n := m + 1) j)
    (E : ℂ → Set ℂ) {γ : ℝ → ℂ} {α β : ℝ} (hαβ : α ≤ β) {x y : ℂ} (a : Path x y)
    (ha : ∀ t : I, a t = γ (α + t * (β - α))) (g : BraidGroup (m + 1)) :
    Published.Braid.IsMonodromyAlong E a (Φ g) ↔
      PathBraid E γ α β g ∧ E x = braidEnds (m + 1) ∧ E y = braidEnds (m + 1) := by
  rw [isMonodromyAlong_iff_pathBraid_extend Φ hΦ]
  refine and_congr_left fun _ => ?_
  have hback {g' : BraidGroup (m + 1)} (h : PathBraid E γ α β g') :
      PathBraid E a.extend 0 1 g' := by
    obtain ⟨e, he, hg⟩ := h.comp_monotone (φ := fun t => α + t * (β - α)) (by fun_prop)
      (fun s t hst => by nlinarith) zero_le_one (by ring) (by ring)
    exact ⟨e, ⟨he.continuousOn, he.injective, fun t ht => (he.range_eq t ht).trans
      (congrArg E ((a.extend_apply ht).trans (ha ⟨t, ht⟩)).symm)⟩, hg⟩
  refine ⟨fun h => ?_, hback⟩
  obtain ⟨e, he, -⟩ := id h
  have hm : ∀ t ∈ Icc α β, (t - α) / (β - α) ∈ Icc (0 : ℝ) 1 := fun t ht =>
    ⟨div_nonneg (sub_nonneg.2 ht.1) (sub_nonneg.2 hαβ),
      div_le_one_of_le₀ (by linarith [ht.2]) (sub_nonneg.2 hαβ)⟩
  have he' : IsLiftOn E γ (Icc α β) fun i t => e i ((t - α) / (β - α)) := by
    refine ⟨fun i => (he.continuousOn i).comp (by fun_prop) hm,
      fun t ht => he.injective _ (hm t ht),
      fun t ht => (he.range_eq _ (hm t ht)).trans (congrArg E ?_)⟩
    rw [a.extend_apply (hm t ht), ha]
    refine congrArg γ ?_
    rcases hαβ.eq_or_lt with rfl | hlt
    · simp [le_antisymm ht.2 ht.1]
    · simp [div_mul_cancel₀ _ (sub_pos.2 hlt).ne']
  obtain ⟨g', hg'⟩ := he'.exists_holonomy hαβ
  have h' : PathBraid E γ α β g' := ⟨_, he', hg'⟩
  rwa [h.unique (hback h')]

/-- **The braids of `Published.Braid.IsMonodromyAlong` and `Braid.PathBraid` agree**: there is an
isomorphism `Φ` of the braid groups, sending the generators to the half twists, such that for every
family `E` of subsets of the plane and every path `γ` over an interval `[α, β]`, run through by `a`
in unit time, the braid `Φ g` is the monodromy along `a` if and only if `g` is the braid of the
family along `γ` and the path begins and ends over `{1, …, m + 1}`. -/
theorem exists_mulEquiv_pathBraid (m : ℕ) :
    ∃ Φ : BraidGroup (m + 1) ≃* ConfigBraidGroup (m + 1),
      (∀ j : Fin m, Φ (BraidGroup.σ (n := m + 1) j) = halfTwistClass (n := m + 1) j) ∧
      ∀ (E : ℂ → Set ℂ) (γ : ℝ → ℂ) (α β : ℝ), α ≤ β → ∀ (x y : ℂ) (a : Path x y),
        (∀ t : I, a t = γ (α + t * (β - α))) → ∀ g : BraidGroup (m + 1),
        (Published.Braid.IsMonodromyAlong E a (Φ g) ↔
          PathBraid E γ α β g ∧ E x = braidEnds (m + 1) ∧ E y = braidEnds (m + 1)) :=
  let ⟨Φ, hΦ⟩ := RefAgreement.Braid.exists_mulEquiv_halfTwistClass (m + 1)
  ⟨Φ, hΦ, fun E _ _ _ hαβ _ _ a ha => isMonodromyAlong_iff_pathBraid Φ hΦ E hαβ a ha⟩

end Published.Links.BraidMonodromy
