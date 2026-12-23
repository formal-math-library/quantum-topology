/-
Lemmas only: parameters of a chain of points that runs monotone in the windows of a link.
-/
import Canon.Lemmas.FloerLinks.Detection.NearClass.Parameters
import Canon.Lemmas.FloerLinks.Detection.NearClass.WindowArcs

/-!
# Parameters of a chain in the windows of a link

A periodic chain of points with short steps near a link that never goes backwards in a window,
does not stall in one and crosses each middle level at one point only follows one component once:
it has weakly growing parameters with a turn over a period, and it crosses every middle level.

## Main results

* `Knot.Link.HasWindows.drop`: parameters of such a chain hardly fall.
* `Knot.Link.HasWindows.exists_crossing`: parameters that grow cross every level.
* `Knot.Link.HasWindows.one_le_turns`, `Knot.Link.HasWindows.turns_eq_one`: it turns once.
* `Knot.Link.HasWindows.exists_parameters`: the parameters.
-/

open scoped Manifold ContDiff InnerProductSpace

open Set

namespace Knot.Link.HasWindows

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {n : ℕ}
  {L : Link 𝓘(ℝ, F) F n} {W : Fin n → ℝ → F} {C R : ℝ} {i : Fin n} {p : ℤ → F} {θ : ℤ → ℝ}
  {e ε : ℝ}

/-- **Parameters of a chain that runs monotone hardly fall.** -/
theorem drop (h : L.HasWindows W C R) (hε : 0 ≤ ε) (he : 0 ≤ e) (hsmall : 4 * C * ε + e < R / 4)
    (hnear : ∀ m, ‖p m - L i (θ m)‖ ≤ ε)
    (hstep : ∀ m, ∀ τ ∈ uIcc (θ m) (θ (m + 1)), ‖L i τ - L i (θ m)‖ ≤ e)
    (hmono : ∀ s m, ‖p m - L i s‖ ≤ R → 0 ≤ ⟪p (m + 1) - p m, W i s⟫_ℝ) {k l : ℤ} (hkl : k ≤ l) :
    θ k ≤ θ l ∨ ∀ τ ∈ Icc (θ l) (θ k), ‖L i τ - L i (θ k)‖ ≤ 2 * C * ε := by
  obtain ⟨d, hd⟩ : ∃ d : ℕ, (d : ℤ) = l - k := ⟨(l - k).toNat, by omega⟩
  induction d using Nat.strong_induction_on generalizing k with
  | _ d ih =>
  have hR := h.pos
  have hC := h.one_le
  have hCε : ε ≤ C * ε := le_mul_of_one_le_left hε hC
  obtain ⟨a, b, has, hsb, hball, hLa, hLb, -, -⟩ := h.exists_exit i (θ k)
  set s := θ k
  have hk : ‖L i s - L i s‖ ≤ R := by simpa using hR.le
  have inside : ∀ m, k ≤ m → (∀ m', k ≤ m' → m' < m → θ m' ∈ Ioo a b) → θ m ∈ Icc a b →
      s ≤ θ m ∨ ∀ τ ∈ Icc (θ m) s, ‖L i τ - L i s‖ ≤ 2 * C * ε := by
    intro m hm hprev hmab
    obtain ⟨t, ht⟩ : ∃ t : ℕ, (t : ℤ) = m - k := ⟨(m - k).toNat, by omega⟩
    have hlev : ∀ u : ℕ, u ≤ t → ⟪p k, W i s⟫_ℝ ≤ ⟪p (k + u), W i s⟫_ℝ := fun u hu => by
      induction u with
      | zero => simp
      | succ u ihu =>
        have hu' := hprev (k + u) (by omega) (by omega)
        have h₁ := hball _ ⟨hu'.1.le, hu'.2.le⟩
        have h₂ := hmono s (k + u) (by
          have := norm_sub_le_norm_sub_add_norm_sub (p (k + u)) (L i (θ (k + u))) (L i s)
          linarith [hnear (k + u)])
        rw [inner_sub_left] at h₂
        rw [Nat.cast_succ, ← add_assoc]
        linarith [ihu (by omega)]
    have hlev' := hlev t le_rfl
    rw [show k + (t : ℤ) = m by omega] at hlev'
    refine (le_or_gt s (θ m)).imp id fun hlt τ hτ => ?_
    have hbl : ∀ σ ∈ Icc (θ m) s, ‖L i σ - L i s‖ ≤ R := fun σ hσ =>
      (hball σ ⟨hmab.1.trans hσ.1, hσ.2.trans hsb.le⟩).trans (by linarith)
    refine (h.cone i s i τ i s (hbl τ hτ) hk).trans ?_
    rw [mul_comm 2 C, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ h.slope_pos.le
    have h₁ := h.inner_le hτ.1 fun σ hσ => hbl σ ⟨hσ.1, hσ.2.trans hτ.2⟩
    have h₂ := h.inner_le hτ.2 fun σ hσ => hbl σ ⟨hτ.1.trans hσ.1, hσ.2⟩
    have h₃ := h.abs_inner_le i s (p k - L i s)
    have h₄ := h.abs_inner_le i s (p m - L i (θ m))
    rw [inner_sub_left, abs_le] at h₃ h₄
    rw [inner_sub_left, abs_of_nonpos (by linarith)]
    linarith [hnear k, hnear m]
  by_cases hall : ∀ m, k ≤ m → m ≤ l → θ m ∈ Ioo a b
  · have hl := hall l hkl le_rfl
    exact inside l hkl (fun m hm hm' => hall m hm hm'.le) ⟨hl.1.le, hl.2.le⟩
  -- the first time outside
  push Not at hall
  obtain ⟨m₀, hm₀, hm₀l, hm₀out⟩ := hall
  classical
  have hex : ∃ u : ℕ, θ (k + u) ∉ Ioo a b := ⟨(m₀ - k).toNat, by
    rwa [show k + (((m₀ - k).toNat : ℕ) : ℤ) = m₀ by omega]⟩
  set u := Nat.find hex
  have hu := Nat.find_spec hex
  have hule : u ≤ (m₀ - k).toNat := Nat.find_le (by
    rwa [show k + (((m₀ - k).toNat : ℕ) : ℤ) = m₀ by omega])
  have hbefore : ∀ m, k ≤ m → m < k + u → θ m ∈ Ioo a b := fun m hm hm' => by
    have := Nat.find_min hex (show (m - k).toNat < u by omega)
    rw [not_not, show k + (((m - k).toNat : ℕ) : ℤ) = m by omega] at this
    exact this
  have hu1 : 1 ≤ u := Nat.one_le_iff_ne_zero.2 fun e => hu (by
    rw [show (Nat.find hex : ℤ) = 0 by exact_mod_cast e, add_zero]
    exact ⟨has, hsb⟩)
  have hlast := hbefore (k + u - 1) (by omega) (by omega)
  have hstep' := hstep (k + u - 1)
  rw [sub_add_cancel] at hstep'
  -- it leaves forwards
  have hge : b ≤ θ (k + u) := by
    by_contra hlt
    push Not at hlt
    have hle : θ (k + u) ≤ a := not_lt.1 fun h' => hu ⟨h', hlt⟩
    have ha := hstep' a (mem_uIcc.2 (Or.inr ⟨hle, hlast.1.le⟩))
    rcases inside (k + u - 1) (by omega) (fun m hm hm' => hbefore m hm (by omega))
      ⟨hlast.1.le, hlast.2.le⟩ with hs | hs
    · have hs' := hstep' s (mem_uIcc.2 (Or.inr ⟨hle.trans has.le, hs⟩))
      have := norm_sub_le_norm_sub_add_norm_sub (L i a) (L i (θ (k + u - 1))) (L i s)
      rw [norm_sub_rev (L i (θ (k + u - 1))) (L i s), hLa] at this
      nlinarith
    · rcases le_or_gt (θ (k + u - 1)) s with hls | hls
      · have hs' := hs _ ⟨le_rfl, hls⟩
        have := norm_sub_le_norm_sub_add_norm_sub (L i a) (L i (θ (k + u - 1))) (L i s)
        rw [hLa] at this
        nlinarith
      · have hs' := hstep' s (mem_uIcc.2 (Or.inr ⟨hle.trans has.le, hls.le⟩))
        have := norm_sub_le_norm_sub_add_norm_sub (L i a) (L i (θ (k + u - 1))) (L i s)
        rw [norm_sub_rev (L i (θ (k + u - 1))) (L i s), hLa] at this
        nlinarith
  rcases ih (l - (k + u)).toNat (by omega) (k := k + u) (by omega) (by omega) with hl | hl
  · exact Or.inl ((hsb.le.trans hge).trans hl)
  · refine Or.inl (not_lt.1 fun hlt => ?_)
    have hs' := hl s ⟨hlt.le, hsb.le.trans hge⟩
    have hb' := hl b ⟨(hlt.trans hsb).le, hge⟩
    have := norm_sub_le_norm_sub_add_norm_sub (L i b) (L i (θ (k + u))) (L i s)
    rw [norm_sub_rev (L i (θ (k + u))) (L i s), hLb] at this
    nlinarith

/-- **Parameters that grow cross every middle level.** -/
theorem exists_crossing (h : L.HasWindows W C R) (hε : 0 ≤ ε) (he : 0 ≤ e)
    (hsmall : ε + e < R / (4 * C)) (hnear : ∀ m, ‖p m - L i (θ m)‖ ≤ ε)
    (hstep : ∀ m, ∀ τ ∈ uIcc (θ m) (θ (m + 1)), ‖L i τ - L i (θ m)‖ ≤ e)
    (hlo : ∀ x, ∃ m, θ m < x) (hhi : ∀ x k, ∃ m, k ≤ m ∧ x < θ m) (s : ℝ) :
    ∃ m, (∀ τ ∈ uIcc s (θ m), ‖L i τ - L i s‖ ≤ R / 2) ∧ ‖p m - L i s‖ ≤ R ∧
      ⟪p m, W i s⟫_ℝ ≤ ⟪L i s, W i s⟫_ℝ ∧ ⟪L i s, W i s⟫_ℝ < ⟪p (m + 1), W i s⟫_ℝ := by
  classical
  have hR := h.pos
  have hC := h.one_le
  have hC4 : R / (4 * C) ≤ R / 4 := div_le_div_of_nonneg_left hR.le (by norm_num) (by linarith)
  have hC2 : R / (2 * C) = 2 * (R / (4 * C)) := by
    field_simp
    ring
  obtain ⟨a, b, has, hsb, hball, hLa, hLb, hla, hlb⟩ := h.exists_exit i s
  obtain ⟨m₀, hm₀⟩ := hlo a
  obtain ⟨m₁, hm₁, hm₁b⟩ := hhi b m₀
  -- the first time beyond, and the last time before
  have hexE : ∃ u : ℕ, b < θ (m₀ + u) := ⟨(m₁ - m₀).toNat, by
    rwa [show m₀ + (((m₁ - m₀).toNat : ℕ) : ℤ) = m₁ by omega]⟩
  obtain ⟨E, hE, hEmin⟩ : ∃ E : ℕ, b < θ (m₀ + E) ∧ ∀ u < E, θ (m₀ + u) ≤ b :=
    ⟨Nat.find hexE, Nat.find_spec hexE, fun u hu => not_lt.1 (Nat.find_min hexE hu)⟩
  have hexF : ∃ u : ℕ, θ (m₀ + E - u) < a := ⟨E, by simpa using hm₀⟩
  obtain ⟨G, hG, hGmin⟩ : ∃ G : ℕ, θ (m₀ + E - G) < a ∧ ∀ u < G, a ≤ θ (m₀ + E - u) :=
    ⟨Nat.find hexF, Nat.find_spec hexF, fun u hu => not_lt.1 (Nat.find_min hexF hu)⟩
  have hGE : G ≤ E := by
    by_contra hlt
    push Not at hlt
    have := hGmin E hlt
    rw [add_sub_cancel_right] at this
    linarith
  obtain ⟨f, hf⟩ : ∃ f, f = m₀ + E - (G : ℤ) := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = m₀ + (E : ℤ) := ⟨_, rfl⟩
  rw [← hf] at hG
  rw [← hg] at hE
  have hmid : ∀ m, f < m → m < g → a ≤ θ m ∧ θ m ≤ b := fun m h₁ h₂ => by
    have hu₁ := hGmin (g - m).toNat (by omega)
    rw [show m₀ + E - (((g - m).toNat : ℕ) : ℤ) = m by omega] at hu₁
    have hu₂ := hEmin (m - m₀).toNat (by omega)
    rw [show m₀ + (((m - m₀).toNat : ℕ) : ℤ) = m by omega] at hu₂
    exact ⟨hu₁, hu₂⟩
  have hfg : f + 1 < g := by
    rcases lt_trichotomy f g with hlt | heq | hgt
    · rcases (show f + 1 < g ∨ f + 1 = g by omega) with h' | h'
      · exact h'
      · exfalso
        have ha := hstep f a (mem_uIcc.2 (Or.inl ⟨hG.le, by rw [h']; linarith⟩))
        have hs' := hstep f s (mem_uIcc.2 (Or.inl ⟨by linarith, by rw [h']; linarith⟩))
        have := norm_sub_le_norm_sub_add_norm_sub (L i a) (L i (θ f)) (L i s)
        rw [norm_sub_rev (L i (θ f)) (L i s), hLa] at this
        linarith
    · rw [heq] at hG
      linarith
    · omega
  have hdist : ∀ m, f < m → m < g → ‖p m - L i s‖ ≤ R := fun m h₁ h₂ => by
    have := norm_sub_le_norm_sub_add_norm_sub (p m) (L i (θ m)) (L i s)
    linarith [hball (θ m) ⟨(hmid m h₁ h₂).1, (hmid m h₁ h₂).2⟩, hnear m]
  -- the levels at the two ends
  have hlev : ∀ m x, ‖L i x - L i (θ m)‖ ≤ 2 * e →
      |⟪p m, W i s⟫_ℝ - ⟪L i x, W i s⟫_ℝ| ≤ ε + 2 * e := fun m x hx => by
    rw [← inner_sub_left]
    refine (h.abs_inner_le i s _).trans ?_
    have := norm_sub_le_norm_sub_add_norm_sub (p m) (L i (θ m)) (L i x)
    rw [norm_sub_rev] at hx
    linarith [hnear m]
  have hfirst : ⟪p (f + 1), W i s⟫_ℝ ≤ ⟪L i s, W i s⟫_ℝ := by
    have ha := hstep f a (mem_uIcc.2 (Or.inl ⟨hG.le, (hmid _ (by omega) hfg).1⟩))
    have hb := hstep f (θ (f + 1)) right_mem_uIcc
    have hx : ‖L i a - L i (θ (f + 1))‖ ≤ 2 * e := by
      have := norm_sub_le_norm_sub_add_norm_sub (L i a) (L i (θ f)) (L i (θ (f + 1)))
      rw [norm_sub_rev (L i (θ f)) (L i (θ (f + 1)))] at this
      linarith
    linarith [abs_le.1 (hlev _ _ hx)]
  have hlast : ⟪L i s, W i s⟫_ℝ < ⟪p (g - 1), W i s⟫_ℝ := by
    have hb := hstep (g - 1) b (by
      rw [sub_add_cancel]
      exact mem_uIcc.2 (Or.inl ⟨(hmid _ (by omega) (by omega)).2, hE.le⟩))
    linarith [abs_le.1 (hlev (g - 1) b (by linarith))]
  -- the crossing
  have hexU : ∃ u : ℕ, ⟪L i s, W i s⟫_ℝ < ⟪p (f + 1 + u), W i s⟫_ℝ :=
    ⟨(g - 1 - (f + 1)).toNat, by
      rwa [show f + 1 + (((g - 1 - (f + 1)).toNat : ℕ) : ℤ) = g - 1 by omega]⟩
  obtain ⟨U, hU, hUmin⟩ : ∃ U : ℕ, ⟪L i s, W i s⟫_ℝ < ⟪p (f + 1 + U), W i s⟫_ℝ ∧
      ∀ u < U, ⟪p (f + 1 + u), W i s⟫_ℝ ≤ ⟪L i s, W i s⟫_ℝ :=
    ⟨Nat.find hexU, Nat.find_spec hexU, fun u hu => not_lt.1 (Nat.find_min hexU hu)⟩
  have hU1 : 1 ≤ U := Nat.one_le_iff_ne_zero.2 fun e => by
    rw [e, Nat.cast_zero, add_zero] at hU
    linarith
  have hUle : f + 1 + U ≤ g - 1 := by
    by_contra hlt
    have := hUmin (g - 1 - (f + 1)).toNat (by omega)
    rw [show f + 1 + (((g - 1 - (f + 1)).toNat : ℕ) : ℤ) = g - 1 by omega] at this
    linarith
  have hprev := hUmin (U - 1) (by omega)
  rw [show f + 1 + ((U - 1 : ℕ) : ℤ) = f + U by omega] at hprev
  refine ⟨f + U, fun τ hτ => hball τ ?_, hdist _ (by omega) (by omega), hprev, ?_⟩
  · exact uIcc_subset_Icc ⟨has.le, hsb.le⟩ ⟨(hmid _ (by omega) (by omega)).1,
      (hmid _ (by omega) (by omega)).2⟩ hτ
  · rwa [show f + (U : ℤ) + 1 = f + 1 + U by ring]

/-- The bounds that follow from a small error. -/
theorem bounds (h : L.HasWindows W C R) {σ : ℝ} (hε : 0 ≤ ε) (hσ : 0 ≤ σ)
    (hsmall : 200 * C ^ 2 * (ε + σ) < R) :
    200 * (C * (ε + σ)) < R / C ∧ R / C ≤ R ∧ ε + σ ≤ C * (ε + σ) := by
  refine ⟨?_, div_le_self h.pos.le h.one_le, le_mul_of_one_le_left (by linarith) h.one_le⟩
  rw [lt_div_iff₀ h.slope_pos]
  linarith [show 200 * (C * (ε + σ)) * C = 200 * C ^ 2 * (ε + σ) by ring]

/-- Continuous parameters of a periodic chain of short steps near the link. -/
theorem exists_lifted (h : L.HasWindows W C R) {σ : ℝ} (hε : 0 ≤ ε) (hσ : 0 ≤ σ)
    (hsmall : 200 * C ^ 2 * (ε + σ) < R)
    {N : ℕ} (hN : 0 < N) (hp : ∀ m, p (m + N) = p m) (hstep : ∀ m, ‖p (m + 1) - p m‖ ≤ σ)
    (hnear : ∀ m, ∃ i τ, ‖p m - L i τ‖ ≤ ε) :
    ∃ (i : Fin n) (θ : ℤ → ℝ) (q : ℤ), (∀ m, θ (m + N) = θ m + q * (2 * Real.pi)) ∧
      (∀ m, ‖p m - L i (θ m)‖ ≤ ε) ∧
      ∀ m, ∀ τ ∈ uIcc (θ m) (θ (m + 1)), ‖L i τ - L i (θ m)‖ ≤ C * (2 * ε + σ) := by
  obtain ⟨hX2, hRC, hX⟩ := h.bounds hε hσ hsmall
  have hR := h.pos
  have hR2 : R / (2 * C) = R / C / 2 := by ring
  -- nearest points
  have hNz : (N : ℤ) ≠ 0 := by omega
  choose I₀ T₀ hIT₀ using hnear
  obtain ⟨I, hI'⟩ : ∃ I : ℤ → Fin n, ∀ m, I m = I₀ (m % N) := ⟨_, fun _ => rfl⟩
  obtain ⟨T, hT'⟩ : ∃ T : ℤ → ℝ, ∀ m, T m = T₀ (m % N) := ⟨_, fun _ => rfl⟩
  have hpmod : ∀ m : ℤ, p (m % (N : ℤ)) = p m := fun m => by
    have hper : Function.Periodic p (N : ℤ) := hp
    rw [Int.emod_def, mul_comm]
    exact hper.sub_int_mul_eq _
  have hIT : ∀ m, ‖p m - L (I m) (T m)‖ ≤ ε := fun m => by
    rw [hI', hT', ← hpmod m]
    exact hIT₀ _
  have hlink : ∀ m, I (m + 1) = I m ∧ ∃ z : ℤ,
      ∀ τ ∈ uIcc (T m) (T (m + 1) + z * (2 * Real.pi)),
        ‖L (I m) τ - L (I m) (T m)‖ ≤ R / 2 := fun m => by
    obtain ⟨e, z, hz⟩ := h.linked (i := I m) (j := I (m + 1)) (s := T m) (t := T (m + 1)) (by
      have h₁ := norm_sub_le_norm_sub_add_norm_sub (L (I m) (T m)) (p m) (L (I (m + 1)) (T (m + 1)))
      have h₂ := norm_sub_le_norm_sub_add_norm_sub (p m) (p (m + 1)) (L (I (m + 1)) (T (m + 1)))
      rw [norm_sub_rev (L (I m) (T m)) (p m)] at h₁
      rw [norm_sub_rev (p m) (p (m + 1))] at h₂
      linarith [hIT m, hIT (m + 1), hstep m])
    exact ⟨e.symm, z, hz⟩
  have hIconst : ∀ m, I m = I 0 := fun m => by
    induction m using Int.induction_on with
    | zero => rfl
    | succ m ih => rw [(hlink m).1, ih]
    | pred m ih =>
      have := (hlink (-(m : ℤ) - 1)).1
      rw [sub_add_cancel] at this
      rw [← this, ih]
  set i := I 0
  obtain ⟨θ, q, hcongr, hθstep, hθper⟩ := FloerLinks.Detection.exists_lift (N := N) T
    (fun m => by rw [hT', hT', Int.add_emod_right])
    (fun x y => ∀ τ ∈ uIcc x y, ‖L i τ - L i x‖ ≤ R / 2)
    (fun x y z hxy τ hτ => by
      have hpL : ∀ u, L i (u + z * (2 * Real.pi)) = L i u := fun u => (L.periodic i).int_mul z u
      have := hxy (τ - z * (2 * Real.pi)) (by
        rcases mem_uIcc.1 hτ with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
        · exact mem_uIcc.2 (Or.inl ⟨by linarith, by linarith⟩)
        · exact mem_uIcc.2 (Or.inr ⟨by linarith, by linarith⟩))
      rwa [← hpL (τ - z * (2 * Real.pi)), sub_add_cancel, ← hpL x] at this)
    (fun m => by
      obtain ⟨-, z, hz⟩ := hlink m
      simp only [hIconst] at hz
      exact ⟨z, hz⟩)
  have hθnear : ∀ m, ‖p m - L i (θ m)‖ ≤ ε := fun m => by
    obtain ⟨z, hz⟩ := hcongr m
    rw [hz, (L.periodic i).int_mul z]
    simpa only [hIconst] using hIT m
  have hθlink : ∀ m, ∀ τ ∈ uIcc (θ m) (θ (m + 1)),
      ‖L i τ - L i (θ m)‖ ≤ C * (2 * ε + σ) := fun m τ hτ => by
    refine (h.norm_le_of_mem (fun σ hσ => (hθstep m σ hσ).trans (by linarith)) hτ).trans
      (mul_le_mul_of_nonneg_left ?_ h.slope_pos.le)
    have h₁ := norm_sub_le_norm_sub_add_norm_sub (L i (θ (m + 1))) (p (m + 1)) (L i (θ m))
    have h₂ := norm_sub_le_norm_sub_add_norm_sub (p (m + 1)) (p m) (L i (θ m))
    rw [norm_sub_rev (L i (θ (m + 1))) (p (m + 1))] at h₁
    linarith [hθnear m, hθnear (m + 1), hstep m]
  exact ⟨i, θ, q, hθper, hθnear, hθlink⟩

/-- The parameters after whole periods. -/
theorem apply_add_mul {N : ℕ} {q : ℤ}
    (hθper : ∀ m, θ (m + N) = θ m + q * (2 * Real.pi)) (j m : ℤ) :
    θ (m + j * N) = θ m + j * q * (2 * Real.pi) := by
  induction j using Int.induction_on with
  | zero => simp
  | succ j ih =>
    rw [show m + ((j : ℤ) + 1) * N = m + (j : ℤ) * N + N by ring, hθper, ih]
    push_cast
    ring
  | pred j ih =>
    have := hθper (m + (-(j : ℤ) - 1) * N)
    rw [show m + (-(j : ℤ) - 1) * N + N = m + -(j : ℤ) * N by ring, ih] at this
    push_cast at this ⊢
    linarith

/-- **A chain that runs monotone and does not stall turns forwards.** -/
theorem one_le_turns (h : L.HasWindows W C R) {σ : ℝ} (hε : 0 ≤ ε) (hσ : 0 ≤ σ)
    (hsmall : 200 * C ^ 2 * (ε + σ) < R)
    {N : ℕ} (hN : 0 < N) {q : ℤ} (hθper : ∀ m, θ (m + N) = θ m + q * (2 * Real.pi))
    (hθnear : ∀ m, ‖p m - L i (θ m)‖ ≤ ε)
    (hθlink : ∀ m, ∀ τ ∈ uIcc (θ m) (θ (m + 1)), ‖L i τ - L i (θ m)‖ ≤ C * (2 * ε + σ))
    (hp : ∀ m, p (m + N) = p m)
    (hmono : ∀ i s m, ‖p m - L i s‖ ≤ R → 0 ≤ ⟪p (m + 1) - p m, W i s⟫_ℝ)
    (hstall : ∀ i s, ¬∀ m, ‖p m - L i s‖ ≤ R ∧ ⟪p (m + 1) - p m, W i s⟫_ℝ = 0) : 1 ≤ q := by
  obtain ⟨hX2, hRC, hX⟩ := h.bounds hε hσ hsmall
  have hR := h.pos
  have hR2 : R / (2 * C) = R / C / 2 := by ring
  have hNz : (N : ℤ) ≠ 0 := by omega
  have hCε : 0 ≤ C * ε := mul_nonneg h.slope_pos.le hε
  have hCσ : 0 ≤ C * σ := mul_nonneg h.slope_pos.le hσ
  have he0 : 0 ≤ C * (2 * ε + σ) := mul_nonneg h.slope_pos.le (by linarith)
  have hdrop : ∀ {k l : ℤ}, k ≤ l →
      θ k ≤ θ l ∨ ∀ τ ∈ Icc (θ l) (θ k), ‖L i τ - L i (θ k)‖ ≤ 2 * C * ε :=
    fun hkl => h.drop hε he0 (by linarith) hθnear hθlink (hmono i) hkl
  have hiter := apply_add_mul hθper
  obtain ⟨a, b, has, hsb, hball, hLa, hLb, -, -⟩ := h.exists_exit i (θ 0)
  have hb2 : b - θ 0 ≤ 2 * Real.pi := by
    by_contra hlt
    obtain ⟨τ, hτ, hτR⟩ := h.not_turn i i (θ 0) (θ 0)
    linarith [hball τ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩]
  have hq0 : 0 ≤ q := by
    by_contra hneg
    push Not at hneg
    have hqR : (q : ℝ) ≤ -1 := by exact_mod_cast (by omega : q ≤ -1)
    have e0 : θ (1 * (N : ℤ)) = θ 0 + q * (2 * Real.pi) := by simpa using hiter 1 0
    rcases hdrop (show (0 : ℤ) ≤ 1 * N by omega) with hl | hl
    · nlinarith [Real.two_pi_pos]
    · have := hl (b - 2 * Real.pi) ⟨by nlinarith [Real.two_pi_pos], by linarith⟩
      rw [(L.periodic i).sub_eq b, hLb] at this
      linarith
  by_contra hlt
  obtain rfl : q = 0 := by omega
  have hsame : ∀ j m : ℤ, θ (m + j * N) = θ m := fun j m => by simp [hiter]
  have hmem : ∀ m, θ m ∈ Icc a b := fun m => by
    obtain ⟨r, hr, hr0, hr1⟩ : ∃ r, θ r = θ m ∧ 0 ≤ r ∧ r ≤ (N : ℤ) := by
      refine ⟨m % N, ?_, Int.emod_nonneg _ hNz, (Int.emod_lt_of_pos _ (by omega)).le⟩
      rw [Int.emod_def, ← hsame (-(m / N)) m]
      congr 1
      ring
    have hN0 : θ N = θ 0 := by simpa using hsame 1 0
    rw [← hr]
    constructor
    · by_contra hlt
      push Not at hlt
      rcases hdrop hr0 with hl | hl
      · linarith
      · have := hl a ⟨hlt.le, has.le⟩
        rw [hLa] at this
        linarith
    · by_contra hlt
      push Not at hlt
      rcases hdrop hr1 with hl | hl
      · linarith
      · rw [hN0] at hl
        have h₁ := hl b ⟨hsb.le, hlt.le⟩
        have h₂ := hl (θ 0) ⟨le_rfl, by linarith⟩
        have := norm_sub_le_norm_sub_add_norm_sub (L i b) (L i (θ r)) (L i (θ 0))
        rw [norm_sub_rev (L i (θ r)) (L i (θ 0)), hLb] at this
        linarith
  have hin : ∀ m, ‖p m - L i (θ 0)‖ ≤ R := fun m => by
    have := norm_sub_le_norm_sub_add_norm_sub (p m) (L i (θ m)) (L i (θ 0))
    linarith [hθnear m, hball _ (hmem m)]
  have hlev : Monotone fun m => ⟪p m, W i (θ 0)⟫_ℝ := monotone_int_of_le_succ fun m => by
    have := hmono i (θ 0) m (hin m)
    rw [inner_sub_left] at this
    linarith
  refine hstall i (θ 0) fun m => ⟨hin m, ?_⟩
  have h₁ := hlev (show m + 1 ≤ m + N by omega)
  have h₂ := hmono i (θ 0) m (hin m)
  simp only [hp] at h₁
  rw [inner_sub_left] at h₂ ⊢
  linarith

/-- **A chain that turns crosses every middle level in every turn.** -/
theorem exists_crossing_turn (h : L.HasWindows W C R) {σ : ℝ} (hε : 0 ≤ ε) (hσ : 0 ≤ σ)
    (hsmall : 200 * C ^ 2 * (ε + σ) < R)
    {N : ℕ} {q : ℤ} (hθper : ∀ m, θ (m + N) = θ m + q * (2 * Real.pi))
    (hθnear : ∀ m, ‖p m - L i (θ m)‖ ≤ ε)
    (hθlink : ∀ m, ∀ τ ∈ uIcc (θ m) (θ (m + 1)), ‖L i τ - L i (θ m)‖ ≤ C * (2 * ε + σ))
    (hq1 : 1 ≤ q) (z : ℤ) (s : ℝ) :
    ∃ m, (∀ τ ∈ uIcc s (θ m - z * (2 * Real.pi)), ‖L i τ - L i s‖ ≤ R / 2) ∧
      ‖p m - L i s‖ ≤ R ∧
      ⟪p m, W i s⟫_ℝ ≤ ⟪L i s, W i s⟫_ℝ ∧ ⟪L i s, W i s⟫_ℝ < ⟪p (m + 1), W i s⟫_ℝ := by
  obtain ⟨hX2, hRC, hX⟩ := h.bounds hε hσ hsmall
  have hR := h.pos
  have hR2 : R / (2 * C) = R / C / 2 := by ring
  have hR4 : R / (4 * C) = R / C / 4 := by ring
  have hCε : 0 ≤ C * ε := mul_nonneg h.slope_pos.le hε
  have hCσ : 0 ≤ C * σ := mul_nonneg h.slope_pos.le hσ
  have he0 : 0 ≤ C * (2 * ε + σ) := mul_nonneg h.slope_pos.le (by linarith)
  have hiter := apply_add_mul hθper
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have hgrow : ∀ x k, ∃ m, k ≤ m ∧ x < θ m := fun x k => by
    obtain ⟨J, hJ⟩ := exists_nat_gt ((x - θ k) / (2 * Real.pi))
    refine ⟨k + J * N, by nlinarith, ?_⟩
    rw [hiter, Int.cast_natCast]
    rw [div_lt_iff₀ Real.two_pi_pos] at hJ
    nlinarith [mul_le_mul_of_nonneg_left hqR (Nat.cast_nonneg (α := ℝ) J), Real.two_pi_pos]
  have hfall : ∀ x, ∃ m, θ m < x := fun x => by
    obtain ⟨J, hJ⟩ := exists_nat_gt ((θ 0 - x) / (2 * Real.pi))
    refine ⟨0 + (-(J : ℤ)) * N, ?_⟩
    rw [hiter]
    push_cast
    rw [div_lt_iff₀ Real.two_pi_pos] at hJ
    nlinarith [mul_le_mul_of_nonneg_left hqR (Nat.cast_nonneg (α := ℝ) J), Real.two_pi_pos]
  exact h.exists_crossing (θ := fun m => θ m - z * (2 * Real.pi)) hε he0
    (by linarith)
    (fun m => by rw [(L.periodic i).sub_int_mul_eq]; exact hθnear m)
    (fun m τ hτ => by
      have hpL := (L.periodic i).int_mul z τ
      have := hθlink m (τ + z * (2 * Real.pi)) (by
        rcases mem_uIcc.1 hτ with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
        · exact mem_uIcc.2 (Or.inl ⟨by linarith, by linarith⟩)
        · exact mem_uIcc.2 (Or.inr ⟨by linarith, by linarith⟩))
      rwa [hpL, ← (L.periodic i).sub_int_mul_eq (x := θ m) z] at this)
    (fun x => by
      obtain ⟨m, hm⟩ := hfall (x + z * (2 * Real.pi))
      exact ⟨m, by linarith⟩)
    (fun x k => by
      obtain ⟨m, hm, hm'⟩ := hgrow (x + z * (2 * Real.pi)) k
      exact ⟨m, hm, by linarith⟩) s

/-- **A chain that crosses each middle level at one point turns once.** -/
theorem turns_eq_one (h : L.HasWindows W C R) {σ : ℝ} (hε : 0 ≤ ε) (hσ : 0 ≤ σ)
    (hsmall : 200 * C ^ 2 * (ε + σ) < R)
    {N : ℕ} {q : ℤ} (hθper : ∀ m, θ (m + N) = θ m + q * (2 * Real.pi))
    (hθnear : ∀ m, ‖p m - L i (θ m)‖ ≤ ε)
    (hθlink : ∀ m, ∀ τ ∈ uIcc (θ m) (θ (m + 1)), ‖L i τ - L i (θ m)‖ ≤ C * (2 * ε + σ))
    (hq1 : 1 ≤ q)
    (huniq : ∀ s m m', ‖p m - L i s‖ ≤ R → ‖p m' - L i s‖ ≤ R →
      ⟪p m, W i s⟫_ℝ ≤ ⟪L i s, W i s⟫_ℝ → ⟪L i s, W i s⟫_ℝ < ⟪p (m + 1), W i s⟫_ℝ →
      ⟪p m', W i s⟫_ℝ ≤ ⟪L i s, W i s⟫_ℝ → ⟪L i s, W i s⟫_ℝ < ⟪p (m' + 1), W i s⟫_ℝ → p m = p m')
    (hmin : ∀ m m', p m = p m' → ∃ j : ℤ, m' = m + j * N) : q = 1 := by
  have hR := h.pos
  have hiter := apply_add_mul hθper
  have hcross := fun z : ℤ => h.exists_crossing_turn hε hσ hsmall hθper hθnear hθlink hq1 z
  obtain ⟨m, hmI, hm₁, hm₂, hm₃⟩ := hcross 0 (θ 0)
  obtain ⟨m', hm'I, hm₁', hm₂', hm₃'⟩ := hcross 1 (θ 0)
  obtain ⟨j, rfl⟩ := hmin m m' (huniq _ m m' hm₁ hm₁' hm₂ hm₃ hm₂' hm₃')
  by_contra hne
  obtain ⟨z, hz⟩ : ∃ z : ℤ, z = j * q - 1 := ⟨_, rfl⟩
  have hz0 : z ≠ 0 := fun e => by
    have e1 : q * j = 1 := by rw [mul_comm]; omega
    rcases Int.eq_one_or_neg_one_of_mul_eq_one e1 with e2 | e2 <;> omega
  have hd : θ (m + j * N) - (1 : ℤ) * (2 * Real.pi) =
      θ m - (0 : ℤ) * (2 * Real.pi) + z * (2 * Real.pi) := by
    rw [hiter, hz]
    push_cast
    ring
  rw [hd] at hm'I
  set x := θ m - (0 : ℤ) * (2 * Real.pi)
  obtain ⟨τ, hτ, hτR⟩ := h.not_turn i i (θ 0) (min x (x + z * (2 * Real.pi)))
  have hzR : (1 : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast Int.one_le_abs hz0
  have hτ' : τ ∈ uIcc x (x + z * (2 * Real.pi)) := by
    refine ⟨hτ.1, hτ.2.trans ?_⟩
    have : |z * (2 * Real.pi)| = |(z : ℝ)| * (2 * Real.pi) := by
      rw [abs_mul, abs_of_pos Real.two_pi_pos]
    have h₁ := max_sub_min_eq_abs x (x + z * (2 * Real.pi))
    rw [add_sub_cancel_left, this] at h₁
    show _ ≤ max x _
    nlinarith [Real.two_pi_pos]
  rcases uIcc_subset_uIcc_union_uIcc (b := θ 0) hτ' with h' | h'
  · linarith [hmI τ (by rwa [uIcc_comm] at h')]
  · linarith [hm'I τ h']

/-- **The parameters of a chain that runs monotone in the windows.**  The chain `p` of period `N`
has short steps near the link, never goes backwards in a window, does not stall in one and crosses
the middle level of each window at one point.  Then it has weakly growing parameters on one
component with one turn over a period, within `R / (16 * C)` of its vertices along their edges, and
it crosses every middle level of this component. -/
theorem exists_parameters (h : L.HasWindows W C R) {σ : ℝ} (hε : 0 ≤ ε) (hσ : 0 ≤ σ)
    (hsmall : 200 * C ^ 2 * (ε + σ) < R) {N : ℕ} (hN : 0 < N) (hp : ∀ m, p (m + N) = p m)
    (hstep : ∀ m, ‖p (m + 1) - p m‖ ≤ σ) (hnear : ∀ m, ∃ i τ, ‖p m - L i τ‖ ≤ ε)
    (hmono : ∀ i s m, ‖p m - L i s‖ ≤ R → 0 ≤ ⟪p (m + 1) - p m, W i s⟫_ℝ)
    (hstall : ∀ i s, ¬∀ m, ‖p m - L i s‖ ≤ R ∧ ⟪p (m + 1) - p m, W i s⟫_ℝ = 0)
    (huniq : ∀ i s m m', ‖p m - L i s‖ ≤ R → ‖p m' - L i s‖ ≤ R →
      ⟪p m, W i s⟫_ℝ ≤ ⟪L i s, W i s⟫_ℝ → ⟪L i s, W i s⟫_ℝ < ⟪p (m + 1), W i s⟫_ℝ →
      ⟪p m', W i s⟫_ℝ ≤ ⟪L i s, W i s⟫_ℝ → ⟪L i s, W i s⟫_ℝ < ⟪p (m' + 1), W i s⟫_ℝ → p m = p m')
    (hmin : ∀ m m', p m = p m' → ∃ j : ℤ, m' = m + j * N) :
    ∃ (i : Fin n) (θ : ℤ → ℝ), (∀ m, θ (m + N) = θ m + 2 * Real.pi) ∧ (∀ m, θ m ≤ θ (m + 1)) ∧
      (∀ m, ∀ τ ∈ Icc (θ m) (θ (m + 1)),
        ‖p m - L i τ‖ ≤ R / (16 * C) ∧ ‖p (m + 1) - L i τ‖ ≤ R / (16 * C)) ∧
      ∀ s, ∃ m, ‖p m - L i s‖ ≤ R ∧
        ⟪p m, W i s⟫_ℝ ≤ ⟪L i s, W i s⟫_ℝ ∧ ⟪L i s, W i s⟫_ℝ < ⟪p (m + 1), W i s⟫_ℝ := by
  have hR := h.pos
  obtain ⟨hX2, hRC, hX⟩ := h.bounds hε hσ hsmall
  have hR16 : R / (16 * C) = R / C / 16 := by ring
  have hCε : 0 ≤ C * ε := mul_nonneg h.slope_pos.le hε
  have hCσ : 0 ≤ C * σ := mul_nonneg h.slope_pos.le hσ
  have he0 : 0 ≤ C * (2 * ε + σ) := mul_nonneg h.slope_pos.le (by linarith)
  obtain ⟨i, θ, q, hθper, hθnear, hθlink⟩ := h.exists_lifted hε hσ hsmall hN hp hstep hnear
  have hdrop : ∀ {k l : ℤ}, k ≤ l →
      θ k ≤ θ l ∨ ∀ τ ∈ Icc (θ l) (θ k), ‖L i τ - L i (θ k)‖ ≤ 2 * C * ε :=
    fun hkl => h.drop hε he0 (by linarith) hθnear hθlink (hmono i) hkl
  have hq1 := h.one_le_turns hε hσ hsmall hN hθper hθnear hθlink hp hmono hstall
  obtain rfl := h.turns_eq_one hε hσ hsmall hθper hθnear hθlink hq1 (huniq i) hmin
  -- running maxima
  obtain ⟨θ', hθ'per, hθ'le, hθ'max, hθ'att⟩ :=
    FloerLinks.Detection.exists_runningMax hN Real.two_pi_pos.le
      (fun m => by simpa using hθper m)
  refine ⟨i, θ', hθ'per, hθ'le, fun m τ hτ => ?_, fun s => ?_⟩
  · have hτ' : ‖L i τ - L i (θ m)‖ ≤ 4 * C * ε + C * (2 * ε + σ) := by
      obtain ⟨l₀, hl₀, e₀⟩ := hθ'att m
      obtain ⟨l₁, hl₁, e₁⟩ := hθ'att (m + 1)
      rcases le_or_gt τ (θ m) with hle | hgt
      · have : τ = θ m := le_antisymm hle ((hθ'max m m le_rfl).trans hτ.1)
        rw [this, sub_self, norm_zero]
        linarith
      rcases le_or_gt τ (θ' m) with hτm | hτm
      · rw [e₀] at hτm
        rcases hdrop hl₀ with hl | hl
        · linarith
        · have h₁ := hl τ ⟨hgt.le, hτm⟩
          have h₂ := hl (θ m) ⟨le_rfl, by linarith⟩
          have := norm_sub_le_norm_sub_add_norm_sub (L i τ) (L i (θ l₀)) (L i (θ m))
          rw [norm_sub_rev (L i (θ l₀)) (L i (θ m))] at this
          linarith
      · have hl : l₁ = m + 1 := by
          by_contra hne
          have h₁ := hθ'max m l₁ (by omega)
          linarith [hτ.2, e₁ ▸ hτ.2]
        rw [e₁, hl] at hτ
        have := hθlink m τ (mem_uIcc.2 (Or.inl ⟨hgt.le, hτ.2⟩))
        nlinarith
    have h₁ := norm_sub_le_norm_sub_add_norm_sub (p m) (L i (θ m)) (L i τ)
    have h₂ := norm_sub_le_norm_sub_add_norm_sub (p (m + 1)) (p m) (L i τ)
    rw [norm_sub_rev (L i (θ m)) (L i τ)] at h₁
    have := hθnear m
    have := hstep m
    rw [hR16]
    constructor <;> nlinarith
  · obtain ⟨m, -, hm⟩ :=
      h.exists_crossing_turn hε hσ hsmall hθper hθnear hθlink hq1 0 s
    exact ⟨m, hm⟩

end Knot.Link.HasWindows
