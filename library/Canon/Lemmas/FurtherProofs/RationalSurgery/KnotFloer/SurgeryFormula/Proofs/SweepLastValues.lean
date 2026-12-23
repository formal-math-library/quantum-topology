/-
The values of a domain along the strands and about the tip of the finger.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.SweepJumps
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.SweepLastPlaces
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.SweepTipJump

/-!
# Values along the strands and about the tip

A function that is constant off a closed set in the four families of the last step and jumps by
`J` along the second curve gains `J` at every strand of the row below the meridian.  Beside the
window after the foot the side of larger heights of the band of the push is right of the strand of
that window, and it is joined to the outside of the tip of the finger.

## Main results

* `KnotFloer.SurgeryFormula.IsTwistedSystem.row_value`: the values in the row.
* `KnotFloer.SurgeryFormula.IsTwistedSystem.exists_tip_values`: the values about the tip.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Manifold3 Manifold3.TunnelFilling FloerAnalysis FloerAnalysis.Surgery
  FurtherProofs.RationalSurgery.FloerAnalysis.Surgery HeegaardFloer
open FloerAnalysis.Isotopy (IsBand)

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.IsTwistedSystem

open FurtherProofs.RationalSurgery

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {t : ℕ}
  {F : WindingFrame S (t + 1)} {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y]
  {K : Knot.Link (𝓡 3) Y 1} {T : Knot.Tube K} {φT : Fin t → E3 → Y} {ι : S → Y} {a₀ δ₀ : ℝ}
  {σ : ℝ × ℝ → ℝ} {q : ℕ} {n : ℤ} {m a : ℕ} {ε b c η φ κ ν : ℝ} {γ δ : Circle → S} {i : ℤ}
  {Z : Set S} {G : ℝ × ℝ → S} {e : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S} {Λ : ℝ → ℝ} {ρ : ℝ}
  (D : IsTwistedSystem T φT ι F a₀ δ₀ σ q n m a ε b c η φ γ δ)
  (P : IsFingerPush F a₀ δ₀ q i κ ν δ Z G e) (hGb : IsCurveBand T ι q Λ ρ G)
  (hκ : 0 ≤ κ) (hν : 0 < ν) (hκν : κ + ν < 1 / 16)
  (hfree : ∀ j, ∀ y ∈ Icc F.s₀ (F.s₀ + π), y ∉ F.level F.μ j)
  {C : Set S} (hC : IsClosed C)
  (hCsub : C ⊆ circleSet F.lower ∪ circleSet (pushedFamily F κ ν e) ∪ circleSet F.core ∪
    circleSet (fractionalFamily F δ))
  {f : S → ℤ} (hf : ∀ u ∈ Cᶜ, ∀ v ∈ connectedComponentIn Cᶜ u, f v = f u)

include D P hGb hκ hν hκν hfree hC hCsub hf

omit [RiemannSurface S] hC in
/-- Between the strands the row is constant. -/
theorem row_const {s s' : ℝ} (hs : s ∈ Icc F.s₀ (b + ε * q + π))
    (hs' : s' ∈ Icc F.s₀ (b + ε * q + π))
    (hno : ∀ r : ℤ, 0 ≤ r → r < q → b + c + π + ε * r ∉ uIcc s s') :
    f (F.band F.μ (s, -(1 / 16))) = f (F.band F.μ (s', -(1 / 16))) := by
  have hθ : (-(1 / 16) : ℝ) ∈ Ioo (-(1 / 8) + ν) 0 := ⟨by linarith, by norm_num⟩
  have hsub : (fun y => F.band F.μ (y, -(1 / 16))) '' uIcc s s' ⊆ Cᶜ := by
    rintro _ ⟨y, hy, rfl⟩ hm
    have hyrow := uIcc_subset_Icc hs hs' hy
    rcases hCsub hm with h | h
    · exact D.row_notMem P hκ hν (by linarith) hfree hyrow hθ
        (D.band_notMem_box hκ hν (by linarith) hGb ⟨by norm_num, by norm_num⟩) h
    · obtain ⟨r, h0, h1, hr⟩ := D.exists_of_row_mem hyrow (by norm_num) h
      exact hno r h0 h1 (hr ▸ hy)
  exact (hf _ (hsub ⟨s, left_mem_uIcc, rfl⟩) _
    ((isPreconnected_uIcc.image _ ((F.isBand F.μ).contMDiff.continuous.comp
      (by fun_prop)).continuousOn).subset_connectedComponentIn ⟨s, left_mem_uIcc, rfl⟩ hsub
        ⟨s', right_mem_uIcc, rfl⟩)).symm

variable {J : ℤ}
  (hJ : ∀ y, δ (Circle.exp y) ∉
      circleSet F.lower ∪ circleSet (pushedFamily F κ ν e) ∪ circleSet F.core →
    HasJump f δ y J)

include hJ

/-- **Across a strand of the row** the values grow by the jump along the second curve. -/
theorem row_step {r : ℕ} (hr : r < q) :
    f (F.band F.μ (b + c + π + ε * r + ε / 2, -(1 / 16))) -
      f (F.band F.μ (b + c + π + ε * r - ε / 2, -(1 / 16))) = J := by
  have := SmoothEmbedding.isManifold_real S
  have := F.isOfType.compactSpace
  have := F.isOfType.t2Space
  have hδ₀ := D.second.frame.pos
  have hε := D.width_pos
  have hq : (0 : ℝ) < q := by exact_mod_cast D.second.strands.pos
  set O := circleSet F.lower ∪ circleSet (pushedFamily F κ ν e) ∪ circleSet F.core
  set xr := b + c + π + ε * r
  have hlo := (D.strand_mem_row (r := r) (by positivity) (by exact_mod_cast hr.le)).1
  have hhi := (D.strand_mem_row (r := r + 1) (by positivity) (by exact_mod_cast hr)).2
  have hrow : ∀ {s}, s ∈ Icc (xr - ε / 2) (xr + ε / 2) → s ∈ Icc F.s₀ (b + ε * q + π) :=
    fun {s} hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hθ : (-(1 / 16) : ℝ) ∈ Ioo (-(1 / 8) + ν) 0 := ⟨by linarith, by norm_num⟩
  have hoffO : ∀ {s}, s ∈ Icc (xr - ε / 2) (xr + ε / 2) → F.band F.μ (s, -(1 / 16)) ∉ O :=
    fun hs => D.row_notMem P hκ hν (by linarith) hfree (hrow hs) hθ
      (D.band_notMem_box hκ hν (by linarith) hGb ⟨by norm_num, by norm_num⟩)
  set l := strandWindow q (n + q * m) (r : ℤ)
  have hl : (n + q * m) * l % q = r :=
    D.mul_strandWindow_emod ⟨Int.natCast_nonneg r, by exact_mod_cast hr⟩
  have hpt : ∀ {θ}, |θ| ≤ 1 / 4 →
      δ (Circle.exp (windowParam a₀ δ₀ q l θ)) = F.band F.μ (xr, θ) := fun hθ' => by
    rw [D.apply_windowParam l hθ', hl]
    norm_num [xr]
  set y₀ := windowParam a₀ δ₀ q l (-(1 / 16))
  set h : ℝ → ℝ := fun y => (a₀ + l * (2 * π) - q * y) / δ₀ with hh
  have hinv : ∀ y, windowParam a₀ δ₀ q l (h y) = y := fun y => by
    simp only [windowParam, hh]
    field_simp
    ring
  have hy₀ : h y₀ = -(1 / 16) := by
    simp only [hh, y₀, windowParam]
    field_simp
    ring
  have hd : HasDerivAt h (-(q : ℝ) / δ₀) y₀ :=
    ((((hasDerivAt_id y₀).const_mul (q : ℝ)).const_sub _).div_const δ₀).congr_deriv (by ring)
  have hfam := D.second.isCurveFamily_family
  have hδfam : δ = fractionalFamily F δ F.μ := (fractionalFamily_self δ).symm
  have hx : δ (Circle.exp y₀) = F.band F.μ (xr, -(1 / 16)) := hpt (by norm_num)
  have hmid : xr ∈ Icc (xr - ε / 2) (xr + ε / 2) := ⟨by linarith, by linarith⟩
  have hloc : ∀ᶠ y in 𝓝 (δ (Circle.exp y₀)), y ∈ C → y ∈ range δ := by
    have hO : IsClosed O :=
      ((DomainBoundary.isClosed_curves F.isCurveFamily_lower).union (DomainBoundary.isClosed_curves
        (P.isCurveFamily_pushed hκ hν (by linarith)))).union
        (DomainBoundary.isClosed_curves F.isCurveFamily_core)
    filter_upwards [eventually_mem_member hfam hO (k := F.μ)
      (by rw [fractionalFamily_self]; exact mem_range_self _)
      (hx ▸ hoffO hmid)] with y hy hyC
    exact fractionalFamily_self δ ▸ hy (hCsub hyC)
  have key := Plus.sub_eq_of_hasJump_coords_near (P := F.band F.μ) hC hf
    (c := δ) (hδfam ▸ hfam.injective F.μ) (hδfam ▸ hfam.contMDiff F.μ)
    (hδfam ▸ hfam.velocity_ne_zero F.μ) (hJ y₀ (hx ▸ hoffO hmid)) hloc
    (γ := fun y => (xr, h y)) (v := (0, -(q : ℝ) / δ₀))
    ((hasDerivAt_const _ _).prodMk hd)
    (by
      filter_upwards [(hd.continuousAt.abs).preimage_mem_nhds
        (Iio_mem_nhds (show |h y₀| < 1 / 4 by rw [hy₀]; norm_num))] with y hy
      rw [← hpt (le_of_lt hy), hinv])
    ((F.isBand F.μ).contMDiff.mdifferentiableAt (by simp))
    (F.band_pos F.μ _ (by simp only [hy₀]; norm_num)) (e := ((1 : ℝ), (0 : ℝ)))
    (by simp only; rw [zero_mul, zero_sub, neg_div, mul_one, neg_neg]; positivity)
    (half_pos hε) ((F.isBand F.μ).contMDiff.continuous.comp (by fun_prop)).continuousOn
    (fun s hs hs0 hm => by
      simp only [Prod.smul_mk, smul_eq_mul, mul_one, mul_zero, Prod.mk_add_mk, add_zero, hy₀] at hm
      have hs' : xr + s ∈ Icc (xr - ε / 2) (xr + ε / 2) :=
        ⟨by linarith [hs.1], by linarith [hs.2]⟩
      rcases hCsub hm with h | h
      · exact hoffO hs' h
      · obtain ⟨r', -, -, hr'⟩ := D.exists_of_row_mem (hrow hs') (by norm_num) h
        have he : ε * ((r' : ℝ) - r) = s := by simp only [xr] at hr'; linarith
        have h1 : |((r' : ℝ) - r)| ≤ 1 / 2 := le_of_mul_le_mul_left (by
          rw [← abs_of_pos hε, ← abs_mul, he, abs_of_pos hε]
          exact abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩) hε
        have h2 : |r' - (r : ℤ)| = 0 := by
          have : ((|r' - (r : ℤ)| : ℤ) : ℝ) < 1 := by
            push_cast
            linarith
          have h3 : |r' - (r : ℤ)| < 1 := by exact_mod_cast this
          linarith [abs_nonneg (r' - (r : ℤ)), Int.lt_add_one_iff.1 (h3.trans_eq (zero_add 1).symm)]
        rw [abs_eq_zero, sub_eq_zero] at h2
        exact hs0 (by rw [← he, h2]; push_cast; ring))
  simpa only [Prod.smul_mk, smul_eq_mul, mul_one, mul_zero, Prod.mk_add_mk, add_zero, hy₀,
    ← sub_eq_add_neg] using key

/-- **The row**: left of the strand `r` the value is `r` jumps above that at the radius of the
longitude. -/
theorem row_value {r : ℕ} (hr : r ≤ q) :
    f (F.band F.μ (b + c + π + ε * r - ε / 2, -(1 / 16))) =
      f (F.band F.μ (F.s₀, -(1 / 16))) + r * J := by
  have hε := D.width_pos
  induction r with
  | zero =>
    obtain ⟨h1, h2⟩ := D.strand_mem_row (r := 0) le_rfl (by positivity)
    simp only [Nat.cast_zero, mul_zero, add_zero, zero_mul] at h1 h2 ⊢
    refine (D.row_const P hGb hκ hν hκν hfree hCsub hf ⟨le_rfl, by linarith⟩ ⟨h1, h2⟩
      fun k hk _ hm => ?_).symm
    rw [uIcc_of_le h1] at hm
    have : (0 : ℝ) ≤ ε * k := mul_nonneg hε.le (by exact_mod_cast hk)
    linarith [hm.2]
  | succ r ih =>
    have h := D.row_step P hGb hκ hν hκν hfree hC hCsub hf hJ (r := r) (by omega)
    rw [ih (by omega)] at h
    rw [show b + c + π + ε * ((r + 1 : ℕ) : ℝ) - ε / 2 = b + c + π + ε * r + ε / 2 by
      push_cast; ring]
    push_cast
    linarith

/-- Beside the strand `r` of the row the value is that of its side. -/
theorem row_side {r : ℕ} (hr : r < q) {s : ℝ}
    (hs : s ∈ Ioo (b + c + π + ε * r - ε / 2) (b + c + π + ε * r + ε / 2))
    (hne : s ≠ b + c + π + ε * r) :
    f (F.band F.μ (s, -(1 / 16))) = f (F.band F.μ (F.s₀, -(1 / 16))) +
      (if s < b + c + π + ε * r then (r : ℤ) else r + 1) * J := by
  have hε := D.width_pos
  obtain ⟨hlo, hlo'⟩ := D.strand_mem_row (r := r) (by positivity) (by exact_mod_cast hr.le)
  obtain ⟨hhi', hhi⟩ := D.strand_mem_row (r := r + 1) (by positivity) (by exact_mod_cast hr)
  have hrow : s ∈ Icc F.s₀ (b + ε * q + π) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hno : ∀ {u v : ℝ}, b + c + π + ε * r - ε / 2 ≤ u → v ≤ b + c + π + ε * r + ε / 2 →
      b + c + π + ε * r ∉ Icc u v → ∀ k : ℤ, b + c + π + ε * k ∉ Icc u v := by
    intro u v hu hv hn k hk
    have h1 : ((k : ℝ) - r) ≤ 1 / 2 := by nlinarith [hk.2]
    have h2 : -(1 / 2) ≤ ((k : ℝ) - r) := by nlinarith [hk.1]
    have h3 : ((k - r : ℤ) : ℝ) < 1 := by push_cast; linarith
    have h4 : (-1 : ℝ) < ((k - r : ℤ) : ℝ) := by push_cast; linarith
    have h3' : k - r < 1 := by exact_mod_cast h3
    have h4' : -1 < k - (r : ℤ) := by exact_mod_cast h4
    obtain rfl : k = r := by omega
    exact hn (by simpa using hk)
  split_ifs with hlt
  · rw [← D.row_value P hGb hκ hν hκν hfree hC hCsub hf hJ hr.le]
    refine (D.row_const P hGb hκ hν hκν hfree hCsub hf ⟨hlo, hlo'⟩ hrow fun k _ _ => ?_).symm
    rw [uIcc_of_le hs.1.le]
    exact hno le_rfl (by linarith) (fun h => not_le.2 hlt h.2) k
  · have h := D.row_value P hGb hκ hν hκν hfree hC hCsub hf hJ (r := r + 1) hr
    push_cast at h
    rw [← h, show b + c + π + ε * ((r : ℝ) + 1) - ε / 2 = b + c + π + ε * r + ε / 2 by ring]
    refine D.row_const P hGb hκ hν hκν hfree hCsub hf hrow
      ⟨by linarith, by linarith⟩ fun k _ _ => ?_
    rw [uIcc_of_le hs.2.le]
    exact hno hs.1.le le_rfl (fun h => hne (le_antisymm h.1 (not_lt.1 hlt))) k

variable (hlev : ∀ j, ∀ s ∈ F.level F.μ j, ∀ θ ∈ Icc (-(1 / 4) : ℝ) 0, F.band F.μ (s, θ) ∈ Z)
  [Nonempty S] {k : ℤ}
  (hk : ∀ y, (⇑e ∘ graphCircle (F.band F.μ) (lowHeight κ ν F.s₀)) (Circle.exp y) ∉
      circleSet F.lower ∪ circleSet F.core ∪ circleSet (fractionalFamily F δ) →
    HasJump f (⇑e ∘ graphCircle (F.band F.μ) (lowHeight κ ν F.s₀)) y k)

include hlev hk

/-- **About the tip**: outside the finger the value is at most `q` jumps above that at the radius
of the longitude, inside it is one jump of the pushed curve more. -/
theorem exists_tip_values : ∃ r : ℕ, r < q ∧ ∃ pi po : S, pi ∈ Cᶜ ∧
    f po = f (F.band F.μ (F.s₀, -(1 / 16))) + (r + 1) * J ∧ f pi = f po + k := by
  have := SmoothEmbedding.isManifold_real S
  have := F.isOfType.compactSpace
  have := F.isOfType.t2Space
  have hq := D.second.strands.pos
  have hδ := D.second.frame.pos
  have hδ1 := D.second.frame.le_one
  have hε := D.width_pos
  have hν8 : ν < 1 / 8 := by linarith
  have hκν8 : κ + ν < 1 / 8 := by linarith
  obtain ⟨h01, h12, h23, h34, -⟩ := fingerSpan_order (a₀ := a₀) (i := i) hq hδ hδ1 hν hν8
  obtain ⟨-, hmem, htip, -⟩ := fingerEdge_spec (a₀ := a₀) (i := i) hq hδ hδ1 hν hν8
  have hcont : Continuous G := P.isBand.contMDiff.continuous
  set T₀ := fingerTip a₀ δ₀ q i with hT₀
  set B := windowParam a₀ δ₀ q (i + 1) 0
  set hi' := windowParam a₀ δ₀ q (i + 1) (-(1 / 24))
  set τ := min (T₀ - B) (hi' - T₀) / 2 with hτd
  have hτ : 0 < τ := half_pos (lt_min (by linarith) (by linarith))
  have hτ1 : τ < T₀ - B := by linarith [min_le_left (T₀ - B) (hi' - T₀)]
  have hτ2 : τ < hi' - T₀ := by linarith [min_le_right (T₀ - B) (hi' - T₀)]
  -- about the tip
  have hoff : ∀ {y u : ℝ}, y ∈ Ioo B hi' → |u| < 1 → u ≠ 0 →
      y ≠ fingerEdge a₀ δ₀ q i ν u → G (y, u) ∈ Cᶜ := fun {y u} hy hu hu0 hne hm => by
    obtain ⟨h1, h2, h3⟩ := D.tip_notMem P hκ hν hκν8 hGb hlev hy hu
    rcases hCsub hm with ((h | h) | h) | h
    exacts [h1 (Or.inl h), h3 hne h, h1 (Or.inr h), h2 hu0 h]
  have hT : T₀ ∈ Ioo B hi' := ⟨h23, h34⟩
  obtain ⟨θt, hθt, hsign⟩ :=
    P.sub_eq_of_hasJump_tip hq hδ hδ1 hν hν8 D.second.frame hGb hκ hκν8
  have hnotT : G (T₀, 1 / 2) ∉
      circleSet F.lower ∪ circleSet F.core ∪ circleSet (fractionalFamily F δ) := by
    obtain ⟨h1, h2, -⟩ := D.tip_notMem P hκ hν hκν8 hGb hlev hT (u := 1 / 2) (by norm_num)
    exact fun h => h.elim h1 (h2 (by norm_num))
  have hlocT : ∀ᶠ y in 𝓝 (G (T₀, 1 / 2)), y ∈ C →
      y ∈ range (⇑e ∘ graphCircle (F.band F.μ) (lowHeight κ ν F.s₀)) := by
    filter_upwards [eventually_mem_member (P.isCurveFamily_pushed hκ hν hκν8) (k := F.μ)
      (((DomainBoundary.isClosed_curves F.isCurveFamily_lower).union
        (DomainBoundary.isClosed_curves F.isCurveFamily_core)).union
        (DomainBoundary.isClosed_curves D.second.isCurveFamily_family))
      (by rw [pushedFamily, waveFamily_self, ← hθt]; exact mem_range_self _) hnotT] with y hy hyC
    rw [pushedFamily, waveFamily_self] at hy
    refine hy ?_
    rcases hCsub hyC with ((h | h) | h) | h
    exacts [Or.inl (Or.inl (Or.inl h)), Or.inr h, Or.inl (Or.inl (Or.inr h)), Or.inl (Or.inr h)]
  have hjt := hsign hC hf hlocT (hk θt (by rw [hθt]; exact hnotT)) hτ fun s hs hs0 =>
    hoff ⟨by linarith [hs.1], by linarith [hs.2]⟩ (by norm_num) (by norm_num) (by
      rw [htip]
      exact fun h => hs0 (by linarith))
  -- the way from the window after the foot
  set yo := T₀ + τ with hyo
  set yA := windowParam a₀ δ₀ q (i + 1) (-(1 / 16)) with hyA
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hmono : ∀ {θ θ' : ℝ}, windowParam a₀ δ₀ q (i + 1) θ ≤ windowParam a₀ δ₀ q (i + 1) θ' →
      θ' ≤ θ := fun {θ θ'} h => by
    rw [windowParam, windowParam, div_le_div_iff_of_pos_right hq'] at h
    exact le_of_mul_le_mul_left (by linarith) hδ
  have hmono' : ∀ {θ θ' : ℝ}, θ < θ' →
      windowParam a₀ δ₀ q (i + 1) θ' < windowParam a₀ δ₀ q (i + 1) θ := fun h =>
    lt_of_not_ge fun h' => not_lt.2 (hmono h') h
  have hoA : yo ≤ yA := by linarith [hmono' (show (-(1 / 16) : ℝ) < -(1 / 24) by norm_num)]
  obtain ⟨r, hr⟩ : ∃ r : ℕ, (r : ℤ) = (n + q * m) * (i + 1) % q :=
    ⟨_, Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hq.ne'))⟩
  have hrq : r < q := by
    have := Int.emod_lt_of_pos ((n + q * m) * (i + 1)) (show (0 : ℤ) < q by exact_mod_cast hq)
    omega
  set xr := b + c + π + ε * r with hxr
  have hline : ∀ y ∈ Icc yo yA, ∃ θ ∈ Icc (-(1 / 16) : ℝ) (-(1 / 32)),
      G (y, 0) = F.band F.μ (xr, θ) := fun y hy => by
    set θ := (a₀ + ((i + 1 : ℤ) : ℝ) * (2 * π) - q * y) / δ₀ with hθd
    have hyθ : windowParam a₀ δ₀ q (i + 1) θ = y := by
      simp only [windowParam, hθd]
      field_simp
      ring
    have hθ : θ ∈ Icc (-(1 / 16) : ℝ) (-(1 / 32)) :=
      ⟨hmono (hyθ.symm ▸ hy.2), hmono (by
        rw [hyθ]
        simp only [hT₀, fingerTip] at hyo ⊢
        linarith [hy.1])⟩
    refine ⟨θ, hθ, ?_⟩
    rw [← P.apply_zero, ← hyθ, D.apply_windowParam _ (abs_le.2 ⟨by linarith [hθ.1],
      by linarith [hθ.2]⟩), ← hr]
    norm_num [hxr]
  set U := F.band F.μ '' (Ioo (xr - ε / 2) (xr + ε / 2) ×ˢ Ioo (-(1 / 8) + ν) 0)
  have hU : IsOpen U := (F.isBand F.μ).isOpen_image (isOpen_Ioo.prod isOpen_Ioo) fun p hp =>
    abs_lt.2 ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩
  obtain ⟨r₀, hr₀, htube⟩ := exists_compact_tube P.isBand (isCompact_Icc (a := yo) (b := yA))
    hU.isClosed_compl fun y hy hn => by
      obtain ⟨θ, hθ, he⟩ := hline y hy
      exact hn ⟨(xr, θ), ⟨⟨by linarith, by linarith⟩, by linarith [hθ.1], by linarith [hθ.2]⟩,
        he.symm⟩
  simp only [notMem_compl_iff] at htube
  set u₀ := min r₀ (1 / 8) with hu₀d
  have hu₀ : 0 < u₀ := lt_min hr₀ (by norm_num)
  have hu₀' : u₀ ≤ r₀ ∧ u₀ ≤ 1 / 8 := ⟨min_le_left _ _, min_le_right _ _⟩
  obtain ⟨hlo, hlo'⟩ := D.strand_mem_row (r := r) (by positivity) (by exact_mod_cast hrq.le)
  obtain ⟨-, hhi⟩ := D.strand_mem_row (r := r + 1) (by positivity) (by exact_mod_cast hrq)
  have hnear : ∀ y ∈ Icc yo yA, ∀ u : ℝ, |u| ≤ u₀ →
      (∃ s θ, s ∈ Ioo (xr - ε / 2) (xr + ε / 2) ∧ θ ∈ Ioo (-(1 / 8) + ν) 0 ∧
        G (y, u) = F.band F.μ (s, θ)) ∧
      G (y, u) ∉ circleSet F.lower ∪ circleSet (pushedFamily F κ ν e) ∪ circleSet F.core ∧
      (u ≠ 0 → G (y, u) ∈ Cᶜ) := by
    intro y hy u hu
    obtain ⟨⟨s, θ⟩, ⟨hs, hθ⟩, he⟩ := htube y hy u (hu.trans hu₀'.1)
    have hu1 : |u| < 1 := hu.trans_lt (hu₀'.2.trans_lt (by norm_num))
    have hbox : F.band F.μ (s, θ) ∉ G '' fingerBox a₀ δ₀ q i ν := by
      rintro ⟨p, hp, hpe⟩
      have := (P.isBand.injective p (y, u) (fingerBox_subset hp).2 hu1 (hpe.trans he)).1
      linarith [hp.2.1, le_abs_self u, hu₀'.2]
    have hnO := D.row_notMem P hκ hν hκν8 hfree
      (s := s) ⟨by linarith [hs.1], by linarith [hs.2]⟩ hθ hbox
    refine ⟨⟨s, θ, hs, hθ, he.symm⟩, he ▸ hnO, fun hu0 hm => ?_⟩
    rcases hCsub hm with h | h
    · exact (he ▸ hnO) h
    · exact P.notMem_second hu1 hu0 h
  have hside : ∀ u : ℝ, |u| = u₀ → ∃ r' : ℤ, (r' = r ∨ r' = r + 1) ∧
      f (G (yA, u)) = f (F.band F.μ (F.s₀, -(1 / 16))) + r' * J := fun u hu => by
    obtain ⟨⟨s, θ, hs, hθ, he⟩, -, hnC⟩ := hnear yA (right_mem_Icc.2 hoA) u hu.le
    have hu0 : u ≠ 0 := fun h => by simp [h] at hu; linarith
    have hu1 : |u| < 1 := hu ▸ hu₀'.2.trans_lt (by norm_num)
    obtain ⟨l, hl⟩ := hGb.exists_windowParam D.second.frame hq (p := (yA, u)) hu1
      (abs_lt.2 ⟨by linarith [hθ.1], by linarith [hθ.2]⟩) he
    obtain ⟨-, rfl⟩ := windowParam_inj hq hδ hδ1 (hl.symm.trans hyA)
      (abs_le.2 ⟨by linarith [hθ.1], by linarith [hθ.2]⟩)
    have hne : s ≠ xr := fun h => P.notMem_second hu1 hu0 (by
      rw [he, h]
      refine mem_iUnion.2 ⟨F.μ, ?_⟩
      rw [fractionalFamily_self]
      refine ⟨Circle.exp yA, ?_⟩
      rw [hyA, D.apply_windowParam _ (by norm_num), ← hr]
      norm_num [hxr])
    refine ⟨if s < xr then (r : ℤ) else r + 1, by split_ifs <;> simp, ?_⟩
    rw [he, D.row_side P hGb hκ hν hκν hfree hC hCsub hf hJ hrq hs hne]
  -- the side of larger heights
  have hvalue : f (G (yA, u₀)) = f (F.band F.μ (F.s₀, -(1 / 16))) + (r + 1) * J := by
    obtain ⟨r₁, h₁, e₁⟩ := hside u₀ (abs_of_pos hu₀)
    obtain ⟨r₂, h₂, e₂⟩ := hside (-u₀) (by rw [abs_neg, abs_of_pos hu₀])
    have hA := right_mem_Icc.2 hoA
    have hO0 := (hnear yA hA 0 (by simpa using hu₀.le)).2.1
    set O := circleSet F.lower ∪ circleSet (pushedFamily F κ ν e) ∪ circleSet F.core
    have hO : IsClosed O :=
      ((DomainBoundary.isClosed_curves F.isCurveFamily_lower).union (DomainBoundary.isClosed_curves
        (P.isCurveFamily_pushed hκ hν hκν8))).union
        (DomainBoundary.isClosed_curves F.isCurveFamily_core)
    have hd := sub_eq_of_hasJump_member D.second.isCurveFamily_family (j := F.μ) (θ := yA)
      P.isBand P.isPositiveAt (by simpa [fractionalFamily_self] using P.apply_zero)
      hO (fun u hu v hv => hf u (fun h => hu (hCsub h)) v
        (connectedComponentIn_mono u (compl_subset_compl.2 hCsub) hv))
      (by rw [fractionalFamily_self]; exact hJ yA (by rw [P.apply_zero]; exact hO0)) hO0 hu₀
      (fun u hu hu0 h => h.elim (hnear yA hA u (abs_le.2 hu)).2.1
        (P.notMem_second ((abs_le.2 hu).trans_lt (hu₀'.2.trans_lt (by norm_num))) hu0))
    rw [e₁, e₂] at hd
    rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;> linarith
  refine ⟨r, hrq, G (T₀ - τ, 1 / 2), G (T₀ + τ, 1 / 2),
    hoff ⟨by linarith, by linarith⟩ (by norm_num) (by norm_num)
      (by rw [htip]; exact fun h => by linarith), ?_, by linarith⟩
  -- the path
  have hp₁ : f (G (yA, u₀)) = f (G (yo, u₀)) := by
    have hsub : (fun y => G (y, u₀)) '' Icc yo yA ⊆ Cᶜ := by
      rintro _ ⟨y, hy, rfl⟩
      exact (hnear y hy u₀ (abs_of_pos hu₀).le).2.2 hu₀.ne'
    exact hf _ (hsub ⟨yo, left_mem_Icc.2 hoA, rfl⟩) _
      ((isPreconnected_Icc.image _
        (hcont.comp (by fun_prop)).continuousOn).subset_connectedComponentIn
        ⟨yo, left_mem_Icc.2 hoA, rfl⟩ hsub ⟨yA, right_mem_Icc.2 hoA, rfl⟩)
  have hp₂ : f (G (yo, 1 / 2)) = f (G (yo, u₀)) := by
    have hsub : (fun u => G (yo, u)) '' Icc u₀ (1 / 2) ⊆ Cᶜ := by
      rintro _ ⟨u, hu, rfl⟩
      exact hoff ⟨by linarith, by linarith⟩ (abs_lt.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩)
        (by linarith [hu.1]) (by linarith [(hmem u).2])
    exact hf _ (hsub ⟨u₀, left_mem_Icc.2 (by linarith), rfl⟩) _
      ((isPreconnected_Icc.image _
        (hcont.comp (by fun_prop)).continuousOn).subset_connectedComponentIn
        ⟨u₀, left_mem_Icc.2 (by linarith), rfl⟩ hsub ⟨1 / 2, right_mem_Icc.2 (by linarith), rfl⟩)
  rw [hp₂, ← hp₁, hvalue]

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.IsTwistedSystem

end
