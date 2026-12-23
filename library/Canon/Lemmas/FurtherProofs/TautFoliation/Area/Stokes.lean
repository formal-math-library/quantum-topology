/-
Stokes' theorem for a function that is locally constant off two crossing families of curves.
-/
import Canon.Lemmas.FurtherProofs.TautFoliation.Area.Edge

/-!
# Stokes' theorem for domains

Let `a` and `b` be two crossing families of smooth closed curves on a compact Riemann surface and
`f` an integral function that is locally constant off them.  For every smooth one-form `η` the
integral of `f dη` is the sum of the integrals of `η` along the curves, each weighted by the jump
of `f` across it.
-/

open MeasureTheory Set Filter Topology Metric Manifold FloerAnalysis HeegaardFloer
  HeegaardFloer.CurveFamily
open scoped Manifold ContDiff Real ComplexConjugate

noncomputable section

namespace FurtherProofs.TautFoliation

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

section Local

variable {p : S} {Ψ : OpenPartialHomeomorph S ℂ} (hΨ : IsStraightening ⊤ p Ψ) {f : S → ℤ}

omit [RiemannSurface S] in
include hΨ in
/-- A function that is locally constant on a convex part of a straightening chart is constant
there. -/
theorem eq_of_convex {T : Set ℂ} (hT : Convex ℝ T) (hTb : T ⊆ ball 0 1)
    (hf : ∀ w ∈ T, ∀ᶠ z in 𝓝 (Ψ.symm w), f z = f (Ψ.symm w)) {v w : ℂ} (hv : v ∈ T)
    (hw : w ∈ T) : f (Ψ.symm v) = f (Ψ.symm w) := by
  refine hT.isPreconnected.constant (f := fun w => f (Ψ.symm w)) (fun u hu => ?_) hv hw
  have hc := Ψ.continuousAt_symm (show u ∈ Ψ.target from hΨ.target_eq ▸ hTb hu)
  exact (continuousAt_const.congr (f := fun _ => f (Ψ.symm u))
    ((hc.eventually (hf u hu)).mono fun w h => h.symm)).continuousWithinAt

variable {d : ℕ} {c : Fin d → Circle → S} (hc : IsCurveFamily c)
  {η : (x : S) → TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin 1]→L[ℝ] ℝ} (h0 : ∀ x ∉ Ψ.source, η x = 0)

omit [RiemannSurface S] in
include h0 in
/-- A curve off the support of the form contributes nothing. -/
theorem edgeIntegral_eq_zero {c : Circle → S} (hd : ∀ x ∈ Ψ.source, x ∉ range c) :
    edgeIntegral f c η = 0 := by
  have h : ∀ s, (η (c s) fun _ => velocity c s) = 0 := fun s => by
    rw [h0 (c s) fun h => hd _ h ⟨s, rfl⟩]
    rfl
  simp only [edgeIntegral, h, mul_zero, intervalIntegral.integral_zero]

include hΨ hc h0 in
/-- The boundary terms of a family of curves that is an axis of a straightening chart. -/
theorem sum_edgeIntegral_eq {i : Fin d} {θ₀ r : ℝ} {e : ℂ} (he : ‖e‖ = 1) (hr : 0 < r) (hr1 : r < 1)
    (hpar : ∀ u : ℝ, |u| < 1 → Ψ.symm (u * e) = c i (Circle.exp (θ₀ + r * u)))
    (hax : ∀ x ∈ Ψ.source, x ∈ ⋃ k, range (c k) → ∃ u : ℝ, |u| < 1 ∧ Ψ x = u * e)
    {L R : SignType → ℤ} (hf : ∀ u : ℝ, |u| < 1 → u ≠ 0 →
      (∀ᶠ y in 𝓝 (Ψ.symm (u * e)), y ∉ ⋃ k, range (c k) → ∀ᶠ z in 𝓝 y, f z = f y) ∧
      ∀ᶠ ε : ℝ in 𝓝[>] 0, f (Ψ.symm (u * e + ε * (Complex.I * e))) = L (SignType.sign u) ∧
        f (Ψ.symm (u * e - ε * (Complex.I * e))) = R (SignType.sign u)) :
    ∑ k, edgeIntegral f (c k) η = ∫ t : ℝ, ((L (SignType.sign t) : ℝ) - R (SignType.sign t)) *
      straightForm p Ψ η (t * e) ![e] := by
  have hi : ∀ x ∈ Ψ.source, x ∈ ⋃ k, range (c k) → x ∈ range (c i) := fun x hx h => by
    obtain ⟨u, hu, hu'⟩ := hax x hx h
    rw [← Ψ.left_inv hx, hu', hpar u hu]
    exact ⟨_, rfl⟩
  rw [Finset.sum_eq_single i (fun k _ hk => edgeIntegral_eq_zero h0 fun x hx h =>
    disjoint_left.1 (hc.disjoint hk) h (hi x hx (mem_iUnion.2 ⟨k, h⟩)))
    fun h => absurd (Finset.mem_univ i) h]
  refine edgeIntegral_eq (hc.contMDiff i) hΨ he hpar (hc.injective i) (hc.velocity_ne_zero i) hr hr1
    (fun x hx h => hax x hx (mem_iUnion.2 ⟨i, h⟩)) h0 fun u hu hu0 => ⟨?_, (hf u hu hu0).2⟩
  have h1 : Ψ.symm (u * e) ∈ Ψ.source := Ψ.map_target (hΨ.target_eq ▸ mul_mem_ball he hu)
  rw [← hpar u hu]
  filter_upwards [(hf u hu hu0).1, Ψ.open_source.mem_nhds h1] with y hy hys hyc
  exact hy fun h => hyc (hi y hys h)

omit [RiemannSurface S] in
include hΨ in
/-- A function that is locally constant off the axes is a function of the quadrant. -/
theorem eq_quadrant (hf : ∀ w ∈ ball (0 : ℂ) 1, w.re ≠ 0 → w.im ≠ 0 →
      ∀ᶠ z in 𝓝 (Ψ.symm w), f z = f (Ψ.symm w)) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1)
    (hre : w.re ≠ 0) (him : w.im ≠ 0) :
    f (Ψ.symm w) = f (Ψ.symm ⟨(SignType.sign w.re : ℝ) / 2, (SignType.sign w.im : ℝ) / 2⟩) := by
  set s := SignType.sign w.re with hs
  set t := SignType.sign w.im with ht
  have hs1 : (s : ℝ) * s = 1 := by
    rcases lt_or_gt_of_ne hre with h | h <;> simp [hs, h]
  have ht1 : (t : ℝ) * t = 1 := by
    rcases lt_or_gt_of_ne him with h | h <;> simp [ht, h]
  have hconv : Convex ℝ (ball (0 : ℂ) 1 ∩ ({z | 0 < (s : ℝ) * z.re} ∩ {z | 0 < (t : ℝ) * z.im})) :=
    (convex_ball 0 1).inter
      ((convex_halfSpace_gt ((s : ℝ) • Complex.reLm).isLinear 0).inter
        (convex_halfSpace_gt ((t : ℝ) • Complex.imLm).isLinear 0))
  refine eq_of_convex hΨ hconv inter_subset_left (fun z hz => hf z hz.1 ?_ ?_)
    ⟨hw, ?_, ?_⟩ ⟨?_, ?_, ?_⟩
  · rintro h
    have := hz.2.1
    simp [h] at this
  · rintro h
    have := hz.2.2
    simp [h] at this
  · rw [mem_ofPred_eq, hs, sign_mul_self]
    exact abs_pos.2 hre
  · rw [mem_ofPred_eq, ht, sign_mul_self]
    exact abs_pos.2 him
  · rw [mem_ball_zero_iff, ← sq_lt_one_iff₀ (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
      Complex.normSq_mk]
    linarith
  · rw [mem_ofPred_eq]
    linarith
  · rw [mem_ofPred_eq]
    linarith

end Local

/-- The points just beside an axis lie in the disc. -/
theorem eventually_side_mem_ball {e : ℂ} (he : ‖e‖ = 1) {u : ℝ} (hu : |u| < 1) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε ∧ (u * e + ε * (Complex.I * e) : ℂ) ∈ ball (0 : ℂ) 1 ∧
      (u * e - ε * (Complex.I * e) : ℂ) ∈ ball (0 : ℂ) 1 := by
  have h1 : Continuous fun ε : ℝ => (u * e + ε * (Complex.I * e) : ℂ) := by fun_prop
  have h2 : Continuous fun ε : ℝ => (u * e - ε * (Complex.I * e) : ℂ) := by fun_prop
  have hb := isOpen_ball.mem_nhds (mul_mem_ball he hu)
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (h1.continuousAt.preimage_mem_nhds (by simpa using hb)),
    nhdsWithin_le_nhds (h2.continuousAt.preimage_mem_nhds (by simpa using hb))] with ε h h' h''
  exact ⟨h, h', h''⟩

/-- The boundary terms of a family of curves that is an axis, for a function `g` of the quadrant:
`l` and `m` are the quadrants on the left and on the right of the axis. -/
theorem sum_edgeIntegral_eq_of_quadrant {p : S} {Ψ : OpenPartialHomeomorph S ℂ}
    (hΨ : IsStraightening ⊤ p Ψ) {f : S → ℤ} {d : ℕ} {c : Fin d → Circle → S} (hc : IsCurveFamily c)
    {η : (x : S) → TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin 1]→L[ℝ] ℝ} (h0 : ∀ x ∉ Ψ.source, η x = 0)
    {i : Fin d} {θ₀ r : ℝ} {e : ℂ} (he : ‖e‖ = 1) (hr : 0 < r) (hr1 : r < 1)
    (hpar : ∀ u : ℝ, |u| < 1 → Ψ.symm (u * e) = c i (Circle.exp (θ₀ + r * u)))
    (hax : ∀ x ∈ Ψ.source, x ∈ ⋃ k, range (c k) → ∃ u : ℝ, |u| < 1 ∧ Ψ x = u * e)
    (hf : ∀ u : ℝ, |u| < 1 → u ≠ 0 →
      ∀ᶠ y in 𝓝 (Ψ.symm (u * e)), y ∉ ⋃ k, range (c k) → ∀ᶠ z in 𝓝 y, f z = f y)
    {g : SignType → SignType → ℤ} (hg : ∀ w ∈ ball (0 : ℂ) 1, w.re ≠ 0 → w.im ≠ 0 →
      f (Ψ.symm w) = g (SignType.sign w.re) (SignType.sign w.im))
    {l m : SignType → SignType × SignType}
    (hl : ∀ u ε : ℝ, 0 < ε → (SignType.sign (u * e + ε * (Complex.I * e) : ℂ).re,
      SignType.sign (u * e + ε * (Complex.I * e) : ℂ).im) = l (SignType.sign u))
    (hm : ∀ u ε : ℝ, 0 < ε → (SignType.sign (u * e - ε * (Complex.I * e) : ℂ).re,
      SignType.sign (u * e - ε * (Complex.I * e) : ℂ).im) = m (SignType.sign u))
    (hlm : ∀ s, s ≠ 0 → (l s).1 ≠ 0 ∧ (l s).2 ≠ 0 ∧ (m s).1 ≠ 0 ∧ (m s).2 ≠ 0) :
    ∑ k, edgeIntegral f (c k) η =
      ∫ t : ℝ, ((g (l (SignType.sign t)).1 (l (SignType.sign t)).2 : ℝ) -
        g (m (SignType.sign t)).1 (m (SignType.sign t)).2) * straightForm p Ψ η (t * e) ![e] := by
  refine sum_edgeIntegral_eq hΨ hc h0 he hr hr1 hpar hax (L := fun s => g (l s).1 (l s).2)
    (R := fun s => g (m s).1 (m s).2) fun u hu hu0 => ⟨hf u hu hu0, ?_⟩
  filter_upwards [eventually_side_mem_ball he hu] with ε ⟨hε, hb, hb'⟩
  obtain ⟨h1, h2, h3, h4⟩ := hlm _ (sign_ne_zero.2 hu0)
  rw [← hl u ε hε] at h1 h2
  rw [← hm u ε hε] at h3 h4
  refine ⟨?_, ?_⟩
  · rw [hg _ hb (sign_ne_zero.1 h1) (sign_ne_zero.1 h2), ← hl u ε hε]
  · rw [hg _ hb' (sign_ne_zero.1 h3) (sign_ne_zero.1 h4), ← hm u ε hε]

variable {d : ℕ}

/-- Near `p` Stokes' theorem holds for the function `f` and the families `a` and `b` of curves,
and `f` is bounded off the curves. -/
def IsStokesAt (a b : Fin d → Circle → S) (f : S → ℤ) (p : S) : Prop :=
  ∃ U : Set S, IsOpen U ∧ p ∈ U ∧ U ⊆ (chartAt ℂ p).source ∧
    (∃ C : ℝ, ∀ x ∈ U, x ∉ (⋃ k, range (a k)) ∪ ⋃ k, range (b k) → |(f x : ℝ)| ≤ C) ∧
    ∀ η : (x : S) → TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin 1]→L[ℝ] ℝ, IsSmoothForm 𝓘(ℝ, ℂ) η →
      ∀ K ⊆ U, IsCompact K → (∀ x ∉ K, η x = 0) →
        chartArea p (fun x => f x) (extDeriv 𝓘(ℝ, ℂ) η) =
          ∑ k, edgeIntegral f (a k) η + ∑ k, edgeIntegral f (b k) η

/-- The two families may be exchanged. -/
theorem IsStokesAt.swap {a b : Fin d → Circle → S} {f : S → ℤ} {p : S} (h : IsStokesAt a b f p) :
    IsStokesAt b a f p := by
  obtain ⟨U, hU, hp, hs, ⟨C, hC⟩, h⟩ := h
  refine ⟨U, hU, hp, hs, ⟨C, fun x hx hx' => hC x hx (by rwa [union_comm])⟩,
    fun η hη K hK hKc h0 => ?_⟩
  rw [h η hη K hK hKc h0, add_comm]

variable {a b : Fin d → Circle → S} {f : S → ℤ}

/-- Stokes' theorem at a crossing. -/
theorem isStokesAt_crossing (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hab : Crosses a b)
    (hna : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => a k (Circle.exp θ))
    (hnb : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => b k (Circle.exp θ))
    (hf : ∀ z ∉ (⋃ k, range (a k)) ∪ ⋃ k, range (b k), ∀ᶠ w in 𝓝 z, f w = f z) {i j : Fin d}
    {θ φ : ℝ} (h : a i (Circle.exp θ) = b j (Circle.exp φ)) :
    IsStokesAt a b f (a i (Circle.exp θ)) := by
  obtain ⟨r, σ, Ψ, hr, hr1, hσ, -, hΨ, -, hsa, hsb, hax⟩ := exists_straightening_crossing
    (n := ⊤) (by simp) ha hb hab hna hnb h univ_mem
  set g : SignType → SignType → ℤ := fun s t => f (Ψ.symm ⟨(s : ℝ) / 2, (t : ℝ) / 2⟩) with hg
  have hloc : ∀ w ∈ ball (0 : ℂ) 1, w.re ≠ 0 → w.im ≠ 0 →
      ∀ᶠ z in 𝓝 (Ψ.symm w), f z = f (Ψ.symm w) := fun w hw hre him => by
    have hwt : w ∈ Ψ.target := hΨ.target_eq ▸ hw
    have := hax _ (Ψ.map_target hwt)
    rw [Ψ.right_inv hwt] at this
    exact hf _ fun h => h.elim (fun h => him (this.1.1 h)) fun h => hre (this.2.1 h)
  have hquad : ∀ w ∈ ball (0 : ℂ) 1, w.re ≠ 0 → w.im ≠ 0 →
      f (Ψ.symm w) = g (SignType.sign w.re) (SignType.sign w.im) := fun w hw hre him =>
    eq_quadrant hΨ hloc hw hre him
  refine ⟨Ψ.source, Ψ.open_source, hΨ.mem_source, hΨ.source_subset, ?_, fun η hη K hK hKc h0 => ?_⟩
  · obtain ⟨C, hC⟩ := (Set.toFinite (range fun s : SignType × SignType =>
      |(g s.1 s.2 : ℝ)|)).bddAbove
    refine ⟨C, fun x hx hx' => ?_⟩
    have hxb : Ψ x ∈ ball (0 : ℂ) 1 := hΨ.target_eq ▸ Ψ.map_source hx
    have h1 := hquad (Ψ x) hxb (fun h => hx' (Or.inr ((hax x hx).2.2 h)))
      fun h => hx' (Or.inl ((hax x hx).1.2 h))
    rw [Ψ.left_inv hx] at h1
    rw [h1]
    exact hC ⟨(_, _), rfl⟩
  have h0' : ∀ x ∉ Ψ.source, η x = 0 := fun x hx => h0 x fun h => hx (hK h)
  rw [chartArea_extDeriv_eq hΨ hKc hK h0 hη (g := fun s t => (g s t : ℝ))
    fun w hw hre him => by rw [hquad w hw hre him]]
  have habs : ∀ x ∈ Ψ.source, |(Ψ x).re| < 1 ∧ |(Ψ x).im| < 1 := fun x hx => by
    have hxb : ‖Ψ x‖ < 1 := mem_ball_zero_iff.1 (hΨ.target_eq ▸ Ψ.map_source hx)
    exact ⟨(Complex.abs_re_le_norm _).trans_lt hxb, (Complex.abs_im_le_norm _).trans_lt hxb⟩
  have hmem : ∀ e : ℂ, ‖e‖ = 1 → ∀ u : ℝ, |u| < 1 → u * e ∈ Ψ.target := fun e he u hu =>
    hΨ.target_eq ▸ mul_mem_ball he hu
  have hfa : ∀ u : ℝ, |u| < 1 → u ≠ 0 → ∀ᶠ y in 𝓝 (Ψ.symm (u * 1)), y ∉ ⋃ k, range (a k) →
      ∀ᶠ z in 𝓝 y, f z = f y := fun u hu hu0 => by
    have ht := hmem 1 norm_one u hu
    have h1 : ∀ᶠ y in 𝓝 (Ψ.symm (u * 1)), (Ψ y).re ≠ 0 :=
      (Complex.continuous_re.continuousAt.comp (Ψ.continuousAt (Ψ.map_target ht))).eventually_ne
        (by rw [Function.comp_apply, Ψ.right_inv ht]; simpa using hu0)
    filter_upwards [h1, Ψ.open_source.mem_nhds (Ψ.map_target ht)] with y hy hys hya
    exact hf y fun h => h.elim hya fun h => hy ((hax y hys).2.1 h)
  have hfb : ∀ e : ℂ, (e = Complex.I ∨ e = -Complex.I) → ∀ u : ℝ, |u| < 1 → u ≠ 0 →
      ∀ᶠ y in 𝓝 (Ψ.symm (u * e)), y ∉ ⋃ k, range (b k) → ∀ᶠ z in 𝓝 y, f z = f y :=
    fun e he u hu hu0 => by
    have ht := hmem e (by rcases he with rfl | rfl <;> simp) u hu
    have h1 : ∀ᶠ y in 𝓝 (Ψ.symm (u * e)), (Ψ y).im ≠ 0 :=
      (Complex.continuous_im.continuousAt.comp (Ψ.continuousAt (Ψ.map_target ht))).eventually_ne
        (by rw [Function.comp_apply, Ψ.right_inv ht]; rcases he with rfl | rfl <;> simpa using hu0)
    filter_upwards [h1, Ψ.open_source.mem_nhds (Ψ.map_target ht)] with y hy hys hya
    exact hf y fun h => h.elim (fun h => hy ((hax y hys).1.1 h)) hya
  congr 1
  · rw [sum_edgeIntegral_eq_of_quadrant hΨ ha h0' (i := i) (θ₀ := θ) (r := r) (e := 1) norm_one hr
      hr1 (fun u hu => by rw [mul_one, hsa u hu])
      (fun x hx hxa => ⟨(Ψ x).re, (habs x hx).1, ?_⟩) hfa
      hquad (l := fun s => (s, 1)) (m := fun s => (s, -1)) (fun u ε hε => by simp [hε])
      (fun u ε hε => by simp [hε]) fun s hs => by simp [hs]]
    · simp only [mul_one]
    · exact Complex.ext (by simp) (by simp [(hax x hx).1.1 hxa])
  · rcases hσ with rfl | rfl
    · rw [sum_edgeIntegral_eq_of_quadrant hΨ hb h0' (i := j) (θ₀ := φ) (r := σ) (e := Complex.I)
        Complex.norm_I hr hr1 hsb (fun x hx hxb => ⟨(Ψ x).im, (habs x hx).2, ?_⟩)
        (hfb _ (Or.inl rfl)) hquad (l := fun s => (-1, s)) (m := fun s => (1, s))
        (fun u ε hε => by simp [hε]) (fun u ε hε => by simp [hε]) fun s hs => by simp [hs]]
      exact Complex.ext (by simp [(hax x hx).2.1 hxb]) (by simp)
    · rw [sum_edgeIntegral_eq_of_quadrant hΨ hb h0' (i := j) (θ₀ := φ) (r := r) (e := -Complex.I)
        (by simp) hr hr1 (fun u hu => ?_) (fun x hx hxb => ⟨-(Ψ x).im, ?_, ?_⟩)
        (hfb _ (Or.inr rfl)) hquad (l := fun s => (1, -s)) (m := fun s => (-1, -s))
        (fun u ε hε => by simp [hε, Left.sign_neg]) (fun u ε hε => by simp [hε, Left.sign_neg])
        fun s hs => by simp [hs]]
      · rw [← integral_neg_eq_self]
        refine integral_congr_ae (Eventually.of_forall fun t => ?_)
        have h1 : ((t : ℝ) : ℂ) * -Complex.I = ((-t : ℝ) : ℂ) * Complex.I := by
          push_cast
          ring
        have h2 := (straightForm (a i (Circle.exp θ)) Ψ η
          (((-t : ℝ) : ℂ) * Complex.I)).map_smul_univ (fun _ : Fin 1 => (-1 : ℝ)) ![Complex.I]
        have h3 : (fun i => (-1 : ℝ) • ![Complex.I] i) = ![-Complex.I] := by
          ext i
          fin_cases i
          simp
        rw [h3] at h2
        simp only [h1, h2, Left.sign_neg, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          pow_one, smul_eq_mul]
        ring
      · have := hsb (-u) (by rwa [abs_neg])
        rw [mul_neg, ← neg_mul, ← Complex.ofReal_neg, this, neg_mul_neg]
      · rw [abs_neg]
        exact (habs x hx).2
      · exact Complex.ext (by simp [(hax x hx).2.1 hxb]) (by simp)

/-- Stokes' theorem at a point of one family off the other. -/
theorem isStokesAt_arc (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hna : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => a k (Circle.exp θ))
    (hf : ∀ z ∉ (⋃ k, range (a k)) ∪ ⋃ k, range (b k), ∀ᶠ w in 𝓝 z, f w = f z) {i : Fin d}
    {θ : ℝ} (h : a i (Circle.exp θ) ∉ ⋃ k, range (b k)) :
    IsStokesAt a b f (a i (Circle.exp θ)) := by
  obtain ⟨r, Ψ, hr, hr1, hΨ, hU, hsa, hax⟩ := exists_straightening_arc (n := ⊤) (by simp) ha hna i θ
    ((isClosed_iUnion_of_finite fun k => hb.isClosed_range k).isOpen_compl.mem_nhds h)
  set g : SignType → SignType → ℤ := fun _ t => f (Ψ.symm ⟨0, (t : ℝ) / 2⟩) with hg
  have hloc : ∀ x ∈ Ψ.source, x ∉ ⋃ k, range (a k) → ∀ᶠ z in 𝓝 x, f z = f x := fun x hx hxa =>
    hf x fun h => h.elim hxa (hU hx)
  have hloc' : ∀ w ∈ ball (0 : ℂ) 1, w.im ≠ 0 →
      ∀ᶠ z in 𝓝 (Ψ.symm w), f z = f (Ψ.symm w) := fun w hw him => by
    have hwt : w ∈ Ψ.target := hΨ.target_eq ▸ hw
    refine hloc _ (Ψ.map_target hwt) fun h => him ?_
    rw [← (hax _ (Ψ.map_target hwt)).1 h, Ψ.right_inv hwt]
  have hquad : ∀ w ∈ ball (0 : ℂ) 1, w.im ≠ 0 →
      f (Ψ.symm w) = g (SignType.sign w.re) (SignType.sign w.im) := fun w hw him => by
    set t := SignType.sign w.im with ht
    have ht1 : (t : ℝ) * t = 1 := by
      rcases lt_or_gt_of_ne him with h | h <;> simp [ht, h]
    refine eq_of_convex hΨ ((convex_ball (0 : ℂ) 1).inter
      (convex_halfSpace_gt ((t : ℝ) • Complex.imLm).isLinear 0)) inter_subset_left
      (fun z hz => hloc' z hz.1 ?_) ⟨hw, ?_⟩ ⟨?_, ?_⟩
    · rintro h
      have := hz.2
      simp [h] at this
    · show 0 < (t : ℝ) * w.im
      rw [ht, sign_mul_self]
      exact abs_pos.2 him
    · rw [mem_ball_zero_iff, ← sq_lt_one_iff₀ (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
        Complex.normSq_mk]
      linarith
    · show 0 < (t : ℝ) * (t / 2)
      linarith
  refine ⟨Ψ.source, Ψ.open_source, hΨ.mem_source, hΨ.source_subset, ?_, fun η hη K hK hKc h0 => ?_⟩
  · obtain ⟨C, hC⟩ := (Set.toFinite (range fun s : SignType × SignType =>
      |(g s.1 s.2 : ℝ)|)).bddAbove
    refine ⟨C, fun x hx hx' => ?_⟩
    have h1 := hquad (Ψ x) (hΨ.target_eq ▸ Ψ.map_source hx) fun h => hx' (Or.inl ((hax x hx).2 h))
    rw [Ψ.left_inv hx] at h1
    rw [h1]
    exact hC ⟨(0, _), rfl⟩
  have h0' : ∀ x ∉ Ψ.source, η x = 0 := fun x hx => h0 x fun h => hx (hK h)
  rw [chartArea_extDeriv_eq hΨ hKc hK h0 hη (g := fun s t => (g s t : ℝ))
    fun w hw _ him => by rw [hquad w hw him],
    Finset.sum_eq_zero (f := fun k => edgeIntegral f (b k) η) fun k _ => edgeIntegral_eq_zero h0'
      fun x hx h => hU hx (mem_iUnion.2 ⟨k, h⟩),
    sum_edgeIntegral_eq_of_quadrant hΨ ha h0' (i := i) (θ₀ := θ) (r := r) (e := 1) norm_one hr hr1
      (fun u hu => by rw [mul_one, hsa u hu]) (fun x hx hxa => ⟨(Ψ x).re, ?_, ?_⟩)
      (fun u hu _ => ?_) (fun w hw _ him => hquad w hw him)
      (l := fun s => (s, 1)) (m := fun s => (s, -1)) (fun u ε hε => by simp [hε])
      (fun u ε hε => by simp [hε]) fun s hs => by simp [hs]]
  · simp only [mul_one, hg, sub_self, zero_mul, integral_zero]
  · exact (Complex.abs_re_le_norm _).trans_lt
      (mem_ball_zero_iff.1 (hΨ.target_eq ▸ Ψ.map_source hx))
  · exact Complex.ext (by simp) (by simp [(hax x hx).1 hxa])
  · filter_upwards [Ψ.open_source.mem_nhds (Ψ.map_target
      (hΨ.target_eq ▸ mul_mem_ball norm_one hu))] with y hy hya
    exact hloc y hy hya

omit [RiemannSurface S] in
/-- There are straightening charts in every neighbourhood of a point. -/
theorem exists_isStraightening (p : S) {U : Set S} (hU : U ∈ 𝓝 p) :
    ∃ Ψ : OpenPartialHomeomorph S ℂ, IsStraightening ⊤ p Ψ ∧ Ψ.source ⊆ U := by
  set φ := chartAt ℂ p with hφ
  have hline : ∀ v : ℂ, (∀ᶠ s : ℝ in 𝓝 0, φ.symm (φ p + s * v) ∈ φ.source ∧
      ContDiffAt ℝ (⊤ : ℕ∞) (φ ∘ fun s : ℝ => φ.symm (φ p + s * v)) s) ∧
      HasDerivAt (φ ∘ fun s : ℝ => φ.symm (φ p + s * v)) v 0 := by
    intro v
    have hev : ∀ᶠ u : ℝ in 𝓝 0, φ p + u * v ∈ φ.target := by
      have h : Continuous fun u : ℝ => φ p + u * v := by fun_prop
      exact h.continuousAt.preimage_mem_nhds (φ.open_target.mem_nhds (by simp [hφ]))
    constructor
    · filter_upwards [hev.eventually_nhds] with u hu
      refine ⟨φ.map_target hu.self_of_nhds, ?_⟩
      have h : ContDiffAt ℝ (⊤ : ℕ∞) (fun u : ℝ => φ p + u * v) u :=
        contDiffAt_const.add (Complex.ofRealCLM.contDiff.contDiffAt.mul contDiffAt_const)
      exact h.congr_of_eventuallyEq (hu.mono fun w hw => φ.right_inv hw)
    · have h : HasDerivAt (fun u : ℝ => φ p + u * v) v 0 := by
        simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const v).const_add (φ p)
      exact h.congr_of_eventuallyEq (hev.mono fun w hw => φ.right_inv hw)
  obtain ⟨-, ρ, -, -, -, Ψ, hΨ, hs, -⟩ := exists_straightening_pair (n := ⊤) (by simp) (p := p)
    (γ₁ := fun s => φ.symm (φ p + s * 1)) (γ₂ := fun s => φ.symm (φ p + s * Complex.I))
    (by simp [hφ]) (by simp [hφ]) (hline 1).1 (hline Complex.I).1 (hline 1).2 (hline Complex.I).2
    (by simp) (U := fun _ => U) (fun _ _ => hU) one_pos
  exact ⟨Ψ, hΨ, hs⟩

/-- Stokes' theorem at a point off the curves. -/
theorem isStokesAt_of_notMem (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hf : ∀ z ∉ (⋃ k, range (a k)) ∪ ⋃ k, range (b k), ∀ᶠ w in 𝓝 z, f w = f z) {p : S}
    (hp : p ∉ (⋃ k, range (a k)) ∪ ⋃ k, range (b k)) : IsStokesAt a b f p := by
  obtain ⟨Ψ, hΨ, hU⟩ := exists_isStraightening p
    (((isClosed_iUnion_of_finite fun k => ha.isClosed_range k).union
      (isClosed_iUnion_of_finite fun k => hb.isClosed_range k)).isOpen_compl.mem_nhds hp)
  have hquad : ∀ w ∈ ball (0 : ℂ) 1, f (Ψ.symm w) = f (Ψ.symm 0) := fun w hw =>
    eq_of_convex hΨ (convex_ball 0 1) Subset.rfl
      (fun v hv => hf _ (hU (Ψ.map_target (hΨ.target_eq ▸ hv)))) hw (mem_ball_self one_pos)
  refine ⟨Ψ.source, Ψ.open_source, hΨ.mem_source, hΨ.source_subset, ⟨|(f (Ψ.symm 0) : ℝ)|,
    fun x hx _ => ?_⟩, fun η hη K hK hKc h0 => ?_⟩
  · rw [← hquad _ (hΨ.target_eq ▸ Ψ.map_source hx), Ψ.left_inv hx]
  have h0' : ∀ x ∉ Ψ.source, η x = 0 := fun x hx => h0 x fun h => hx (hK h)
  rw [chartArea_extDeriv_eq hΨ hKc hK h0 hη (g := fun _ _ => (f (Ψ.symm 0) : ℝ))
    fun w hw _ _ => by rw [hquad w hw]]
  simp only [sub_self, zero_mul, integral_zero, add_zero]
  rw [Finset.sum_eq_zero fun k _ => edgeIntegral_eq_zero h0' fun x hx h =>
      hU hx (Or.inl (mem_iUnion.2 ⟨k, h⟩)),
    Finset.sum_eq_zero fun k _ => edgeIntegral_eq_zero h0' fun x hx h =>
      hU hx (Or.inr (mem_iUnion.2 ⟨k, h⟩)), add_zero]

end FurtherProofs.TautFoliation
