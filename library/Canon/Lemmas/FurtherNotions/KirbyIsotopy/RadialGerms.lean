/-
Band germs that cross the spheres in the tubes of 1-handles radially.
-/
import Canon.Lemmas.FurtherNotions.KirbyValue.Cut

/-!
# Band germs that are radial at a page

In the tube of a 1-handle a band is radial when it is a cone over a short segment that points
towards the viewer.  A family of band germs that is radial where its cores cross the page of
radius `c` is straight at the cut along this page.

## Main definitions

* `FurtherNotions.RelativeHandlebody.Region.IsRadialAt`: bands that cross a sphere radially.
* `FurtherNotions.RelativeHandlebody.Region.IsLeg`: the position of a leg.

## Main results

* `FurtherNotions.RelativeHandlebody.OneHandlebody.isStraight_of_isRadialAt`: radial bands are straight
  at the cut.
* `FurtherNotions.RelativeHandlebody.OneHandlebody.legs_eq_empty`: their legs lie in one half of the
  balls.
-/

open Set Function Filter Metric Topology TopologicalSpace Skein
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody

namespace Region

variable {R : Region} {n : ℕ} {g : Fin n → ℝ × ℝ → R.Front} {φ ψ : AttachingMap} {c σ : ℝ}

variable (R φ g c σ) in
/-- The bands `g` cross the sphere of radius `c` round the foot `φ false` **radially**, in its upper
half for `σ = 1` and in its lower half for `σ = -1`: near each crossing the band is the cone over a
segment of points `(a, -t, σ)` with `|a| < 1`. -/
def IsRadialAt : Prop :=
  ∀ i s v, ‖v‖ = c → φ false v ∈ R.trace {g i (s, 0)} →
    ∃ (a : ℝ) (ρ : ℝ × ℝ → ℝ), |a| < 1 ∧ ContDiffAt ℝ ∞ ρ (s, 0) ∧ 0 < ρ (s, 0) ∧
      v = ρ (s, 0) • !₂[a, 0, σ] ∧
      ∀ᶠ q in 𝓝 (s, 0), φ false (ρ q • !₂[a, -q.2, σ]) ∈ R.trace {g i q}

variable (σ) in
/-- A point `v` of the core of a band, with the velocity `τ` and the framing vector `ν`, has the
position of a **leg**: it lies in the plane of the picture, in the upper quarter for `σ = 1` and in
the lower quarter for `σ = -1`, the core runs radially, and the framing vector points to the
viewer. -/
def IsLeg (v τ ν : Space) : Prop :=
  0 < σ * v 2 ∧ v 1 = 0 ∧ |v 0| < |v 2| ∧ (∃ a : ℝ, τ = a • v) ∧
    ∃ b > (0 : ℝ), ∃ a : ℝ, ν = a • v - EuclideanSpace.single 1 b

/-- Two points of collars of feet that give the same point of the front boundary. -/
theorem eq_or_eq_invert {x : R.Front} (hφ : φ ∈ R.feet) (hψ : ψ ∈ R.feet) {e : Bool} {v w : Space}
    (hv : v ∈ closedBall 0 2) (hw : w ∈ closedBall 0 2) (h : ψ e v ∈ R.trace {x})
    (h' : φ false w ∈ R.trace {x}) : ψ = φ ∧ v = if e then invert w else w := by
  have hrel := toFront_eq_toFront_iff.1 ((mem_singleton_iff.1 h.2).trans
    (mem_singleton_iff.1 h'.2).symm)
  obtain h1 | ⟨χ, hχ, b, u, hu, h1, h2⟩ := hrel
  · obtain ⟨rfl, rfl, rfl⟩ := R.isFeet.injective ψ hψ φ hφ e false v hv w hw h1
    exact ⟨rfl, rfl⟩
  · obtain ⟨rfl, rfl, rfl⟩ := R.isFeet.injective ψ hψ χ hχ e b v hv u
      (mem_closedBall_of_mem_shell hu) h1
    obtain ⟨rfl, h3, rfl⟩ := R.isFeet.injective φ hφ ψ hψ false (!e) w hw (invert v)
      (mem_closedBall_of_mem_shell (invert_mem_shell hu)) h2
    have he : e = true := by simpa using h3.symm
    exact ⟨rfl, by rw [he, if_pos rfl, invert_invert]⟩

/-- Near a radial crossing the bands are cones in the coordinates of both feet. -/
theorem exists_cone {i : Fin n} {s a : ℝ} {ρ : ℝ × ℝ → ℝ} {k : ℝ × ℝ → Space} {e : Bool}
    (hφ : φ ∈ R.feet) (hψ : ψ ∈ R.feet) (hρ : DifferentiableAt ℝ ρ (s, 0)) (h0 : 0 < ρ (s, 0))
    (hρs : ρ (s, 0) • !₂[a, 0, σ] ∈ shell)
    (hρg : ∀ᶠ q in 𝓝 (s, 0), φ false (ρ q • !₂[a, -q.2, σ]) ∈ R.trace {g i q})
    (hk : ContinuousAt k (s, 0)) (hks : k (s, 0) ∈ shell)
    (hkg : ∀ᶠ q in 𝓝 (s, 0), ψ e (k q) ∈ R.trace {g i q}) :
    ψ = φ ∧ ∃ κ : ℝ × ℝ → ℝ, DifferentiableAt ℝ κ (s, 0) ∧ 0 < κ (s, 0) ∧
      k =ᶠ[𝓝 (s, 0)] fun q => κ q • !₂[a, -q.2, σ] := by
  have hw : DifferentiableAt ℝ (fun q : ℝ × ℝ => ρ q • (!₂[a, -q.2, σ] : Space)) (s, 0) := by
    refine hρ.smul ((differentiableAt_euclidean).2 fun j => ?_)
    fin_cases j
    · exact differentiableAt_const a
    · exact differentiableAt_snd.neg
    · exact differentiableAt_const σ
  have hne : ρ (s, 0) • (!₂[a, -((s, 0) : ℝ × ℝ).2, σ] : Space) ≠ 0 := by
    rw [neg_zero]
    exact ne_zero_of_mem_shell hρs
  have hev : ∀ᶠ q in 𝓝 (s, 0), ψ = φ ∧ k q =
      if e then invert (ρ q • !₂[a, -q.2, σ]) else ρ q • !₂[a, -q.2, σ] := by
    filter_upwards [hρg, hkg, hk.eventually (isOpen_shell.mem_nhds hks),
      hw.continuousAt.eventually (isOpen_shell.mem_nhds (by simpa using hρs))] with q h1 h2 h3 h4
    exact eq_or_eq_invert hφ hψ (mem_closedBall_of_mem_shell h3) (mem_closedBall_of_mem_shell h4)
      h2 h1
  refine ⟨hev.self_of_nhds.1, ?_⟩
  cases e
  · exact ⟨ρ, hρ, h0, hev.mono fun _ h => h.2⟩
  · refine ⟨fun q => (‖ρ q • (!₂[a, -q.2, σ] : Space)‖ ^ 2)⁻¹ * ρ q,
      (((hw.norm_sq ℝ).inv (pow_ne_zero 2 (norm_ne_zero_iff.2 hne))).mul hρ),
      mul_pos (inv_pos.2 (pow_pos (norm_pos_iff.2 hne) 2)) h0, ?_⟩
    filter_upwards [hev] with q hq
    rw [hq.2, if_pos rfl, mul_smul]
    ext j
    exact invert_apply _ j

/-- The velocity and the framing vector of a cone. -/
theorem fderiv_cone {κ : ℝ × ℝ → ℝ} {s a : ℝ} (hκ : DifferentiableAt ℝ κ (s, 0)) (z : ℝ × ℝ) :
    fderiv ℝ (fun q => κ q • (!₂[a, -q.2, σ] : Space)) (s, 0) z =
      fderiv ℝ κ (s, 0) z • !₂[a, 0, σ] - EuclideanSpace.single 1 (κ (s, 0) * z.2) := by
  have e : (fun q : ℝ × ℝ => κ q • (!₂[a, -q.2, σ] : Space)) =
      fun q => κ q • (!₂[a, 0, σ] - q.2 • EuclideanSpace.single 1 1) := by
    ext q j
    fin_cases j <;> simp
  have h : HasFDerivAt (fun q : ℝ × ℝ => κ q • (!₂[a, 0, σ] - q.2 • EuclideanSpace.single 1 1)) _
      (s, 0) := hκ.hasFDerivAt.smul (((hasFDerivAt_snd (𝕜 := ℝ) (p := (s, (0 : ℝ)))).smul_const
    (EuclideanSpace.single 1 1 : Space)).const_sub !₂[a, 0, σ])
  rw [e, h.fderiv]
  ext j
  fin_cases j <;> simp

/-- A point of a core is drawn at a parameter of the first period. -/
theorem IsFrame.exists_mem_Icc {f : Space → Space} {v τ ν : Space}
    (hg : ∀ i s t, g i (s + 1, t) = g i (s, t)) (h : R.IsFrame f g v τ ν) :
    ∃ i, ∃ s ∈ Icc (0 : ℝ) 1, ∃ k : ℝ × ℝ → Space, ContDiffAt ℝ ∞ k (s, 0) ∧
      (∀ᶠ q in 𝓝 (s, 0), f (k q) ∈ R.trace {g i q}) ∧ k (s, 0) = v ∧
      fderiv ℝ k (s, 0) (1, 0) = τ ∧ fderiv ℝ k (s, 0) (0, 1) = ν := by
  obtain ⟨i, s, k, hk, hkg, rfl, rfl, rfl⟩ := h
  have e : ((Int.fract s, 0) : ℝ × ℝ) + ((⌊s⌋ : ℝ), 0) = (s, 0) := by
    simp
  refine ⟨i, Int.fract s, ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩,
    fun q => k (q + ((⌊s⌋ : ℝ), 0)), ?_, ?_, congrArg k e, ?_, ?_⟩
  · rw [← e] at hk
    exact ContDiffAt.comp (Int.fract s, (0 : ℝ)) hk (contDiffAt_id.add contDiffAt_const)
  · have hc : Tendsto (fun q : ℝ × ℝ => q + ((⌊s⌋ : ℝ), 0)) (𝓝 (Int.fract s, 0)) (𝓝 (s, 0)) := by
      rw [← e]
      exact (continuous_id.add continuous_const).continuousAt
    filter_upwards [hc.eventually hkg] with q hq
    rwa [← apply_add_int_of_periodic (hg i) ⌊s⌋ q.1 q.2, ← show q + ((⌊s⌋ : ℝ), 0) =
      (q.1 + ⌊s⌋, q.2) from Prod.ext rfl (add_zero _)]
  · rw [fderiv_comp_add_right, e]
  · rw [fderiv_comp_add_right, e]

/-- A point of the front boundary with coordinates in a foot lies on the page given by their
distance from the centre, which is inverted in the foot `true`. -/
theorem mem_pages_of_mem_trace {x : R.Front} {J : Set ℝ} (hφ : φ ∈ R.feet) {e : Bool} {v : Space}
    (hv : (if e then ‖v‖⁻¹ else ‖v‖) ∈ J) (h : φ e v ∈ R.trace {x}) : x ∈ R.pages J := by
  cases e
  · exact ⟨φ, hφ, v, hv, _, h.2, Or.inl rfl⟩
  · exact ⟨φ, hφ, invert v, by rwa [norm_invert], _, h.2, Or.inr (by rw [invert_invert])⟩

/-- A point off the page of radius `c` is off the pages of the radii near `c`. -/
theorem exists_notMem_pages {x : R.Front} (hc : c ∈ Ioo (1 / 2 : ℝ) 2) (hx : x ∉ R.pages {c}) :
    ∃ η > 0, c - η > 1 / 2 ∧ c + η < 2 ∧ x ∉ R.pages (Icc (c - η) (c + η)) := by
  obtain ⟨η, hη, h⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (isOpen_Ioo.mem_nhds hc)
  rw [Real.closedBall_eq_Icc] at h
  have h1 := (h (left_mem_Icc.2 (by linarith))).1
  have h2 := (h (right_mem_Icc.2 (by linarith))).2
  by_cases hxη : x ∈ R.pages (Icc (c - η) (c + η))
  · obtain ⟨φ, hφ, v, hv, hp⟩ := id hxη
    have hvc : ‖v‖ ≠ c := fun e => hx ⟨φ, hφ, v, e, hp⟩
    have hpos := abs_pos.2 (sub_ne_zero.2 hvc)
    have hle : |‖v‖ - c| ≤ η := abs_le.2 ⟨by linarith [hv.1], by linarith [hv.2]⟩
    refine ⟨|‖v‖ - c| / 2, by positivity, by linarith, by linarith, fun h3 => ?_⟩
    refine disjoint_left.1 (disjoint_pages (J := {‖v‖}) ?_ ?_ ?_) ⟨φ, hφ, v, rfl, hp⟩ h3
    · exact singleton_subset_iff.2 (h hv)
    · exact Icc_subset_Ioo (by linarith) (by linarith)
    · refine disjoint_singleton_left.2 fun h4 => ?_
      have h5 : |‖v‖ - c| ≤ |‖v‖ - c| / 2 := abs_le.2 ⟨by linarith [h4.1], by linarith [h4.2]⟩
      linarith
  · exact ⟨η, hη, h1, h2, hxη⟩

end Region

namespace OneHandlebody

variable {s t : ℕ} {V : OneHandlebody s t} {n : ℕ} {g : Fin n → ℝ × ℝ → V.region.Front} {c : ℝ}
  {σ : AttachingMap → ℝ}

/-- The spheres near those of the cut lie on pages near the page of radius `c`. -/
theorem eventually_radius_mem (hc : c ∈ Ioo (1 / 2 : ℝ) 2) {A : Set ℝ} (hA : A ∈ 𝓝 c) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ (φ : AttachingMap) (e : Bool) (x : ℝ),
      |x - cutRadius (fun _ => c) φ e| < δ → (if e then x⁻¹ else x) ∈ A := by
  have key : ∀ (f : ℝ → ℝ) (y : ℝ), ContinuousAt f y → f y = c →
      ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ x, |x - y| < δ → f x ∈ A := fun f y hf hfy => by
    obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 (hf (by rwa [hfy]))
    filter_upwards [Ioo_mem_nhdsGT hε] with δ hδ x hx
    exact hb (mem_ball.2 (hx.trans hδ.2))
  have h0 : c⁻¹ ≠ 0 := inv_ne_zero (by linarith [hc.1])
  filter_upwards [key _ c continuousAt_id rfl, key _ _ (continuousAt_inv₀ h0) (inv_inv c)]
    with δ h1 h2 φ e x hx
  cases e
  · exact h1 x hx
  · exact h2 x hx

/-- The points of the page of radius `c` are drawn at the feet `false`. -/
theorem exists_mem_trace {x : V.region.Front} (hc : c ∈ Ioo (1 / 2 : ℝ) 2)
    (hx : x ∈ V.region.pages {c}) :
    ∃ φ ∈ V.region.feet, ∃ v, ‖v‖ = c ∧ φ false v ∈ V.region.trace {x} := by
  obtain ⟨φ, hφ, v, hv, p, rfl, hp⟩ := hx
  have hv' : v ∈ shell := by
    rw [mem_singleton_iff.1 hv.symm] at hc
    exact hc
  refine ⟨φ, hφ, v, hv, ?_⟩
  obtain hp | hp := hp
  · rw [← hp]
    exact ⟨p.2, rfl⟩
  · have h1 := apply_invert_mem_carrier hφ true (invert_mem_shell hv') (hp ▸ p.2.1)
    rw [invert_invert] at h1
    have h2 : φ false v ∈ V.region.outside := apply_mem_outside hφ hv' h1
    exact ⟨h2, Region.toFront_eq_toFront_iff.2 (Or.inr ⟨φ, hφ, false, v, hv', rfl, hp⟩)⟩

/-- The points of the core of a cone have the position of legs. -/
theorem isLeg_of_cone {a σ s : ℝ} {κ : ℝ × ℝ → ℝ} {k : ℝ × ℝ → Space} (ha : |a| < |σ|)
    (hκ : DifferentiableAt ℝ κ (s, 0)) (h0 : 0 < κ (s, 0))
    (hk : k =ᶠ[𝓝 (s, 0)] fun q => κ q • !₂[a, -q.2, σ]) :
    Region.IsLeg σ (k (s, 0)) (fderiv ℝ k (s, 0) (1, 0)) (fderiv ℝ k (s, 0) (0, 1)) := by
  have hd : ∀ z, fderiv ℝ k (s, 0) z = (fderiv ℝ κ (s, 0) z / κ (s, 0)) • k (s, 0) -
      EuclideanSpace.single 1 (κ (s, 0) * z.2) := fun z => by
    rw [hk.fderiv_eq, Region.fderiv_cone hκ, hk.self_of_nhds, smul_smul, div_mul_cancel₀ _ h0.ne',
      neg_zero]
  refine ⟨?_, ?_, ?_, ⟨fderiv ℝ κ (s, 0) (1, 0) / κ (s, 0), ?_⟩, κ (s, 0), h0,
    fderiv ℝ κ (s, 0) (0, 1) / κ (s, 0), ?_⟩
  · have hσ : σ ≠ 0 := abs_pos.1 ((abs_nonneg a).trans_lt ha)
    have h1 : σ * (κ (s, 0) * σ) = κ (s, 0) * σ ^ 2 := by ring
    rw [hk.self_of_nhds]
    simpa [h1] using mul_pos h0 (by positivity : 0 < σ ^ 2)
  · rw [hk.self_of_nhds]
    simp
  · rw [hk.self_of_nhds]
    simpa [abs_mul, abs_of_pos h0] using mul_lt_mul_of_pos_left ha h0
  · rw [hd]
    simp
  · rw [hd, mul_one]

/-- Frames near a point of a core have the position of legs as soon as they are near the spheres of
the cut. -/
theorem eventually_isLeg (hg : IsBandGerm (𝓡 3) g) (hc : c ∈ Ioo (1 / 2 : ℝ) 2)
    (hσ : ∀ φ ∈ V.region.feet, |σ φ| = 1)
    (h : ∀ φ ∈ V.region.feet, V.region.IsRadialAt g φ c (σ φ)) (i : Fin n) (s : ℝ) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 s ×ˢ 𝓝[>] 0, ∀ φ ∈ V.region.feet, ∀ e k, ContDiffAt ℝ ∞ k (p.1, 0) →
      (∀ᶠ q in 𝓝 (p.1, 0), φ e (k q) ∈ V.region.trace {g i q}) →
      |‖k (p.1, 0)‖ - cutRadius (fun _ => c) φ e| < p.2 →
      Region.IsLeg (σ φ) (k (p.1, 0)) (fderiv ℝ k (p.1, 0) (1, 0))
        (fderiv ℝ k (p.1, 0) (0, 1)) := by
  have hs : Tendsto (fun s : ℝ => (s, (0 : ℝ))) (𝓝 s) (𝓝 (s, 0)) :=
    (continuous_id.prodMk continuous_const).continuousAt
  by_cases hx : g i (s, 0) ∈ V.region.pages {c}
  · obtain ⟨φ₀, hφ₀, v₀, hv₀, hv₀g⟩ := exists_mem_trace hc hx
    obtain ⟨a, ρ, ha, hρ, hρ0, rfl, hρg⟩ := h φ₀ hφ₀ i s v₀ hv₀ hv₀g
    have hsh : ρ (s, 0) • !₂[a, 0, σ φ₀] ∈ shell := by
      rw [shell, mem_ofPred_eq, hv₀]
      exact hc
    have h1 : ∀ᶠ q in 𝓝 (s, (0 : ℝ)), ContDiffAt ℝ 1 ρ q ∧ 0 < ρ q ∧
        ρ q • !₂[a, 0, σ φ₀] ∈ shell :=
      ((hρ.of_le (by simp)).eventually (by simp)).and
        ((hρ.continuousAt.eventually (isOpen_Ioi.mem_nhds hρ0)).and
          ((hρ.continuousAt.smul continuousAt_const).eventually (isOpen_shell.mem_nhds hsh)))
    filter_upwards [prod_mem_prod (hs.eventually (h1.and hρg.eventually_nhds))
      (eventually_radius_mem hc (isOpen_Ioo.mem_nhds hc))]
      with p ⟨⟨⟨h1, h2, h3⟩, h4⟩, h5⟩ φ hφ e k hk hkg hp
    have h6 : k (p.1, 0) ∈ shell := by
      have := h5 φ e _ hp
      cases e
      · exact this
      · rw [← invert_invert (k (p.1, 0))]
        refine invert_mem_shell ?_
        rw [shell, mem_ofPred_eq, norm_invert]
        exact this
    obtain ⟨rfl, κ, hκ, hκ0, hkκ⟩ := Region.exists_cone hφ₀ hφ (h1.differentiableAt (by simp)) h2
      h3 h4 hk.continuousAt h6 hkg
    exact isLeg_of_cone (by rwa [hσ _ hφ₀]) hκ hκ0 hkκ
  · obtain ⟨η, hη, h1, h2, hη'⟩ := Region.exists_notMem_pages hc hx
    have h3 : ∀ᶠ q in 𝓝 (s, (0 : ℝ)), g i q ∉ V.region.pages (Icc (c - η) (c + η)) :=
      (hg.1 i).continuous.continuousAt.eventually
        ((Region.isClosed_pages h1 h2).isOpen_compl.mem_nhds hη')
    filter_upwards [prod_mem_prod (hs.eventually h3) (eventually_radius_mem hc (Icc_mem_nhds
      (sub_lt_self c hη) (lt_add_of_pos_right c hη)))] with p ⟨h3, h4⟩ φ hφ e k hk hkg hp
    exact (h3 (Region.mem_pages_of_mem_trace hφ (h4 φ e _ hp) hkg.self_of_nhds)).elim

/-- The points of the cores near the spheres of the cut are legs. -/
theorem exists_isLeg (hg : IsBandGerm (𝓡 3) g) (hc : c ∈ Ioo (1 / 2 : ℝ) 2)
    (hσ : ∀ φ ∈ V.region.feet, |σ φ| = 1)
    (h : ∀ φ ∈ V.region.feet, V.region.IsRadialAt g φ c (σ φ)) :
    ∃ δ > 0, ∀ φ ∈ V.region.feet, ∀ e v τ ν, |‖v‖ - cutRadius (fun _ => c) φ e| < δ →
      V.region.IsFrame (φ e) g v τ ν → Region.IsLeg (σ φ) v τ ν := by
  have key : ∀ i, ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ s ∈ Icc (0 : ℝ) 1, ∀ φ ∈ V.region.feet, ∀ e k,
      ContDiffAt ℝ ∞ k (s, 0) → (∀ᶠ q in 𝓝 (s, 0), φ e (k q) ∈ V.region.trace {g i q}) →
      |‖k (s, 0)‖ - cutRadius (fun _ => c) φ e| < δ →
      Region.IsLeg (σ φ) (k (s, 0)) (fderiv ℝ k (s, 0) (1, 0)) (fderiv ℝ k (s, 0) (0, 1)) :=
    fun i => by
      obtain ⟨A, hA, B, hB, hAB⟩ := mem_prod_iff.1 <| isCompact_Icc.mem_nhdsSet_prod_of_forall
        fun s (_ : s ∈ Icc (0 : ℝ) 1) => eventually_isLeg hg hc hσ h i s
      filter_upwards [hB] with δ hδ s hs
      exact hAB (mk_mem_prod (subset_of_mem_nhdsSet hA hs) hδ)
  obtain ⟨δ, h1, h2⟩ := ((eventually_all.2 key).and self_mem_nhdsWithin).exists
  refine ⟨δ, h2, fun φ hφ e v τ ν hv hf => ?_⟩
  obtain ⟨i, s, hs, k, hk, hkg, rfl, rfl, rfl⟩ := hf.exists_mem_Icc hg.2.1
  exact h1 i s hs φ hφ e k hk hkg hv

/-- **Radial bands are straight.** -/
theorem isStraight_of_isRadialAt (hg : IsBandGerm (𝓡 3) g) (hc : c ∈ Ioo (1 / 2 : ℝ) 2)
    (hσ : ∀ φ ∈ V.region.feet, |σ φ| = 1)
    (h : ∀ φ ∈ V.region.feet, V.region.IsRadialAt g φ c (σ φ)) :
    V.IsStraight (cutRadius fun _ => c) g :=
  ⟨hg, isCut_cutRadius fun _ _ => hc, by
    obtain ⟨δ, hδ, h⟩ := exists_isLeg hg hc hσ h
    exact ⟨δ, hδ, fun φ hφ e v τ ν hv hf => (h φ hφ e v τ ν hv hf).2⟩⟩

/-- Radial bands have no legs in the other half. -/
theorem legs_eq_empty (hg : IsBandGerm (𝓡 3) g) (hc : c ∈ Ioo (1 / 2 : ℝ) 2)
    (hσ : ∀ φ ∈ V.region.feet, |σ φ| = 1)
    (h : ∀ φ ∈ V.region.feet, V.region.IsRadialAt g φ c (σ φ)) {φ : AttachingMap}
    (hφ : φ ∈ V.region.feet) (e : Bool) {top : Bool} (ht : σ φ = -RibbonGraphB.outward top) :
    V.legs (cutRadius fun _ => c) g φ e top = ∅ := by
  obtain ⟨δ, hδ, h⟩ := exists_isLeg hg hc hσ h
  refine eq_empty_of_forall_notMem ?_
  rintro v ⟨hv, hv', τ, ν, hf⟩
  have h1 := (h φ hφ e v τ ν (by rwa [hv, sub_self, abs_zero]) hf).1
  rw [ht, neg_mul] at h1
  linarith

end OneHandlebody

end FurtherNotions.RelativeHandlebody

end
