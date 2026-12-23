/-
Windows in thin strips about arcs near the curves of a page.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Diagram.BookDiagram
import Canon.Lemmas.FurtherProofs.ContactClass.Straight.CrossWindow
import Canon.Lemmas.FurtherProofs.ContactClass.Straight.PageRoom

/-!
# Windows for thin strips

On a page the upper curves are replaced by the middles of strips about arcs that only differ from
them near their ends, and the lower curves by arcs that climb through these strips.  There are
arbitrarily narrow windows about the middles of the strips in which the old curves are the axes.

## Main definitions

* `FurtherProofs.ContactClass.IsNearArcs`: strips about arcs near the upper curves of a page.

## Main results

* `FurtherProofs.ContactClass.exists_climbInverse`: the climbing arc as a graph over the height.
* `FurtherProofs.ContactClass.IsNearArcs.exists_window`: the windows.
-/

open Set Function Filter Metric FloerAnalysis FloerAnalysis.Contact HeegaardFloer
  HeegaardFloer.CurveFamily
open Complex (I)
open scoped Topology Manifold ContDiff Real

noncomputable section

namespace FurtherProofs.ContactClass

/-- **The climbing arc is a graph over the height**, near its middle. -/
theorem exists_climbInverse {ε : ℝ} (hε : 0 < ε) : ∃ (m : ℝ → ℝ) (u₀ : ℝ), 0 < u₀ ∧
    ∀ u : ℝ, |u| ≤ u₀ → ContDiffAt ℝ 1 m u ∧ |m u - 1 / 2| < ε ∧ m u ∈ Icc (0 : ℝ) 1 ∧
      ∀ s ∈ Icc (0 : ℝ) 1, climb s = u ↔ s = m u := by
  have hπ := Real.pi_pos
  set f : ℝ → ℝ := fun u => Real.tan (π / 2 * u) with hf
  have hfd : ∀ᶠ u in 𝓝 (0 : ℝ), ContDiffAt ℝ 1 f u := by
    have h1 : ∀ᶠ u in 𝓝 (0 : ℝ), Real.cos (π / 2 * u) ≠ 0 :=
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousAt.eventually_ne
        (by simp)
    filter_upwards [h1] with u hu
    exact (Real.contDiffAt_tan.2 hu).comp u (contDiffAt_const.mul contDiffAt_id)
  have hf0 : f 0 = 0 := by simp [hf]
  have hc : ContinuousAt f 0 := hfd.self_of_nhds.continuousAt
  have hcr : Continuous crossTime := by
    unfold crossTime
    exact continuous_const.add ((Real.continuous_arcsin.comp (by fun_prop)).div_const _)
  have h1 : ∀ᶠ u in 𝓝 (0 : ℝ), |f u| < 1 / 4 :=
    (continuous_abs.continuousAt.comp hc).eventually_lt continuousAt_const (by simp [hf0])
  have h2 : ∀ᶠ u in 𝓝 (0 : ℝ), |crossTime (f u) - 1 / 2| < min ε (1 / 2) := by
    refine ContinuousAt.eventually_lt (g := fun _ => min ε (1 / 2)) ?_ continuousAt_const ?_
    · exact continuous_abs.continuousAt.comp ((hcr.continuousAt.comp hc).sub continuousAt_const)
    · simpa [hf0, crossTime] using hε
  have h3 : ∀ᶠ u in 𝓝 (0 : ℝ), |u| < 1 :=
    continuous_abs.continuousAt.eventually_lt continuousAt_const (by simp)
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.1 (hfd.and (h1.and (h2.and h3)))
  refine ⟨fun u => crossTime (f u), r / 2, by positivity, fun u hu => ?_⟩
  obtain ⟨hd, hu1, hu2, hu3⟩ := h (y := u) (by
    rw [Real.dist_0_eq_abs]
    exact hu.trans_lt (half_lt_self hr))
  obtain ⟨h4, h5⟩ := abs_lt.1 (hu2.trans_le (min_le_right _ _))
  have hmem : crossTime (f u) ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hclimb : climb (crossTime (f u)) = u := by
    rw [climb_crossTime hu1, stripHeight, hf]
    obtain ⟨h6, h7⟩ := abs_lt.1 hu3
    rw [Real.arctan_tan (by nlinarith) (mul_lt_of_lt_one_right (div_pos hπ zero_lt_two) h7)]
    field_simp
  refine ⟨?_, hu2.trans_le (min_le_left _ _), hmem, fun s hs => ⟨fun he => ?_, fun he => ?_⟩⟩
  · obtain ⟨h6, h7⟩ := abs_lt.1 hu1
    have h8 : ContDiffAt ℝ 1 (fun u => Real.arcsin (2 * f u)) u :=
      (Real.contDiffAt_arcsin (by linarith) (by linarith)).comp u (contDiffAt_const.mul hd)
    exact contDiffAt_const.add (h8.div_const π)
  · exact strictMonoOn_climb.injOn hs hmem (he.trans hclimb.symm)
  · rw [he, hclimb]

/-- Path connected sets that all meet one of them have a path connected union. -/
theorem isPathConnected_union_iUnion {X ι : Type*} [TopologicalSpace X] {Z : Set X} {Γ : ι → Set X}
    (hZ : IsPathConnected Z) (hΓ : ∀ i, IsPathConnected (Γ i)) (h : ∀ i, (Z ∩ Γ i).Nonempty) :
    IsPathConnected (Z ∪ ⋃ i, Γ i) := by
  obtain ⟨x, hx, hxZ⟩ := hZ
  refine ⟨x, Or.inl hx, fun {y} hy => ?_⟩
  rcases hy with hy | hy
  · exact (hxZ hy).mono subset_union_left
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hy
    obtain ⟨p, hp, hpΓ⟩ := h i
    exact ((hxZ hp).mono subset_union_left).trans (((hΓ i).joinedIn p hpΓ y hi).mono
      ((subset_iUnion Γ i).trans subset_union_right))

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}

/-- The strips `E` lie about arcs that are the upper curves `b` near the middles of the strips `G`
of a page, and differ from them only in the boxes at the ends of those strips. -/
structure IsNearArcs (b : Fin d → Circle → S) (G E : Fin d → ℂ → S) : Prop where
  continuousOn : ∀ i, ContinuousOn (E i) closedStrip
  injOn : ∀ i, InjOn (E i) closedStrip
  disjoint : Pairwise fun i j => Disjoint (E i '' closedStrip) (E j '' closedStrip)
  contMDiffAt : ∀ i, ∀ᶠ w in 𝓝 ((1 / 2 : ℝ) : ℂ), ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (E i) w
  injective_mfderiv : ∀ i, Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (E i) ((1 / 2 : ℝ) : ℂ))
  hasLocalDegree : ∀ i, HasLocalDegree (E i) ((1 / 2 : ℝ) : ℂ) 1
  apply_half : ∀ i, E i ((1 / 2 : ℝ) : ℂ) = G i (1 / 2)
  exists_angle : ∀ i, ∃ θ : ℝ → ℝ, DifferentiableAt ℝ θ (1 / 2) ∧
    ∀ᶠ s : ℝ in 𝓝 (1 / 2), E i s = b i (Circle.exp (θ s))
  eventually_mem : ∀ i, ∀ᶠ x in 𝓝 (G i (1 / 2)), x ∈ ⋃ k, range (b k) → x ∈ E i '' midLine
  midLine_subset : ∀ i, E i '' midLine ⊆ range (b i) ∪ G i '' endBox

variable {a b : Fin d → Circle → S} {z : S} {Q : Set S} {G E : Fin d → ℂ → S}

/-- **Windows at the middles of the strips.**  The lower curves are graphs `s = 1 / 2 + σ v` in the
strips `E`, and thin boxes along them are windows in which the curves are the axes. -/
theorem IsNearArcs.exists_window (hE : IsNearArcs b G E)
    (hP : IsPage (range ∘ a) (range ∘ b) z univ Q G) (ha : IsCurveFamily a)
    (has : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => a k (Circle.exp θ))
    (hbs : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => b k (Circle.exp θ)) (hab : Crosses a b)
    (i : Fin d) :
    ∃ (σ : ℝ → ℝ) (K κ₀ : ℝ), 0 < K ∧ K ≤ 1 / 4 ∧ 0 < κ₀ ∧ κ₀ ≤ 1 / 2 ∧
      (∀ v, |v| < κ₀ → ContDiffAt ℝ 1 σ v ∧ |σ v| < K / 8) ∧
      ∀ κ ∈ Ioc 0 κ₀, ∃ Ψ : OpenPartialHomeomorph S ℂ, IsWindow Ψ ∧ BP.IsDisc Ψ.symm (ball 0 1) ∧
        (∀ w ∈ ball (0 : ℂ) 1, Ψ.symm w = E i ⟨1 / 2 + σ (κ * w.re) - K * w.im, κ * w.re⟩) ∧
        Ψ.source ⊆ G i '' {w ∈ openStrip | w.re ∈ Ioo (1 / 4 : ℝ) (3 / 4)} ∧
        (∀ w ∈ ball (0 : ℂ) 1, (Ψ.symm w ∈ ⋃ k, range (a k) ↔ w.im = 0) ∧
          (Ψ.symm w ∈ ⋃ k, range (b k) ↔ w.re = 0)) ∧
        corner Ψ 1 ∈ pageRoom (range ∘ a) (range ∘ b) z Q G ∧
        corner Ψ (-1) ∈ pageRoom (range ∘ a) (range ∘ b) z Q G := by
  set U : Set ℂ := {w ∈ openStrip | w.re ∈ Ioo (1 / 4 : ℝ) (3 / 4)} with hU
  have hhalf : ((1 / 2 : ℝ) : ℂ) = 1 / 2 := by push_cast; rfl
  have hmid : (1 / 2 : ℂ) ∈ U := ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩
  have hmidc := openStrip_subset_closedStrip hmid.1
  have hUo : IsOpen U := isOpen_openStrip.inter (isOpen_Ioo.preimage Complex.continuous_re)
  have hUs : U ⊆ closedStrip := fun w hw => openStrip_subset_closedStrip hw.1
  obtain ⟨θ, hθ, hθb⟩ := hE.exists_angle i
  obtain ⟨⟨t, ht⟩, -⟩ := (hP.lower i (mem_univ i)).ge
    ⟨⟨1 / 2, ⟨hmidc, by norm_num⟩, rfl⟩, (hP.mem_iff i (mem_univ i) _ hmidc).2 hmid.1.1⟩
  have ht' : a i t = E i ((1 / 2 : ℝ) : ℂ) := ht.trans (hE.apply_half i).symm
  obtain ⟨σ, r, hr, hσ0, hσ, hM, hC⟩ := exists_crossWindow ha has (hE.contMDiffAt i)
    (hE.injective_mfderiv i) (hE.hasLocalDegree i) ht' (hbs i) hθ hθb
    (hab i i t _ (ht'.trans hθb.self_of_nhds))
  -- what holds near the middle
  have hEc : ContinuousAt (E i) ((1 / 2 : ℝ) : ℂ) := (hE.contMDiffAt i).self_of_nhds.continuousAt
  have hN : ∀ᶠ w in 𝓝 ((1 / 2 : ℝ) : ℂ), E i w ∈ G i '' U ∧
      (E i w ∈ ⋃ k, range (b k) ↔ w.im = 0) := by
    have h1 : ∀ᶠ w in 𝓝 ((1 / 2 : ℝ) : ℂ), E i w ∈ G i '' U := hEc.eventually_mem (by
      rw [hE.apply_half i]
      exact (isOpen_image_plane hUo ((hP.continuousOn i (mem_univ i)).mono hUs)
        ((hP.injOn i (mem_univ i)).mono hUs)).mem_nhds ⟨_, hmid, rfl⟩)
    have h2 : ∀ᶠ w in 𝓝 ((1 / 2 : ℝ) : ℂ), E i w ∈ ⋃ k, range (b k) → E i w ∈ E i '' midLine :=
      hEc.eventually (by
        rw [hE.apply_half i]
        exact hE.eventually_mem i)
    have h3 : ∀ᶠ w : ℂ in 𝓝 ((1 / 2 : ℝ) : ℂ), E i (w.re : ℂ) = b i (Circle.exp (θ w.re)) :=
      (Complex.continuous_re.continuousAt (x := ((1 / 2 : ℝ) : ℂ))).eventually (by
        rwa [Complex.ofReal_re])
    have h4 : ∀ᶠ w : ℂ in 𝓝 ((1 / 2 : ℝ) : ℂ), w ∈ openStrip :=
      isOpen_openStrip.eventually_mem (hhalf ▸ hmid.1)
    filter_upwards [h1, h2, h3, h4] with w hw1 hw2 hw3 hw4
    refine ⟨hw1, fun hb => ?_, fun h0 => ?_⟩
    · obtain ⟨v, hv, hvw⟩ := hw2 hb
      exact hE.injOn i hv.1 (openStrip_subset_closedStrip hw4) hvw ▸ hv.2
    · rw [show w = (w.re : ℂ) from Complex.ext rfl (by simp [h0]), hw3]
      exact mem_iUnion.2 ⟨i, mem_range_self _⟩
  obtain ⟨ρ₀, hρ₀, hball⟩ := Metric.eventually_nhds_iff.1 hN
  set ρ := min (ρ₀ / 3) (min r (1 / 4)) with hρdef
  have hρ : 0 < ρ := by positivity
  have hρ1 : ρ ≤ ρ₀ / 3 := min_le_left _ _
  have hρ2 : ρ ≤ r := (min_le_right _ _).trans (min_le_left _ _)
  have hρ3 : ρ ≤ 1 / 4 := (min_le_right _ _).trans (min_le_right _ _)
  have hbox : ∀ x y : ℝ, |x| ≤ ρ → |y| ≤ ρ → E i (((1 / 2 : ℝ) : ℂ) + y + x * I) ∈ G i '' U ∧
      (E i (((1 / 2 : ℝ) : ℂ) + y + x * I) ∈ ⋃ k, range (b k) ↔ x = 0) := fun x y hx hy => by
    have h1 := hball (y := ((1 / 2 : ℝ) : ℂ) + y + x * I) (by
      rw [dist_eq_norm, add_assoc, add_sub_cancel_left]
      refine (norm_add_le _ _).trans_lt ?_
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs]
      linarith)
    simpa using h1
  -- the graph is flat near the middle
  have hσd : ∀ v, |v| < r → ContDiffAt ℝ 1 σ v := fun v hv =>
    (hσ.contDiffAt (Icc_mem_nhds (abs_lt.1 hv).1 (abs_lt.1 hv).2)).of_le (by simp)
  obtain ⟨κ₁, hκ₁, hκσ⟩ := Metric.eventually_nhds_iff.1
    ((continuous_abs.continuousAt.comp (hσd 0 (by simpa using hr)).continuousAt).eventually_lt
      continuousAt_const (show |σ 0| < ρ / 2 / 8 by rw [hσ0, abs_zero]; positivity))
  refine ⟨σ, ρ / 2, min κ₁ ρ, by positivity, (div_le_iff₀ zero_lt_two).2 (hρ3.trans (by norm_num)),
      by positivity,
    (min_le_right _ _).trans (hρ3.trans (by norm_num)), fun v hv => ⟨hσd v (hv.trans_le
      ((min_le_right _ _).trans hρ2)), hκσ (by
        rw [Real.dist_0_eq_abs]; exact hv.trans_le (min_le_left _ _))⟩, fun κ hκ => ?_⟩
  obtain ⟨Ψ, hst, hwin, hdisc, hsymm⟩ := hC κ
    ⟨hκ.1, hκ.2.trans ((min_le_right _ _).trans hρ2)⟩ (ρ / 2) ⟨by positivity, by linarith⟩
  have hxy : ∀ w ∈ ball (0 : ℂ) 1, |κ * w.re| ≤ ρ ∧ |σ (κ * w.re) - ρ / 2 * w.im| ≤ ρ := by
    intro w hw
    rw [mem_ball_zero_iff] at hw
    have h1 : |κ * w.re| < κ := by
      rw [abs_mul, abs_of_pos hκ.1]
      exact mul_lt_of_lt_one_right hκ.1 ((Complex.abs_re_le_norm w).trans_lt hw)
    have h2 : |σ (κ * w.re)| < ρ / 2 / 8 := hκσ (by
      rw [Real.dist_0_eq_abs]; exact h1.trans_le (hκ.2.trans (min_le_left _ _)))
    refine ⟨h1.le.trans (hκ.2.trans (min_le_right _ _)), (abs_sub _ _).trans ?_⟩
    have h3 : |ρ / 2 * w.im| ≤ ρ / 2 := by
      rw [abs_mul, abs_of_pos (by positivity)]
      exact mul_le_of_le_one_right (by positivity) ((Complex.abs_im_le_norm w).trans hw.le)
    linarith
  have hpt : ∀ w ∈ ball (0 : ℂ) 1, Ψ.symm w = E i (((1 / 2 : ℝ) : ℂ) +
      ((σ (κ * w.re) - ρ / 2 * w.im : ℝ) : ℂ) + ((κ * w.re : ℝ) : ℂ) * I) := fun w hw => by
    rw [hsymm w hw]
    congr 1
    push_cast
    ring
  have hsrc : Ψ.source ⊆ G i '' U := fun x hx => by
    have hw : Ψ x ∈ ball (0 : ℂ) 1 := hwin.target_eq ▸ Ψ.map_source hx
    rw [← Ψ.left_inv hx, hpt _ hw]
    exact (hbox _ _ (hxy _ hw).1 (hxy _ hw).2).1
  have hax : ∀ w ∈ ball (0 : ℂ) 1, (Ψ.symm w ∈ ⋃ k, range (a k) ↔ w.im = 0) ∧
      (Ψ.symm w ∈ ⋃ k, range (b k) ↔ w.re = 0) := fun w hw => by
    rw [hpt w hw, (hbox _ _ (hxy _ hw).1 (hxy _ hw).2).2,
      hM _ _ ((hxy _ hw).1.trans hρ2) ((hxy _ hw).2.trans hρ2)]
    exact ⟨by simp [hρ.ne'], by simp [hκ.1.ne']⟩
  refine ⟨Ψ, hwin, hdisc, fun w hw => ?_, hsrc, hax, ?_⟩
  · rw [hpt w hw]
    congr 1
    apply Complex.ext <;> simp
    ring
  · refine hP.corner_mem_pageRoom i (n := 1) one_ne_zero (hE.apply_half i ▸ hst) (fun x hx => ?_)
      (hsrc.trans (hP.image_middle_subset i))
    have h1 := hax (Ψ x) (hwin.target_eq ▸ Ψ.map_source hx)
    rwa [Ψ.left_inv hx] at h1

end FurtherProofs.ContactClass
