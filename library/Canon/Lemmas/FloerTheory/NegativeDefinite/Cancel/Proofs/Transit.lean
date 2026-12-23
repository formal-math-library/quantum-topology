/-
The time in which a germ of orbits reaches a linear chart.
-/
import Canon.Lemmas.FloerTheory.NegativeDefinite.Cancel.Proofs.LongChart
import Canon.Lemmas.HandleCalculus.Proofs.Morse.GeneralPosition.Basic

/-!
# The time of transit

A family of orbits which passes a section of a linear chart, given by a constant value of a
coordinate, does so at a time depending smoothly on the parameter.  No orbit of a pseudo-gradient
returns, so for small parameters there is no other time.

## Main results

* `FloerTheory.NegativeDefinite.exists_transit`: the time.
-/

noncomputable section

open Set Filter Real Canon
open scoped Manifold ContDiff Topology

namespace FloerTheory.NegativeDefinite

/-- If the orbit of `P z` passes the point of coordinates `Q z` for all small `z`, and the
coordinate `l₀` of all these is `r₀ ≠ 0`, it does so after the time `T₀ + δ z` with `δ` smooth and
`δ 0 = 0`. -/
theorem exists_transit {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] [T2Space M] {f : M → ℝ}
    {X : M → EuclideanSpace ℝ (Fin n)} {φ : ℝ → M → M} {q : M} {i : ℕ}
    {χ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))} {r : ℝ}
    (hc : IsLinearChart X q i χ) (hX : IsPseudoGradient f X) (hF : IsFlowOf φ X)
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) (hr : coordBox r ⊆ χ.target)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {P : E → M}
    {Q : E → EuclideanSpace ℝ (Fin n)} (hP : ∀ᶠ z in 𝓝 0, ContMDiffAt 𝓘(ℝ, E) (𝓡 n) ∞ P z)
    (hQ : Continuous Q) (hQ0 : Q 0 ∈ openBox r) {l₀ : Fin n} {r₀ : ℝ} (hr₀ : r₀ ≠ 0)
    (hl₀ : morseSign i l₀ = -1) (hQl : ∀ z, Q z l₀ = r₀)
    (hmatch : ∀ᶠ z in 𝓝 0, ∃ t, φ t (P z) = χ.symm (Q z)) :
    ∃ (T₀ : ℝ) (δ : E → ℝ), δ 0 = 0 ∧ ∀ᶠ z in 𝓝 0,
      ContDiffAt ℝ ∞ δ z ∧ φ (T₀ + δ z) (P z) = χ.symm (Q z) := by
  obtain ⟨T₀, hT₀⟩ := hmatch.self_of_nhds
  have hQt : Q 0 ∈ χ.target := hr (openBox_subset hQ0)
  set y₀ := χ.symm (Q 0)
  set y : E → M := fun z => φ T₀ (P z)
  set a : E → ℝ := fun z => χ (y z) l₀
  have hy : ∀ᶠ z in 𝓝 0, ContMDiffAt 𝓘(ℝ, E) (𝓡 n) ∞ y z :=
    hP.mono fun z hz => (hF.contMDiff_time T₀ _).comp z hz
  have hy0 : y 0 = y₀ := hT₀
  have hys : ∀ᶠ z in 𝓝 0, y z ∈ χ.source :=
    hy.self_of_nhds.continuousAt.eventually_mem (χ.open_source.mem_nhds
      (hy0 ▸ χ.map_target hQt))
  have hcoord : ContinuousAt (fun z => χ (y z)) 0 :=
    (χ.continuousAt (hy0 ▸ χ.map_target hQt)).comp hy.self_of_nhds.continuousAt
  have hw0 : χ (y 0) = Q 0 := by rw [hy0, χ.right_inv hQt]
  have ha0 : a 0 = r₀ := by simp only [a, hw0, hQl]
  set δ : E → ℝ := fun z => Real.log (a z / r₀)
  have hδ0 : δ 0 = 0 := by simp [δ, ha0, hr₀]
  have hac : ContinuousAt a 0 := by
    have h : Continuous fun w : EuclideanSpace ℝ (Fin n) => w l₀ := by fun_prop
    exact h.continuousAt.comp hcoord
  have hpos : ∀ᶠ z in 𝓝 0, 0 < a z / r₀ :=
    (hac.div_const r₀).eventually (eventually_gt_nhds (by simp [ha0, hr₀]))
  have hδc : ContinuousAt δ 0 := (hac.div_const r₀).log (by simp [ha0, hr₀])
  -- a short time keeps the points near the crossing in the cube
  have hflow : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin n) => linFlow i p.1 p.2 :=
    (contDiff_linFlow (i := i)).continuous
  obtain ⟨ε, hε, hbox⟩ : ∃ ε > 0, ∀ᶠ w in 𝓝 (Q 0), ∀ s, |s| ≤ ε → linFlow i s w ∈ openBox r := by
    have h := hflow.continuousAt.eventually_mem (x := ((0 : ℝ), Q 0))
      (isOpen_openBox.mem_nhds (show linFlow i 0 (Q 0) ∈ openBox r by simpa using hQ0))
    rw [nhds_prod_eq, eventually_prod_iff] at h
    obtain ⟨pa, hpa, pb, hpb, h⟩ := h
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hpa
    exact ⟨ε / 2, half_pos hε, hpb.mono fun w hw s hs =>
      h (hball (by simpa [Real.dist_eq] using hs.trans_lt (half_lt_self hε))) hw⟩
  -- on the chart the time is found
  have hnc : ¬ IsCriticalPoint (𝓡 n) f y₀ := fun h => hr₀ <| by
    have h1 := (hc.eq_zero_iff (χ.map_target hQt)).1 (hX.eq_zero _ h)
    rw [← hQl 0, ← χ.right_inv hQt, h1, hc.map_center]
    rfl
  have hmono := hX.strictMono_height hF hf hnc
  have hsymm : ContinuousAt (fun z => χ.symm (Q z)) 0 :=
    (χ.continuousAt_symm hQt).comp hQ.continuousAt
  set x : E → M := fun z => φ (δ z) (y z)
  have hxc : ContinuousAt x 0 :=
    hF.continuous.continuousAt.comp (hδc.prodMk hy.self_of_nhds.continuousAt)
  have hx0 : x 0 = y₀ := by simp only [x, hδ0, hF.map_zero, hy0]
  have hlate : ∀ᶠ z in 𝓝 0, f (χ.symm (Q z)) < f (φ ε (x z)) ∧
      f (φ (-ε) (x z)) < f (χ.symm (Q z)) := by
    have h1 : ∀ s, ContinuousAt (fun z => f (φ s (x z))) 0 := fun s =>
      (hf.continuous.comp (hF.contMDiff_time s).continuous).continuousAt.comp hxc
    have h2 : ContinuousAt (fun z => f (χ.symm (Q z))) 0 := hf.continuous.continuousAt.comp hsymm
    have e : ∀ s, f (φ s (x 0)) = (fun t => f (φ t y₀)) s := fun s => by simp only [hx0]
    have e0 : f (χ.symm (Q 0)) = (fun t => f (φ t y₀)) 0 := by simp only [hF.map_zero, y₀]
    refine (h2.eventually_lt (h1 ε) ?_).and ((h1 (-ε)).eventually_lt h2 ?_)
    · rw [e, e0]; exact hmono hε
    · rw [e, e0]; exact hmono (neg_lt_zero.2 hε)
  have hbox1 : ∀ᶠ z in 𝓝 0, ∀ s, |s| ≤ ε → linFlow i s (χ (y z)) ∈ openBox r :=
    (hw0 ▸ hcoord.tendsto).eventually hbox
  have hw1 : ∀ᶠ z in 𝓝 0, ∀ s, |s| ≤ ε → linFlow i s (linFlow i (δ z) (χ (y z))) ∈ openBox r :=
    Tendsto.eventually (by
      have h : ContinuousAt (fun z => linFlow i (δ z) (χ (y z))) 0 :=
        hflow.continuousAt.comp (hδc.prodMk hcoord)
      simpa [hδ0, hw0] using h.tendsto) hbox
  have hδε : ∀ᶠ z in 𝓝 0, |δ z| ≤ ε :=
    (hδc.abs.eventually (eventually_lt_nhds (by simpa [hδ0] using hε))).mono fun z hz => hz.le
  refine ⟨T₀, δ, hδ0, ?_⟩
  filter_upwards [hys, hpos, hlate, hbox1, hw1, hδε, hmatch, hy,
    hQ.continuousAt.eventually_mem (χ.open_target.mem_nhds hQt)] with z hs ha hl hb1 hb2 hd ht hz hzt
  refine ⟨?_, ?_⟩
  · have hproj : ContDiff ℝ ∞ fun w : EuclideanSpace ℝ (Fin n) => w l₀ := contDiff_euclidean.1
      contDiff_id l₀
    have h1 : ContDiffAt ℝ ∞ a z := contMDiffAt_iff_contDiffAt.1
      ((hproj.contMDiff _).comp z ((contMDiffAt_of_mem_maximalAtlas hc.mem_atlas hs).comp z hz))
    exact (h1.div_const r₀).log ha.ne'
  have h0 : χ (y z) ∈ openBox r := by simpa using hb1 0 (by simpa using hε.le)
  have hxz : x z = χ.symm (linFlow i (δ z) (χ (y z))) :=
    hc.flow_eq hF hX.contMDiff_field hr hs (openBox_subset h0) (openBox_subset (hb1 _ hd))
  obtain ⟨t, ht⟩ := ht
  set Δ := t - T₀ - δ z with hΔ
  have hxQ : φ Δ (x z) = χ.symm (Q z) := by
    rw [← ht]
    simp only [x, y, ← hF.map_add, hΔ]
    congr 1
    ring
  have hm := hX.monotone_height hF hf (x z)
  have hΔε : |Δ| ≤ ε := by
    rw [abs_le]
    constructor
    · by_contra hlt
      have := hm (not_le.1 hlt).le
      simp only [hxQ] at this
      linarith [hl.2]
    · by_contra hlt
      have := hm (not_le.1 hlt).le
      simp only [hxQ] at this
      linarith [hl.1]
  have hlin := hc.flow_symm hF hX.contMDiff_field hr (y := linFlow i (δ z) (χ (y z)))
    (openBox_subset (hb1 _ hd)) (openBox_subset (hb2 _ hΔε))
  rw [← hxz, hxQ] at hlin
  have hQz : Q z = linFlow i Δ (linFlow i (δ z) (χ (y z))) :=
    χ.symm.injOn hzt (hr (openBox_subset (hb2 _ hΔε))) hlin
  have hΔ0 : Δ = 0 := by
    have h := congrArg (fun w : EuclideanSpace ℝ (Fin n) => w l₀) hQz
    simp only [linFlow_apply, hQl, hl₀, neg_one_mul, Real.exp_neg] at h
    rw [show δ z = Real.log (a z / r₀) from rfl, Real.exp_log ha] at h
    have ha' : a z ≠ 0 := fun e => by simp [e] at ha
    have h' : (a z / r₀)⁻¹ * a z = r₀ := by field_simp
    rw [show χ (y z) l₀ = a z from rfl, h'] at h
    have : Real.exp Δ = 1 := by
      field_simp [hr₀] at h
      linarith
    simpa using congrArg Real.log this
  rw [← hxQ, hΔ0, hF.map_zero]
  simp only [x, y, ← hF.map_add]
  rw [add_comm]

end FloerTheory.NegativeDefinite
