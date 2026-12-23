/-
A line with a corner in the boundary of the half space.
-/
import Canon.Lemmas.FurtherTheory.NahmPole.KnotLines
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# A bent line in the boundary of the half space

The line `x¹ = |x⁰|, x² = y = 0` is closed and connected and has a corner at the origin. A
homeomorphism of the half space makes it the axis, but no smooth chart does so near the corner.
-/

set_option maxSynthPendingDepth 3

noncomputable section

namespace KapustinWitten.KnotCorner

open Set Filter HalfSpace KnotCircles KnotLines Asymptotics
open scoped Manifold ContDiff Topology

/-- The bent line `x¹ = |x⁰|, x² = y = 0`. -/
def corner : Set Half := {q | co q 1 = |co q 0| ∧ co q 2 = 0 ∧ co q 3 = 0}

/-- The point `(s, |s|, 0, 0)` of the bent line. -/
def cornerPoint (s : ℝ) : Half := pt ![s, |s|, 0, 0]

theorem co_cornerPoint (s : ℝ) : co (cornerPoint s) = ![s, |s|, 0, 0] := co_pt (by simp)

theorem cornerPoint_mem (s : ℝ) : cornerPoint s ∈ corner := by simp [corner, co_cornerPoint]

theorem corner_eq_range : corner = range cornerPoint := by
  refine ext fun q => ⟨fun hq => ⟨co q 0, ?_⟩, by rintro ⟨s, rfl⟩; exact cornerPoint_mem s⟩
  refine (congrArg (param chart) (funext fun μ => ?_)).trans (pt_co q)
  fin_cases μ
  exacts [rfl, hq.1.symm, hq.2.1.symm, hq.2.2.symm]

theorem isClosed_corner : IsClosed corner :=
  (isClosed_eq (continuous_co_apply 1) (continuous_co_apply 0).abs).inter
    ((isClosed_eq (continuous_co_apply 2) continuous_const).inter
      (isClosed_eq (continuous_co_apply 3) continuous_const))

theorem isConnected_corner : IsConnected corner :=
  corner_eq_range ▸ isConnected_range
    ((contMDiffOn_param chart_mem_maximalAtlas).continuousOn.comp_continuous
      (continuous_pi fun μ => by fin_cases μ <;> simp <;> fun_prop)
      fun s => mem_domain_chart.2 (by simp))

theorem corner_subset_boundary : corner ⊆ (𝓡∂ 4).boundary Half := fun _ hq => mem_boundary hq.2.2

/-! ### A homeomorphism that straightens the corner -/

/-- The map that adds `c |x⁰|` to `x¹`. -/
def fold (c : ℝ) (z : Coord) : Coord := ![z 0, z 1 + c * |z 0|, z 2, z 3]

theorem fold_fold (c : ℝ) (z : Coord) : fold (-c) (fold c z) = z := by
  funext μ; fin_cases μ <;> simp [fold]

theorem continuous_pt_fold (c : ℝ) : Continuous fun q : Half => pt (fold c (co q)) :=
  (contMDiffOn_param chart_mem_maximalAtlas).continuousOn.comp_continuous
    (continuous_pi fun μ => by
      have h := continuous_co_apply
      fin_cases μ
      exacts [h 0, (h 1).add (continuous_const.mul (h 0).abs), h 2, h 3])
    fun q => mem_domain_chart.2 (co_three_nonneg q)

theorem pt_fold_pt_fold (c : ℝ) (q : Half) : pt (fold (-c) (co (pt (fold c (co q))))) = q := by
  rw [co_pt (z := fold c (co q)) (co_three_nonneg q), fold_fold, pt_co]

/-- The homeomorphism of the half space that takes `|x⁰|` away from `x¹`. -/
def foldModel : Half ≃ₜ Half where
  toFun q := pt (fold (-1) (co q))
  invFun q := pt (fold 1 (co q))
  left_inv q := by simpa using pt_fold_pt_fold (-1) q
  right_inv q := pt_fold_pt_fold 1 q
  continuous_toFun := continuous_pt_fold (-1)
  continuous_invFun := continuous_pt_fold 1

/-- The homeomorphism makes the bent line the axis. -/
theorem isStraightAlong_foldModel :
    IsStraightAlong foldModel.toOpenPartialHomeomorph corner := fun q _ => by
  have h : coords foldModel.toOpenPartialHomeomorph q = fold (-1) (co q) :=
    co_pt (z := fold (-1) (co q)) (co_three_nonneg q)
  rw [h]
  simp [fold, corner, ← sub_eq_add_neg, sub_eq_zero]

/-! ### No smooth chart straightens it -/

/-- **No smooth chart makes the bent line an axis near its corner.** -/
theorem not_isStraightAlong_corner {φ : OpenPartialHomeomorph Half (EuclideanHalfSpace 4)}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ Half) (h0 : cornerPoint 0 ∈ φ.source) :
    ¬ IsStraightAlong φ corner := by
  intro hS
  set w := coords φ (cornerPoint 0) with hw
  have hwd : w ∈ domain φ := coords_mem_domain h0
  obtain ⟨a1, a2, a3⟩ := (hS _ h0).1 (cornerPoint_mem 0)
  rw [← hw] at a1 a2 a3
  set line : ℝ → Coord := fun s => w + s • (Pi.single 0 1 : Coord) with hline
  have hl : HasDerivAt line (Pi.single 0 1) 0 := by
    simpa [hline] using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single 0 1 : Coord)).const_add w
  have hlz : line 0 = w := by simp [hline]
  obtain ⟨U, hU, hUe⟩ := exists_isOpen_domain_eq φ
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ), line s ∈ domain φ := by
    filter_upwards [hl.continuousAt.preimage_mem_nhds
      (hU.mem_nhds (hlz ▸ (hUe ▸ hwd : w ∈ U ∩ _).1))] with s hs
    rw [hUe]
    exact ⟨hs, by simp [hline, a3]⟩
  -- the coordinate line runs in the bent line, so its velocity at the corner vanishes
  set f : ℝ → Coord := fun s => co (param φ (line s)) with hf
  have hf0 : f 0 = 0 := by
    rw [hf]
    simp only [hlz, hw, param_coords h0, co_cornerPoint]
    funext μ; fin_cases μ <;> simp
  have hcorner : ∀ᶠ s in 𝓝 (0 : ℝ), f s 1 = |f s 0| ∧ f s 2 = 0 ∧ f s 3 = 0 :=
    hev.mono fun s hs => (hS _ (param_mem_source hs)).2 (by
      rw [coords_param hs]; simp [hline, a1, a2, a3])
  have hdom : domain φ ∩ param φ ⁻¹' chart.source = domain φ :=
    inter_eq_left.2 fun w _ => mem_source_chart (param φ w)
  obtain ⟨D, hD⟩ : ∃ D, HasDerivAt f D 0 := by
    have hT := contDiffOn_coords_param hφ chart_mem_maximalAtlas
    rw [hdom] at hT
    have hd := ((hT w hwd).differentiableWithinAt (by simp)).hasFDerivWithinAt
    rw [← hlz] at hd
    exact ⟨_, hd.comp_hasDerivAt (0 : ℝ) hl hev⟩
  have hDμ := hasDerivAt_pi.1 hD
  have hD1 : D 1 = 0 := by
    refine IsLocalMin.hasDerivAt_eq_zero (f := fun s => f s 1) ?_ (hDμ 1)
    filter_upwards [hcorner] with s hs
    rw [hf0, hs.1]
    exact abs_nonneg _
  have hsmall : f =o[𝓝 0] fun s : ℝ => s := by
    refine isLittleO_pi.2 fun μ => ?_
    have h1 : (fun s => f s 1) =o[𝓝 0] fun s : ℝ => s := by
      have := (hasDerivAt_iff_isLittleO.1 (hDμ 1))
      simpa [hD1, hf0] using this
    have hz : ∀ ν : Fin 4, (∀ᶠ s in 𝓝 (0 : ℝ), |f s ν| ≤ |f s 1|) →
        (fun s => f s ν) =o[𝓝 0] fun s : ℝ => s := fun ν h =>
      (IsBigO.of_bound 1 (by simpa using h)).trans_isLittleO h1
    fin_cases μ
    · exact hz 0 (hcorner.mono fun s hs => by rw [hs.1, abs_abs])
    · exact h1
    · exact hz 2 (hcorner.mono fun s hs => by simp [hs.2.1])
    · exact hz 3 (hcorner.mono fun s hs => by simp [hs.2.2])
  -- but the coordinates of the chart are Lipschitz at the corner
  have h00 : param chart 0 = cornerPoint 0 :=
    congrArg (param chart) (funext fun μ => by fin_cases μ <;> simp)
  have h0d : (0 : Coord) ∈ domain chart ∩ param chart ⁻¹' φ.source :=
    ⟨mem_domain_chart.2 le_rfl, show param chart 0 ∈ φ.source from h00 ▸ h0⟩
  have hO := ((contDiffOn_coords_param chart_mem_maximalAtlas hφ 0 h0d).differentiableWithinAt
    (by simp)).hasFDerivWithinAt.isBigO_sub
  have hft : Tendsto f (𝓝 0) (𝓝[domain chart ∩ param chart ⁻¹' φ.source] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨hf0 ▸ hD.continuousAt, hev.mono fun s hs => ?_⟩
    refine ⟨mem_domain_chart.2 (co_three_nonneg _), ?_⟩
    show pt (co (param φ (line s))) ∈ φ.source
    rw [pt_co]
    exact param_mem_source hs
  have hlo := (hO.comp_tendsto hft).trans_isLittleO
    (show ((fun x : Coord => x - 0) ∘ f) =o[𝓝 0] fun s : ℝ => s from
      hsmall.congr_left fun s => (sub_zero (f s)).symm)
  have hid : (fun s : ℝ => s) =o[𝓝 0] fun s : ℝ => s := by
    refine (IsBigO.of_bound 1 (hev.mono fun s hs => ?_)).trans_isLittleO hlo
    have e : (coords φ ∘ param chart) (f s) - (coords φ ∘ param chart) 0 =
        s • (Pi.single 0 1 : Coord) := by
      show coords φ (pt (co (param φ (line s)))) - coords φ (param chart 0) = _
      rw [pt_co, coords_param hs, h00, ← hw]
      simp [hline]
    rw [Function.comp_apply, e, one_mul]
    simpa using norm_le_pi_norm (s • (Pi.single 0 1 : Coord)) 0
  have hne : ∀ᶠ s : ℝ in 𝓝[≠] 0, s ≠ 0 := eventually_mem_nhdsWithin
  exact isLittleO_irrefl hne.frequently (hid.mono nhdsWithin_le_nhds)

end KapustinWitten.KnotCorner

end
