/-
Flattening charts of a disc in the coordinates of the disc.
-/
import Canon.Lemmas.Knot.DiscShrink
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Lemmas.Topology.AlexanderTrick

/-!
# Flattening charts of a disc

Let `h` be a continuous injective map of the closed unit disc of `ℂ` into a space `M`, and let
`φ` be a chart of `M` with values in three-space that flattens the image of `h`: in the chart the
disc is a piece of the coordinate plane `y 0 = 0`, or, at a point of the boundary circle, a piece
of a closed half-plane in it with the circle on the edge.  Such a chart knows nothing of the
parametrisation `h`.  This file turns it into a chart `χ` with values in `ℝ × ℂ` in which `h`
itself is the inclusion `w ↦ (0, w)`, that is, into a chart flattening the disc in the sense of
`Knot.IsDiscChart`.

The last two coordinates of `φ ∘ h` are a continuous injective map `μ` of an open subset of the
plane into the plane; at a point of the boundary circle `μ` is first continued across the circle
with the help of the radial retraction.  Then `(t, w) ↦ (t, μ w)` is a continuous injective map
of an open subset of `ℝ × ℂ` into three-space, hence a homeomorphism onto an open set by the
invariance of domain, and `χ` is `φ` followed by its inverse.

## Main results

* `Knot.exists_isDiscChart_of_extension`: the construction of `χ` from `φ` and `μ`.
* `Knot.exists_isDiscChart_of_plane`: the flattening chart at an interior point of the disc.
* `Knot.exists_isDiscChart_of_edge`: the flattening chart at a point of the boundary circle.
-/

open Set Metric Topology

namespace Knot

variable {M : Type*} [TopologicalSpace M]

/-- The core of the flattening charts of a disc.  Let `φ` be a chart of `M` with values in
three-space, `B` an open subset of the plane round the point `z` of the closed unit disc, and `μ` a
continuous injective map of `B` into the plane such that the points `h w` of the disc with `w ∈ B`
lie in the domain of `φ` and have the coordinates `(0, μ w)`, while no other point of the disc in
the domain of `φ` has its last two coordinates in the image of `μ`.  Then there is a chart with
values in `ℝ × ℂ` that flattens the disc `h` over an open set round `z`. -/
theorem exists_isDiscChart_of_extension {h : ℂ → M}
    (φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))) {z : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) 1) {B : Set ℂ} (hB : IsOpen B) (hzB : z ∈ B) {μ : ℂ → ℝ × ℝ}
    (hμc : ContinuousOn μ B) (hμi : InjOn μ B)
    (hBφ : ∀ w ∈ B, w ∈ closedBall (0 : ℂ) 1 →
      h w ∈ φ.source ∧ φ (h w) 0 = 0 ∧ (φ (h w) 1, φ (h w) 2) = μ w)
    (huniq : ∀ w ∈ closedBall (0 : ℂ) 1, h w ∈ φ.source → ∀ w' ∈ B,
      (φ (h w) 1, φ (h w) 2) = μ w' → w = w') :
    ∃ χ N ε, z ∈ N ∧ IsDiscChart h χ N ε := by
  obtain ⟨hzs, hz0, hzμ⟩ := hBφ z hzB hz
  -- the map `(t, w) ↦ (t, μ w)` into three-space
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : ℝ × ℂ → EuclideanSpace ℝ (Fin 3),
      Ψ = fun p => !₂[p.1, (μ p.2).1, (μ p.2).2] := ⟨_, rfl⟩
  have hΨ0 : ∀ p, Ψ p 0 = p.1 := fun p => by simp [hΨ]
  have hΨ1 : ∀ p, Ψ p 1 = (μ p.2).1 := fun p => by simp [hΨ]
  have hΨ2 : ∀ p, Ψ p 2 = (μ p.2).2 := fun p => by simp [hΨ]
  have hΨdisc : ∀ w ∈ B, w ∈ closedBall (0 : ℂ) 1 → Ψ (0, w) = φ (h w) := by
    intro w hw hwD
    obtain ⟨-, h0, h12⟩ := hBφ w hw hwD
    ext i
    fin_cases i
    · simp [hΨ0, h0]
    · simp [hΨ1, ← h12]
    · simp [hΨ2, ← h12]
  have hΨc : ContinuousOn Ψ (univ ×ˢ B) := by
    rw [hΨ]
    refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun i => ?_)
    have hμ' : ContinuousOn (fun p : ℝ × ℂ => μ p.2) (univ ×ˢ B) :=
      hμc.comp continuousOn_snd fun p hp => hp.2
    fin_cases i
    · exact continuousOn_fst
    · exact continuous_fst.comp_continuousOn hμ'
    · exact continuous_snd.comp_continuousOn hμ'
  have hΨi : InjOn Ψ (univ ×ˢ B) := by
    intro p hp q hq hpq
    have h0 := congrArg (fun y : EuclideanSpace ℝ (Fin 3) => y 0) hpq
    have h1 := congrArg (fun y : EuclideanSpace ℝ (Fin 3) => y 1) hpq
    have h2 := congrArg (fun y : EuclideanSpace ℝ (Fin 3) => y 2) hpq
    simp only [hΨ0, hΨ1, hΨ2] at h0 h1 h2
    exact Prod.ext h0 (hμi hp.2 hq.2 (Prod.ext h1 h2))
  -- a box round `(0, z)` that `Ψ` maps into the range of the chart
  have hpre : Ψ ⁻¹' φ.target ∈ 𝓝 ((0 : ℝ), z) := by
    have hat : ContinuousAt Ψ (0, z) :=
      hΨc.continuousAt ((isOpen_univ.prod hB).mem_nhds ⟨mem_univ _, hzB⟩)
    refine hat.preimage_mem_nhds ?_
    rw [hΨdisc z hzB hz]
    exact φ.open_target.mem_nhds (φ.map_source hzs)
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.1 hpre
  obtain ⟨ε', hε', hεU⟩ := Metric.mem_nhds_iff.1 hU
  obtain ⟨N₀, hN₀V, hN₀o, hzN₀⟩ := _root_.mem_nhds_iff.1 hV
  obtain ⟨S, hS⟩ : ∃ S : Set (ℝ × ℂ), S = Ioo (-ε') ε' ×ˢ (B ∩ N₀) := ⟨_, rfl⟩
  have hSo : IsOpen S := hS ▸ isOpen_Ioo.prod (hB.inter hN₀o)
  have hSB : S ⊆ univ ×ˢ B := by
    rw [hS]
    exact fun p hp => ⟨mem_univ _, hp.2.1⟩
  have hSt : S ⊆ Ψ ⁻¹' φ.target := by
    rw [hS]
    intro p hp
    refine hUV ⟨hεU ?_, hN₀V hp.2.2⟩
    rw [mem_ball, Real.dist_eq, sub_zero, abs_lt]
    exact hp.1
  -- `Ψ` is a homeomorphism of the box onto an open subset of three-space
  have hdim : Module.finrank ℝ (ℝ × ℂ) = Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    simp [Complex.finrank_real_complex]
  have hopen : IsOpenMap (S.domRestrict Ψ) := by
    intro O hO
    have h1 : IsOpen (Subtype.val '' O : Set (ℝ × ℂ)) := hSo.isOpenMap_subtype_val O hO
    have h2 : (Subtype.val '' O : Set (ℝ × ℂ)) ⊆ S := by
      rintro _ ⟨x, -, rfl⟩
      exact x.2
    have h3 := Brouwer.isOpen_image_of_injOn_of_finrank_eq hdim h1
      (hΨc.mono (h2.trans hSB)) (hΨi.mono (h2.trans hSB))
    rwa [Set.domRestrict_eq, image_comp]
  obtain ⟨Θ, hΘ⟩ : ∃ Θ : OpenPartialHomeomorph (ℝ × ℂ) (EuclideanSpace ℝ (Fin 3)),
      Θ = OpenPartialHomeomorph.ofContinuousOpenRestrict
        ((hΨi.mono hSB).toPartialEquiv Ψ S) (hΨc.mono hSB) hopen hSo := ⟨_, rfl⟩
  have hΘs : Θ.source = S := by rw [hΘ]; rfl
  have hΘt : Θ.target = Ψ '' S := by rw [hΘ]; rfl
  have hΘa : ∀ p, Θ p = Ψ p := fun p => by rw [hΘ]; rfl
  have h0S : ∀ w ∈ B ∩ N₀, ((0 : ℝ), w) ∈ S := by
    intro w hw
    rw [hS]
    exact ⟨⟨by linarith, by linarith⟩, hw⟩
  refine ⟨φ.trans Θ.symm, B ∩ N₀, ε' / 2, ⟨hzB, hzN₀⟩, by positivity, hB.inter hN₀o, ?_, ?_, ?_⟩
  · -- the box lies in the range of the new chart
    rw [OpenPartialHomeomorph.trans_target, OpenPartialHomeomorph.symm_target,
      OpenPartialHomeomorph.symm_symm, hΘs]
    intro p hp
    have hpS : p ∈ S := by
      rw [hS]
      exact ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, hp.2⟩
    refine ⟨hpS, ?_⟩
    rw [mem_preimage, hΘa]
    exact hSt hpS
  · -- the points of the disc in the domain of the new chart
    intro w hwD
    rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source, hΘt]
    constructor
    · rintro ⟨hws, p, hpS, hp⟩
      have hpB : p.2 ∈ B ∩ N₀ := by
        rw [hS] at hpS
        exact hpS.2
      have hwp := huniq w hwD hws p.2 hpB.1 (by rw [← hp, hΨ1, hΨ2])
      rw [hwp]
      exact hpB
    · intro hwN
      obtain ⟨hws, -, -⟩ := hBφ w hwN.1 hwD
      exact ⟨hws, (0, w), h0S w hwN, hΨdisc w hwN.1 hwD⟩
  · -- the coordinates of the points of the disc
    intro w hwD hwN
    rw [OpenPartialHomeomorph.trans_apply, ← hΨdisc w hwN.1 hwD, ← hΘa]
    exact Θ.left_inv (by rw [hΘs]; exact h0S w hwN)

/-- Two points of the closed unit disc whose images under an injective map `h` lie in the domain
of a chart and have the same three coordinates are equal. -/
theorem eq_of_chart_coord_eq {h : ℂ → M} (hi : InjOn h (closedBall 0 1))
    (φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))) {w w' : ℂ}
    (hw : w ∈ closedBall (0 : ℂ) 1) (hw' : w' ∈ closedBall (0 : ℂ) 1) (hws : h w ∈ φ.source)
    (hws' : h w' ∈ φ.source) (h0 : φ (h w) 0 = φ (h w') 0)
    (h12 : (φ (h w) 1, φ (h w) 2) = (φ (h w') 1, φ (h w') 2)) : w = w' := by
  have h3 : φ (h w) = φ (h w') := by
    ext i
    fin_cases i
    · exact h0
    · exact congrArg Prod.fst h12
    · exact congrArg Prod.snd h12
  exact hi hw hw' (φ.injOn hws hws' h3)

/-- The last two coordinates, in a chart `φ`, of the points of a disc `h` depend continuously on
the point, on every set of points of the closed unit disc which `h` maps into the domain of
`φ`. -/
theorem continuousOn_chart_coord {h : ℂ → M} (hc : ContinuousOn h (closedBall 0 1))
    (φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))) {s : Set ℂ}
    (hs : s ⊆ closedBall 0 1) (hsφ : ∀ w ∈ s, h w ∈ φ.source) :
    ContinuousOn (fun w => (φ (h w) 1, φ (h w) 2)) s := by
  have h1 : ContinuousOn (fun w => φ (h w)) s := φ.continuousOn.comp (hc.mono hs) hsφ
  exact ((EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous
    |>.comp_continuousOn h1).prodMk
    ((EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous
    |>.comp_continuousOn h1)

/-- **Flattening chart at an interior point of a disc.**  Let `h` be a continuous injective map
of the closed unit disc into `M`, and `φ` a chart of `M` with values in three-space in which the
disc is the part of the coordinate plane `y 0 = 0` in the range of `φ`.  Then round every interior
point `z` of the disc whose image lies in the domain of `φ` there is a chart with values in
`ℝ × ℂ` that flattens the disc in the coordinates of the disc. -/
theorem exists_isDiscChart_of_plane {h : ℂ → M} (hc : ContinuousOn h (closedBall 0 1))
    (hi : InjOn h (closedBall 0 1)) (φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)))
    {z : ℂ} (hz : ‖z‖ < 1) (hzφ : h z ∈ φ.source)
    (hflat : φ '' (φ.source ∩ h '' closedBall 0 1) =
      φ.target ∩ {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0}) :
    ∃ χ N ε, z ∈ N ∧ IsDiscChart h χ N ε := by
  have h0 : ∀ w ∈ closedBall (0 : ℂ) 1, h w ∈ φ.source → φ (h w) 0 = 0 := by
    intro w hw hws
    have h1 : φ (h w) ∈ φ '' (φ.source ∩ h '' closedBall 0 1) := ⟨h w, ⟨hws, w, hw, rfl⟩, rfl⟩
    rw [hflat] at h1
    exact h1.2
  obtain ⟨B, hBdef⟩ : ∃ B : Set ℂ, B = ball 0 1 ∩ h ⁻¹' φ.source := ⟨_, rfl⟩
  have hB : IsOpen B := by
    rw [hBdef]
    exact (hc.mono ball_subset_closedBall).isOpen_inter_preimage isOpen_ball φ.open_source
  have hBD : B ⊆ closedBall (0 : ℂ) 1 := by
    rw [hBdef]
    exact fun w hw => ball_subset_closedBall hw.1
  have hBφ : ∀ w ∈ B, h w ∈ φ.source := by
    rw [hBdef]
    exact fun w hw => hw.2
  have hzB : z ∈ B := by
    rw [hBdef]
    exact ⟨by simpa using hz, hzφ⟩
  refine exists_isDiscChart_of_extension φ (hBD hzB) hB hzB
    (μ := fun w => (φ (h w) 1, φ (h w) 2)) (continuousOn_chart_coord hc φ hBD hBφ) ?_ ?_ ?_
  · intro w hw w' hw' hww'
    exact eq_of_chart_coord_eq hi φ (hBD hw) (hBD hw') (hBφ w hw) (hBφ w' hw')
      (by rw [h0 w (hBD hw) (hBφ w hw), h0 w' (hBD hw') (hBφ w' hw')]) hww'
  · intro w hw hwD
    exact ⟨hBφ w hw, h0 w hwD (hBφ w hw), rfl⟩
  · intro w hwD hws w' hw' hww'
    exact eq_of_chart_coord_eq hi φ hwD (hBD hw') hws (hBφ w' hw')
      (by rw [h0 w hwD hws, h0 w' (hBD hw') (hBφ w' hw')]) hww'

open AlexanderTrick in
/-- **Flattening chart at an edge point of a disc.**  Let `h` be a continuous injective map of
the closed unit disc into `M`, and `φ` a chart of `M` with values in three-space in which the disc
is the part of the half-plane `y 0 = 0`, `0 ≤ y 1` in the range of `φ`, and its boundary circle
the part of the line `y 0 = 0`, `y 1 = 0`.  Then round every point `z` of the boundary circle
whose image lies in the domain of `φ` there is a chart with values in `ℝ × ℂ` that flattens the
disc in the coordinates of the disc.  The disc coordinates are continued across the edge by the
radial retraction: a point `w` outside the disc gets the second coordinate `1 - ‖w‖` and the
third coordinate of its radial projection. -/
theorem exists_isDiscChart_of_edge {h : ℂ → M} (hc : ContinuousOn h (closedBall 0 1))
    (hi : InjOn h (closedBall 0 1)) (φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)))
    {z : ℂ} (hz : ‖z‖ = 1) (hzφ : h z ∈ φ.source)
    (hflat : φ '' (φ.source ∩ h '' closedBall 0 1) =
      φ.target ∩ {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0 ∧ 0 ≤ y 1})
    (hedge : φ '' (φ.source ∩ h '' sphere 0 1) =
      φ.target ∩ {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0 ∧ y 1 = 0}) :
    ∃ χ N ε, z ∈ N ∧ IsDiscChart h χ N ε := by
  have hzD : z ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hz.le
  have h0 : ∀ w ∈ closedBall (0 : ℂ) 1, h w ∈ φ.source → φ (h w) 0 = 0 ∧ 0 ≤ φ (h w) 1 := by
    intro w hw hws
    have h1 : φ (h w) ∈ φ '' (φ.source ∩ h '' closedBall 0 1) := ⟨h w, ⟨hws, w, hw, rfl⟩, rfl⟩
    rw [hflat] at h1
    exact h1.2
  have h1 : ∀ w : ℂ, h w ∈ φ.source → ‖w‖ = 1 → φ (h w) 1 = 0 := by
    intro w hws hw1
    have h2 : φ (h w) ∈ φ '' (φ.source ∩ h '' sphere 0 1) :=
      ⟨h w, ⟨hws, w, mem_sphere_zero_iff_norm.2 hw1, rfl⟩, rfl⟩
    rw [hedge] at h2
    exact h2.2.2
  -- the points of the disc in the domain of the chart form a relatively open set
  obtain ⟨O, hO, hOeq⟩ := (continuousOn_iff'.1 hc) φ.source φ.open_source
  have hOφ : ∀ w ∈ closedBall (0 : ℂ) 1, w ∈ O → h w ∈ φ.source := by
    intro w hw hwO
    have h2 : w ∈ h ⁻¹' φ.source ∩ closedBall 0 1 := by
      rw [hOeq]
      exact ⟨hwO, hw⟩
    exact h2.1
  have hzO : z ∈ O := by
    have h2 : z ∈ O ∩ closedBall 0 1 := by
      rw [← hOeq]
      exact ⟨hzφ, hzD⟩
    exact h2.1
  obtain ⟨B, hBdef⟩ : ∃ B : Set ℂ, B = radial ⁻¹' O := ⟨_, rfl⟩
  have hB : IsOpen B := hBdef ▸ hO.preimage continuous_radial
  have hzB : z ∈ B := by
    rw [hBdef, mem_preimage, radial_of_norm_le hz.le]
    exact hzO
  have hBφ : ∀ w ∈ B, h (radial w) ∈ φ.source := by
    intro w hw
    rw [hBdef] at hw
    exact hOφ _ (radial_mem w) hw
  have hBφ' : ∀ w ∈ B, ‖w‖ ≤ 1 → h w ∈ φ.source := by
    intro w hw hle
    have h2 := hBφ w hw
    rwa [radial_of_norm_le hle] at h2
  -- the disc coordinates, continued across the edge
  obtain ⟨μ, hμ⟩ : ∃ μ : ℂ → ℝ × ℝ,
      μ = fun w => (φ (h (radial w)) 1 + (1 - max 1 ‖w‖), φ (h (radial w)) 2) := ⟨_, rfl⟩
  have hμin : ∀ w : ℂ, ‖w‖ ≤ 1 → μ w = (φ (h w) 1, φ (h w) 2) := by
    intro w hw
    rw [hμ]
    simp only [radial_of_norm_le hw, max_eq_left hw, sub_self, add_zero]
  have hμout : ∀ w ∈ B, 1 < ‖w‖ → (μ w).1 = 1 - ‖w‖ := by
    intro w hwB hw
    rw [hμ]
    simp only
    rw [h1 _ (hBφ w hwB) (norm_radial_of_one_le hw.le), zero_add, max_eq_right hw.le]
  have hsm : ∀ v : ℂ, 1 < ‖v‖ → v = ‖v‖ • radial v := by
    intro v hv
    unfold radial
    rw [max_eq_right hv.le, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
  refine exists_isDiscChart_of_extension φ hzD hB hzB (μ := μ) ?_ ?_ ?_ ?_
  · -- continuity
    have hν := continuousOn_chart_coord hc φ (s := closedBall 0 1 ∩ h ⁻¹' φ.source)
      inter_subset_left fun w hw => hw.2
    have h3 : ContinuousOn (fun w => (φ (h (radial w)) 1, φ (h (radial w)) 2)) B :=
      hν.comp continuous_radial.continuousOn fun w hw => ⟨radial_mem w, hBφ w hw⟩
    have h4 : Continuous fun w : ℂ => (1 - max 1 ‖w‖, (0 : ℝ)) := by fun_prop
    refine (h3.add h4.continuousOn).congr fun w _ => ?_
    rw [hμ]
    simp
  · -- injectivity
    intro w hw w' hw' hww'
    rcases le_or_gt ‖w‖ 1 with hle | hgt <;> rcases le_or_gt ‖w'‖ 1 with hle' | hgt'
    · rw [hμin w hle, hμin w' hle'] at hww'
      have hwD := mem_closedBall_zero_iff.2 hle
      have hwD' := mem_closedBall_zero_iff.2 hle'
      exact eq_of_chart_coord_eq hi φ hwD hwD' (hBφ' w hw hle) (hBφ' w' hw' hle')
        (by rw [(h0 w hwD (hBφ' w hw hle)).1, (h0 w' hwD' (hBφ' w' hw' hle')).1]) hww'
    · exfalso
      have ha := congrArg Prod.fst hww'
      rw [hμin w hle, hμout w' hw' hgt'] at ha
      have h2 := (h0 w (mem_closedBall_zero_iff.2 hle) (hBφ' w hw hle)).2
      simp only at ha
      linarith
    · exfalso
      have ha := congrArg Prod.fst hww'
      rw [hμin w' hle', hμout w hw hgt] at ha
      have h2 := (h0 w' (mem_closedBall_zero_iff.2 hle') (hBφ' w' hw' hle')).2
      simp only at ha
      linarith
    · have ha := congrArg Prod.fst hww'
      rw [hμout w hw hgt, hμout w' hw' hgt'] at ha
      have hn : ‖w‖ = ‖w'‖ := by linarith
      have hb := congrArg Prod.snd hww'
      rw [hμ] at hb
      simp only at hb
      have hr : radial w = radial w' :=
        eq_of_chart_coord_eq hi φ (radial_mem w) (radial_mem w') (hBφ w hw) (hBφ w' hw')
          (by rw [(h0 _ (radial_mem w) (hBφ w hw)).1, (h0 _ (radial_mem w') (hBφ w' hw')).1])
          (Prod.ext (by
            rw [h1 _ (hBφ w hw) (norm_radial_of_one_le hgt.le),
              h1 _ (hBφ w' hw') (norm_radial_of_one_le hgt'.le)]) hb)
      rw [hsm w hgt, hsm w' hgt', hn, hr]
  · -- the points of the disc
    intro w hw hwD
    have hle : ‖w‖ ≤ 1 := mem_closedBall_zero_iff.1 hwD
    exact ⟨hBφ' w hw hle, (h0 w hwD (hBφ' w hw hle)).1, (hμin w hle).symm⟩
  · -- no other point of the disc has its coordinates in the image
    intro w hwD hws w' hw' hww'
    rcases le_or_gt ‖w'‖ 1 with hle' | hgt'
    · rw [hμin w' hle'] at hww'
      have hwD' := mem_closedBall_zero_iff.2 hle'
      exact eq_of_chart_coord_eq hi φ hwD hwD' hws (hBφ' w' hw' hle')
        (by rw [(h0 w hwD hws).1, (h0 w' hwD' (hBφ' w' hw' hle')).1]) hww'
    · exfalso
      have ha := congrArg Prod.fst hww'
      rw [hμout w' hw' hgt'] at ha
      have h2 := (h0 w hwD hws).2
      simp only at ha
      linarith

end Knot
