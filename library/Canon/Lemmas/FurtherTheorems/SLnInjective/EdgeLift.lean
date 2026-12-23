/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.SLnCut.Tangle
import Canon.Lemmas.Skein.SLnWebs.Parametrisation

/-!
# Framed curves in a web that begin at an end on a wall

## Main results

* `FurtherTheorems.SLnInjective.exists_depth_lift`: such a curve is the edge of the web there, run
  through at other times and with another framing.
-/

open Set Filter Skein Skein.WallTangle
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherTheorems.SLnInjective

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] [T2Space S] {n nC nE : ℕ}
  {c : Fin nC → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {F : ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)} {T : ℝ} {x : Fin nE × Bool}

/-- A curve in a web that begins at an end on a wall runs along the edge there. -/
theorem exists_edgeTime (h : IsWebParam n c e) (hT : 0 < T)
    (hF : ContinuousOn (fun u => (F u).proj) (Icc 0 T)) (h0 : (F 0).proj = (endFrame e x).proj)
    (hb : (endFrame e x).proj.1 ∈ I.boundary S)
    (hint : ∀ u ∈ Ioc 0 T, (F u).proj.1 ∈ I.interior S ∧ (F u).proj ∉ webVertices e)
    (hmem : ∀ u ∈ Ioc 0 T, (F u).proj ∈ Sigma.fst '' webFrames c e) :
    ∃ φ : ℝ → ℝ, Continuous φ ∧ φ 0 = endTime x.2 ∧ (∀ u ∈ Ioc 0 T, φ u ∈ Ioo (0 : ℝ) 1) ∧
      ∀ u ∈ Icc 0 T, (e x.1 (φ u)).proj = (F u).proj := by
  have : PreconnectedSpace (Ioc (0 : ℝ) T) := Subtype.preconnectedSpace isPreconnected_Ioc
  have : Nonempty (Ioc (0 : ℝ) T) := ⟨⟨T, hT, le_rfl⟩⟩
  have hγ : Continuous fun u : Ioc (0 : ℝ) T => (F u).proj :=
    continuousOn_iff_continuous_domRestrict.1 (hF.mono Ioc_subset_Icc_self)
  have hcl : ∀ A : Set (S × ℝ), _root_.IsClosed A → (∀ u ∈ Ioc 0 T, (F u).proj ∈ A) →
      ∀ u ∈ Icc 0 T, (F u).proj ∈ A := by
    intro A hA hA' u hu
    rw [← closure_Ioc hT.ne] at hF hu
    exact closure_minimal (image_subset_iff.2 hA') hA (hF.image_closure ⟨u, hu, rfl⟩)
  have hendI : endTime x.2 ∈ Icc (0 : ℝ) 1 := endTime_mem x.2
  obtain ⟨i, hi⟩ | ⟨j, hj⟩ := h.exists_common_curve hγ fun u => by
    obtain ⟨y, hy, hyu⟩ := hmem u u.2
    have := IsWebParam.exists_circle_or_edge (c' := c) (e' := e) rfl rfl hy
      (hyu ▸ (hint u u.2).1) (hyu ▸ (hint u u.2).2)
    rwa [hyu] at this
  · obtain ⟨t, ht⟩ := hcl _ (h.isClosed_range_circle i) (fun u hu => hi ⟨u, hu⟩) 0
      ⟨le_rfl, hT.le⟩
    exact absurd (ht.trans h0) (h.2.2.2.1 i x.1 t _ hendI)
  have hall : ∀ u : Icc (0 : ℝ) T, ∃ t ∈ Icc (0 : ℝ) 1, (e j t).proj = (F u).proj := fun u =>
    hcl _ (isCompact_Icc.image_of_continuousOn (h.2.1 j).1.1.continuousOn).isClosed
      (fun u hu => (hj ⟨u, hu⟩).imp fun t ht => ⟨Ioo_subset_Icc_self ht.1, ht.2⟩) u u.2
  have hend : ∀ t ∈ Icc (0 : ℝ) 1, (e j t).proj = (F 0).proj → j = x.1 ∧ t = endTime x.2 := by
    intro t ht he
    rcases h.2.2.2.2.1 j x.1 t ht _ hendI (he.trans h0) with h1 | ⟨-, -, h1⟩
    · exact h1
    · rw [he, h0] at h1
      exact (disjoint_left.1 ModelWithCorners.disjoint_interior_boundary h1 hb).elim
  obtain ⟨t₀, ht₀, he₀⟩ := hall ⟨0, le_rfl, hT.le⟩
  obtain ⟨rfl, -⟩ := hend t₀ ht₀ he₀
  obtain ⟨ψ, hψc, hψ⟩ := h.exists_lift_edge x.1 (γ := fun u : Icc (0 : ℝ) T => (F u).proj)
    (continuousOn_iff_continuous_domRestrict.1 hF) hall
  have hφ : ∀ u (hu : u ∈ Icc (0 : ℝ) T), IccExtend hT.le ψ u = ψ ⟨u, hu⟩ := fun u hu =>
    IccExtend_of_mem _ _ hu
  refine ⟨IccExtend hT.le ψ, hψc.Icc_extend', ?_, fun u hu => ?_, fun u hu => ?_⟩
  · rw [hφ 0 ⟨le_rfl, hT.le⟩]
    exact (hend _ (hψ _).1 (hψ _).2).2
  · rw [hφ u (Ioc_subset_Icc_self hu)]
    obtain ⟨t, ht, he⟩ := hj ⟨u, hu⟩
    rwa [(h.eq_of_edge_proj ht (hψ _).1 ((hψ _).2.trans he.symm)).2]
  · rw [hφ u hu]
    exact (hψ _).2

/-- **A framed curve in a web that begins at an end on a wall** is the edge there, run through from
this end at other times and with another framing. -/
theorem exists_depth_lift (h : IsWebParam n c e) (hT : 0 < T) (hF : IsFramedCurve F (Icc 0 T))
    (h0 : (F 0).proj = (endFrame e x).proj) (hb : (endFrame e x).proj.1 ∈ I.boundary S)
    (hint : ∀ u ∈ Ioc 0 T, (F u).proj.1 ∈ I.interior S ∧ (F u).proj ∉ webVertices e)
    (hmem : ∀ u ∈ Icc 0 T, (⟨(F u).proj, (bif x.2 then (-1 : ℝ) else 1) •
      curveVelocity F (Icc 0 T) u, (F u).2⟩ : TangentPair (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)) ∈
        webFrames c e)
    (hup : ∃ r : ℝ, @Eq (E × ℝ) (F 0).2 (0, r)) :
    ∃ ρ β γ : ℝ → ℝ, ContDiffOn ℝ ∞ ρ (Icc 0 T) ∧
      (∀ u ∈ Icc 0 T, 0 < derivWithin ρ (Icc 0 T) u) ∧ ρ 0 = 0 ∧ ρ T < 1 ∧
      ContinuousOn β (Icc 0 T) ∧ ContinuousOn γ (Icc 0 T) ∧ γ 0 = 0 ∧
      ∀ u ∈ Icc 0 T, 0 < β u ∧ (F u).proj = (e x.1 (depth x.2 (ρ u))).proj ∧
        @Eq (E × ℝ) (F u).2 (β u • (show E × ℝ from (e x.1 (depth x.2 (ρ u))).2) +
          γ u • (show E × ℝ from curveVelocity (e x.1) (Icc 0 1) (depth x.2 (ρ u)))) := by
  obtain ⟨φ, hφc, hφ0, hφi, hφ⟩ := exists_edgeTime h hT hF.1.continuousOn h0 hb hint fun u hu =>
    ⟨_, hmem u (Ioc_subset_Icc_self hu), rfl⟩
  have hu01 := uniqueDiffOn_Icc_zero_one
  have huT : UniqueDiffOn ℝ (Icc 0 T) := uniqueDiffOn_Icc hT
  have hmaps : MapsTo φ (Icc 0 T) (Icc 0 1) := fun u hu => by
    rcases eq_or_lt_of_le hu.1 with rfl | h1
    · rw [hφ0]
      exact endTime_mem x.2
    · exact Ioo_subset_Icc_self (hφi u ⟨h1, hu.2⟩)
  have he := (h.2.1 x.1).1
  have hsm : ContDiffOn ℝ ∞ φ (Icc 0 T) := contDiffOn_of_proj_eq huT hu01 hF.1 he.1
    (fun r hr => he.velocity_ne_zero hr) hφc.continuousOn hmaps hφ
  have hdφ := hsm.differentiableOn (by simp)
  have hvel : ∀ u ∈ Icc 0 T, @Eq (E × ℝ) (curveVelocity F (Icc 0 T) u)
      (derivWithin φ (Icc 0 T) u •
        (show E × ℝ from curveVelocity (e x.1) (Icc 0 1) (φ u))) := fun u hu =>
    curveVelocity_eq_smul (huT u hu) hu
      ((he.1 _ (hmaps hu)).mdifferentiableWithinAt (by simp)) (hdφ u hu) hmaps hφ
  set σ : ℝ := bif x.2 then -1 else 1 with hσ
  have hσ0 : σ ≠ 0 := by cases hx : x.2 <;> simp [hσ, hx]
  -- the direction
  have hpos' : ∀ u ∈ Ioc 0 T, 0 < σ * derivWithin φ (Icc 0 T) u := fun u hu => by
    obtain ⟨a, b, r, ha, -, hv, -⟩ := h.frame_of_edge (hmem u (Ioc_subset_Icc_self hu)) x.1
      (hφi u hu) (hφ u (Ioc_subset_Icc_self hu)).symm
    have h1 : (σ * derivWithin φ (Icc 0 T) u - a) •
        (show E × ℝ from curveVelocity (e x.1) (Icc 0 1) (φ u)) = 0 := by
      rw [sub_smul, mul_smul, sub_eq_zero, ← hv]
      exact (congrArg (σ • · : E × ℝ → E × ℝ) (hvel u (Ioc_subset_Icc_self hu))).symm
    rw [sub_eq_zero.1 ((smul_eq_zero.1 h1).resolve_right
      (he.velocity_ne_zero (hmaps (Ioc_subset_Icc_self hu))))]
    exact ha
  set k : ℝ := bif x.2 then 1 else 0 with hk
  have hdρ : ∀ u ∈ Icc 0 T, derivWithin (fun u => k + σ * φ u) (Icc 0 T) u =
      σ * derivWithin φ (Icc 0 T) u := fun u hu => by
    rw [derivWithin_const_add, derivWithin_const_mul _ (hdφ u hu)]
  have hmono : StrictMonoOn (fun u => k + σ * φ u) (Icc 0 T) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 T)
      (continuousOn_const.add (continuousOn_const.mul hφc.continuousOn)) fun u hu => ?_
    rw [interior_Icc] at hu
    rw [← derivWithin_of_mem_nhds (Icc_mem_nhds hu.1 hu.2), hdρ u (Ioo_subset_Icc_self hu)]
    exact hpos' u ⟨hu.1, hu.2.le⟩
  have hpos : ∀ u ∈ Icc 0 T, 0 < σ * derivWithin φ (Icc 0 T) u := fun u hu => by
    refine lt_of_le_of_ne (hdρ u hu ▸ hmono.monotoneOn.derivWithin_nonneg) fun h1 => ?_
    refine hF.velocity_ne_zero hu ((hvel u hu).trans ?_)
    rw [(mul_eq_zero.1 h1.symm).resolve_left hσ0, zero_smul]
  have hdepth : ∀ t, depth x.2 (k + σ * t) = t := fun t => by
    cases hx : x.2 <;> simp [hσ, hk, hx, depth]
  have hdepth' : ∀ t, k + σ * t = depth x.2 t := fun t => by
    cases hx : x.2 <;> simp [hσ, hk, hx, depth, sub_eq_add_neg]
  -- the framing
  have hfr : ∀ u ∈ Icc 0 T, ∃ b r : ℝ, 0 < b ∧ (u = 0 → r = 0) ∧
      @Eq (E × ℝ) (F u).2 (b • (show E × ℝ from (e x.1 (φ u)).2) +
        r • (show E × ℝ from curveVelocity (e x.1) (Icc 0 1) (φ u))) := fun u hu => by
    rcases eq_or_lt_of_le hu.1 with rfl | h1
    · obtain ⟨y, a, b, r, hy, -, hb', -, hw⟩ := h.frame_of_end (hmem 0 hu) x h0
      obtain rfl := h.eq_of_boundary (hy ▸ hb) hy
      obtain ⟨r₁, hr₁⟩ := hup
      obtain ⟨r₀, hr₀, he₀⟩ := h.2.2.2.2.2.1 y hb
      refine ⟨b, r, hb', fun _ => ?_, ?_⟩
      · have hli : LinearIndependent ℝ ![endVelocity e y, endFraming e y] :=
          he.2.2 _ (endTime_mem y.2)
        have h2 := LinearIndependent.pair_iff.1 hli r (b - r₁ / r₀) ?_
        · exact h2.1
        have h3 : b • endFraming e y + r • endVelocity e y = (r₁ / r₀) • endFraming e y := by
          refine hw.symm.trans (hr₁.trans ?_)
          rw [he₀]
          simp [hr₀.ne']
        rw [sub_smul, ← h3]
        abel
      · rw [hφ0]
        exact hw
    · obtain ⟨a, b, r, -, hb', -, hw⟩ := h.frame_of_edge (hmem u hu) x.1 (hφi u ⟨h1, hu.2⟩)
        (hφ u hu).symm
      exact ⟨b, r, hb', fun h2 => absurd h2 h1.ne', hw⟩
  choose! β γ hβ hγ hβγ using hfr
  have hcont : ∀ u ∈ Icc 0 T, ContinuousWithinAt β (Icc 0 T) u ∧
      ContinuousWithinAt γ (Icc 0 T) u := fun u hu =>
    continuousWithinAt_coefficients (W := fun u => e x.1 (φ u)) (W' := F)
      (V := fun u => ⟨(e x.1 (φ u)).proj, curveVelocity (e x.1) (Icc 0 1) (φ u)⟩)
      (he.2.1.comp hφc.continuousOn hmaps) hF.2.1
      ((continuousOn_velocityPath hu01 he.1).comp hφc.continuousOn hmaps) (fun _ _ => rfl)
      (fun u hu => (hφ u hu).symm) hβγ hu (he.2.2 _ (hmaps hu))
  refine ⟨fun u => k + σ * φ u, β, γ, contDiffOn_const.add (contDiffOn_const.mul hsm),
    fun u hu => hdρ u hu ▸ hpos u hu, ?_, ?_, fun u hu => (hcont u hu).1,
    fun u hu => (hcont u hu).2, hγ 0 ⟨le_rfl, hT.le⟩ rfl, fun u hu => ?_⟩
  · simp only [hdepth', hφ0]
    cases x.2 <;> simp [depth, endTime]
  · have h1 := hφi T ⟨hT, le_rfl⟩
    simp only [hdepth']
    cases x.2 <;> simp only [depth, cond_true, cond_false] <;> linarith [h1.1, h1.2]
  · have key : ∀ t, t = φ u → (F u).proj = (e x.1 t).proj ∧
        @Eq (E × ℝ) (F u).2 (β u • (show E × ℝ from (e x.1 t).2) +
          γ u • (show E × ℝ from curveVelocity (e x.1) (Icc 0 1) t)) := by
      rintro _ rfl
      exact ⟨(hφ u hu).symm, hβγ u hu⟩
    exact ⟨hβ u hu, key _ (hdepth _)⟩

end FurtherTheorems.SLnInjective
