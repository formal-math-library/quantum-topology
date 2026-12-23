/-
The points of a surface which a disc in the symmetric product does not cross transversally form a
closed null set.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.Placement.CrossingValues
import Canon.Lemmas.FloerAnalysis.Stab.ModelDiagram

/-!
# Transverse crossings are stable

A disc in the symmetric product of a surface that crosses the divisor of a point transversally at a
time without repeated points crosses the divisors of the points nearby transversally at the times
nearby.  So the points of a closed disc in the surface that a disc does not cross transversally form
a closed null set, when the disc has repeated points at finitely many times and its boundary misses
the points.

## Main results

* `FurtherProofs.FloerNaturality.eventually_isTransverseCrossing`: stability.
* `FurtherProofs.FloerNaturality.exists_isClosed_isTransverseCrossing`: the closed null set.
-/

noncomputable section

open Set Metric Filter Function MeasureTheory HeegaardFloer FloerAnalysis
open FurtherTheory.FloerNaturality.Placement (volume_badValues)
open scoped Manifold ContDiff Topology

namespace FurtherProofs.FloerNaturality

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {d : ℕ}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}

omit [Nonempty S] in
/-- A sheet of a disc whose derivative is invertible crosses the divisor of its value
transversally. -/
theorem exists_isTransverseCrossing_of_det_ne_zero {z : OpenPartialHomeomorph S ℂ}
    (hz : z ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) {P : ℂ → Fin d → S} {ζ : ℂ}
    (hP : ∀ᶠ y in 𝓝 ζ, SymmetricProductSpace.mk (P y) = diskExtension u y) (hinj : Injective (P ζ))
    {k : Fin d} (hk : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun y => P y k) ζ) (hks : P ζ k ∈ z.source)
    (hdet : (fderiv ℝ (fun y => z (P y k)) ζ).det ≠ 0) :
    ∃ ε, IsTransverseCrossing SymmetricProductSpace.mk (P ζ k) u ζ ε := by
  have hrd := hk.mdifferentiableAt (by simp)
  set φ := chartAt ℂ (P ζ k)
  have hφd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ (P ζ k) :=
    mdifferentiableAt_atlas (chart_mem_atlas ℂ _) (mem_chart_source ℂ _)
  have hdφ : (fderiv ℝ (fun y => φ (P y k)) ζ).det ≠ 0 := by
    have h1 := det_mfderiv_comp (g := z) (f := fun y => P y k) (x := ζ)
      (((Stab.contMDiffOn_real (contMDiffOn_of_mem_maximalAtlas hz)).contMDiffAt
        (z.open_source.mem_nhds hks)).mdifferentiableAt (by simp)) hrd
    have h2 := det_mfderiv_comp (g := φ) (f := fun y => P y k) (x := ζ) hφd hrd
    rw [mfderiv_eq_fderiv] at h1 h2
    refine fun h0 => hdet (h1.trans (mul_eq_zero_of_right _ ?_))
    exact (mul_eq_zero.1 (h2.symm.trans h0)).resolve_left
      (det_mfderiv_chartAt_pos (mem_chart_source ℂ _)).ne'
  have hL : HasFDerivAt (fun y => φ (P y k)) (fderiv ℝ (fun y => φ (P y k)) ζ) ζ :=
    (hφd.comp ζ hrd).differentiableAt.hasFDerivAt
  have hcross : ∀ ε : ℤ, (ε = 1 ∨ ε = -1) → 0 < ε * (fderiv ℝ (fun y => φ (P y k)) ζ).det →
      IsTransverseCrossing SymmetricProductSpace.mk (P ζ k) u ζ ε := fun ε hε hpos =>
    ⟨fun p hp => by
      obtain ⟨π, rfl⟩ := (SymmetricProductSpace.mk_eq_mk_iff (P ζ) p).1
        (hP.self_of_nhds.trans hp.symm)
      exact ⟨π.symm k, congrArg _ (π.apply_symm_apply k), fun j hj =>
        (Equiv.eq_symm_apply _).2 (hinj hj)⟩,
      fun y => P y k, _, rfl, hk.continuousAt, hP.mono fun y hy => ⟨P y, hy, k, rfl⟩, hL, hε, hpos⟩
  rcases lt_or_gt_of_ne hdφ with h | h
  · exact ⟨-1, hcross (-1) (Or.inr rfl) (by push_cast; exact mul_pos_of_neg_of_neg (by norm_num) h)⟩
  · exact ⟨1, hcross 1 (Or.inl rfl) (by push_cast; exact mul_pos zero_lt_one h)⟩

/-- **Transverse crossings are stable**, in the time and in the point, at times without repeated
points. -/
theorem eventually_isTransverseCrossing
    (hsm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ (diskExtension u) (ball 0 1)) {ζ : ℂ}
    (hζ : ζ ∈ ball (0 : ℂ) 1) (hn : (SymmetricProductSpace.points (diskExtension u ζ)).Nodup)
    {w : S} {ε : ℤ} (h : IsTransverseCrossing SymmetricProductSpace.mk w u ζ ε) :
    ∀ᶠ a in 𝓝 (w, ζ), (SymmetricProductSpace.points (diskExtension u a.2)).Nodup ∧
      (a.1 ∈ SymmetricProductSpace.points (diskExtension u a.2) →
        ∃ ε, IsTransverseCrossing SymmetricProductSpace.mk a.1 u a.2 ε) := by
  obtain ⟨p, hp⟩ := SymmetricProductSpace.mk_surjective (diskExtension u ζ)
  obtain ⟨W, P, hW, hζW, -, rfl, hP, hPm, -, -⟩ := exists_smoothLift isOpen_ball hsm hζ hp
    (SymmetricProductSpace.nodup_points_mk.1 (hp ▸ hn))
  obtain ⟨hone, r, L, hr, hrc, hev, hL, -, hdet⟩ := h
  obtain ⟨k, hk, huniq⟩ := hone _ hp
  have hWn := hW.mem_nhds hζW
  have hPk : ∀ j, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun y => P y j) ζ := fun j =>
    (hP j).contMDiffAt hWn
  -- the other sheets stay away
  have hfar : ∀ᶠ a in 𝓝 (w, ζ), ∀ j, a.1 = P a.2 j → j = k := by
    refine eventually_all.2 fun j => ?_
    by_cases hj : j = k
    · exact Eventually.of_forall fun _ _ => hj
    · exact ((ContinuousAt.ne_iff_eventually_ne (x := (w, ζ)) continuousAt_fst
        (ContinuousAt.comp (g := fun y => P y j) (hPk j).continuousAt continuousAt_snd)).1
          fun h => hj (huniq j h.symm)).mono fun a ha h => absurd h ha
  set φ := chartAt ℂ w
  have hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S := IsManifold.chart_mem_maximalAtlas w
  have hkφ : P ζ k ∈ φ.source := hk ▸ mem_chart_source ℂ w
  have hg : ContDiffAt ℝ ∞ (fun y => φ (P y k)) ζ := contMDiffAt_iff_contDiffAt.1
    (((Stab.contMDiffOn_real (contMDiffOn_of_mem_maximalAtlas hφ)).contMDiffAt
      (φ.open_source.mem_nhds hkφ)).comp ζ (hPk k))
  have hLg : fderiv ℝ (fun y => φ (P y k)) ζ = L := by
    refine (HasFDerivAt.congr_of_eventuallyEq hL ?_).fderiv
    have hry : ContinuousAt (fun y => (r y, y)) ζ := hrc.prodMk continuousAt_id
    filter_upwards [hev, hWn, hry.eventually (hr ▸ hfar)] with y ⟨q, hq, i, hi⟩ hyW hy
    obtain ⟨j, hj⟩ := SymmetricProductSpace.mem_points_mk.1
      (show r y ∈ SymmetricProductSpace.points (SymmetricProductSpace.mk (P y)) by
        rw [(hPm y hyW).1, ← hq]
        exact SymmetricProductSpace.mem_points_mk.2 ⟨i, hi⟩)
    rw [← hj, hy j hj.symm]
  have hdet' : ∀ᶠ y in 𝓝 ζ, (fderiv ℝ (fun y => φ (P y k)) y).det ≠ 0 :=
    (ContinuousLinearMap.continuous_det.continuousAt.comp
      (hg.continuousAt_fderiv (by simp))).eventually_ne fun h0 => by
        rw [comp_apply, hLg] at h0
        simp [h0] at hdet
  have hkey : ∀ᶠ y in 𝓝 ζ, y ∈ W ∧ P y k ∈ φ.source ∧
      (fderiv ℝ (fun y => φ (P y k)) y).det ≠ 0 := by
    filter_upwards [hWn, (hPk k).continuousAt.eventually (φ.open_source.mem_nhds hkφ), hdet']
      with y h1 h2 h3 using ⟨h1, h2, h3⟩
  filter_upwards [hfar, continuousAt_snd.eventually hkey] with a ha ⟨haW, haφ, had⟩
  refine ⟨(hPm _ haW).1 ▸ SymmetricProductSpace.nodup_points_mk.2 (hPm _ haW).2, fun hmem => ?_⟩
  obtain ⟨j, hj⟩ := SymmetricProductSpace.mem_points_mk.1 ((hPm _ haW).1 ▸ hmem)
  obtain rfl := ha j hj.symm
  rw [← hj]
  exact exists_isTransverseCrossing_of_det_ne_zero hφ
    (eventually_of_mem (hW.mem_nhds haW) fun y hy => (hPm y hy).1) (hPm _ haW).2
    ((hP j).contMDiffAt (hW.mem_nhds haW)) haφ had

omit [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] in
/-- Not to be a point of an unordered tuple is an open condition. -/
theorem eventually_notMem_points [T2Space S] {w : S} {x : SymmetricProductSpace S d}
    (h : w ∉ SymmetricProductSpace.points x) :
    ∀ᶠ a in 𝓝 (w, x), a.1 ∉ SymmetricProductSpace.points a.2 := by
  obtain ⟨U, V, hU, hV, hxU, hwV, hUV⟩ := SeparatedNhds.of_isCompact_isCompact
    (Multiset.finite_toSet (SymmetricProductSpace.points x)).isCompact
    (isCompact_singleton (x := w)) (disjoint_singleton_right.2 h)
  filter_upwards [prod_mem_nhds (hV.mem_nhds (hwV rfl))
    ((SymmetricProductSpace.isOpen_setOf_forall_mem hU).mem_nhds fun y hy => hxU hy)] with a ha hm
  exact disjoint_left.1 hUV (ha.2 _ hm) ha.1

/-- **The points that a disc does not cross transversally** form a closed null set, among the points
of a closed disc in the surface which the boundary misses. -/
theorem exists_isClosed_isTransverseCrossing {z : OpenPartialHomeomorph S ℂ}
    (hzm : z ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) (hz : closedBall (0 : ℂ) 1 ⊆ z.target)
    (hsm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ (diskExtension u) (ball 0 1))
    (hfin : {ζ ∈ ball (0 : ℂ) 1 |
      ¬ (SymmetricProductSpace.points (diskExtension u ζ)).Nodup}.Finite)
    (hbd : ∀ ζ : closedBall (0 : ℂ) 1, ‖ζ.1‖ = 1 → ∀ a ∈ closedBall (0 : ℂ) 1,
      z.symm a ∉ SymmetricProductSpace.points (u ζ)) :
    ∃ B : Set ℂ, IsClosed B ∧ volume B = 0 ∧ ∀ a ∈ closedBall (0 : ℂ) 1, a ∉ B →
      ∀ ζ : closedBall (0 : ℂ) 1, z.symm a ∈ SymmetricProductSpace.points (u ζ) →
        ∃ ε, IsTransverseCrossing SymmetricProductSpace.mk (z.symm a) u ζ ε := by
  have hval : ∀ ζ : closedBall (0 : ℂ) 1, diskExtension u ζ = u ζ := fun ζ => dif_pos ζ.2
  set good : ℂ → closedBall (0 : ℂ) 1 → Prop := fun a ζ =>
    z.symm a ∈ SymmetricProductSpace.points (u ζ) → (SymmetricProductSpace.points (u ζ)).Nodup ∧
      ∃ ε, IsTransverseCrossing SymmetricProductSpace.mk (z.symm a) u ζ ε
  refine ⟨{a ∈ closedBall 0 1 | ¬ ∀ ζ, good a ζ}, ?_, ?_, fun a ha haB ζ hζ => ?_⟩
  · refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun a ha => ?_)
    by_cases hab : a ∈ closedBall (0 : ℂ) 1
    · have hg : ∀ ζ, good a ζ := by
        by_contra h
        exact ha ⟨hab, h⟩
      have hza : ContinuousAt z.symm a := z.continuousAt_symm (hz hab)
      have hev := isCompact_univ.eventually_forall_of_forall_eventually (x₀ := a) (P := good)
        fun ζ _ => ?_
      · exact hev.mono fun b hb h => h.2 fun ζ => hb ζ (mem_univ ζ)
      · by_cases hm : z.symm a ∈ SymmetricProductSpace.points (u ζ)
        · have hζ : ζ.1 ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2
            (lt_of_le_of_ne (mem_closedBall_zero_iff.1 ζ.2) fun h => hbd ζ h a hab hm)
          obtain ⟨hn, ε, hε⟩ := hg ζ hm
          have h := eventually_isTransverseCrossing hsm hζ ((hval ζ).symm ▸ hn) hε
          have hc : ContinuousAt (fun p : ℂ × closedBall (0 : ℂ) 1 => (z.symm p.1, p.2.1)) (a, ζ) :=
            (hza.comp continuousAt_fst).prodMk
              (continuous_subtype_val.continuousAt.comp continuousAt_snd)
          filter_upwards [hc.eventually h] with p hp hpm
          rw [hval] at hp
          exact ⟨hp.1, hp.2 hpm⟩
        · have hc : ContinuousAt (fun p : ℂ × closedBall (0 : ℂ) 1 => (z.symm p.1, u p.2)) (a, ζ) :=
            (hza.comp continuousAt_fst).prodMk (u.continuous.continuousAt.comp continuousAt_snd)
          exact (hc.eventually (eventually_notMem_points hm)).mono fun p hp h => absurd h hp
    · exact mem_of_superset (isClosed_closedBall.isOpen_compl.mem_nhds hab) fun b hb h => hb h.1
  · have hF := (hfin.biUnion fun ζ _ => Multiset.finite_toSet
      (SymmetricProductSpace.points (diskExtension u ζ))).image z
    refine measure_mono_null (fun a ⟨hab, ha⟩ => ?_)
      (measure_union_null (hF.measure_zero volume) (volume_badValues hzm hsm hfin))
    obtain ⟨ζ, hg⟩ := not_forall.1 ha
    obtain ⟨hm, hn⟩ := Classical.not_imp.1 hg
    have hζ : ζ.1 ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2
      (lt_of_le_of_ne (mem_closedBall_zero_iff.1 ζ.2) fun h => hbd ζ h a hab hm)
    by_cases hd : (SymmetricProductSpace.points (u ζ)).Nodup
    · exact Or.inr ⟨hz hab, ζ, hζ, (hval ζ).symm ▸ hm, fun h => hn ⟨hd, h⟩⟩
    · exact Or.inl ⟨z.symm a, mem_biUnion (x := ζ.1) ⟨hζ, (hval ζ).symm ▸ hd⟩ ((hval ζ).symm ▸ hm),
        z.right_inv (hz hab)⟩
  · have hg : ∀ ζ, good a ζ := by
      by_contra h
      exact haB ⟨ha, h⟩
    exact (hg ζ hζ).2

end FurtherProofs.FloerNaturality

end
