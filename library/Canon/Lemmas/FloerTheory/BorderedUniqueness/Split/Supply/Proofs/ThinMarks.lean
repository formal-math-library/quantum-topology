/-
Lemmas only: test points for the thin triangles at the crossings of two waves.
-/
import Canon.Lemmas.FloerApplications.Signs.Finger.Proofs.FingerRegions
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Supply.Proofs.ThinTriangles
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.TriangleConfined
import Canon.Lemmas.FloerAnalysis.Diag.Regions
import Canon.Lemmas.FloerAnalysis.ISO.BandPeriodicClasses

/-!
# Test points for thin triangles

Three families of closed curves that cross in pairs and have no common point are locally two
families, so on a compact surface finitely many points meet every region they leave, and these can
be chosen off a given set with empty interior and off given closed sets.  At two waves of bands in
a part of the surface the regions at the top crossings are then thin triangles there, for every set
of test points that holds these finitely many and misses the regions, whichever wave comes first.

## Main results

* `FloerTheory.BorderedUniqueness.exists_finite_thinMarks`: the points.
* `FloerTheory.BorderedUniqueness.exists_isThinTriangles_of_waveRegions`: the thin triangles.
-/

open Set Function Filter Metric Complex HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
  Manifold3
open FloerAnalysis.Isotopy (IsBandFamily bandCurve wave topPoint abs_wave_le)
open FarFloer.Signs (HasWaveRegion)
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {m : ℕ}
  {α β γ : Fin m → Circle → S}

/-- Near every point the part off three families without common point that cross in pairs is
covered by four preconnected sets off them. -/
theorem exists_preconnected_cover_of_three (hα : IsCurveFamily α) (hβ : IsCurveFamily β)
    (hγ : IsCurveFamily γ) (hab : Crosses α β) (hbc : Crosses β γ) (hac : Crosses α γ)
    (h3 : circleSet α ∩ circleSet β ∩ circleSet γ = ∅) (p : S) :
    ∃ U ∈ 𝓝 p, ∃ P : Bool × Bool → Set S,
      (∀ σ, IsPreconnected (P σ) ∧ P σ ⊆ (circleSet α ∪ circleSet β ∪ circleSet γ)ᶜ) ∧
        U \ (circleSet α ∪ circleSet β ∪ circleSet γ) ⊆ ⋃ σ, P σ := by
  have hcl : ∀ {a : Fin m → Circle → S}, IsCurveFamily a → IsOpen (circleSet a)ᶜ := fun ha =>
    (isClosed_iUnion_of_finite fun j =>
      (isCompact_range (ha.continuous j)).isClosed).isOpen_compl
  by_cases hc : p ∈ circleSet γ
  · by_cases hb : p ∈ circleSet β
    · refine Diag.exists_preconnected_cover_of_eventually hβ hγ hbc ?_
      filter_upwards [(hcl hα).mem_nhds fun ha => h3.le ⟨⟨ha, hb⟩, hc⟩] with x hx hxC
      exact hxC.elim (fun h => Or.inl (h.resolve_left hx)) Or.inr
    · refine Diag.exists_preconnected_cover_of_eventually hα hγ hac ?_
      filter_upwards [(hcl hβ).mem_nhds hb] with x hx hxC
      exact hxC.elim (fun h => Or.inl (h.resolve_right hx)) Or.inr
  · refine Diag.exists_preconnected_cover_of_eventually hα hβ hab ?_
    filter_upwards [(hcl hγ).mem_nhds hc] with x hx hxC
    exact hxC.resolve_right hx

/-- **The test points.**  In a set `U` finitely many points off the curves, off a set with empty
interior and off a closed set `K` meet every region that reaches out of `K` and stays in `U`. -/
theorem exists_finite_thinMarks [CompactSpace S] (hα : IsCurveFamily α) (hβ : IsCurveFamily β)
    (hγ : IsCurveFamily γ) (hab : Crosses α β) (hbc : Crosses β γ) (hac : Crosses α γ)
    (h3 : circleSet α ∩ circleSet β ∩ circleSet γ = ∅) {Z K : Set S}
    (hZi : interior Z = ∅) (hK : IsClosed K) (U : Set S) :
    ∃ Q : Set S, Q.Finite ∧ Q ⊆ U \ (Z ∪ K ∪ (circleSet α ∪ circleSet β ∪ circleSet γ)) ∧
      ∀ p ∈ (K ∪ (circleSet α ∪ circleSet β ∪ circleSet γ))ᶜ, ∃ q ∈ Q ∪ Uᶜ,
        q ∈ connectedComponentIn (circleSet α ∪ circleSet β ∪ circleSet γ)ᶜ p := by
  classical
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace ℂ S
  set C := circleSet α ∪ circleSet β ∪ circleSet γ
  obtain ⟨B, hB, -, -, hmeet⟩ := Diag.exists_finite_meets_compl (W := ∅)
    (exists_preconnected_cover_of_three hα hβ hγ hab hbc hac h3) finite_empty (empty_disjoint C)
  set pick : S → Set S := fun z =>
    if h : (connectedComponentIn Cᶜ z ∩ (U \ (Z ∪ K ∪ C))).Nonempty then {h.some} else ∅
    with hpick
  have hsub : ∀ z, pick z ⊆ connectedComponentIn Cᶜ z ∩ (U \ (Z ∪ K ∪ C)) := fun z => by
    simp only [hpick]
    split_ifs with h
    · exact singleton_subset_iff.2 h.some_mem
    · exact empty_subset _
  refine ⟨⋃ z ∈ B, pick z, hB.biUnion fun z _ => ?_,
    iUnion₂_subset fun z _ => (hsub z).trans inter_subset_right, fun p hp => ?_⟩
  · simp only [hpick]
    split_ifs <;> simp
  obtain ⟨z, hzB, hz⟩ := hmeet p fun h => hp (Or.inr h)
  have heq := connectedComponentIn_eq hz
  by_cases hU : connectedComponentIn Cᶜ p ⊆ U
  · have hCcl : IsClosed C := ((isClosed_iUnion_of_finite fun j =>
      (isCompact_range (hα.continuous j)).isClosed).union (isClosed_iUnion_of_finite fun j =>
      (isCompact_range (hβ.continuous j)).isClosed)).union (isClosed_iUnion_of_finite fun j =>
      (isCompact_range (hγ.continuous j)).isClosed)
    obtain ⟨q, ⟨hq, hqK⟩, hqZ⟩ : ((connectedComponentIn Cᶜ p ∩ Kᶜ) ∩ Zᶜ).Nonempty :=
      (interior_eq_empty_iff_dense_compl.1 hZi).inter_open_nonempty _
        (hCcl.isOpen_compl.connectedComponentIn.inter hK.isOpen_compl)
        ⟨p, mem_connectedComponentIn fun h => hp (Or.inr h), fun h => hp (Or.inl h)⟩
    have hne : (connectedComponentIn Cᶜ z ∩ (U \ (Z ∪ K ∪ C))).Nonempty :=
      ⟨q, heq ▸ hq, hU hq, fun h => h.elim (fun h => h.elim hqZ hqK)
        fun h => connectedComponentIn_subset _ _ hq h⟩
    exact ⟨hne.some, Or.inl (mem_iUnion₂.2 ⟨z, hzB, by simp [hpick, hne]⟩),
      heq.symm ▸ hne.some_mem.1⟩
  · obtain ⟨q, hq, hqU⟩ := not_subset.1 hU
    exact ⟨q, Or.inr hqU, hq⟩

omit [RiemannSurface S] in
/-- The circle of a wave is smooth in the angle. -/
theorem contMDiff_bandCurve_exp {K₀ : Set S} {G : Fin m → ℝ × ℝ → S} (hG : IsBandFamily K₀ G)
    (v : ℝ × ℝ) (i : Fin m) :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => bandCurve G v i (Circle.exp θ) := by
  have he : (fun θ : ℝ => bandCurve G v i (Circle.exp θ)) = fun θ => G i (θ, wave v θ) :=
    funext fun θ => Manifold.circleDescent_exp (γ := Isotopy.waveGraph G v i)
      (fun s => by simp only [Isotopy.waveGraph, Isotopy.periodic_wave _ s, (hG.isBand i).periodic])
      θ
  rw [he]
  exact (hG.isBand i).contMDiff.comp (contDiff_id.prodMk (by unfold wave; fun_prop)).contMDiff

/-- **Thin triangles at two waves.**  Regions at the top crossings of two waves in bands inside
`U`, one in each band, are thin triangles for the test points of a finite set and any others off
them. -/
theorem exists_isThinTriangles_of_waveRegions [CompactSpace S] [Nonempty S] {K₀ : Set S}
    {G : Fin m → ℝ × ℝ → S} (hG : IsBandFamily K₀ G) {v v' : ℝ × ℝ} (hv : |v.1| + |v.2| < 1)
    (hv' : |v'.1| + |v'.2| < 1) {ε : ℝ} (hα : IsCurveFamily α)
    (hαs : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => α k (Circle.exp θ))
    (hab : Crosses α (bandCurve G v)) (hbc : Crosses (bandCurve G v) (bandCurve G v'))
    (hac : Crosses α (bandCurve G v'))
    (h3 : circleSet α ∩ circleSet (bandCurve G v) ∩ circleSet (bandCurve G v') = ∅)
    (σ : Equiv.Perm (Fin m)) {x y : Fin m → S}
    (hreg : ∀ k, HasWaveRegion G α ε v v' k (σ k) (x k) (y k)) {U : Set S}
    (hGU : ∀ i (q : ℝ × ℝ), |q.2| < 1 → G i q ∈ U) {Z : Set S} (hZi : interior Z = ∅) :
    ∃ (Ψ : Fin m → C(closedBall (0 : ℂ) 1, S)) (Q : Set S), Q.Finite ∧
      Q ⊆ U \ (Z ∪ (circleSet α ∪ circleSet (bandCurve G v) ∪ circleSet (bandCurve G v'))) ∧
      (∀ k, Disjoint (range (Ψ k)) Q) ∧ (∀ k, Injective (Ψ k)) ∧
      (∀ k z, Ψ k z ∈ G (σ k) '' {q | |q.2| < 1}) ∧
      ∀ P, Q ⊆ P → (∀ k, Disjoint (range (Ψ k)) P) →
        IsThinTriangles U P α (bandCurve G v ∘ σ) (bandCurve G v' ∘ σ) x
          (fun k => topPoint G v v' (σ k)) y Ψ := by
  choose S' E Φ Ψ φ hT hS hx hy hθ using hreg
  have hperm : ∀ w : ℝ × ℝ, circleSet (bandCurve G w ∘ σ) = circleSet (bandCurve G w) :=
    fun w => σ.surjective.iUnion_comp fun k => range (bandCurve G w k)
  have hfam : ∀ {w : ℝ × ℝ}, |w.1| + |w.2| < 1 → IsCurveFamily (bandCurve G w ∘ σ) := fun hw =>
    have h := hG.isCurveFamily_bandCurve hw
    ⟨fun k => h.injective _, h.disjoint.comp_of_injective σ.injective, fun k => h.contMDiff _,
      fun k s => h.velocity_ne_zero _ s⟩
  -- a wave meets a region only in the band of the region
  have hindex : ∀ k j, ∀ q : ℝ × ℝ, |q.2| < 1 → G j q ∈ S' k → j = σ k := fun k j q hq h => by
    obtain ⟨r, ⟨hr, -⟩, hrq⟩ := hS k h
    exact hG.eq_of_apply_eq j (σ k) q r hq hr hrq.symm
  have hband : ∀ {w : ℝ × ℝ}, |w.1| + |w.2| < 1 → ∀ k, ∀ p ∈ S' k,
      p ∈ circleSet (bandCurve G w ∘ σ) → p ∈ range (bandCurve G w (σ k)) := by
    intro w hw k p hp h
    rw [hperm] at h
    obtain ⟨j, hj⟩ := mem_iUnion.1 h
    obtain ⟨t, ht⟩ := (hG.range_bandCurve w j).le hj
    rwa [← hindex k j _ ((abs_wave_le w t).trans_lt hw) (ht ▸ hp)]
  have hdisj : Pairwise (onFun Disjoint S') := fun k l hkl => disjoint_left.2 fun p hpk hpl => by
    obtain ⟨r, ⟨hr, -⟩, rfl⟩ := hS k hpk
    exact hkl (σ.injective (hindex l (σ k) r hr hpl))
  have hKc : IsClosed (⋃ k, S' k) := isClosed_iUnion_of_finite fun k =>
    IsCompact.isClosed ((hT k).region.image_eq ▸
      (isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn (hT k).region.inv_continuousOn)
  obtain ⟨Q, hQ, hQU, hmeet⟩ := exists_finite_thinMarks hα (hG.isCurveFamily_bandCurve hv)
    (hG.isCurveFamily_bandCurve hv') hab hbc hac h3 hZi hKc U
  set Ψ' : Fin m → C(closedBall (0 : ℂ) 1, S) := fun k => ⟨fun z => Ψ k z,
    (hT k).region.inv_continuousOn.comp_continuous continuous_subtype_val fun z => z.2⟩
  have hmem : ∀ k z, Ψ' k z ∈ S' k := fun k z => (hT k).region.inv_mapsTo z.2
  refine ⟨Ψ', Q, hQ, fun q hq => ⟨(hQU hq).1, fun h => (hQU hq).2 (h.imp Or.inl id)⟩,
    fun k => disjoint_left.2 ?_,
    fun k z z' h => Subtype.ext ((((hT k).region.right_inv _ z.2).symm.trans
      (congrArg (Φ k) h)).trans ((hT k).region.right_inv _ z'.2)),
    fun k z => ?_, fun P hQP hP => ?_⟩
  · rintro _ ⟨z, rfl⟩ hq
    exact (hQU hq).2 (Or.inl (Or.inr (mem_iUnion.2 ⟨k, hmem k z⟩)))
  · obtain ⟨r, ⟨hr, -⟩, hrz⟩ := hS k (hmem k z)
    exact ⟨r, hr, hrz⟩
  have hsurj : ∀ k, ∀ p ∈ S' k, ∃ z, Ψ' k z = p := fun k p hp => by
    obtain ⟨z, hz, hzp⟩ := (hT k).region.image_eq.symm ▸ hp
    exact ⟨⟨z, hz⟩, hzp⟩
  have hdense : (⋃ k, S' k)ᶜ ⊆ closure ((⋃ k, S' k) ∪
      (circleSet α ∪ circleSet (bandCurve G v) ∪ circleSet (bandCurve G v')))ᶜ := by
    have h := dense_compl_iUnion_curves hα (hG.isCurveFamily_bandCurve hv)
      (hG.isCurveFamily_bandCurve hv')
    simp only [comp_apply, iUnion_union_distrib] at h
    rw [compl_union]
    exact h.open_subset_closure_inter hKc.isOpen_compl
  have hthin := isThinTriangles_of_translateRegions (U := U) (P := P)
    (β := bandCurve G v ∘ σ) (γ := bandCurve G v' ∘ σ) hT hdisj
    (fun k p hp h => h.imp (hband hv k p hp) (hband hv' k p hp)) hα (hfam hv) (hfam hv')
    (fun k c hc => ?_) (fun i j s t h => hab i (σ j) s t h)
    (fun i j s t h => hbc (σ i) (σ j) s t h) (fun i j s t h => hac i (σ j) s t h)
    (by simpa only [hperm] using h3)
    (fun k p hp => ?_) (fun k => disjoint_left.2 fun p hp hpP => ?_) hdense
    (fun p hp h => hp (Or.inr (by simpa only [hperm] using h)))
    fun p hp => by
      obtain ⟨q, hq, hqc⟩ := hmeet p hp
      exact ⟨q, hq.imp (fun h => hQP h) id, by simpa only [hperm] using hqc⟩
  · rwa [funext hx, funext hθ, funext hy] at hthin
  · rcases hc with rfl | rfl | rfl
    · exact hαs k
    all_goals exact contMDiff_bandCurve_exp hG _ (σ k)
  · obtain ⟨r, ⟨hr, -⟩, rfl⟩ := hS k hp
    exact hGU _ r hr
  · obtain ⟨z, rfl⟩ := hsurj k p hp
    exact disjoint_left.1 (hP k) ⟨z, rfl⟩ hpP

end FloerTheory.BorderedUniqueness
