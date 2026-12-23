/-
The discs at the vertices of the triangles cut off by a falling curve are seen at the test points.
-/
import Canon.Lemmas.FloerAnalysis.Stab.DiscAvoidance
import Canon.Lemmas.FloerAnalysis.TRI.Proofs.TriangleLimitAtComplexStructure
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.Proofs.CutTriangleClass
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.Proofs.WindingDiagDiscs

/-!
# Discs at the vertices of cut triangles

A holomorphic disc of `Sym^d(j)` between two families of a cut position with an end at one of the
three vertices, of multiplicity zero at the test points, has one component in each band, and the
lift of each to the strip has its boundary on two of the edges.  From every point where the lift
may lie a path avoids the two edges and leaves that region, so the lift is constant: every
non-constant such disc has a positive multiplicity at a test point.

## Main results

* `FloerAnalysis.Surgery.WindingFrame.IsCutPosition.hasPositiveDiscsAt_start`,
  `hasPositiveDiscsAt_top`, `hasPositiveDiscsAt_core`: the discs at the three vertices.
-/

open scoped Manifold ContDiff Topology Real
open Set Function Filter Metric HeegaardFloer Manifold3 SymmetricProductSpace

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Surgery.WindingFrame

open _root_.FloerAnalysis
open FurtherProofs.RationalSurgery
open _root_.FloerAnalysis.Isotopy
  (IsBand mem_bandStrip mapsTo_graphTriangle graphTriangle cutTriangle)

variable {N : ℕ} {M : MultiDiagram N} {F : WindingFrame M.Surface M.d} {σ : Fin M.d → Circle}
  {C : ℝ → ℝ} {L θ : ℝ} {i j l : Fin N} (hP : F.IsCutPosition (M.curve j) σ C L θ)
  (hi : M.curve i = F.lower) (hl : M.curve l = F.core)
  (hw : ∀ k m, M.w k ∉ F.band m '' F.cutRegion σ C L θ m)

include hP hw in
/-- Discs at a vertex over points of the triangles are seen at the test points when every confined
lift from such a point with boundary on the two families is constant. -/
theorem IsCutPosition.hasPositiveDiscsAt_of_confined {p₁ p₂ : Fin N} {g : M.Generator p₁ p₂}
    {e : Fin M.d → ℝ × ℝ} (he : ∀ m, e m ∈ F.cutRegion σ C L θ m)
    (hg : g.1 = SymmetricProductSpace.mk fun m => F.band m (e m))
    (hedge : ∀ (m : Fin M.d) (w : ℂ → ℝ × ℝ) (z₀ : ℂ), (z₀ = -Complex.I ∨ z₀ = Complex.I) →
      ContinuousOn w (closedBall 0 1) → MapsTo w (closedBall 0 1) bandStrip →
      (∀ z ∈ closedBall (0 : ℂ) 1, |(w z).2| ≤ 1 / 2) → w z₀ = e m →
      (∀ z : ℂ, ‖z‖ = 1 → 0 ≤ z.re → F.band m (w z) ∈ circleSet (M.curve p₁)) →
      (∀ z : ℂ, ‖z‖ = 1 → z.re ≤ 0 → F.band m (w z) ∈ circleSet (M.curve p₂)) →
      ∃ Γ : Set (ℝ × ℝ), (∀ z : ℂ, ‖z‖ = 1 → w z ∈ Γ) ∧ interior Γ = ∅ ∧
        ∀ p ∈ {p : ℝ × ℝ | |p.2| ≤ 1 / 2 ∧ (m ≠ F.μ → p ∈ F.cutRegion σ C L θ m)}, p ∉ Γ →
          ∃ Z, IsPreconnected Z ∧ p ∈ Z ∧ Disjoint Z Γ ∧
            ¬ Z ⊆ {p : ℝ × ℝ | |p.2| ≤ 1 / 2 ∧ (m ≠ F.μ → p ∈ F.cutRegion σ C L θ m)}) :
    M.HasPositiveDiscsAt (F.cutTestPoints σ C L θ) g := by
  intro q q' φ hq u hu hne
  by_contra hno
  push Not at hno
  have hoff : ∀ p ∈ F.cutTestPoints σ C L θ, ∀ c,
      p ∉ (range ∘ M.curve p₁) c ∧ p ∉ (range ∘ M.curve p₂) c := fun p hp c =>
    ⟨M.notMem_circle (cutTestPoints_subset hw hp).1 p₁ c,
      M.notMem_circle (cutTestPoints_subset hw hp).1 p₂ c⟩
  have hmult : ∀ p ∈ F.cutTestPoints σ C L θ,
      HasClassMultiplicity SymmetricProductSpace.mk (range ∘ M.curve p₁)
        (range ∘ M.curve p₂) p φ 0 := fun p hp => by
    obtain ⟨n, hn⟩ := CLS.exists_hasClassMultiplicity (fun c => (hoff p hp c).1)
      (fun c => (hoff p hp c).2) φ
    have hle : n ≤ 0 := not_lt.1 fun h => hno p hp n h hn
    have hnn : 0 ≤ n := MultiAnalyticData.disc_multiplicity_nonneg_complexStructure hu (fun h => by
      obtain ⟨c, hc | hc⟩ := mem_iUnion.1 h
      exacts [(hoff p hp c).1 hc, (hoff p hp c).2 hc]) hn
    obtain rfl : n = 0 := le_antisymm hle hnn
    exact hn
  obtain ⟨-, hW, hφ, hhol⟩ := hu
  have havoid : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ < 1 →
      ∀ p ∈ F.cutTestPoints σ C L θ, p ∉ points (u z) := fun z _ p hp =>
    Stab.notMem_points_of_multiplicity_zero (fun c => (hoff p hp c).1) (fun c => (hoff p hp c).2)
      ⟨univ, isOpen_univ, fun _ _ => trivial, fun _ _ _ _ _ => rfl⟩ hW hhol
      (hφ.symm ▸ hmult p hp) z
  obtain ⟨z₀, hz₀, hstart⟩ : ∃ z₀ : ℂ, (z₀ = -Complex.I ∨ z₀ = Complex.I) ∧
      ∀ z : closedBall (0 : ℂ) 1, (z : ℂ) = z₀ →
        u z = SymmetricProductSpace.mk fun m => F.band m (e m) := by
    rcases hq with rfl | rfl
    · exact ⟨_, Or.inl rfl, fun z hz => (hW.1 z hz).trans hg⟩
    · exact ⟨_, Or.inr rfl, fun z hz => (hW.2.1 z hz).trans hg⟩
  have hz₀b : z₀ ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2
    (by rcases hz₀ with rfl | rfl <;> simp)
  obtain ⟨f, hfc, hfK, hfd, hfu, hfp⟩ := exists_components_of_avoids hP.isCompact_image
    hP.disjoint_regions (hhol : IsHolomorphicDisk 𝓘(ℝ, Fin M.d → ℂ) StandardDisk.smulI u)
    (p₀ := fun m => F.band m (e m)) (fun m => ⟨_, he m, rfl⟩) hz₀b hstart
    (fun s hs => closure_mono subset_union_right
      (M.dense_compl_curves.open_subset_closure_inter hP.isOpen_cutOutside hs)) havoid
  have hconst : ∀ (m : Fin M.d) (z z' : closedBall (0 : ℂ) 1), f m z = f m z' := by
    intro m z z'
    obtain ⟨w, hwc, hws, hwf, hwe, hwM⟩ := hP.exists_lift (hfc m) (hfK m) hz₀b (he m)
      (hfp ⟨z₀, hz₀b⟩ _ (fun m' => ⟨_, he m', rfl⟩) (hstart ⟨z₀, hz₀b⟩ rfl) m).symm
    have hedges : ∀ {k : Fin N} (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) 1),
        u ⟨z, hz⟩ ∈ torus (range ∘ M.curve k) →
        F.band m (w z) ∈ circleSet (M.curve k) := fun z hz h =>
      mem_circleSet_of_mem_torus h (by rw [hfu, hwf z hz]; exact mem_points_mk.2 ⟨m, rfl⟩)
    obtain ⟨Γ, hb, hΓ, hesc⟩ := hedge m w z₀ hz₀ hwc hws (fun x hx => (hwM hx).1) hwe
      (fun z hz hre => hedges z (mem_closedBall_zero_iff.2 hz.le) (hW.2.2.1 ⟨z, _⟩ hz hre))
      (fun z hz hre => hedges z (mem_closedBall_zero_iff.2 hz.le) (hW.2.2.2 ⟨z, _⟩ hz hre))
    rw [← hwf z z.2, ← hwf z' z'.2]
    refine (F.isBand m).comp_eq_of_confined hwc hws (fun x hx => ?_) hwM hb hΓ hesc z.2 z'.2
    exact (hfd m x hx).congr_of_eventuallyEq
      (mem_of_superset (closedBall_mem_nhds_of_mem hx) hwf)
  obtain ⟨z, z', hzz⟩ := hne
  exact hzz ((hfu z).trans
    ((congrArg SymmetricProductSpace.mk (funext fun m => hconst m z z')).trans (hfu z').symm))

include hP hi hw in
/-- The discs at the crossing of the family with the lower circles are seen. -/
theorem IsCutPosition.hasPositiveDiscsAt_start {x : M.Generator i j}
    (hx : x.1 = SymmetricProductSpace.mk fun m =>
      F.band m (F.cutLevel σ L m, F.cutHeight σ L θ m)) :
    M.HasPositiveDiscsAt (F.cutTestPoints σ C L θ) x := by
  refine hP.hasPositiveDiscsAt_of_confined hw
    (e := fun m => (F.cutLevel σ L m, F.cutHeight σ L θ m)) (fun m => ?_) hx
    fun m w z₀ hz₀ hwc hws hwh hwe hA hB => ?_
  · obtain ⟨Ψ, hΨ⟩ := hP.exists_piece m
    exact hΨ.apply_x ▸ hΨ.bijOn.mapsTo (by simp)
  set l₀ := F.cutLevel σ L m with hl₀
  have hz₀1 : ‖z₀‖ = 1 ∧ z₀.re = 0 := by rcases hz₀ with rfl | rfl <;> simp
  have hwA : ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ z.re → (w z).1 = l₀ := fun z hz hre => by
    have hs : {z : ℂ | ‖z‖ = 1 ∧ 0 ≤ z.re} ⊆ closedBall (0 : ℂ) 1 := fun z h =>
      mem_closedBall_zero_iff.2 h.1.le
    rw [F.fst_eq_of_lower m isPreconnected_rightArc (hwc.mono hs) (hws.mono_left hs)
      (fun z h => hi ▸ hA z h.1 h.2) (x := z) (y := z₀) ⟨hz, hre⟩ ⟨hz₀1.1, hz₀1.2.ge⟩, hwe]
  have hup : ∀ (Γ : Set (ℝ × ℝ)) {p : ℝ × ℝ},
      (∀ r ∈ uIcc p.2 (3 / 4), (p.1, r) ∉ Γ) ∨ (∀ r ∈ uIcc p.2 (-(3 / 4)), (p.1, r) ∉ Γ) →
      ∃ Z, IsPreconnected Z ∧ p ∈ Z ∧ Disjoint Z Γ ∧
        ¬ Z ⊆ {p : ℝ × ℝ | |p.2| ≤ 1 / 2 ∧ (m ≠ F.μ → p ∈ F.cutRegion σ C L θ m)} := by
    rintro Γ p (h | h)
    all_goals
      exact exists_preconnected_escape (γ := fun r => (p.1, r))
        (continuous_const.prodMk continuous_id).continuousOn rfl h (fun h' => by norm_num at h')
  have hs : {z : ℂ | ‖z‖ = 1 ∧ z.re ≤ 0} ⊆ closedBall (0 : ℂ) 1 := fun z h =>
    mem_closedBall_zero_iff.2 h.1.le
  rcases eq_or_ne m F.μ with rfl | hm
  · refine ⟨{p | p.1 = l₀} ∪ {p | p.1 = C p.2}, fun z hz => ?_, ?_, fun p hp hpΓ => ?_⟩
    · rcases le_total 0 z.re with hre | hre
      · exact Or.inl (hwA z hz hre)
      · have h := hP.fst_eq isPreconnected_leftArc (hwc.mono hs) (fun z h => hwh z (hs h))
          (fun z h => hB z h.1 h.2) (x := z) (y := z₀) ⟨hz, hre⟩ ⟨hz₀1.1, hz₀1.2.le⟩
        rw [hwe] at h
        simp only [hl₀, cutLevel, cutHeight, if_pos, (hP.eq_iff θ).2 rfl, sub_self] at h
        exact Or.inr (sub_eq_zero.1 h)
    · rw [interior_union_isClosed_of_interior_empty
        (isClosed_eq continuous_fst continuous_const) (interior_fst_graph_eq_empty _)]
      exact interior_fst_graph_eq_empty fun _ => l₀
    · simp only [mem_union, mem_ofPred_eq, not_or] at hpΓ
      refine hup _ ?_
      have h3 := abs_le.1 hp.1
      rcases lt_or_gt_of_ne hpΓ.2 with h | h
      · refine Or.inr fun r hr => ?_
        rw [uIcc_of_ge (by linarith)] at hr
        simp only [mem_union, mem_ofPred_eq, not_or]
        exact ⟨hpΓ.1, (h.trans_le (hP.antitone hr.2)).ne⟩
      · refine Or.inl fun r hr => ?_
        rw [uIcc_of_le (by linarith)] at hr
        simp only [mem_union, mem_ofPred_eq, not_or]
        exact ⟨hpΓ.1, (lt_of_le_of_lt (hP.antitone hr.1) h).ne'⟩
  · refine ⟨{p | p.1 = l₀} ∪ {p | p.2 = translateHeight p.1}, fun z hz => ?_, ?_,
      fun p hp hpΓ => ?_⟩
    · rcases le_total 0 z.re with hre | hre
      · exact Or.inl (hwA z hz hre)
      · exact Or.inr (hP.snd_eq hm (hwh z (hs ⟨hz, hre⟩)) (hB z hz hre))
    · rw [interior_union_isClosed_of_interior_empty
        (isClosed_eq continuous_fst continuous_const) (interior_snd_graph_eq_empty _)]
      exact interior_fst_graph_eq_empty fun _ => l₀
    · simp only [mem_union, mem_ofPred_eq, not_or] at hpΓ
      refine hup _ ?_
      have h3 := abs_le.1 hp.1
      rcases lt_or_gt_of_ne hpΓ.2 with h | h
      · refine Or.inr fun r hr => ?_
        rw [uIcc_of_ge (by linarith)] at hr
        simp only [mem_union, mem_ofPred_eq, not_or]
        exact ⟨hpΓ.1, (hr.2.trans_lt h).ne⟩
      · refine Or.inl fun r hr => ?_
        rw [uIcc_of_le (by linarith)] at hr
        simp only [mem_union, mem_ofPred_eq, not_or]
        exact ⟨hpΓ.1, (h.trans_le hr.1).ne'⟩

include hP hi hl hw in
/-- The discs at the generator of the lower circles and the cores are seen. -/
theorem IsCutPosition.hasPositiveDiscsAt_core {v : M.Generator i l}
    (hv : v.1 = SymmetricProductSpace.mk fun m => F.band m (F.cutLevel σ L m, 0)) :
    M.HasPositiveDiscsAt (F.cutTestPoints σ C L θ) v := by
  refine hP.hasPositiveDiscsAt_of_confined hw
    (e := fun m => (F.cutLevel σ L m, 0)) (fun m => ?_) hv
    fun m w z₀ hz₀ hwc hws _ hwe hA hC => ?_
  · obtain ⟨Ψ, hΨ⟩ := hP.exists_piece m
    exact hΨ.apply_v ▸ hΨ.bijOn.mapsTo (by simp)
  set l₀ := F.cutLevel σ L m
  have hz₀1 : ‖z₀‖ = 1 ∧ z₀.re = 0 := by rcases hz₀ with rfl | rfl <;> simp
  refine ⟨{p | p.1 = l₀} ∪ {p | p.2 = (fun _ : ℝ => (0 : ℝ)) p.1}, fun z hz => ?_, ?_,
    fun p hp hpΓ => ?_⟩
  · rcases le_total 0 z.re with hre | hre
    · have hs : {z : ℂ | ‖z‖ = 1 ∧ 0 ≤ z.re} ⊆ closedBall (0 : ℂ) 1 := fun z h =>
        mem_closedBall_zero_iff.2 h.1.le
      refine Or.inl ?_
      show (w z).1 = l₀
      rw [F.fst_eq_of_lower m isPreconnected_rightArc (hwc.mono hs) (hws.mono_left hs)
        (fun z h => hi ▸ hA z h.1 h.2) (x := z) (y := z₀) ⟨hz, hre⟩ ⟨hz₀1.1, hz₀1.2.ge⟩, hwe]
    · exact Or.inr (F.snd_eq_zero_of_core m (hws (mem_closedBall_zero_iff.2 hz.le))
        (hl ▸ hC z hz hre))
  · exact (interior_union_isClosed_of_interior_empty (isClosed_eq continuous_fst continuous_const)
      (interior_snd_graph_eq_empty fun _ => (0 : ℝ))).trans (interior_fst_graph_eq_empty fun _ =>
        l₀)
  · simp only [mem_union, mem_ofPred_eq, not_or] at hpΓ
    have h3 := abs_le.1 hp.1
    rcases lt_or_gt_of_ne hpΓ.2 with h | h
    · refine exists_preconnected_escape (γ := fun r => (p.1, r))
        (continuous_const.prodMk continuous_id).continuousOn rfl (r₁ := -(3 / 4))
        (fun r hr => ?_) (fun h' => by norm_num at h')
      rw [uIcc_of_ge (by linarith)] at hr
      simp only [mem_union, mem_ofPred_eq, not_or]
      exact ⟨hpΓ.1, (hr.2.trans_lt h).ne⟩
    · refine exists_preconnected_escape (γ := fun r => (p.1, r))
        (continuous_const.prodMk continuous_id).continuousOn rfl (r₁ := 3 / 4)
        (fun r hr => ?_) (fun h' => by norm_num at h')
      rw [uIcc_of_le (by linarith)] at hr
      simp only [mem_union, mem_ofPred_eq, not_or]
      exact ⟨hpΓ.1, (h.trans_le hr.1).ne'⟩

include hP hl hw in
/-- The discs at the crossing of the family with the cores are seen: over the other bands a path
along a multiple of the translate leaves the triangle. -/
theorem IsCutPosition.hasPositiveDiscsAt_top {y : M.Generator j l}
    (hy : y.1 = SymmetricProductSpace.mk fun m => F.band m (F.cutVertex C m, 0)) :
    M.HasPositiveDiscsAt (F.cutTestPoints σ C L θ) y := by
  refine hP.hasPositiveDiscsAt_of_confined hw
    (e := fun m => (F.cutVertex C m, 0)) (fun m => ?_) hy
    fun m w z₀ hz₀ hwc hws hwh hwe hB hC => ?_
  · obtain ⟨Ψ, hΨ⟩ := hP.exists_piece m
    exact hΨ.apply_y ▸ hΨ.bijOn.mapsTo (by simp)
  have hz₀1 : ‖z₀‖ = 1 ∧ z₀.re = 0 := by rcases hz₀ with rfl | rfl <;> simp
  have hwC : ∀ z : ℂ, ‖z‖ = 1 → z.re ≤ 0 → (w z).2 = 0 := fun z hz hre =>
    F.snd_eq_zero_of_core m (hws (mem_closedBall_zero_iff.2 hz.le)) (hl ▸ hC z hz hre)
  rcases eq_or_ne m F.μ with rfl | hm
  · have hs : {z : ℂ | ‖z‖ = 1 ∧ 0 ≤ z.re} ⊆ closedBall (0 : ℂ) 1 := fun z h =>
      mem_closedBall_zero_iff.2 h.1.le
    refine ⟨{p | p.1 = C p.2} ∪ {p | p.2 = (fun _ : ℝ => (0 : ℝ)) p.1},
      fun z hz => ?_, ?_, fun p hp hpΓ => ?_⟩
    · rcases le_total 0 z.re with hre | hre
      · have h := hP.fst_eq isPreconnected_rightArc (hwc.mono hs) (fun z h => hwh z (hs h))
          (fun z h => hB z h.1 h.2) (x := z) (y := z₀) ⟨hz, hre⟩ ⟨hz₀1.1, hz₀1.2.ge⟩
        rw [hwe, cutVertex, if_pos rfl, sub_self, sub_eq_zero] at h
        exact Or.inl h
      · exact Or.inr (hwC z hz hre)
    · exact (interior_union_isClosed_of_interior_empty (isClosed_eq continuous_fst
        (hP.contDiff.continuous.comp continuous_snd))
        (interior_snd_graph_eq_empty fun _ => (0 : ℝ))).trans (interior_fst_graph_eq_empty C)
    · simp only [mem_union, mem_ofPred_eq, not_or] at hpΓ
      have h3 := abs_le.1 hp.1
      set c := p.1 - C p.2
      have hc : c ≠ 0 := sub_ne_zero.2 hpΓ.1
      set γ : ℝ → ℝ × ℝ := fun r => (C r + c, r)
      have hγ : Continuous γ := (hP.contDiff.continuous.add continuous_const).prodMk continuous_id
      have h₀ : γ p.2 = p := Prod.ext (by simp [γ, c]) rfl
      rcases lt_or_gt_of_ne hpΓ.2 with h | h
      · refine exists_preconnected_escape (r₁ := -(3 / 4)) hγ.continuousOn h₀ (fun r hr => ?_)
          (fun h' => by norm_num [γ] at h')
        rw [uIcc_of_ge (by linarith)] at hr
        simp only [mem_union, mem_ofPred_eq, not_or, γ, add_eq_left]
        exact ⟨hc, (hr.2.trans_lt h).ne⟩
      · refine exists_preconnected_escape (r₁ := 3 / 4) hγ.continuousOn h₀ (fun r hr => ?_)
          (fun h' => by norm_num [γ] at h')
        rw [uIcc_of_le (by linarith)] at hr
        simp only [mem_union, mem_ofPred_eq, not_or, γ, add_eq_left]
        exact ⟨hc, (h.trans_le hr.1).ne'⟩
  · refine ⟨{p | p.2 = translateHeight p.1} ∪ {p | p.2 = (fun _ : ℝ => (0 : ℝ)) p.1},
      fun z hz => ?_, ?_, fun p hp hpΓ => ?_⟩
    · rcases le_total 0 z.re with hre | hre
      · exact Or.inl (hP.snd_eq hm (hwh z (mem_closedBall_zero_iff.2 hz.le)) (hB z hz hre))
      · exact Or.inr (hwC z hz hre)
    · exact (interior_union_isClosed_of_interior_empty
        (isClosed_eq continuous_snd (translateHeight_spec.1.continuous.comp continuous_fst))
        (interior_snd_graph_eq_empty fun _ => (0 : ℝ))).trans
        (interior_snd_graph_eq_empty translateHeight)
    · simp only [mem_union, mem_ofPred_eq, not_or] at hpΓ
      obtain ⟨hL, hLπ⟩ := hP.level_mem_of_ne hm
      set l₀ := F.cutLevel σ L m
      have hpT : p ∈ graphTriangle translateHeight l₀ := by
        have := hp.2 hm
        rwa [cutRegion, if_neg hm] at this
      have hh : translateHeight p.1 ≠ 0 := fun h => hpΓ.2 (by simpa [h] using hpT.2)
      have hπ := Real.pi_pos
      have hsπ : p.1 ≠ π := fun h => hh (by rw [h, translateHeight, Real.sin_pi, zero_div])
      obtain ⟨s₁, hs₁, hout⟩ : ∃ s₁ : ℝ,
          uIcc p.1 s₁ ⊆ Ioo 0 (2 * π) \ {π} ∧ s₁ ∉ uIcc l₀ π := by
        have hs := hpT.1
        rcases lt_or_gt_of_ne hLπ with h | h
        · rw [uIcc_of_le h.le] at hs
          refine ⟨l₀ / 2, fun r hr => ?_, ?_⟩
          · rw [uIcc_of_ge (by linarith [hL.1, hs.1])] at hr
            have := lt_of_le_of_ne hs.2 hsπ
            exact ⟨⟨by linarith [hL.1, hr.1], by linarith [hr.2]⟩,
              fun hrπ : r = π => by linarith [hr.2]⟩
          · rw [uIcc_of_le h.le, mem_Icc]
            exact fun h' => by linarith [h'.1, hL.1]
        · rw [uIcc_of_ge h.le] at hs
          refine ⟨(l₀ + 2 * π) / 2, fun r hr => ?_, ?_⟩
          · rw [uIcc_of_le (by linarith [hL.2, hs.2])] at hr
            have := lt_of_le_of_ne hs.1 hsπ.symm
            exact ⟨⟨by linarith [hr.1], by linarith [hL.2, hr.2]⟩,
              fun hrπ : r = π => by linarith [hr.1]⟩
          · rw [uIcc_of_ge h.le, mem_Icc]
            exact fun h' => by linarith [h'.2, hL.2]
      set c := p.2 / translateHeight p.1
      refine exists_preconnected_escape (γ := fun r => (r, c * translateHeight r))
        (continuous_id.prodMk (continuous_const.mul translateHeight_spec.1.continuous)).continuousOn
        (r₁ := s₁) (Prod.ext rfl (div_mul_cancel₀ _ hh)) (fun r hr => ?_) (fun h' => ?_)
      · have hr0 := translateHeight_ne_zero (hs₁ hr).1 (hs₁ hr).2
        simp only [mem_union, mem_ofPred_eq, not_or, mul_eq_zero, hr0, or_false]
        refine ⟨fun h => hpΓ.1 ?_, fun h => hpΓ.2 ?_⟩
        · rw [mul_eq_right₀ hr0] at h
          exact eq_of_div_eq_one h
        · exact ((div_eq_zero_iff.1 h).resolve_right hh)
      · have h'' := h'.2 hm
        rw [cutRegion, if_neg hm] at h''
        exact hout h''.1

end FurtherProofs.RationalSurgery.FloerAnalysis.Surgery.WindingFrame

end
