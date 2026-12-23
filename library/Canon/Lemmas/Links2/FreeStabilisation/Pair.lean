import Canon.Lemmas.FloerAnalysis.INV.PieceFamily
import Canon.Lemmas.FloerAnalysis.MOV.Transport
import Canon.Lemmas.Links2.AttachingCircles.Criteria
import Canon.Lemmas.Links2.FreeStabilisation.Component
import Canon.Lemmas.Links2.FreeStabilisation.Disc

/-!
# A small pair of circles added to a pointed diagram

Two round circles in a small disc of a pointed diagram, with centres to the left and to the right of
the centre of the disc, meet in two points. With the centre as a new basepoint they can be added to
the diagram.

## Main statements

* `Published2.Links.exists_disc_freePair`: the two circles, in a disc about a given point.
* `Published2.Links.exists_freePair`.
-/

namespace Published2.Links

open Set Metric Topology Function Matrix FloerAnalysis HeegaardFloer HeegaardFloer.CurveFamily
open scoped Manifold ContDiff ComplexConjugate

section Disc

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {φ : ℂ → S}

/-- A disc of radius `2` seen from a point `c` at distance at most `1 / 2` from its centre. -/
theorem disc_shift (hsm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ φ (ball 0 2))
    (hd : ∀ z ∈ ball (0 : ℂ) 2, Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ z))
    (hi : InjOn φ (ball 0 2)) {c : ℂ} (hc : ‖c‖ ≤ 1 / 2) :
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun z => φ (c + z)) (ball 0 (3 / 2)) ∧
      (∀ z ∈ ball (0 : ℂ) (3 / 2), Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z => φ (c + z)) z)) ∧
      InjOn (fun z => φ (c + z)) (ball 0 (3 / 2)) := by
  have hmem : ∀ z ∈ ball (0 : ℂ) (3 / 2), c + z ∈ ball (0 : ℂ) 2 := fun z hz => by
    rw [mem_ball_zero_iff] at hz ⊢
    linarith [norm_add_le c z]
  have hcs : ContDiff ℝ ∞ fun z : ℂ => c + z := contDiff_const.add contDiff_id
  refine ⟨hsm.comp hcs.contMDiff.contMDiffOn hmem, fun z hz => ?_, fun z hz w hw h =>
    add_left_cancel (hi (hmem z hz) (hmem w hw) h)⟩
  have h1 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ (c + z) :=
    (hsm.contMDiffAt (isOpen_ball.mem_nhds (hmem z hz))).mdifferentiableAt (by simp)
  have h2 := mfderiv_comp z h1 (hcs.contMDiff.mdifferentiable (by simp) z)
  have h3 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z => c + z) z = ContinuousLinearMap.id ℝ ℂ := by
    rw [mfderiv_eq_fderiv]
    exact ((hasFDerivAt_id z).const_add c).fderiv
  rw [h3] at h2
  have h4 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z => φ (c + z)) z = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ (c + z) := h2
  rw [h4]
  exact hd _ (hmem z hz)

/-- The velocity of the circle of radius `1` about `c` in a disc. -/
theorem velocity_discCircle (hsm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ φ (ball 0 2)) {c : ℂ}
    (hc : ‖c‖ ≤ 1 / 2) (s : Circle) :
    velocity (fun u : Circle => φ (c + u)) s =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ (c + s) ((s : ℂ) * Complex.I) := by
  have hmem : c + s ∈ ball (0 : ℂ) 2 := by
    rw [mem_ball_zero_iff]
    linarith [norm_add_le c s, s.norm_coe]
  have h1 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ (c + s) :=
    (hsm.contMDiffAt (isOpen_ball.mem_nhds hmem)).mdifferentiableAt (by simp)
  have h2 : HasDerivAt (fun θ : ℝ => c + (s * Circle.exp θ : Circle)) ((s : ℂ) * Complex.I) 0 := by
    have h3 := ((((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const Complex.I).cexp.const_mul
      (s : ℂ)).const_add c)
    simpa [Circle.coe_exp] using h3
  have h := h1.hasMFDerivAt.2
  set L : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ (c + s)
  simp only [writtenInExtChartAt, mfld_simps] at h
  have h3 : HasFDerivAt (chartAt ℂ (φ (c + s)) ∘ φ) L (c + s) := hasFDerivWithinAt_univ.1 h
  exact (h3.comp_hasDerivAt_of_eq (0 : ℝ) h2 (by simp)).deriv

/-- Add to a pointed set of attaching circles the circle of radius `1` about a point `c` near the
centre of a disc off the circles and the basepoints, with the centre of the disc as a new
basepoint. -/
theorem isPointedSet_vecCons_disc {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] {φ : ℂ → S}
    (hsm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ φ (ball 0 2))
    (hd : ∀ z ∈ ball (0 : ℂ) 2, Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ z))
    (hi : InjOn φ (ball 0 2)) (ho : ∀ B ⊆ ball (0 : ℂ) 2, IsOpen B → IsOpen (φ '' B))
    {n k : ℕ} {w : Fin k → S} {γ : Fin n → Circle → S}
    (h : Published2.AttachingCircles.IsPointedSet w γ)
    (hφ : Disjoint (φ '' ball 0 2) ((⋃ i, range (γ i)) ∪ range w)) {c : ℂ} (hc : ‖c‖ ≤ 1 / 2) :
    Published2.AttachingCircles.IsPointedSet (vecCons (φ 0) w)
      (vecCons (fun u : Circle => φ (c + u)) γ) := by
  have := SmoothEmbedding.isManifold_real S
  obtain ⟨hsm', hd', hi'⟩ := disc_shift hsm hd hi hc
  obtain ⟨⟨g, hS, hn⟩, ⟨hemb, hdis, havoid⟩, hcomp⟩ :=
    Published2.AttachingCircles.isPointedSet_iff.1 h
  have hmem : ∀ z ∈ closedBall (0 : ℂ) 1, c + z ∈ ball (0 : ℂ) 2 := fun z hz => by
    rw [mem_closedBall_zero_iff] at hz
    rw [mem_ball_zero_iff]
    linarith [norm_add_le c z]
  have hsub : closedBall (0 : ℂ) 1 ⊆ ball 0 (3 / 2) := closedBall_subset_ball (by norm_num)
  have hcirc : ∀ u : Circle, φ (c + u) ∈ φ '' ball 0 2 := fun u =>
    mem_image_of_mem φ (hmem u (by simp [u.norm_coe]))
  have hcγ : ∀ i, Disjoint (range fun u : Circle => φ (c + u)) (range (γ i)) := fun i => by
    rw [disjoint_left]
    rintro _ ⟨u, rfl⟩ hx
    exact disjoint_left.1 hφ (hcirc u) (Or.inl (mem_iUnion.2 ⟨i, hx⟩))
  refine Published2.AttachingCircles.isPointedSet_iff.2 ⟨⟨g, hS, by omega⟩,
    ⟨fun i => ?_, fun i j hij => ?_, fun i => ?_⟩, ?_⟩
  · cases i using Fin.cases with
    | zero =>
      have := INV.isSmoothEmbedding_comp_circle isOpen_ball hsm' hd' one_pos
        (sphere_subset_closedBall.trans hsub) (hi'.mono (sphere_subset_closedBall.trans hsub))
      simpa using this
    | succ i => exact hemb i
  · cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact absurd rfl hij
      | succ j => exact hcγ j
    | succ i =>
      cases j using Fin.cases with
      | zero => exact (hcγ i).symm
      | succ j => exact hdis fun h => hij (congrArg Fin.succ h)
  · have hr : range (vecCons (φ 0) w) = insert (φ 0) (range w) := by simp
    rw [hr, disjoint_insert_right]
    cases i using Fin.cases with
    | zero =>
      refine ⟨?_, ?_⟩
      · rintro ⟨u, hu⟩
        have h0 := hi (hmem u (by simp [u.norm_coe])) (mem_ball_self two_pos) hu
        rw [← neg_eq_iff_add_eq_zero] at h0
        linarith [u.norm_coe, norm_neg c, congrArg norm h0]
      · rw [disjoint_left]
        rintro _ ⟨u, rfl⟩ hx
        exact disjoint_left.1 hφ (hcirc u) (Or.inr hx)
    | succ i =>
      exact ⟨fun h0 => disjoint_left.1 hφ ⟨0, mem_ball_self two_pos, rfl⟩
        (Or.inl (mem_iUnion.2 ⟨i, h0⟩)), havoid i⟩
  · have himg : ∀ B ⊆ closedBall (0 : ℂ) 1, (fun z => φ (c + z)) '' B ⊆ φ '' ball 0 2 := by
      rintro B hB _ ⟨z, hz, rfl⟩
      exact ⟨c + z, hmem z (hB hz), rfl⟩
    refine existsUnique_mem_component_vecCons
      (isClosed_iUnion_of_finite fun i =>
        (isCompact_range (hemb i).isEmbedding.continuous).isClosed) hcomp
      (φ := fun z => φ (c + z)) (hsm'.continuousOn.mono hsub) (hi'.mono hsub) ?_
      (hφ.mono (himg _ subset_rfl) subset_union_left) (fun m hm => ?_) ?_
      ⟨-c, by rw [mem_ball_zero_iff, norm_neg]; linarith, by simp⟩
    · have := ho ((fun z => c + z) '' ball 0 1) ?_ ((Homeomorph.addLeft c).isOpenMap _ isOpen_ball)
      · rwa [image_image] at this
      · rintro _ ⟨z, hz, rfl⟩
        exact hmem z (ball_subset_closedBall hz)
    · exact disjoint_left.1 hφ (himg _ subset_rfl hm) (Or.inr ⟨m, rfl⟩)
    · ext x
      constructor
      · rintro ⟨u, rfl⟩
        exact ⟨u, by simp [u.norm_coe], rfl⟩
      · rintro ⟨z, hz, rfl⟩
        exact ⟨⟨z, hz⟩, rfl⟩

end Disc

/-- Let `U` be an open set off the circles and the basepoints of a pointed diagram. Every point `p`
of `U` is the centre of a smooth open disc of radius `2` in `U` such that the circles of radius `1`
about the points `-1 / 2` and `1 / 2` of the disc can be added to the diagram as a lower and an upper
circle, with `p` as a basepoint. They meet in two points. -/
theorem exists_disc_freePair (D : PointedDiagram) {U : Set D.Surface} (hU : IsOpen U)
    (hUD : Disjoint U ((⋃ i, range (D.lower i)) ∪ (⋃ j, range (D.upper j)) ∪ range D.w))
    {p : D.Surface} (hp : p ∈ U) :
    ∃ φ : ℂ → D.Surface, φ 0 = p ∧ ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ φ (ball 0 2) ∧
      InjOn φ (ball 0 2) ∧ (∀ B ⊆ ball (0 : ℂ) 2, IsOpen B → IsOpen (φ '' B)) ∧
      φ '' ball 0 2 ⊆ U ∧
      Published2.AttachingCircles.IsPointedSet (vecCons p D.w)
        (vecCons (fun u : Circle => φ (-1 / 2 + u)) D.lower) ∧
      Published2.AttachingCircles.IsPointedSet (vecCons p D.w)
        (vecCons (fun u : Circle => φ (1 / 2 + u)) D.upper) ∧
      (∀ i j s t, vecCons (fun u : Circle => φ (-1 / 2 + u)) D.lower i s =
          vecCons (fun u : Circle => φ (1 / 2 + u)) D.upper j t →
        (conj (velocity (vecCons (fun u : Circle => φ (-1 / 2 + u)) D.lower i) s) *
          velocity (vecCons (fun u : Circle => φ (1 / 2 + u)) D.upper j) t).im ≠ 0) ∧
      (range (fun u : Circle => φ (-1 / 2 + u)) ∩
        range fun u : Circle => φ (1 / 2 + u)).ncard = 2 := by
  obtain ⟨φ, rfl, hsm, hd, hi, ho, hφU⟩ := exists_disc hU hp
  have hdis := hUD.mono_left hφU
  have hoff : ∀ {z : ℂ}, z ∈ ball (0 : ℂ) 2 →
      φ z ∉ (⋃ i, range (D.lower i)) ∪ (⋃ j, range (D.upper j)) ∪ range D.w :=
    fun hz => disjoint_left.1 hdis ⟨_, hz, rfl⟩
  have hc : ‖(-1 / 2 : ℂ)‖ ≤ 1 / 2 := by norm_num
  have hc' : ‖(1 / 2 : ℂ)‖ ≤ 1 / 2 := by norm_num
  have hmem : ∀ {c : ℂ}, ‖c‖ ≤ 1 / 2 → ∀ u : Circle, c + u ∈ ball (0 : ℂ) 2 := fun {c} hc u => by
    rw [mem_ball_zero_iff]
    linarith [norm_add_le c u, u.norm_coe]
  have hre : ∀ {s t : Circle}, -1 / 2 + (s : ℂ) = 1 / 2 + t →
      (t : ℂ).re = -1 / 2 ∧ (t : ℂ).im ^ 2 = 3 / 4 := fun {s t} hst => by
    have h1 := t.normSq_coe
    have h2 := s.normSq_coe
    rw [show (s : ℂ) = 1 + t by linear_combination hst, Complex.normSq_apply] at h2
    rw [Complex.normSq_apply] at h1
    simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im] at h2
    constructor <;> nlinarith
  refine ⟨φ, rfl, hsm, hi, ho, hφU,
    isPointedSet_vecCons_disc hsm hd hi ho (Published2.AttachingCircles.isPointedSet_diagram D).1
      (hdis.mono_right (union_subset_union_left _ subset_union_left)) hc,
    isPointedSet_vecCons_disc hsm hd hi ho (Published2.AttachingCircles.isPointedSet_diagram D).2
      (hdis.mono_right (union_subset_union_left _ subset_union_right)) hc', fun i j s t h => ?_, ?_⟩
  · cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero =>
        have hst : -1 / 2 + (s : ℂ) = 1 / 2 + t := hi (hmem hc s) (hmem hc' t) h
        have hs : (s : ℂ) = 1 + t := by linear_combination hst
        simp only [cons_val_zero]
        rw [velocity_discCircle hsm hc, velocity_discCircle hsm hc', hst]
        have hdet : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ (1 / 2 + t) : ℂ →L[ℝ] ℂ).det ≠ 0 := fun h0 => by
          have hlt := LinearMap.bot_lt_ker_of_det_eq_zero h0
          rw [LinearMap.ker_eq_bot.2] at hlt
          · exact lt_irrefl _ hlt
          · exact hd _ (hmem hc' t)
        refine (MOV.im_conj_mul_apply (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ (1 / 2 + t) : ℂ →L[ℝ] ℂ) _
          _).trans_ne (mul_ne_zero hdet ?_)
        have h3 : (conj ((s : ℂ) * Complex.I) * ((t : ℂ) * Complex.I)).im = (t : ℂ).im := by
          rw [hs]
          simp
          ring
        rw [h3]
        intro h0
        have := (hre hst).2
        rw [h0] at this
        norm_num at this
      | succ j => exact (hoff (hmem hc s) (Or.inl (Or.inr (mem_iUnion.2 ⟨j, t, h.symm⟩)))).elim
    | succ i =>
      cases j using Fin.cases with
      | zero => exact (hoff (hmem hc' t) (Or.inl (Or.inl (mem_iUnion.2 ⟨i, s, h⟩)))).elim
      | succ j => exact D.transverse i j s t h
  · have ht : (√3 / 2) ^ 2 = 3 / 4 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    have hr : ∀ {r : ℝ}, r ^ 2 = 3 / 4 → (⟨0, r⟩ : ℂ) ∈ ball (0 : ℂ) 2 ∧
        φ ⟨0, r⟩ ∈ (range fun u : Circle => φ (-1 / 2 + u)) ∩
          range fun u : Circle => φ (1 / 2 + u) := fun {r} hr => by
      have hx : ∀ x : ℝ, x ^ 2 = 1 / 4 → ‖(⟨x, r⟩ : ℂ)‖ = 1 := fun x hx => by
        rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← Complex.normSq_eq_norm_sq,
          Complex.normSq_apply]
        linarith
      let u : Circle := ⟨⟨1 / 2, r⟩, mem_sphere_zero_iff_norm.2 (hx _ (by norm_num))⟩
      let v : Circle := ⟨⟨-1 / 2, r⟩, mem_sphere_zero_iff_norm.2 (hx _ (by norm_num))⟩
      have hu : -1 / 2 + (u : ℂ) = ⟨0, r⟩ := by
        apply Complex.ext <;> simp [u]
        norm_num
      have hv : 1 / 2 + (v : ℂ) = ⟨0, r⟩ := by
        apply Complex.ext <;> simp [v]
        norm_num
      exact ⟨hu ▸ hmem hc u, ⟨u, congrArg φ hu⟩, v, congrArg φ hv⟩
    have hab : (range fun u : Circle => φ (-1 / 2 + u)) ∩ range (fun u : Circle => φ (1 / 2 + u)) =
        {φ ⟨0, √3 / 2⟩, φ ⟨0, -(√3 / 2)⟩} := by
      refine Subset.antisymm ?_ (pair_subset (hr ht).2 (hr (by rwa [neg_sq])).2)
      rintro _ ⟨⟨u, rfl⟩, v, hv⟩
      have huv := hi (hmem hc' v) (hmem hc u) hv
      have hv' : -1 / 2 + (u : ℂ) = ⟨0, (v : ℂ).im⟩ := by
        rw [← huv]
        apply Complex.ext <;> simp [(hre huv.symm).1]
        norm_num
      exact (sq_eq_sq_iff_eq_or_eq_neg.1 ((hre huv.symm).2.trans ht.symm)).imp
        (fun h => congrArg φ (hv'.trans (by rw [h]))) fun h => congrArg φ (hv'.trans (by rw [h]))
    rw [hab, ncard_pair]
    intro h
    have h1 := congrArg Complex.im (hi (hr ht).1 (hr (by rwa [neg_sq])).1 h)
    simp only at h1
    nlinarith

/-- Off the circles and the basepoints of a pointed diagram, every point `p` can be added as a
basepoint together with two circles, a lower one `a` and an upper one `b`, which meet each other in
two points and lie with `p` in a closed disc off the old circles and basepoints. -/
theorem exists_freePair (D : PointedDiagram) {p : D.Surface}
    (hp : p ∉ (⋃ i, range (D.lower i)) ∪ (⋃ j, range (D.upper j)) ∪ range D.w) :
    ∃ a b : Circle → D.Surface,
      Published2.AttachingCircles.IsPointedSet (vecCons p D.w) (vecCons a D.lower) ∧
      Published2.AttachingCircles.IsPointedSet (vecCons p D.w) (vecCons b D.upper) ∧
      (∀ i j s t, vecCons a D.lower i s = vecCons b D.upper j t →
        (conj (velocity (vecCons a D.lower i) s) * velocity (vecCons b D.upper j) t).im ≠ 0) ∧
      (range a ∩ range b).ncard = 2 ∧
      ∃ φ : closedBall (0 : ℂ) 1 → D.Surface, IsEmbedding φ ∧
        insert p (range a ∪ range b) ⊆ range φ ∧
        Disjoint (range φ) ((⋃ i, range (D.lower i)) ∪ (⋃ j, range (D.upper j)) ∪ range D.w) := by
  have hcl : IsClosed ((⋃ i, range (D.lower i)) ∪ (⋃ j, range (D.upper j)) ∪ range D.w) :=
    ((isClosed_iUnion_of_finite fun i =>
      (isCompact_range (D.lower_isSmoothEmbedding i).isEmbedding.continuous).isClosed).union
      (isClosed_iUnion_of_finite fun i =>
        (isCompact_range (D.upper_isSmoothEmbedding i).isEmbedding.continuous).isClosed)).union
      (finite_range D.w).isClosed
  obtain ⟨φ, rfl, hsm, hi, -, hU, ha, hb, hab, h2⟩ :=
    exists_disc_freePair D hcl.isOpen_compl disjoint_compl_left hp
  have hball : ∀ z : closedBall (0 : ℂ) 1, 3 / 2 * (z : ℂ) ∈ ball (0 : ℂ) 2 := fun z => by
    have := mem_closedBall_zero_iff.1 z.2
    rw [mem_ball_zero_iff, norm_mul]
    norm_num
    linarith
  refine ⟨_, _, ha, hb, hab, h2, fun z => φ (3 / 2 * z), ?_, ?_, ?_⟩
  · refine (Continuous.isClosedEmbedding ?_ fun z w h => ?_).isEmbedding
    · exact hsm.continuousOn.comp_continuous (by fun_prop) hball
    · exact Subtype.ext (mul_left_cancel₀ (by norm_num) (hi (hball z) (hball w) h))
  · have hsub : ∀ {z : ℂ}, ‖z‖ ≤ 3 / 2 →
        φ z ∈ range fun z : closedBall (0 : ℂ) 1 => φ (3 / 2 * z) := fun {z} hz => by
      refine ⟨⟨2 / 3 * z, ?_⟩, congrArg φ (by ring)⟩
      rw [mem_closedBall_zero_iff, norm_mul]
      norm_num
      linarith
    have hcirc : ∀ {c : ℂ}, ‖c‖ ≤ 1 / 2 → ∀ u : Circle, ‖c + u‖ ≤ 3 / 2 := fun {c} hc u => by
      linarith [norm_add_le c u, u.norm_coe]
    refine insert_subset (hsub (by norm_num)) (union_subset ?_ ?_)
    · rintro _ ⟨u, rfl⟩
      exact hsub (hcirc (by norm_num) u)
    · rintro _ ⟨u, rfl⟩
      exact hsub (hcirc (by norm_num) u)
  · rw [disjoint_left]
    rintro _ ⟨z, rfl⟩
    exact hU ⟨_, hball z, rfl⟩

end Published2.Links
