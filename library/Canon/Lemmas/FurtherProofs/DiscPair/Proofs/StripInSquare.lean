/-
The strip of a band lies in the square face.
-/
import Canon.Lemmas.FurtherProofs.DiscPair.Proofs.SquareChart

/-!
# The strip of a band lies in the square face

A frame of the diagram of `J` is carried over the sphere to a frame with the square face.  Then an
embedded square that joins the two strands of a band, and meets the diagram nowhere else, goes to
the square face.

## Main results

* `FurtherProofs.DiscPair.exists_strip_in_square`.
-/

noncomputable section

open Set Function Topology Diagram Knot Knot.HaydenSundberg

namespace FurtherProofs.DiscPair

/-- The finite points, as points of the space; infinity goes to the origin. -/
def finitePart {V : Type*} [Zero V] (x : OnePoint V) : V :=
  x.elim 0 id

theorem finitePart_coe {V : Type*} [Zero V] (x : V) : finitePart (x : OnePoint V) = x :=
  rfl

theorem continuousAt_finitePart {V : Type*} [Zero V] [TopologicalSpace V] {x : OnePoint V}
    (hx : x ≠ OnePoint.infty) : ContinuousAt finitePart x := by
  obtain ⟨x, rfl⟩ := OnePoint.ne_infty_iff_exists.1 hx
  exact OnePoint.continuousAt_coe.2 continuousAt_id

theorem coe_finitePart {V : Type*} [Zero V] {x : OnePoint V} (hx : x ≠ OnePoint.infty) :
    ((finitePart x : V) : OnePoint V) = x := by
  obtain ⟨x, rfl⟩ := OnePoint.ne_infty_iff_exists.1 hx
  rfl

/-- The point of the plane with the coordinates `p` and `q`. -/
abbrev planePoint (p q : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[p, q]

theorem continuous_planePoint : Continuous fun p : ℝ × ℝ => planePoint p.1 p.2 := by
  refine (PiLp.continuous_toLp 2 fun _ : Fin 2 => ℝ).comp (continuous_pi fun k => ?_)
  fin_cases k
  exacts [continuous_fst, continuous_snd]

theorem planePoint_eta (z : EuclideanSpace ℝ (Fin 2)) : planePoint (z 0) (z 1) = z := by
  ext k
  fin_cases k <;> rfl

/-- **The strip lies in the square face.** -/
theorem exists_strip_in_square {F F₀ : Frame knotCode} (hF₀ : HasSquareFace F₀) (i : Fin 2)
    (T : OnePoint (EuclideanSpace ℝ (Fin 2)) ≃ₜ OnePoint (EuclideanSpace ℝ (Fin 2)))
    {σ : Fin F.n ≃ Fin F₀.n} {φ : Fin F.n → ℝ → ℝ} (hφ : ∀ j, IsCircleReparam (φ j))
    (hT : ∀ j t, T (F.diagram j t) = F₀.diagram (σ j) (φ j t))
    {ρ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hρ : ContinuousOn ρ unitSquare)
    (hinj : InjOn ρ unitSquare)
    (hoff : ∀ z ∈ unitSquare, |z 0| < 1 → ∀ j s, F.diagram j s ≠ ρ z)
    (hfirst : ∀ z ∈ unitSquare, z 0 = -1 →
      ρ z ∈ F.strand (bandDarts i 0) \ F.diagram.crossings)
    (hsecond : ∀ z ∈ unitSquare, z 0 = 1 →
      ρ z ∈ F.strand (bandDarts i 2) \ F.diagram.crossings) :
    ∃ ρ' : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2), ContinuousOn ρ' unitSquare ∧
      InjOn ρ' unitSquare ∧ (∀ z ∈ unitSquare, T (ρ z) = ρ' z) ∧
      (∀ z ∈ unitSquare, |z 0| < 1 → ρ' z ∈ openSquare) ∧
      ∀ z ∈ unitSquare, |z 0| = 1 →
        squareChart i (ρ' z) 0 = z 0 ∧ |squareChart i (ρ' z) 1| < 1 := by
  have hTi : Injective fun x : EuclideanSpace ℝ (Fin 2) => T x :=
    T.injective.comp OnePoint.coe_injective
  have hcross : ∀ {j t}, F₀.diagram (σ j) (φ j t) ∈ F₀.diagram.crossings ↔
      F.diagram j t ∈ F.diagram.crossings :=
    mem_crossings_carried_iff hTi OnePoint.coe_injective hφ hT
  -- the strands go to the strands of the same name
  have hstrand : ∀ d x, x ∈ F.strand d \ F.diagram.crossings →
      ∃ y ∈ F₀.strand d \ F₀.diagram.crossings, T x = y := by
    rintro d x ⟨hx, hx'⟩
    have h1 : T x ∈ OnePoint.some '' F₀.strand d := by
      have := image_strand_eq hTi OnePoint.coe_injective σ hφ hT d
      rw [← this]
      exact ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hyx⟩ := h1
    obtain ⟨θ, -, hθ, -⟩ := hx
    refine ⟨y, ⟨hy, fun h => hx' ?_⟩, hyx.symm⟩
    rw [hθ] at hyx ⊢
    rw [← hcross]
    have h2 := OnePoint.coe_injective (hyx.trans (hT _ _))
    rwa [← h2]
  have hTD : ∀ z ∈ unitSquare, |z 0| < 1 → ∀ j s,
      T (ρ z) ≠ (F₀.diagram j s : OnePoint (EuclideanSpace ℝ (Fin 2))) := by
    intro z hz hz0 j s h
    obtain ⟨j, rfl⟩ := σ.surjective j
    obtain ⟨s, rfl⟩ := (hφ j).surjective s
    rw [← hT] at h
    exact hoff z hz hz0 j s (hTi h).symm
  have hTρ : ContinuousOn (fun z => T (ρ z)) unitSquare :=
    T.continuous.comp_continuousOn (OnePoint.continuous_coe.comp_continuousOn hρ)
  have hmem : ∀ {p q : ℝ}, p ∈ Icc (-1 : ℝ) 1 → q ∈ Icc (-1 : ℝ) 1 → planePoint p q ∈ unitSquare :=
    fun hp hq => ⟨abs_le.2 hp, abs_le.2 hq⟩
  -- a level segment that does not pass through infinity goes to the square
  have hseg : ∀ q ∈ Icc (-1 : ℝ) 1,
      (∀ p ∈ Icc (-1 : ℝ) 1, T (ρ (planePoint p q)) ≠ OnePoint.infty) →
      ∀ p ∈ Ioo (-1 : ℝ) 1, finitePart (T (ρ (planePoint p q))) ∈ openSquare := by
    intro q hq hne
    have hend : ∀ (p : ℝ) (d : knotCode.1.Dart), p ∈ Icc (-1 : ℝ) 1 →
        ρ (planePoint p q) ∈ F.strand d \ F.diagram.crossings →
        finitePart (T (ρ (planePoint p q))) ∈ F₀.strand d \ F₀.diagram.crossings := by
      intro p d hp h
      obtain ⟨y, hy, h1⟩ := hstrand d _ h
      rwa [h1, finitePart_coe]
    refine mem_openSquare_of_path hF₀ i (c := fun p => finitePart (T (ρ (planePoint p q)))) ?_
      (hend _ _ (by simp) (hfirst _ (hmem (by simp) hq) rfl))
      (hend _ _ (by simp) (hsecond _ (hmem (by simp) hq) rfl)) fun p hp j s h => ?_
    · intro p hp
      have h1 : ContinuousWithinAt (fun p => T (ρ (planePoint p q))) (Icc (-1) 1) p :=
        (hTρ.comp (continuous_planePoint.comp (continuous_id.prodMk continuous_const)).continuousOn
          fun p hp => hmem hp hq) p hp
      exact ContinuousAt.comp_continuousWithinAt (g := finitePart)
        (continuousAt_finitePart (hne p hp)) h1
    · refine hTD _ (hmem (Ioo_subset_Icc_self hp) hq) (abs_lt.2 hp) j s ?_
      rw [h, coe_finitePart (hne p (Ioo_subset_Icc_self hp))]
  -- the strip does not pass through infinity
  have hside : ∀ z ∈ unitSquare, |z 0| = 1 → ∃ y : EuclideanSpace ℝ (Fin 2), T (ρ z) = y ∧
      squareChart i y 0 = z 0 ∧ |squareChart i y 1| < 1 := by
    intro z hz h0
    rcases (abs_eq zero_le_one).1 h0 with h | h
    · obtain ⟨y, hy, h1⟩ := hstrand _ _ (hsecond z hz h)
      exact ⟨y, h1, h ▸ hF₀.mem_second i hy⟩
    · obtain ⟨y, hy, h1⟩ := hstrand _ _ (hfirst z hz h)
      exact ⟨y, h1, h ▸ hF₀.mem_first i hy⟩
  have hfin : ∀ z ∈ unitSquare, T (ρ z) ≠ OnePoint.infty := by
    intro z hz hinf
    have hz0 : |z 0| < 1 := lt_of_le_of_ne hz.1 fun h => by
      obtain ⟨y, hy, -⟩ := hside z hz h
      exact OnePoint.coe_ne_infty y (hy.symm.trans hinf)
    have hq : ∀ q ∈ Icc (-1 : ℝ) 1, q ≠ z 1 →
        T (ρ (planePoint (z 0) q)) ∈ OnePoint.some '' closure openSquare := by
      intro q hq hne
      have hne' : ∀ p ∈ Icc (-1 : ℝ) 1, T (ρ (planePoint p q)) ≠ OnePoint.infty := by
        intro p hp h
        have h1 := hinj (hmem hp hq) hz (hTi (h.trans hinf.symm))
        exact hne (congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 1) h1)
      exact ⟨_, subset_closure (hseg q hq hne' (z 0) (abs_lt.1 hz0)),
        coe_finitePart (hne' _ (abs_le.1 hz.1))⟩
    have hK : IsClosed (OnePoint.some '' closure openSquare) := by
      refine IsCompact.isClosed (IsCompact.image ?_ OnePoint.continuous_coe)
      refine Metric.isCompact_of_isClosed_isBounded isClosed_closure
        (Bornology.IsBounded.closure ((Metric.isBounded_closedBall (x := 0) (r := 40)).subset ?_))
      rintro x ⟨h1, h2⟩
      rw [mem_closedBall_zero_iff, ← abs_of_nonneg (norm_nonneg x),
        ← abs_of_pos (by norm_num : (0 : ℝ) < 40), ← sq_le_sq, EuclideanSpace.real_norm_sq_eq,
        Fin.sum_univ_two]
      nlinarith [h1.1, h1.2, h2.1, h2.2]
    obtain ⟨s, hs, hs'⟩ : ∃ s ⊆ Icc (-1 : ℝ) 1 \ {z 1}, z 1 ∈ closure s := by
      have h1 := abs_le.1 hz.2
      by_cases h : z 1 < 1
      · refine ⟨Ioo (z 1) 1, fun q hq => ⟨⟨by linarith [hq.1], hq.2.le⟩, hq.1.ne'⟩, ?_⟩
        rw [closure_Ioo h.ne]
        exact left_mem_Icc.2 h.le
      · have h2 : z 1 = 1 := le_antisymm h1.2 (not_lt.1 h)
        refine ⟨Ioo (-1) 1, fun q hq => ⟨Ioo_subset_Icc_self hq, by rw [h2]; exact hq.2.ne⟩, ?_⟩
        rw [closure_Ioo (by norm_num), h2]
        exact right_mem_Icc.2 (by norm_num)
    have h1 : ContinuousWithinAt (fun q => T (ρ (planePoint (z 0) q))) s (z 1) :=
      ((hTρ.comp (continuous_planePoint.comp (continuous_const.prodMk continuous_id)).continuousOn
        fun q hq => hmem (abs_le.1 hz.1) hq) (z 1) (abs_le.1 hz.2)).mono
        (hs.trans sdiff_subset)
    have h2 := closure_minimal (image_subset_iff.2 fun q hqs => ?_) hK (h1.mem_closure_image hs')
    · obtain ⟨y, -, hy⟩ := h2
      rw [planePoint_eta, hinf] at hy
      exact OnePoint.coe_ne_infty y hy
    · exact hq q (hs hqs).1 (hs hqs).2
  refine ⟨fun z => finitePart (T (ρ z)), fun z hz => ?_, fun z hz w hw h => ?_, fun z hz => ?_,
    fun z hz h => ?_, fun z hz h => ?_⟩
  · exact ContinuousAt.comp_continuousWithinAt (g := finitePart)
      (continuousAt_finitePart (hfin z hz)) (hTρ z hz)
  · refine hinj hz hw (hTi ?_)
    simp only
    rw [← coe_finitePart (hfin z hz), ← coe_finitePart (hfin w hw)]
    exact congrArg OnePoint.some h
  · exact (coe_finitePart (hfin z hz)).symm
  · have h1 := hseg (z 1) (abs_le.1 hz.2) (fun p hp => hfin _ (hmem hp (abs_le.1 hz.2))) (z 0)
      (abs_lt.1 h)
    rwa [planePoint_eta] at h1
  · obtain ⟨y, hy, h1⟩ := hside z hz h
    simp only [hy, finitePart_coe]
    exact h1

end FurtherProofs.DiscPair

end
