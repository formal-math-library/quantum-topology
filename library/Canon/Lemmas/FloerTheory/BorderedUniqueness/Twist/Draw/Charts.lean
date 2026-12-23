/-
Charts at the crossings of a fingered twisted collar.
-/
import Canon.Lemmas.BorderedFloer.CodeGluing.Topology.DiscPaths
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Twist.Code
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Twist.Draw.Local

/-!
# The new crossings and their charts

A chart at a new crossing in the collar is that of the crossing of the loop on the same fibre,
moved along the fibres onto the new curve; the discs are joined by moving gradually.  At a crossing
off the loop the chart is shrunk until it misses the collar.

## Main definitions

* `FloerTheory.BorderedUniqueness.FingerDrawing.newPoint`: the new crossings.
* `FloerTheory.BorderedUniqueness.FingerDrawing.IsShiftedChart`: the charts in the collar.

## Main results

* `FloerTheory.BorderedUniqueness.FingerDrawing.exists_shiftedChart`: the moved charts.
-/

open Set Topology Metric BorderedFloer BorderedFloer.GeometricTwist BorderedFloer.CodeGluing
  HeegaardFloer

noncomputable section

namespace FloerTheory.BorderedUniqueness.FingerDrawing

variable {M : Type*} [TopologicalSpace M] {g : ℕ} {bd : Set M} {φ : ℝ × ℝ → M} {C U : Set M}
  {D : Fin g → closedBall (0 : ℂ) 1 → M} {G : Fin 2 → Circle × Icc (0 : ℝ) 1 → M} {w : ℝ}

/-- An open embedding of the disc is the inverse of a chart. -/
theorem exists_chart_of_isOpenEmbedding {S : Set M} {ψ : ball (0 : ℂ) 1 → S}
    (hψ : IsOpenEmbedding ψ) :
    ∃ e : OpenPartialHomeomorph S ℂ, e.target = ball 0 1 ∧
      ∀ z (hz : z ∈ ball (0 : ℂ) 1), e.symm z = ψ ⟨z, hz⟩ := by
  have : Nonempty (ball (0 : ℂ) 1) := ⟨⟨0, mem_ball_self one_pos⟩⟩
  have hv : IsOpenEmbedding ((↑) : ball (0 : ℂ) 1 → ℂ) := isOpen_ball.isOpenEmbedding_subtypeVal
  refine ⟨hψ.toOpenPartialHomeomorph.symm.trans hv.toOpenPartialHomeomorph, ?_, fun z hz => ?_⟩
  · ext z
    simp
  · show ψ (hv.toOpenPartialHomeomorph.symm z) = _
    exact congrArg ψ (hv.toOpenPartialHomeomorph_left_inv (x := ⟨z, hz⟩))

variable {m n : ℕ} {p₀ : Fin m} {edge : Fin m × ZMod 4 → Fin m × ZMod 4}
  {low : Fin m → Fin g ⊕ Fin 2} {up : Fin m → Fin (g + 1)} {P : Finset (Fin m × ZMod 4)}

/-- The new crossings. -/
def newPoint (W : AnnulusCollar bd φ C U D G w) (pt : Fin m → M) (R : ℕ) (θ : ℕ → ℝ)
    (q : Fin (m + n + (R + R))) : M :=
  Fin.addCases
    (Fin.addCases pt fun i : Fin n => strip W (θ (i.val + 1), copyH (θ (i.val + 1))))
    (Fin.addCases (fun i => strip W (θ (i.val + 1), farH n R θ (θ (i.val + 1))))
      fun i => strip W (θ (i.val + 1), nearH n R θ (θ (i.val + 1)))) q

variable {R : ℕ} {θ : ℕ → ℝ} {a : Fin g → Circle → M} {b : Fin (g + 1) → Circle → M}
  {l : Fin 2 → Circle → M} {pt : Fin m → M} {c : Fin m → OpenPartialHomeomorph ↥(C ∩ U) ℂ}
  {z₀ : M} {s : TwistSite p₀ edge low P n} (W : AnnulusCollar bd φ C U D G w)

theorem newPoint_old (p : Fin m) : newPoint W pt R θ (kept R (old n p)) = pt p := by
  simp [newPoint, kept, old]

theorem newPoint_copy (s : TwistSite p₀ edge low P n) {k : ℕ} (hk : 1 ≤ k) (hk' : k ≤ n) :
    newPoint W pt R θ (kept R (s.copy k)) = strip W (θ k, copyH (θ k)) := by
  rw [newPoint, kept, Fin.addCases_left, s.addCases_copy _ _ hk hk', Nat.sub_add_cancel hk]

theorem newPoint_far (s : TwistSite p₀ edge low P n) {k : ℕ} (hk : 1 ≤ k) (hk' : k ≤ R) :
    newPoint W pt R θ (far s R k) = strip W (θ k, farH n R θ (θ k)) := by
  rw [newPoint, far_of_pos s R hk hk', Fin.addCases_right, Fin.addCases_left]
  simp only [Nat.sub_add_cancel hk]

theorem newPoint_near (s : TwistSite p₀ edge low P n) {k : ℕ} (hk : 1 ≤ k) (hk' : k ≤ R) :
    newPoint W pt R θ (near s R k) = strip W (θ k, nearH n R θ (θ k)) := by
  rw [newPoint, near_of_pos s R hk hk', Fin.addCases_right, Fin.addCases_right]
  simp only [Nat.sub_add_cancel hk]

/-- The new α-curves and loops in the strip. -/
theorem strip_mem_lower_new_iff (h : IsKnots n R θ) (hGl : ∀ j u, G j (u, 0) = l j u)
    (hDa : ∀ i (x : closedBall (0 : ℂ) 1) (u : Circle), (x : ℂ) = u → D i x = a i u)
    {p : ℝ × ℝ} (hp : p.2 ∈ Icc (-1 : ℝ) 1) :
    strip W p ∈ (⋃ i, range (a i)) ∪ (⋃ j, range (movedLoops W h l j)) ↔
      p ∈ lowerCurves n R θ := by
  obtain ⟨h0, h1⟩ := strip_mem_image_loops_iff W h hGl hp
  simp only [mem_union, mem_iUnion, Fin.exists_fin_two, range_movedLoops, h0, h1,
    strip_notMem_range_alpha W hDa, exists_false, false_or]
  exact h.mem_lowerCurves_iff_bump.symm

/-- The chart `e` is the chart `ψ` at a crossing of the loop, in the frame `L`, moved up by the
graph `f`. -/
def IsShiftedChart (e : OpenPartialHomeomorph ↥(C ∩ U) ℂ) (L : ℂ → ℝ × ℝ) (f : ℝ → ℝ) : Prop :=
  e.target = ball 0 1 ∧
    ∀ z ∈ ball (0 : ℂ) 1, ((e.symm z : ↥(C ∩ U)) : M) = strip W ((L z).1, (L z).2 + f (L z).1)

variable {η x : ℝ} {d : ZMod 4} {ψ : ℂ → M} {L : ℂ → ℝ × ℝ}

/-- **The moved charts**, joined to the old ones. -/
theorem exists_shiftedChart (hη : η ≤ 1 / 16) (hF : IsFrame W η x d ψ L) {f : ℝ → ℝ}
    (hf : Continuous f) (hb : ∀ t ∈ Ioo (x - η) (x + η), f t ∈ Icc (0 : ℝ) (3 / 4)) :
    ∃ e : OpenPartialHomeomorph ↥(C ∩ U) ℂ, IsShiftedChart W e L f ∧
      DiscsJoinedIn (C ∩ U) ψ fun z => ((e.symm z : ↥(C ∩ U)) : M) := by
  have hbox : ∀ z ∈ ball (0 : ℂ) 1, ∀ σ ∈ Icc (0 : ℝ) 1,
      (L z).1 ∈ Ioo (x - η) (x + η) ∧ (L z).2 + σ * f (L z).1 ∈ Ioo (-1 : ℝ) 1 :=
    fun z hz σ hσ => by
    obtain ⟨h1, h2⟩ := hF.mapsTo hz
    obtain ⟨f0, f1⟩ := hb _ h1
    refine ⟨h1, ?_, ?_⟩
    · linarith [h2.1, mul_nonneg hσ.1 f0]
    · linarith [h2.2, mul_le_of_le_one_left f0 hσ.2]
  have hinj : ∀ σ ∈ Icc (0 : ℝ) 1, InjOn
      (fun z => strip W ((L z).1, (L z).2 + σ * f (L z).1)) (ball 0 1) := by
    intro σ hσ z hz z' hz' q
    obtain ⟨t1, y1⟩ := hbox z hz σ hσ
    obtain ⟨t2, y2⟩ := hbox z' hz' σ hσ
    obtain ⟨e1, i, e2⟩ := (strip_eq_strip_iff W (Ioo_subset_Icc_self y1)
      (Ioo_subset_Icc_self y2)).1 q
    simp only at e1 e2
    have a1 : (-1 : ℝ) < i := by linarith [t1.1, t2.2]
    have a2 : (i : ℝ) < 1 := by linarith [t1.2, t2.1]
    norm_cast at a1 a2
    obtain rfl : i = 0 := by omega
    rw [Int.cast_zero, add_zero] at e2
    rw [e2] at e1
    have := hF.isOpenEmbedding.injective (a₁ := ⟨z, hz⟩) (a₂ := ⟨z', hz'⟩)
      (Prod.ext e2 (by linarith))
    exact congrArg Subtype.val this
  have hLc : ContinuousOn L (ball 0 1) :=
    continuousOn_iff_continuous_domRestrict.2 hF.isOpenEmbedding.continuous
  let τ : ℝ × ℝ ≃ₜ ℝ × ℝ :=
    { toFun := fun p => (p.1, p.2 + f p.1)
      invFun := fun p => (p.1, p.2 - f p.1)
      left_inv := fun p => by simp
      right_inv := fun p => by simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hemb : IsOpenEmbedding fun z : ball (0 : ℂ) 1 =>
      (⟨strip W (τ (L z)), strip_mem W _⟩ : ↥(C ∩ U)) := by
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ (fun z z' q => ?_) fun V hV => ?_
    · exact (((continuous_strip W).comp τ.continuous).comp
        hF.isOpenEmbedding.continuous).subtype_mk _
    · refine Subtype.ext (hinj 1 (right_mem_Icc.2 zero_le_one) z.2 z'.2 ?_)
      simpa [τ] using congrArg Subtype.val q
    · convert isOpen_preimage_strip_image W (τ.isOpenMap _ (hF.isOpenEmbedding.isOpenMap V hV))
        (?_ : τ '' ((fun z : ball (0 : ℂ) 1 => L z) '' V) ⊆ univ ×ˢ Ioo (-1 : ℝ) 1) using 1
      · ext ⟨y, hy⟩
        simp [Set.mem_image, Subtype.ext_iff]
      · rintro _ ⟨_, ⟨z, -, rfl⟩, rfl⟩
        refine ⟨trivial, ?_⟩
        simpa [τ] using (hbox z z.2 1 (right_mem_Icc.2 zero_le_one)).2
  obtain ⟨e, he, hes⟩ := exists_chart_of_isOpenEmbedding hemb
  refine ⟨e, ⟨he, fun z hz => by rw [hes z hz]; rfl⟩, ?_⟩
  have hfam := DiscsJoinedIn.of_family (T := C ∩ U)
    (h := fun σ z => strip W ((L z).1, (L z).2 + σ * f (L z).1))
    ((continuous_strip W).comp_continuousOn (by
      have h2 : ContinuousOn (fun p : ℝ × ℂ => L p.2) (Icc (0 : ℝ) 1 ×ˢ ball 0 1) :=
        hLc.comp continuousOn_snd fun p hp => hp.2
      exact (continuous_fst.comp_continuousOn h2).prodMk
        ((continuous_snd.comp_continuousOn h2).add (continuousOn_fst.mul
          (hf.comp_continuousOn (continuous_fst.comp_continuousOn h2))))))
    fun σ hσ => ⟨hinj σ hσ, fun z _ => strip_mem W _⟩
  refine hfam.congr (fun z hz => ?_) fun z hz => ?_
  · simp only [zero_mul, add_zero, Prod.mk.eta]
    exact hF.strip_eq z hz
  · simp only [one_mul, hes z hz]
    rfl

/-- A chart is joined to its concentric part. -/
theorem discsJoinedIn_chart (e : OpenPartialHomeomorph ↥(C ∩ U) ℂ) (he : e.target = ball 0 1)
    {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) :
    DiscsJoinedIn (C ∩ U) (fun z => ((e.symm z : ↥(C ∩ U)) : M))
      fun z => ((e.symm ((r : ℂ) * z) : ↥(C ∩ U)) : M) :=
  discsJoinedIn_scale (continuous_subtype_val.comp_continuousOn (he ▸ e.continuousOn_symm))
    (Subtype.val_injective.comp_injOn (he ▸ e.symm.injOn)) (fun z _ => (e.symm z).2) hr.1 hr.2

/-- Off the collar a small part of an old chart is a chart of the new curves. -/
theorem exists_offChart [T2Space M] (h : IsKnots n R θ) {e : OpenPartialHomeomorph ↥(C ∩ U) ℂ}
    (he : e.target = ball 0 1) (hout : ((e.symm 0 : ↥(C ∩ U)) : M) ∉ range W.toFun) :
    ∃ r ∈ Ioc (0 : ℝ) 1, ∃ e' : OpenPartialHomeomorph ↥(C ∩ U) ℂ, e'.target = ball 0 1 ∧
      ∀ z ∈ ball (0 : ℂ) 1, (r : ℂ) * z ∈ ball (0 : ℂ) 1 ∧
        e'.symm z = e.symm ((r : ℂ) * z) ∧ ((e'.symm z : ↥(C ∩ U)) : M) ∉ range W.toFun ∧
        ∀ j, ((e'.symm z : ↥(C ∩ U)) : M) ∈ range (movedLoops W h l j) ↔
          ((e'.symm z : ↥(C ∩ U)) : M) ∈ range (l j) := by
  have h00 : (0 : ℂ) ∈ e.target := he ▸ mem_ball_self one_pos
  have hW : IsClosed (range W.toFun) := (isCompact_range W.isEmbedding.continuous).isClosed
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 ((continuous_subtype_val.continuousAt.comp
    (e.symm.continuousAt h00)).preimage_mem_nhds (hW.isOpen_compl.mem_nhds hout))
  set r := min ε 1
  have hr : 0 < r := lt_min hε one_pos
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hin : ∀ z ∈ ball (0 : ℂ) 1, ‖(r : ℂ) * z‖ < r := fun z hz => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
    exact mul_lt_of_lt_one_right hr (mem_ball_zero_iff.1 hz)
  set μ := Homeomorph.mulLeft₀ ((r : ℂ)⁻¹) (inv_ne_zero hr0)
  have hμ : ∀ z : ℂ, μ.symm z = r * z := fun z => by simp [μ]
  have hin1 : ∀ z ∈ ball (0 : ℂ) 1, (r : ℂ) * z ∈ ball (0 : ℂ) 1 := fun z hz =>
    mem_ball_zero_iff.2 ((hin z hz).trans_le (min_le_right _ _))
  refine ⟨r, ⟨hr, min_le_right _ _⟩, (e.transHomeomorph μ).trans
    (OpenPartialHomeomorph.ofSet (ball 0 1) isOpen_ball), ?_, fun z hz => ?_⟩
  · rw [OpenPartialHomeomorph.trans_target]
    refine inter_eq_left.2 fun z hz => ?_
    show μ.symm z ∈ e.target
    rw [hμ, he]
    exact hin1 z hz
  · have hsymm : ((e.transHomeomorph μ).trans
        (OpenPartialHomeomorph.ofSet (ball 0 1) isOpen_ball)).symm z = e.symm ((r : ℂ) * z) := by
      show e.symm (μ.symm z) = _
      rw [hμ]
    have hmem : ((e.symm ((r : ℂ) * z) : ↥(C ∩ U)) : M) ∉ range W.toFun :=
      hball (mem_ball_zero_iff.2 ((hin z hz).trans_le (min_le_left _ _)))
    rw [hsymm]
    exact ⟨hin1 z hz, rfl, hmem, mem_movedLoops_iff_of_notMem W h (e.symm _).2
      fun ⟨p, hp⟩ => hmem (hp ▸ ⟨_, rfl⟩)⟩

end FloerTheory.BorderedUniqueness.FingerDrawing

end
