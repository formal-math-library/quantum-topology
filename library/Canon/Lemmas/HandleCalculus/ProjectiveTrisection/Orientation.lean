/-
The diagram of slopes `0`, `∞`, `1` is a diagram of the projective plane with one orientation only.
-/
import Canon.Lemmas.HandleCalculus.ProjectiveTrisection.Comparison
import Canon.Lemmas.HandleCalculus.ProjectiveTrisection.Degree

/-!
# The orientation of the manifold of a diagram

If the projective plane with the opposite orientation had the diagram, the comparison map, made
equal to the tubes near the surface, would be a self-map of degree minus one.

* `HandleCalculus.ProjectiveTrisection.exists_isDiagramOf_and_not_neg`: exactly one orientation.
-/

open Set Metric Function Topology
open scoped Real ContDiff Manifold
open Manifold (FlatTorus)
open Kirby (ProjectivePlane)

noncomputable section

namespace HandleCalculus.ProjectiveTrisection

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- A point of a sector has component at least half its norm along the bisector. -/
theorem norm_div_two_le_of_mem_sector {c : Fin 3} {w : E2} (hw : w ∈ Trisection.sector c) :
    ‖w‖ / 2 ≤ w 0 * Real.cos (2 * π * ((c : ℝ) + 1 / 2) / 3) +
      w 1 * Real.sin (2 * π * ((c : ℝ) + 1 / 2) / 3) := by
  obtain ⟨r, θ, hr, h1, h2, rfl⟩ := hw
  set m := 2 * π * ((c : ℝ) + 1 / 2) / 3
  have habs : |θ - m| ≤ π / 3 :=
    abs_le.2 ⟨by simp only [m]; linarith, by simp only [m]; linarith⟩
  have hcos : 1 / 2 ≤ Real.cos (θ - m) := by
    rw [← Real.cos_pi_div_three, ← Real.cos_abs (θ - m)]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) habs
  have e : r * Real.cos θ * Real.cos m + r * Real.sin θ * Real.sin m = r * Real.cos (θ - m) := by
    rw [Real.cos_sub]; ring
  simp only [Trisection.polar, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [e, show ‖!₂[r * Real.cos θ, r * Real.sin θ]‖ = r from norm_polar hr θ]
  nlinarith

/-- Only the origin is in a sector with a negative multiple of itself. -/
theorem eq_zero_of_combination_eq_zero {c : Fin 3} {v w : E2} (hv : v ∈ Trisection.sector c)
    (hw : w ∈ Trisection.sector c) (h0 : v = 0 → w = 0) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (h : (1 - s) • v + s • w = 0) : w = 0 := by
  rcases hs.1.eq_or_lt with rfl | hpos
  · exact h0 (by simpa using h)
  · have hv' := norm_div_two_le_of_mem_sector hv
    have hw' := norm_div_two_le_of_mem_sector hw
    have e0 : (1 - s) * v 0 + s * w 0 = 0 := by simpa using congrArg (fun z : E2 => z 0) h
    have e1 : (1 - s) * v 1 + s * w 1 = 0 := by simpa using congrArg (fun z : E2 => z 1) h
    have h3 : (1 - s) * (‖v‖ / 2) + s * (‖w‖ / 2) ≤ 0 := by
      refine (add_le_add (mul_le_mul_of_nonneg_left hv' (by linarith [hs.2]))
        (mul_le_mul_of_nonneg_left hw' hs.1)).trans (le_of_eq ?_)
      linear_combination
        Real.cos (2 * π * ((c : ℝ) + 1 / 2) / 3) * e0 +
          Real.sin (2 * π * ((c : ℝ) + 1 / 2) / 3) * e1
    exact norm_eq_zero.1 (le_antisymm (by nlinarith [norm_nonneg v, hs.2]) (norm_nonneg w))

/-- A manifold with the diagram receives a map of the projective plane which near one point,
alone in its fibre, is the change of tubes. -/
theorem exists_map_preservesAt {X : Manifold.OrientedManifold.{0} (𝓡 4)}
    (h : Trisection.IsDiagramOf Trisection.TorusDiagram.diagram X)
    {o : Manifold.Orientation (𝓡 4) ProjectivePlane}
    (ho : ((FlatTorus.orientation 2).prod (Manifold.Orientation.euclidean 2)).Preserves o tube) :
    ∃ (f : C(ProjectivePlane, X.carrier)) (p : ProjectivePlane),
      MDifferentiableAt (𝓡 4) (𝓡 4) f p ∧ o.PreservesAt X.orientation f p ∧
        ∀ q, f q = f p → q = p := by
  obtain ⟨Φ, P, hΦ', hΦl', hΦo', -, hsec, hinter, hcl⟩ := h
  change FlatTorus 2 × E2 → X.carrier at Φ
  have hΦ : IsOpenEmbedding (Φ : FlatTorus 2 × E2 → X.carrier) := hΦ'
  have hΦl : IsLocalDiffeomorph ((𝓡 2).prod (𝓡 2)) (𝓡 4) ∞
      (Φ : FlatTorus 2 × E2 → X.carrier) := hΦl'
  have hΦo : ((FlatTorus.orientation 2).prod (Manifold.Orientation.euclidean 2)).Preserves
      X.orientation (Φ : FlatTorus 2 × E2 → X.carrier) := hΦo'
  have htriple : ∀ y, (∀ c, y ∈ P c) ↔ ∃ x, Φ (x, 0) = y := fun y => by
    have : (∀ c, y ∈ P c) ↔ y ∈ P 0 ∩ P 1 ∩ P 2 :=
      ⟨fun h => ⟨⟨h 0, h 1⟩, h 2⟩, fun h c => by fin_cases c; exacts [h.1.1, h.1.2, h.2]⟩
    rw [this, hinter]
    refine ⟨?_, fun ⟨x, h⟩ => ⟨(x, 0), ⟨trivial, rfl⟩, h⟩⟩
    rintro ⟨⟨x, w⟩, ⟨-, hw : w = 0⟩, rfl⟩
    exact ⟨x, by rw [hw]; rfl⟩
  obtain ⟨E, hES, hEi, hEm⟩ := exists_comparison hΦ.continuous htriple
    (fun c => by
      obtain ⟨⟨f, e, hfc, hfi, hfim, -, -, -, he, hfe⟩, -, -⟩ := hcl c
      rw [show Trisection.TorusDiagram.diagram.k c = 0 from rfl,
        Trisection.TorusDiagram.model_zero] at hfc hfi hfim
      refine ⟨f, fun x => e (x, 0), hfc, hfi, hfim, fun x => ⟨?_, ?_⟩⟩
      · have := (he x 0 ⟨by simp, le_rfl⟩).2.2 rfl
        rwa [show Trisection.TorusDiagram.diagram.k c = 0 from rfl,
          Trisection.TorusDiagram.frontier_model_zero] at this
      · have h0 : ∀ θ, Trisection.polar 0 θ = 0 := fun θ => by
          ext i; fin_cases i <;> simp [Trisection.polar]
        have := hfe x 0 0 le_rfl one_pos le_rfl Real.pi_pos.le
        rwa [h0, h0] at this)
    (fun c => (hcl c).2.1) (fun c => by
      obtain ⟨F, hFe, hFr, -, hFb⟩ := (hcl c).2.2 (0 : Fin 1)
      exact ⟨F, hFe, hFr, hFb⟩)
  have : Nonempty (FlatTorus 2 × E2) := ⟨(FlatTorus.proj 0, 0)⟩
  -- the comparison read in the tubes
  set U := (fun q => E (tube q)) ⁻¹' range Φ with hUdef
  have hU : IsOpen U :=
    hΦ.isOpen_range.preimage (E.continuous.comp isOpenEmbedding_tube.continuous)
  obtain ⟨V, W, -, hWo, hV, hW, hVW⟩ := generalized_tube_lemma (isCompact_univ (X := FlatTorus 2))
    (isCompact_singleton (x := (0 : E2))) hU fun q ⟨_, (hq : q.2 = 0)⟩ =>
      ⟨q, by rw [← Prod.mk.eta (p := q), hq]; exact (hES q.1).symm⟩
  obtain ⟨r, hr, hrW⟩ := Metric.isOpen_iff.1 hWo 0 (hW rfl)
  have hrU : ∀ q : FlatTorus 2 × E2, q.2 ∈ ball 0 r → q ∈ U := fun q hq =>
    hVW ⟨hV (mem_univ _), hrW hq⟩
  set T := fun q => invFun Φ (E (tube q)) with hTdef
  have hT : ∀ q ∈ U, Φ (T q) = E (tube q) := fun q hq => invFun_eq hq
  have hTc : ContinuousOn T U := by
    rw [continuousOn_iff_continuous_domRestrict, hΦ.isEmbedding.continuous_iff]
    exact ((E.continuous.comp isOpenEmbedding_tube.continuous).comp continuous_subtype_val).congr
      fun q => (hT q q.2).symm
  have hT0 : ∀ x, T (x, 0) = (x, 0) := fun x => by
    rw [hTdef]
    show invFun Φ (E (tube (x, 0))) = _
    rw [hES, leftInverse_invFun hΦ.injective]
  have hTz : ∀ q ∈ U, (T q).2 = 0 → q.2 = 0 := fun q hq h0 => by
    obtain ⟨x, hx⟩ := hEi (tube q) ⟨(T q).1, by rw [← hT q hq, ← h0]⟩
    exact (congrArg Prod.snd (injective_tube hx)).symm
  -- the cutoff
  set χ : E2 → ℝ := fun w => max 0 (min 1 (2 - 3 * ‖w‖ / r)) with hχdef
  have hχc : Continuous χ := by fun_prop
  have hχI : ∀ w, χ w ∈ Icc (0 : ℝ) 1 := fun w =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hχ1 : ∀ w : E2, ‖w‖ ≤ r / 3 → χ w = 1 := fun w hw => by
    have : 3 * ‖w‖ / r ≤ 1 := (div_le_one hr).2 (by linarith)
    rw [hχdef]; dsimp only
    rw [min_eq_left (by linarith), max_eq_right zero_le_one]
  have hχ0 : ∀ w : E2, 2 * r / 3 ≤ ‖w‖ → χ w = 0 := fun w hw => by
    have : 2 ≤ 3 * ‖w‖ / r := (le_div_iff₀ hr).2 (by linarith)
    rw [hχdef]; dsimp only
    rw [max_eq_left ((min_le_right _ _).trans (by linarith))]
  set N : FlatTorus 2 × E2 → X.carrier := fun q =>
    Φ ((T (q.1, (1 - χ q.2) • q.2)).1, (1 - χ q.2) • (T q).2 + χ q.2 • q.2) with hNdef
  have hNc : ContinuousOn N (univ ×ˢ ball 0 r) := by
    have h1 : ContinuousOn (fun q => T (q.1, (1 - χ q.2) • q.2)) (univ ×ˢ ball (0 : E2) r) :=
      hTc.comp (by fun_prop) fun q hq => hrU _ (mem_ball_zero_iff.2 (by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [(hχI q.2).2])]
        exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith [(hχI q.2).1])).trans_lt
          (mem_ball_zero_iff.1 hq.2)))
    have h2 : ContinuousOn T (univ ×ˢ ball (0 : E2) r) := hTc.mono fun q hq => hrU q hq.2
    have hχq : Continuous fun q : FlatTorus 2 × E2 => χ q.2 := hχc.comp continuous_snd
    have h3 : ContinuousOn (fun q => (1 - χ q.2) • (T q).2) (univ ×ˢ ball (0 : E2) r) :=
      (continuous_const.sub hχq).continuousOn.smul h2.snd
    have h4 : ContinuousOn (fun q : FlatTorus 2 × E2 => χ q.2 • q.2) (univ ×ˢ ball (0 : E2) r) :=
      (hχq.smul continuous_snd).continuousOn
    exact hΦ.continuous.comp_continuousOn (h1.fst.prodMk (h3.add h4))
  set O := tube '' (univ ×ˢ ball (0 : E2) r) with hOdef
  set K := tube '' (univ ×ˢ closedBall (0 : E2) (2 * r / 3)) with hKdef
  have hKO : K ⊆ O :=
    image_mono (prod_mono_right (closedBall_subset_ball (by linarith)))
  have hK : IsClosed K :=
    ((isCompact_univ.prod (isCompact_closedBall _ _)).image
      isOpenEmbedding_tube.continuous).isClosed
  classical
  let f : ProjectivePlane → X.carrier := fun y => if y ∈ O then N (invFun tube y) else E y
  have hfO : ∀ q : FlatTorus 2 × E2, q.2 ∈ ball 0 r → f (tube q) = N q := fun q hq => by
    simp only [f, if_pos (show tube q ∈ O from ⟨q, ⟨trivial, hq⟩, rfl⟩),
      leftInverse_invFun injective_tube q]
  have hfK : EqOn f E Kᶜ := fun y hy => by
    by_cases hyO : y ∈ O
    · obtain ⟨q, ⟨-, hq⟩, rfl⟩ := hyO
      have h0 : χ q.2 = 0 := hχ0 _ (not_lt.1 fun hlt =>
        hy ⟨q, ⟨trivial, mem_closedBall_zero_iff.2 hlt.le⟩, rfl⟩)
      rw [hfO q hq, hNdef]
      simp only [h0, sub_zero, one_smul, zero_smul, add_zero, Prod.mk.eta]
      exact hT q (hrU q hq)
    · exact if_neg hyO
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun y => by
    by_cases hy : y ∈ O
    · obtain ⟨q, hq, rfl⟩ := hy
      rw [← isOpenEmbedding_tube.continuousAt_iff]
      exact (hNc.congr fun z hz => hfO z hz.2).continuousAt
        ((isOpen_univ.prod isOpen_ball).mem_nhds hq)
    · exact (E.continuous.continuousOn.congr hfK).continuousAt
        (hK.isOpen_compl.mem_nhds fun h => hy (hKO h))
  let x₀ : FlatTorus 2 := FlatTorus.proj 0
  have hnear : ∀ᶠ q in 𝓝 (x₀, (0 : E2)), f (tube q) = Φ q := by
    filter_upwards [(isOpen_univ.prod isOpen_ball).mem_nhds
      (mk_mem_prod (mem_univ x₀) (mem_ball_self (by linarith : 0 < r / 3)))] with q hq
    have hn := mem_ball_zero_iff.1 hq.2
    rw [hfO q (mem_ball_zero_iff.2 (hn.trans (by linarith))), hNdef]
    simp only [hχ1 _ hn.le, sub_self, zero_smul, hT0, zero_add, one_smul, Prod.mk.eta]
  have hp : f (tube (x₀, 0)) = Φ (x₀, 0) := hnear.self_of_nhds
  have hd : MDifferentiableAt (𝓡 4) (𝓡 4) f (tube (x₀, 0)) := by
    obtain ⟨Ψ, hΨx, hΨ⟩ := isLocalDiffeomorph_tube (x₀, (0 : E2))
    have hΨm := Ψ.map_source hΨx
    rw [← hΨ hΨx] at hΨm
    have h1 : f =ᶠ[𝓝 (tube (x₀, (0 : E2)))] (f ∘ tube) ∘ Ψ.symm := by
      filter_upwards [Ψ.open_target.mem_nhds hΨm] with y hy
      exact congrArg f ((hΨ (Ψ.map_target hy)).trans (Ψ.right_inv hy)).symm
    have h2 : Ψ.symm (tube (x₀, (0 : E2))) = (x₀, 0) := by
      rw [hΨ hΨx]; exact Ψ.left_inv hΨx
    refine (MDifferentiableAt.comp _ ?_
      (Ψ.symm.mdifferentiableAt (by simp) hΨm)).congr_of_eventuallyEq h1
    rw [h2]
    exact ((hΦl (x₀, 0)).mdifferentiableAt (by simp)).congr_of_eventuallyEq hnear
  refine ⟨⟨f, hfc⟩, tube (x₀, 0), hd, ?_, fun y hy => ?_⟩
  · exact (ho (x₀, 0)).of_comp_right
      ((hΦo (x₀, 0)).congr_of_eventuallyEq (hnear.mono fun _ h => h.symm)) hd
      ((isLocalDiffeomorph_tube (x₀, 0)).mdifferentiableAt (by simp))
  · change f y = f _ at hy
    rw [hp] at hy
    by_cases hyO : y ∈ O
    · obtain ⟨⟨x, w⟩, ⟨-, hw⟩, rfl⟩ := hyO
      rw [hfO _ hw, hNdef] at hy
      have hy' := hΦ.injective hy
      obtain ⟨c, hc⟩ := mem_iUnion.1 (iUnion_piece.ge (mem_univ (tube (x, w))))
      have hw0 : w = 0 := eq_zero_of_combination_eq_zero
        (((Set.ext_iff.1 (hsec c) (T (x, w))).1 (by
          show Φ (T (x, w)) ∈ P c
          rw [hT _ (hrU _ hw)]
          exact hEm c hc)).2)
        (((Set.ext_iff.1 (preimage_piece_tube c) (x, w)).1 hc).2)
        (hTz _ (hrU _ hw)) (hχI w) (congrArg Prod.snd hy')
      subst hw0
      have h1 := congrArg Prod.fst hy'
      simp only [hχ1 0 (by rw [norm_zero]; linarith), sub_self, zero_smul, hT0] at h1
      rw [h1]
    · rw [show f y = _ from if_neg hyO] at hy
      obtain ⟨x, rfl⟩ := hEi y ⟨x₀, hy.symm⟩
      exact absurd ⟨(x, 0), ⟨trivial, mem_ball_self hr⟩, rfl⟩ hyO

/-- With the orientation opposite to that of the tube the projective plane does not have the
diagram. -/
theorem not_isDiagramOf_neg {o : Manifold.Orientation (𝓡 4) ProjectivePlane}
    (ho : ((FlatTorus.orientation 2).prod (Manifold.Orientation.euclidean 2)).Preserves o tube) :
    ¬ Trisection.IsDiagramOf Trisection.TorusDiagram.diagram (orientedPlane (-o)) := fun h => by
  obtain ⟨f, p, hd, hp, hf⟩ := exists_map_preservesAt h ho
  exact HandleCalculus.ProjectivePlane.false_of_preservesAt_neg f hd hp hf

/-- **The diagram of slopes `0`, `∞`, `1` is a diagram of the projective plane with exactly one
of its orientations.** -/
theorem exists_isDiagramOf_and_not_neg :
    ∃ o : Manifold.Orientation (𝓡 4) ProjectivePlane,
      Trisection.IsDiagramOf Trisection.TorusDiagram.diagram (orientedPlane o) ∧
        ¬ Trisection.IsDiagramOf Trisection.TorusDiagram.diagram (orientedPlane (-o)) :=
  exists_preserves.imp fun _ ho => ⟨of_preserves ho, not_isDiagramOf_neg ho⟩

end HandleCalculus.ProjectiveTrisection

end
