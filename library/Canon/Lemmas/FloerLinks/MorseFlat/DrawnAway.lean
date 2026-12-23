/-
Drawn links that stay out of a round disc missed by the projection.
-/
import Canon.Lemmas.FloerLinks.MorseFlat.AddDiamond
import Canon.Lemmas.FloerLinks.Picture.Existence

/-!
# Drawings away from a disc

A fine tight polygon of a link stays close to the projection, with the quadrilaterals of its
crossings, so it misses a disc that the projection misses.  Its small displacement onto the
projection is glued with no displacement on the disc.

## Main results

* `FloerLinks.MorseFlat.exists_draws_missesDisc`: the drawing, with a chart fixing the disc.
-/

open Set FoamCat
open FoamCat.RoundCircle
open FloerLinks.Picture
open scoped Manifold

noncomputable section

namespace FloerLinks.MorseFlat

/-- A link with a regular projection missing a round disc is drawn by a diagram that misses the
disc, placed by a chart that fixes the disc. -/
theorem exists_draws_missesDisc {n : ℕ}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    {P : Diagram.PlaneDiagram n} (hP : P.IsProjectionOf L) {c : ℝ × ℝ} {r : ℝ}
    (hmiss : ∀ i θ, planeProj (L i θ) ∉ roundDisc c r) :
    ∃ (D : GlFoam.DrawnDiagram) (h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)),
      D.IsUncoloured ∧ CrossingsApart D ∧ Draws D L h ∧ MissesDisc D (roundDisc c r) ∧
        EqOn h id (roundDisc c r) := by
  classical
  obtain ⟨c₀, m, M, δ, ε, ρ, cT, N₀, hε1, hT⟩ := exists_shift_forall_isTight hP
  set γ : Fin n → ℝ → EuclideanSpace ℝ (Fin 3) := fun i t => L i (t + c₀)
  have hper : ∀ i θ, ∃ u ∈ Icc (0 : ℝ) (2 * Real.pi), L i θ = L i u := fun i θ => by
    obtain ⟨u, hu, he⟩ := (L.periodic i).exists_mem_Ico₀ Real.two_pi_pos θ
    exact ⟨u, Ico_subset_Icc_self hu, he⟩
  have hcont : ∀ i, Continuous fun θ => planeProj (L i θ) := fun i => by
    have := (L.contDiff i).continuous
    unfold planeProj
    fun_prop
  set S : Set (ℝ × ℝ) := ⋃ i, (fun θ => planeProj (L i θ)) '' Icc 0 (2 * Real.pi)
  have hS : IsCompact S := isCompact_iUnion fun i => isCompact_Icc.image (hcont i)
  have hdisj : Disjoint S (roundDisc c r) := disjoint_left.2 fun _ hx => by
    obtain ⟨i, θ, -, rfl⟩ := mem_iUnion.1 hx
    exact hmiss i θ
  obtain ⟨η, hη, hfar⟩ := (hS.prod (isCompact_roundDisc c r)).exists_forall_le'
    (f := fun p => ‖p.1 - p.2‖) (a := 0) (by fun_prop) fun p hp =>
      norm_sub_pos_iff.2 fun e => disjoint_left.1 hdisj hp.1 (e ▸ hp.2)
  have hgap : ∀ i θ, ∀ z ∈ roundDisc c r, η ≤ ‖toPlane (shadowCurves γ i θ) - z‖ :=
    fun i θ z hz => by
    obtain ⟨u, hu, he⟩ := hper i (θ + c₀)
    exact hfar (toPlane (shadowCurves γ i θ), z)
      ⟨mem_iUnion.2 ⟨i, u, hu, (congrArg planeProj he).symm⟩, hz⟩
  -- a fine polygon
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (4 * (|M| + 1) * (2 * Real.pi) / η)
  set N := max N₀ N₁
  have T := hT N (le_max_left _ _)
  set v := tightVertices γ N
  have hstep := step_pos N
  have hsmall : 4 * ((|M| + 1) * step N) < η := by
    have hN : (N₁ : ℝ) ≤ N := by exact_mod_cast le_max_right N₀ N₁
    rw [div_lt_iff₀ hη] at hN₁
    rw [step, ← mul_assoc, ← mul_div_assoc, div_lt_iff₀ (by positivity)]
    nlinarith
  have hMε : M + ε ≤ |M| + 1 := add_le_add (le_abs_self M) hε1
  have hεs : ε * step N ≤ (|M| + 1) * step N :=
    mul_le_mul_of_nonneg_right (hε1.trans (le_add_of_nonneg_left (abs_nonneg M))) hstep.le
  have hclose : ∀ i θ,
      ‖toPlane (polygonShadows v i θ) - toPlane (shadowCurves γ i θ)‖ ≤ ε * step N := fun i θ => by
    rw [← map_sub]
    exact (norm_toPlane_le _).trans ((T.fine i).close θ)
  -- nothing near the disc
  have hball : ∀ i θ, Disjoint
      (toPlane '' Metric.closedBall (shadowCurves γ i θ) ((|M| + 1) * step N)) (roundDisc c r) :=
    fun i θ => disjoint_left.2 fun _ hx hz => by
    obtain ⟨y, hy, rfl⟩ := hx
    have h1 := hgap i θ _ hz
    rw [norm_sub_rev, ← map_sub] at h1
    linarith [(norm_toPlane_le _).trans (mem_closedBall_iff_norm.1 hy),
      mul_pos (show (0 : ℝ) < |M| + 1 by positivity) hstep]
  -- the chart
  obtain ⟨ψ, hψ⟩ := exists_planeIsotopy_extension
    (Sum.elim (fun a : Fin n × ℝ => toPlane (polygonShadows v a.1 a.2))
      (fun z : roundDisc c r => (z : ℝ × ℝ)))
    (Sum.elim (fun a => toPlane (shadowCurves γ a.1 a.2)) fun z => (z : ℝ × ℝ))
    (K := 1 / 2) (by norm_num) (by
      have hmix : ∀ (a : Fin n × ℝ) (z : roundDisc c r),
          ‖toPlane (shadowCurves γ a.1 a.2) - toPlane (polygonShadows v a.1 a.2)‖ ≤
            1 / 2 * ‖toPlane (polygonShadows v a.1 a.2) - z‖ := fun a z => by
        have h1 := hclose a.1 a.2
        have h2 := hgap a.1 a.2 z z.2
        have h3 := norm_le_insert' (toPlane (shadowCurves γ a.1 a.2) - (z : ℝ × ℝ))
          (toPlane (polygonShadows v a.1 a.2) - z)
        rw [sub_sub_sub_cancel_right] at h3
        rw [norm_sub_rev] at h1
        linarith
      push_cast
      rintro (a | z) (b | w) <;>
        simp only [Sum.elim_inl, Sum.elim_inr, sub_self, sub_zero, zero_sub, norm_neg, norm_zero]
      · simp only [← map_sub]
        linarith [(norm_toPlane_le _).trans (T.displacement_le a.1 b.1 a.2 b.2),
          norm_le_two_mul_norm_toPlane (polygonShadows v a.1 a.2 - polygonShadows v b.1 b.2)]
      · exact hmix a w
      · rw [norm_sub_rev (z : ℝ × ℝ)]
        exact hmix b z
      · positivity)
  refine ⟨_, _, T.isDrawable.drawing_uncoloured, T.isDrawable.drawing_apart,
    T.draws hP (τ := fun _ t => t + c₀) (fun _ => by fun_prop)
      (fun _ => fun a b hab => by simpa using hab) (fun _ t => by ring) ψ
      (fun i θ => hψ (Sum.inl (i, θ))), ⟨fun e => ?_, fun x => ?_⟩,
    fun z hz => hψ (Sum.inr ⟨z, hz⟩)⟩
  · refine disjoint_left.2 fun y hy hz => ?_
    rw [segment_eq_image_lineMap] at hy
    obtain ⟨s, hs, rfl⟩ := hy
    set E := IsDrawable.edgeAt (fun _ : Fin n => N) e
    have hy : AffineMap.lineMap (T.isDrawable.drawing.tail e) (T.isDrawable.drawing.head e) s =
        toPlane (polygonShadows v E.1 (angleOf (E, s))) := by
      rw [← polygonShadow_polygonPoint E hs, shadow_polygonPoint]
      rfl
    rw [hy] at hz
    refine disjoint_left.1 (hball E.1 (angleOf (E, s))) ⟨_, ?_, rfl⟩ hz
    exact mem_closedBall_iff_norm.2 (((T.fine E.1).close _).trans hεs)
  · obtain ⟨s, s', hov, -⟩ := T.isDrawable.crossing_spec x
    set ex := IsDrawable.edgeAt (fun _ : Fin n => N) (T.isDrawable.drawing.overEdge x) with hex
    set ey := IsDrawable.edgeAt (fun _ : Fin n => N) (T.isDrawable.drawing.underEdge x) with hey
    have hcorners : corners T.isDrawable.drawing x = {shadowStart v ex,
        shadowStart v (nextEdge ex), shadowStart v ey, shadowStart v (nextEdge ey)} := rfl
    rw [hcorners]
    refine Disjoint.mono_left ?_ (hball ex.1 (angleOf (ex, s)))
    exact le_trans (T.crossingHull_subset_ball (p := (ex, s)) (q := (ey, s')) hov)
      (image_mono (Metric.closedBall_subset_closedBall
        (mul_le_mul_of_nonneg_right hMε hstep.le)))

end FloerLinks.MorseFlat

end
