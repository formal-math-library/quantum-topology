/-
Segments of the shell that a map carries off a laid cobordism.
-/
import Canon.Lemmas.FloerLinks.Ball.CoordChange.ShellReading
import Canon.Lemmas.Manifold.DenseComplImage
import Canon.Lemmas.Manifold.AdaptedChart

/-!
# Segments off the laid cobordism

In the shell the points that a map of the shell carries into the laid cobordism of a frame form a
compact set covered by finitely many surfaces, so the directions of those points have dense
complement: in every open set of directions some segment is carried off the cobordism, and this
stays so for nearby times of a family of maps.

## Main results

* `FloerLinks.Ball.ShellFrame.exists_segmentOff`: segments off it are dense.
* `FloerLinks.Ball.ShellFrame.eventually_segmentOff`: being off it is open along a family.
* `FloerLinks.Ball.ShellFrame.segmentOff_id_omitted`: the segment left out by the frame is off.
-/

open FoamCat Set Function Metric Filter Module Lasagna.GlTwo
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerLinks.Ball

/-- Euclidean four-space. -/
private abbrev E₄ : Type := EuclideanSpace ℝ (Fin 4)

/-- The unit sphere of four-space. -/
private abbrev S₃ : Type := sphere (0 : E₄) 1

attribute [local instance] fact_finrank_four

namespace ShellFrame

variable {X Y : BallLink} {R : ShellFrame X Y}

/-- The segment over the point left out by the frame is off the laid cobordism. -/
theorem segmentOff_id_omitted : R.SegmentOff id R.omitted := fun _ ht h =>
  h.1.2 (radialDir_shellAt _ (by linarith [ht.1]))

/-- **Being off is open along a family.** -/
theorem eventually_segmentOff {F : ℝ → E₄ → E₄} (hF : IsShellFamily F) {q : S₃} {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) (hq : R.SegmentOff (F u) q) :
    ∀ᶠ s in 𝓝[Icc 0 1] u, R.SegmentOff (F s) q := by
  have ho := isOpen_pulledParams (L := ⟨_, R.lower.link⟩) (M := ⟨_, R.upper.link⟩) R.cobordism hF
    (q := q) R.isSphereChart'
  have h : ∀ᶠ s in 𝓝 u, ∀ t ∈ Icc (0 : ℝ) 1, (s, t) ∈
      pulledParams (L := ⟨_, R.lower.link⟩) (M := ⟨_, R.upper.link⟩) R.cobordism hF R.omitted
        R.chart q :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun t ht => ho.mem_nhds
      ⟨show (-1 : ℝ) < t by linarith [ht.1],
        fun p => mem_shellRegion hF hu (shellAt_mem_roundShell p ht), hq t ht⟩
  exact (h.filter_mono nhdsWithin_le_nhds).mono fun s hs t ht => (hs t ht).2.2

/-- Near a point that a map of the shell carries into the laid cobordism, all such points of the
shell lie on one smooth surface, parametrised over a compact disc. -/
theorem exists_surfacePatch {D : E₄ → E₄} (hD : IsShellMap D) {y : E₄} (hy : y ∈ roundShell)
    (hyc : D y ∈ R.cone) :
    ∃ N ∈ 𝓝 y, ∃ (K : Set (ℝ × ℝ)) (B : Set (ℝ × ℝ)) (σ : ℝ × ℝ → E₄), IsCompact K ∧ K ⊆ B ∧
      IsOpen B ∧ ContDiffOn ℝ ∞ σ B ∧ ∀ z ∈ N, D z ∈ R.cone → z ∈ σ '' K := by
  obtain ⟨hyd, hyS⟩ := hyc
  have hyS' : ((polarChart R.chart (D y)).2, (polarChart R.chart (D y)).1) ∈
      R.cobordism.carrier := hyS
  obtain ⟨V, φ, hφ, r, hr, hrp⟩ := R.cobordism.exists_chart' _ hyS'
  obtain ⟨W, hW, hsW, hDW⟩ := hD.exists_contDiffOn
  let L : E₄ ≃L[ℝ] E₄ :=
    ContinuousLinearMap.toContinuousLinearEquivOfDetNeZero _ (hD.det_pos y hy).ne'
  have hd : HasFDerivAt D (L : E₄ →L[ℝ] E₄) y :=
    ((hDW.contDiffAt (hW.mem_nhds (hsW hy))).differentiableAt (by simp)).hasFDerivAt.congr_fderiv
      (ContinuousLinearMap.ext fun _ => rfl)
  obtain ⟨Φ, hyΦ, -, hΦD, -, hΦs⟩ :=
    Manifold.exists_openPartialHomeomorph_contDiffOn hW (hsW hy) hDW hd
  set P : ℝ × ℝ → E₄ := fun w => polarPoint R.chart ((φ w).2, (φ w).1)
  have hP : ContDiffOn ℝ ∞ P V := (contDiff_polarPoint R.isSphereChart'.1).comp_contDiffOn
    ((contDiff_snd.prodMk contDiff_fst).comp_contDiffOn hφ.contDiffOn)
  have hPr : P r = D y := by
    show polarPoint R.chart ((φ r).2, (φ r).1) = _
    rw [hrp]
    exact polarPoint_polarChart R.isSphereChart' hyd
  set B : Set (ℝ × ℝ) := V ∩ P ⁻¹' Φ.target
  have hB : IsOpen B := hP.continuousOn.isOpen_inter_preimage hφ.isOpen Φ.open_target
  have hrB : r ∈ B := ⟨hr, by rw [mem_preimage, hPr, ← hΦD y]; exact Φ.map_source hyΦ⟩
  obtain ⟨ε, hε, hεB⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hB.mem_nhds hrB)
  obtain ⟨O, hO, hOe⟩ := hφ.exists_isOpen_image
    (ball_subset_closedBall.trans (hεB.trans inter_subset_left)) (isOpen_ball (x := r) (ε := ε))
  have hyO : ((polarChart R.chart (D y)).2, (polarChart R.chart (D y)).1) ∈ O :=
    (hOe ▸ ⟨r, mem_ball_self hε, hrp⟩ : _ ∈ R.cobordism.carrier ∩ O).2
  have hc : ContinuousAt (fun z => polarChart R.chart (D z)) y :=
    (((contDiffOn_polarChart R.isSphereChart').continuousOn.continuousAt
      ((isOpen_polarDomain R.omitted).mem_nhds hyd))).comp hd.continuousAt
  refine ⟨Φ.source ∩ (fun z => ((polarChart R.chart (D z)).2, (polarChart R.chart (D z)).1)) ⁻¹' O,
    inter_mem (Φ.open_source.mem_nhds hyΦ) ((hc.snd.prodMk hc.fst).preimage_mem_nhds
      (hO.mem_nhds hyO)), closedBall r ε, B, Φ.symm ∘ P, isCompact_closedBall _ _, hεB, hB,
    hΦs.comp (hP.mono inter_subset_left) fun w hw => hw.2, fun z hz hzc => ?_⟩
  obtain ⟨w, hw, hwe⟩ : ((polarChart R.chart (D z)).2, (polarChart R.chart (D z)).1) ∈
      φ '' ball r ε := hOe ▸ ⟨hzc.2, hz.2⟩
  refine ⟨w, ball_subset_closedBall hw, ?_⟩
  show Φ.symm (polarPoint R.chart ((φ w).2, (φ w).1)) = z
  rw [hwe, polarPoint_polarChart R.isSphereChart' hzc.1, ← hΦD z]
  exact Φ.left_inv hz.1

/-- **Segments off are dense.** -/
theorem exists_segmentOff {D : E₄ → E₄} (hD : IsShellMap D) {O : Set S₃} (hO : IsOpen O)
    (hne : O.Nonempty) : ∃ q ∈ O, R.SegmentOff D q := by
  have hA : IsCompact roundShell := by
    rw [show roundShell = closedBall (0 : E₄) 1 ∩ {x | 1 / 2 ≤ ‖x‖} by
      ext x; simp [roundShell, and_comm]]
    exact (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)
  obtain ⟨W, hW, hsW, hDW⟩ := hD.exists_contDiffOn
  have ho : IsOpen (W ∩ D ⁻¹' ({0}ᶜ \ R.cone)) := hDW.continuousOn.isOpen_inter_preimage hW
    (isOpen_compl_surfaceCone _ R.isSphereChart')
  set Z : Set E₄ := {y | y ∈ roundShell ∧ D y ∈ R.cone}
  have hZ : IsCompact Z := by
    rw [show Z = roundShell \ (W ∩ D ⁻¹' ({0}ᶜ \ R.cone)) by
      ext y
      exact ⟨fun h => ⟨h.1, fun h' => h'.2.2 h.2⟩, fun h => ⟨h.1, by
        by_contra hn
        exact h.2 ⟨hsW h.1, ne_zero_of_mem_roundShell (hD.bijOn.mapsTo h.1), hn⟩⟩⟩]
    exact hA.diff ho
  choose! N hN K B σ hK hKB hB hσ hcov using fun y (hy : y ∈ Z) => exists_surfacePatch hD hy.1 hy.2
  obtain ⟨T, hTZ, hT⟩ := hZ.elim_nhds_subcover N hN
  -- the scaled patches
  set bad : E₄ → Set E₄ := fun y =>
    (fun q : (ℝ × ℝ) × ℝ => q.2 • σ y q.1) '' (K y ×ˢ Icc (0 : ℝ) 2)
  have hsm : ∀ y ∈ T, ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × ℝ) 𝓘(ℝ, E₄) 1
      (fun q : (ℝ × ℝ) × ℝ => q.2 • σ y q.1) (B y ×ˢ univ) := fun y hy =>
    contMDiffOn_iff_contDiffOn.2 ((contDiffOn_snd.smul (((hσ y (hTZ y hy)).of_le (by simp)).comp
      contDiffOn_fst fun q hq => hq.1)).of_le le_rfl)
  have hclosed : ∀ y ∈ T, IsClosed (bad y) := fun y hy =>
    (((hK y (hTZ y hy)).prod isCompact_Icc).image_of_continuousOn
      ((hsm y hy).continuousOn.mono (prod_mono (hKB y (hTZ y hy)) (subset_univ _)))).isClosed
  have hdense : Dense (⋂ y ∈ (T : Set E₄), (bad y)ᶜ) :=
    dense_biInter_of_isOpen (fun y hy => (hclosed y hy).isOpen_compl) T.finite_toSet.countable
      fun y hy => (Manifold.dense_compl_image_of_contMDiffOn ((hB y (hTZ y hy)).prod isOpen_univ)
        (hsm y hy) (by simp [Module.finrank_prod])).mono (compl_subset_compl.2 (image_mono
          (prod_mono (hKB y (hTZ y hy)) (subset_univ _))))
  obtain ⟨p, hp⟩ := hne
  have hdir : ContinuousOn LinkedBall.radialDir ({0}ᶜ : Set E₄) :=
    LinkedBall.contMDiffOn_radialDir.continuousOn
  have hU : IsOpen ({0}ᶜ ∩ LinkedBall.radialDir ⁻¹' O ∩ ball (0 : E₄) 1) :=
    (hdir.isOpen_inter_preimage isOpen_compl_singleton hO).inter isOpen_ball
  have hhalf : shellAt p 0 ∈ ({0}ᶜ ∩ LinkedBall.radialDir ⁻¹' O ∩ ball (0 : E₄) 1) :=
    ⟨⟨shellAt_ne_zero p (by norm_num), by
      show LinkedBall.radialDir (shellAt p 0) ∈ O
      rwa [radialDir_shellAt p (by norm_num)]⟩, by
      rw [mem_ball_zero_iff, norm_shellAt p (by norm_num)]
      norm_num⟩
  obtain ⟨x, ⟨⟨hx0, hxO⟩, hx1⟩, hxT⟩ := hdense.inter_open_nonempty _ hU ⟨_, hhalf⟩
  refine ⟨LinkedBall.radialDir x, hxO, fun t ht hmem => ?_⟩
  have hz : shellAt (LinkedBall.radialDir x) t ∈ Z := ⟨shellAt_mem_roundShell _ ht, hmem⟩
  obtain ⟨y, hy, hzN⟩ := mem_iUnion₂.1 (hT hz)
  obtain ⟨w, hw, hwe⟩ := hcov y (hTZ y hy) _ hzN hmem
  refine mem_iInter₂.1 hxT y hy ⟨(w, ‖x‖ / (1 / 2 + 1 / 2 * t)), ⟨hw, div_nonneg (norm_nonneg _) (by linarith [ht.1]), ?_⟩, ?_⟩
  · rw [mem_ball_zero_iff] at hx1
    rw [div_le_iff₀ (by linarith [ht.1])]
    linarith [ht.1]
  · show (‖x‖ / (1 / 2 + 1 / 2 * t)) • σ y w = x
    rw [hwe, shellAt, LinkedBall.coe_radialDir hx0, smul_smul, smul_smul]
    convert one_smul ℝ x using 2
    have hxn := norm_ne_zero_iff.2 hx0
    field_simp
    exact div_self (by linarith [ht.1])

end ShellFrame

end FloerLinks.Ball

end
