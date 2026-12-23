/-
The axis of a cube in which a graph in a bordism is one strand.
-/
import Canon.DGGPR.Proofs.Local.VariationExistence
import Canon.Lemmas.FurtherNotions.Proofs.DualGraph.Arcs
import Canon.Lemmas.FurtherNotions.Proofs.DualGraph.Painted
import Canon.Lemmas.Skein.RibbonSkein.Local

/-!
# The axis of a cube on a ribbon

If a graph in a bordism is one strand in a cube, directed upwards, then the axis of the cube is a
part of one ribbon, and beyond a point of the axis it lies in the half of the ribbon to which the
ribbon is directed.

## Main results

* `FurtherNotions.DualGraph.exists_strand_eq_axis`: the axis lies on one ribbon.
* `FurtherNotions.DualGraph.axis_mem_half`: the half of the ribbon in which a half of the axis lies.
-/

open scoped Manifold ContDiff Topology
open BordismB CategoryTheory MonoidalCategory RibbonGraphB RibbonGraphB.Diagram Set Filter DGGPR
open DGGPR.Spanning (axisPoints cylinder_point)

noncomputable section

universe v u

namespace FurtherNotions.DualGraph

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S S' : DecoratedSurface C} {W : BordismB S.surface S'.surface}
  {T : CobordismGraph (S := S) (S' := S') W} {ψ β : ℝ × ℝ × ℝ → W.carrier} {X : C}

/-- In a cube in which the graph is one strand the points of the graph are those of the axis. -/
theorem mem_figure_iff_of_part_eq
    (h₀ : ManifoldFigure.part T.figure (β '' Icc 0 1) = Figure.image (𝓡∂ (2 + 1)) β
      (RibbonDiagramB.id (FreeMonoidalCategory.of (X, true))).figure)
    (z : Σ x : W.carrier, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C) :
    z ∈ T.figure.1 ∧ z.1 ∈ β '' Icc 0 1 ↔
      ∃ w ∈ axisPoints (X, true) (Icc 0 1), pushPoint β w = z := by
  rw [← cylinder_point]
  exact Set.ext_iff.1 (congrArg Prod.fst h₀) z

/-- Through every point of the axis goes a ribbon, directed upwards. -/
theorem exists_ribbon_eq_axis (hψ : IsClosedChart T ψ)
    (h₀ : ManifoldFigure.part T.figure (β '' Icc 0 1) = Figure.image (𝓡∂ (2 + 1)) β
      (RibbonDiagramB.id (FreeMonoidalCategory.of (X, true))).figure)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ r, ∃ s ∈ Icc (0 : ℝ) 1, T.diagram.strand r s ∈ openCube ∧
      ψ (T.diagram.strand r s) = β (1 / 2, 1 / 2, t) ∧ ∃ a > (0 : ℝ),
        (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) β (1 / 2, 1 / 2, t) (0, 0, 1) :
          EuclideanSpace ℝ (Fin (2 + 1))) =
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ψ (T.diagram.strand r s)
          ((a * outward (T.diagram.graph.dir r)) • deriv (T.diagram.strand r) s) := by
  obtain ⟨hz, -⟩ := (mem_figure_iff_of_part_eq h₀ _).2
    ⟨((1 / 2, 1 / 2, t), (0, 0, 1), (1, 0, 0), X), ⟨t, ht, 1, one_pos, 1, one_pos, 0, by
      simp [outward]⟩, rfl⟩
  obtain ⟨h, _, ⟨r, s, hs, a, ha, b, hb, c, rfl⟩, hcube, e⟩ := (T.mem_figure_fst_iff _).1 hz
  rw [← pushPoint_congr _ ((hψ.eqOn h).eventuallyEq_of_mem (isOpen_openCube.mem_nhds hcube))] at e
  exact ⟨r, s, hs, hcube, congrArg Sigma.fst e, a, ha,
    (StandardForms.SkeinBaseChange.vector_eq_of_eq e).symm⟩

/-- **The axis lies on one ribbon.** -/
theorem exists_strand_eq_axis (hψ : IsClosedChart T ψ)
    (hT : ∀ r, T.diagram.graph.annular r = false) (hβ : Continuous β)
    (h₀ : ManifoldFigure.part T.figure (β '' Icc 0 1) = Figure.image (𝓡∂ (2 + 1)) β
      (RibbonDiagramB.id (FreeMonoidalCategory.of (X, true))).figure)
    {r : Fin T.diagram.graph.ribbons} (hr : ∃ h, ∃ u ∈ Icc (0 : ℝ) 1,
      T.diagram.strand r u ∈ openCube ∧ T.chart h (T.diagram.strand r u) ∈ β '' Icc 0 1)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ s ∈ Icc (0 : ℝ) 1, T.diagram.strand r s ∈ openCube ∧
      ψ (T.diagram.strand r s) = β (1 / 2, 1 / 2, t) ∧ ∃ a > (0 : ℝ),
        (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) β (1 / 2, 1 / 2, t) (0, 0, 1) :
          EuclideanSpace ℝ (Fin (2 + 1))) =
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ψ (T.diagram.strand r s)
          ((a * outward (T.diagram.graph.dir r)) • deriv (T.diagram.strand r) s) := by
  obtain ⟨h, u, hu, hcube, hball⟩ := hr
  have hz : pushPoint (T.chart h) (T.diagram.strand r u,
      ((1 : ℝ) * outward (T.diagram.graph.dir r)) • deriv (T.diagram.strand r) u,
      (1 : ℝ) • T.diagram.framing r u + (0 : ℝ) • deriv (T.diagram.strand r) u,
      T.diagram.colouring.ribbon r) ∈ T.figure.1 :=
    (T.mem_figure_fst_iff _).2 ⟨h, _, ⟨r, u, hu, 1, one_pos, 1, one_pos, 0, rfl⟩, hcube, rfl⟩
  obtain ⟨_, ⟨t₁, ht₁, x, -, y, -, w, rfl⟩, e⟩ := (mem_figure_iff_of_part_eq h₀ _).1 ⟨hz, hball⟩
  have e₁ : β (1 / 2, 1 / 2, t₁) = ψ (T.diagram.strand r u) :=
    (congrArg Sigma.fst e).trans (hψ.eqOn h hcube).symm
  let K : Fin T.diagram.graph.ribbons → Set (Icc (0 : ℝ) 1) := fun i =>
    (fun x : Icc (0 : ℝ) 1 => β (1 / 2, 1 / 2, x)) ⁻¹'
      ((fun u => ψ (T.diagram.strand i u)) '' Icc 0 1)
  have hK : ∀ i, IsClosed (K i) := fun i => (isCompact_Icc.image_of_continuousOn
    (hψ.continuousOn.comp (T.diagram.strand_contDiff i).continuous.continuousOn
      fun u hu => T.diagram.strand_mem_support i hu)).isClosed.preimage
    (hβ.comp (by fun_prop))
  obtain ⟨r', s, hs, hcube', hs', ha⟩ := exists_ribbon_eq_axis hψ h₀ ht
  obtain ⟨s', hs₁, e'⟩ : (⟨t, ht⟩ : Icc (0 : ℝ) 1) ∈ K r :=
    DefectTQFT.RT.Recolour.mem_of_isClosed_disjoint_cover hK
      (fun x => by
        obtain ⟨i, s, hs, -, e, -⟩ := exists_ribbon_eq_axis hψ h₀ x.2
        exact ⟨i, s, hs, e⟩)
      (by
        rintro x i j ⟨s, hs, h1⟩ ⟨s', hs', h2⟩
        exact (eq_of_strand_eq hψ hT hs hs' (h1.trans h2.symm)).1)
      (x := ⟨t₁, ht₁⟩) ⟨u, hu, e₁.symm⟩ _
  obtain ⟨rfl, rfl⟩ := eq_of_strand_eq hψ hT hs hs₁ (hs'.trans e'.symm)
  exact ⟨s, hs, hcube', hs', ha⟩

/-- **A half of the axis lies in a half of the ribbon**: the upper half in that to which the
ribbon is directed, the lower half in the other one. -/
theorem axis_mem_half (hψ : IsClosedChart T ψ) (hT : ∀ r, T.diagram.graph.annular r = false)
    (hβ : IsOrientedCube W.orientation β)
    (h₀ : ManifoldFigure.part T.figure (β '' Icc 0 1) = Figure.image (𝓡∂ (2 + 1)) β
      (RibbonDiagramB.id (FreeMonoidalCategory.of (X, true))).figure)
    {r : Fin T.diagram.graph.ribbons} (hr : ∃ h, ∃ u ∈ Icc (0 : ℝ) 1,
      T.diagram.strand r u ∈ openCube ∧ T.chart h (T.diagram.strand r u) ∈ β '' Icc 0 1)
    {m : Fin T.diagram.graph.ribbons → ℝ} {t₀ : ℝ} (ht₀ : t₀ ∈ Icc (0 : ℝ) 1)
    (hm : m r ∈ Icc (0 : ℝ) 1) (hmt : ψ (T.diagram.strand r (m r)) = β (1 / 2, 1 / 2, t₀))
    {b : Bool} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (htb : 0 < outward b * (t - t₀)) :
    β (1 / 2, 1 / 2, t) ∈ half T ψ m (r, T.diagram.graph.dir r == b) := by
  have hax : ∀ t ∈ Icc (0 : ℝ) 1, ((1 / 2 : ℝ), (1 / 2 : ℝ), t) ∈ Icc (0 : ℝ × ℝ × ℝ) 1 :=
    fun t ht => mem_Icc_space_iff.2 ⟨by norm_num, by norm_num, ht⟩
  have hβc : Continuous β := hβ.1.continuous
  set J : Set ℝ := {t | t ∈ Icc (0 : ℝ) 1 ∧ 0 < outward b * (t - t₀)}
  have hJ : _root_.IsPreconnected J := by
    refine Set.OrdConnected.isPreconnected ⟨fun x hx y hy z hz =>
      ⟨⟨hx.1.1.trans hz.1, hz.2.trans hy.1.2⟩, ?_⟩⟩
    have h1 := hx.2
    have h2 := hy.2
    cases b <;> simp only [outward] at h1 h2 ⊢ <;> simp at h1 h2 ⊢ <;> linarith [hz.1, hz.2]
  have hmem : ∀ t ∈ J, ∃ b', β (1 / 2, 1 / 2, t) ∈ half T ψ m (r, b') := by
    intro t ht
    obtain ⟨s, hs, -, e, -⟩ := exists_strand_eq_axis hψ hT hβc h₀ hr ht.1
    have hne : s ≠ m r := by
      rintro rfl
      have h1 := hβ.2.2 (hax t ht.1) (hax t₀ ht₀) (e.symm.trans hmt)
      simp only [Prod.mk.injEq] at h1
      have h2 := ht.2
      rw [h1.2.2, sub_self, mul_zero] at h2
      exact h2.false
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨false, s, hs, by simp [outward, h], e⟩
    · exact ⟨true, s, hs, by simp [outward, h], e⟩
  obtain ⟨b', hb'⟩ := hmem t ⟨ht, htb⟩
  have hall : ∀ s ∈ J, β (1 / 2, 1 / 2, s) ∈ half T ψ m (r, b') := fun s hs =>
    mem_half_of_isPreconnected hψ hT hJ (η := fun t => β (1 / 2, 1 / 2, t))
      (hβc.comp (by fun_prop)).continuousOn (fun s hs => (hmem s hs).elim fun b h => ⟨_, h⟩)
      ⟨ht, htb⟩ hb' hs
  suffices h : b = (T.diagram.graph.dir r == b') by
    have e : (T.diagram.graph.dir r == (T.diagram.graph.dir r == b')) = b' := by
      cases T.diagram.graph.dir r <;> cases b' <;> rfl
    rw [h, e]
    exact hb'
  have hc : 0 < outward b * (level b - t₀) := by
    cases b <;> simp only [outward, level] at htb ⊢ <;> simp at htb ⊢ <;> linarith [ht.1, ht.2]
  have hc' : 0 < outward b' * (level b' - m r) := by
    obtain ⟨u, hu, h1, -⟩ := hb'
    cases b' <;> simp only [outward, level] at h1 ⊢ <;> simp at h1 ⊢ <;> linarith [hu.1, hu.2]
  obtain ⟨s₀, hs₀, hcube, e₀, a, ha, hv⟩ := exists_strand_eq_axis hψ hT hβc h₀ hr ht₀
  obtain ⟨-, rfl⟩ := eq_of_strand_eq hψ hT hs₀ hm (e₀.trans hmt.symm)
  obtain ⟨hd, hinj⟩ := hψ.mdifferentiableAt (T.diagram.strand_mem_support r hm) hcube
  set χ := extChartAt (𝓡∂ (2 + 1)) (β (1 / 2, 1 / 2, t₀))
  have hχ : HasMFDerivAt (𝓡∂ (2 + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 + 1))) χ
      (β (1 / 2, 1 / 2, t₀)) (mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 + 1))) χ
        (β (1 / 2, 1 / 2, t₀))) :=
    (mdifferentiableAt_extChartAt (by simp)).hasMFDerivAt
  have hA : HasDerivAt (fun s => χ (β (1 / 2, 1 / 2, t₀ + s * (level b - t₀))))
      (mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 + 1))) χ (β (1 / 2, 1 / 2, t₀))
        (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) β (1 / 2, 1 / 2, t₀) (0, 0, level b - t₀)))
      (level false) := by
    have hl : HasDerivAt (fun s : ℝ => ((1 / 2 : ℝ), (1 / 2 : ℝ), t₀ + s * (level b - t₀)))
        (0, 0, level b - t₀) (level false) :=
      (hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk
        ((hasDerivAt_mul_const (level b - t₀)).const_add t₀))
    exact HasFDerivAt.comp_hasDerivAt_of_eq (l := fun p => χ (β p)) (level false)
      (hasMFDerivAt_iff_hasFDerivAt.1 (hχ.comp (1 / 2, 1 / 2, t₀)
        ((hβ.1 _).mdifferentiableAt (by simp)).hasMFDerivAt)) hl (by simp [level])
  have hχ' : HasMFDerivAt (𝓡∂ (2 + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 + 1))) χ
      (ψ (T.diagram.strand r (m r))) (mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 + 1))) χ
        (ψ (T.diagram.strand r (m r)))) := by
    rw [hmt]
    exact hχ
  have hB : HasDerivAt (fun x => χ (ψ (T.diagram.strand r (m r + x * (level b' - m r)))))
      (mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 + 1))) χ
        (ψ (T.diagram.strand r (m r))) (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ψ
          (T.diagram.strand r (m r)) ((level b' - m r) • deriv (T.diagram.strand r) (m r))))
      (level false) := by
    have hl : HasDerivAt (fun x : ℝ => T.diagram.strand r (m r + x * (level b' - m r)))
        ((level b' - m r) • deriv (T.diagram.strand r) (m r)) (level false) :=
      HasDerivAt.scomp_of_eq (level false)
        (((T.diagram.strand_contDiff r).differentiable (by simp)) (m r)).hasDerivAt
        ((hasDerivAt_mul_const (level b' - m r)).const_add (m r)) (by simp [level])
    exact HasFDerivAt.comp_hasDerivAt_of_eq (l := fun p => χ (ψ p)) (level false)
      (hasMFDerivAt_iff_hasFDerivAt.1 (hχ'.comp (T.diagram.strand r (m r)) hd.hasMFDerivAt)) hl
      (by simp [level])
  have hc0 : level b - t₀ ≠ 0 := fun h0 => by simp [h0] at hc
  have hc0' : level b' - m r ≠ 0 := fun h0 => by simp [h0] at hc'
  have hsub : ∀ O ∈ 𝓝 (level false), ∀ᶠ s in 𝓝[Icc (0 : ℝ) 1] (level false),
      ∃ x ∈ O, x ∈ Icc (0 : ℝ) 1 ∧ χ (β (1 / 2, 1 / 2, t₀ + s * (level b - t₀))) =
        χ (ψ (T.diagram.strand r (m r + x * (level b' - m r)))) := by
    intro O' hO'
    obtain ⟨O, hOO', hO, h0⟩ := mem_nhds_iff.1 hO'
    let K : Set ℝ := Icc 0 1 ∩ ((fun u => (u - m r) / (level b' - m r)) ⁻¹' O)ᶜ
    have hK : IsClosed ((fun u => ψ (T.diagram.strand r u)) '' K) :=
      ((isCompact_Icc.inter_right (hO.preimage (by fun_prop)).isClosed_compl).image_of_continuousOn
        (hψ.continuousOn.comp (T.diagram.strand_contDiff r).continuous.continuousOn
          fun u hu => T.diagram.strand_mem_support r hu.1)).isClosed
    have hnot : β (1 / 2, 1 / 2, t₀) ∉ (fun u => ψ (T.diagram.strand r u)) '' K := by
      rintro ⟨u, hu, e⟩
      obtain ⟨-, rfl⟩ := eq_of_strand_eq hψ hT hu.1 hm (e.trans hmt.symm)
      exact hu.2 (by simpa [level] using h0)
    have hfar : ∀ᶠ s in 𝓝[Icc (0 : ℝ) 1] (level false),
        β (1 / 2, 1 / 2, t₀ + s * (level b - t₀)) ∉ (fun u => ψ (T.diagram.strand r u)) '' K := by
      have hcont : Continuous fun s => β (1 / 2, 1 / 2, t₀ + s * (level b - t₀)) :=
        hβc.comp (by fun_prop)
      exact (hcont.continuousAt.eventually (hK.isOpen_compl.mem_nhds
        (by simpa [level] using hnot))).filter_mono nhdsWithin_le_nhds
    filter_upwards [hfar, self_mem_nhdsWithin] with s hs hsI
    rcases hsI.1.eq_or_lt with rfl | hs0
    · exact ⟨0, hOO' h0, ⟨le_rfl, zero_le_one⟩, by simp [hmt]⟩
    have hin : t₀ + s * (level b - t₀) ∈ Icc (0 : ℝ) 1 := by
      have h2 := level_mem_Icc b
      constructor <;> nlinarith [hsI.1, hsI.2, ht₀.1, ht₀.2, h2.1, h2.2]
    obtain ⟨u, hu, h1, e⟩ := hall _ ⟨hin, by
      rw [add_sub_cancel_left, mul_left_comm]
      exact mul_pos hs0 hc⟩
    refine ⟨(u - m r) / (level b' - m r), hOO' ?_, ⟨?_, ?_⟩, ?_⟩
    · by_contra hx
      exact hs ⟨u, ⟨hu, hx⟩, e⟩
    · rw [← mul_div_mul_left _ _ (outward_ne_zero b')]
      exact (div_pos h1 hc').le
    · rw [← mul_div_mul_left _ _ (outward_ne_zero b'), div_le_one hc']
      cases b' <;> simp [outward, level, hu.1, hu.2]
    · rw [div_mul_cancel₀ _ hc0', add_sub_cancel, e]
  have hD : deriv (T.diagram.strand r) (m r) ≠ 0 := by
    simpa using (T.diagram.framing_independent r _ hm).ne_zero 0
  have hχinj : Function.Injective (mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 + 1))) χ
      (ψ (T.diagram.strand r (m r)))) :=
    (isInvertible_mfderiv_extChartAt (by rw [hmt]; exact mem_extChartAt_source _)).bijective.1
  have key := StandardForms.SkeinBaseChange.beq_eq_of_subset_curve (d := b)
    (d' := (T.diagram.graph.dir r == b')) hA hB
    (fun h => smul_ne_zero hc0' hD (hinj ((hχinj (h.trans (map_zero _).symm)).trans
      (map_zero _).symm))) (by simp [level, hmt]) hsub
    (t := outward b * (level b - t₀) * a / (outward b' * (level b' - m r)))
    (div_pos (mul_pos hc ha) hc') (by
      rw [hmt]
      set L : EuclideanSpace ℝ (Fin (2 + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
        mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 + 1))) χ (β (1 / 2, 1 / 2, t₀))
      set B : ℝ × ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) β (1 / 2, 1 / 2, t₀)
      set P : ℝ × ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ψ (T.diagram.strand r (m r))
      have hv' : B (0, 0, 1) =
          P ((a * outward (T.diagram.graph.dir r)) • deriv (T.diagram.strand r) (m r)) := hv
      have h1 : B (0, 0, level b - t₀) = (level b - t₀) • B (0, 0, 1) := by
        rw [← map_smul]
        simp
      change outward b • L (B (0, 0, level b - t₀)) =
        _ • L (P ((level b' - m r) • deriv (T.diagram.strand r) (m r)))
      rw [h1, hv', map_smul, map_smul, map_smul, map_smul, map_smul, smul_smul, smul_smul,
        smul_smul]
      congr 1
      have h2 : outward (T.diagram.graph.dir r == b') =
          outward (T.diagram.graph.dir r) * outward b' := by
        cases T.diagram.graph.dir r <;> cases b' <;> simp [outward]
      have h3 := outward_ne_zero b'
      rw [h2]
      field_simp)
  cases b <;> cases h : (T.diagram.graph.dir r == b') <;> simp [h] at key ⊢

end FurtherNotions.DualGraph

end
