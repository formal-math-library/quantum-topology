/-
Discs on the torus and the surface outside them.
-/
import Canon.Lemmas.Jordan.CellFilling
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.PlaneDisc
import Canon.Lemmas.NormalSurfaces.SeifertClass.OuterDisc
import Canon.Lemmas.Surface.DiscType
import Canon.Lemmas.Surface.Puncture
import Canon.Lemmas.Surface.TorusSeparation
import Canon.Lemmas.Surface.TorusType

/-!
# Discs on the torus

A closed disc of the torus is a round disc of a chart by the plane: it lifts to the plane, and the
covering is injective near the lift.  So the torus less the disc is the torus less a point.

## Main results

* `FurtherTheorems.MaximalMarkings.exists_isOpenEmbedding_torus`: the chart.
* `FurtherTheorems.MaximalMarkings.exists_outside_torus`: the surface outside the disc.
-/

open Metric Set Topology Surface

noncomputable section

namespace FurtherTheorems.MaximalMarkings

/-- **A curve of the torus which bounds a disc** is a round circle of a chart by the plane. -/
theorem exists_isOpenEmbedding_torus {C : Set (Circle × Circle)} (hC : BoundsDisk C) :
    ∃ (J : ℂ → Circle × Circle) (R : ℝ), 0 < R ∧ IsOpenEmbedding J ∧ J '' sphere 0 R = C := by
  obtain ⟨γ, hγ, rfl, hnull⟩ := hC.isContractibleCurve
  obtain ⟨γ', hγc, hγi, hγp, hinj⟩ :=
    Jordan.exists_lift_injOn_cell_torus γ.continuous hγ.injective hnull
  set p : ℂ → Circle × Circle := fun w => (Circle.exp w.re, Circle.exp w.im)
  have hJ : Jordan.IsJordanCurve (range γ') := ⟨γ', hγc, hγi, rfl⟩
  obtain ⟨Ψ, hΨ⟩ := hJ.exists_homeomorph_cell_closedBall
  have hpo : IsOpenMap p :=
    (isLocalHomeomorph_circleExp.isOpenMap.prodMap isLocalHomeomorph_circleExp.isOpenMap).comp
      Complex.equivRealProdCLM.toHomeomorph.isOpenMap
  have hpc : Continuous p := by fun_prop
  -- the covering is injective near the disc
  obtain ⟨t, ht, htb, hti⟩ := InjOn.exists_isOpen_superset (f := p ∘ Ψ.symm) (s := closedBall 0 1)
    (hinj.comp Ψ.symm.injective.injOn fun z hz => by
      obtain ⟨w, hw, rfl⟩ := hΨ.symm.subset hz
      rwa [Ψ.symm_apply_apply]) (isCompact_closedBall 0 1)
    (fun x _ => (hpc.comp Ψ.symm.continuous).continuousAt) fun x _ => by
      refine ⟨Ψ.symm ⁻¹' ball (Ψ.symm x) 1,
        (isOpen_ball.preimage Ψ.symm.continuous).mem_nhds (mem_ball_self one_pos),
        fun a ha b hb h => Ψ.symm.injective ?_⟩
      have key : ∀ f : ℂ → ℝ, (∀ v w, |f v - f w| ≤ ‖v - w‖) →
          Circle.exp (f (Ψ.symm a)) = Circle.exp (f (Ψ.symm b)) → f (Ψ.symm a) = f (Ψ.symm b) := by
        intro f hf e
        have hm : ∀ v, Ψ.symm v ∈ ball (Ψ.symm x) 1 →
            f (Ψ.symm v) ∈ Icc (f (Ψ.symm x) - 1) (f (Ψ.symm x) + 1) := fun v hv => by
          have := abs_le.1 ((hf _ _).trans (mem_ball_iff_norm.1 hv).le)
          constructor <;> linarith
        exact Circle.exp_injOn_Icc (by linarith [Real.pi_gt_three]) (hm a ha) (hm b hb) e
      exact Complex.ext
        (key _ (fun v w => by simpa using Complex.abs_re_le_norm (v - w)) (Prod.ext_iff.1 h).1)
        (key _ (fun v w => by simpa using Complex.abs_im_le_norm (v - w)) (Prod.ext_iff.1 h).2)
  obtain ⟨δ, hδ, hδt⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_thickening_subset_open ht htb
  rw [thickening_closedBall hδ zero_le_one] at hδt
  obtain ⟨s, hs, hse, hsr⟩ := exists_isOpenEmbedding_ball (r := δ + 1) (by linarith)
  refine ⟨p ∘ Ψ.symm ∘ s, 1, one_pos, .of_continuous_injective_isOpenMap
    (hpc.comp (Ψ.symm.continuous.comp hs.continuous)) (fun a b h => hs.injective
      (hti (hδt (hsr (mem_range_self a))) (hδt (hsr (mem_range_self b))) h))
    (hpo.comp (Ψ.symm.isOpenMap.comp hs.isOpenMap)), ?_⟩
  have hcurve : Ψ.symm '' sphere 0 1 = range γ' := by
    rw [← frontier_closedBall (0 : ℂ) one_ne_zero, Ψ.symm.image_frontier, ← hΨ,
      ← image_comp, Ψ.symm_comp_self, image_id, hJ.isCompact_cell.isClosed.frontier_eq,
      hJ.interior_cell, Jordan.cell, union_sdiff_left]
    exact sdiff_eq_left.2 (Jordan.disjoint_inside _).symm
  rw [image_comp, image_comp, (hse.mono sphere_subset_closedBall).image_eq, image_id, hcurve,
    ← range_comp]
  exact congrArg range (funext hγp)

/-- **Outside a disc of the torus**, with one more point removed, there is a surface of genus
one. -/
theorem exists_outside_torus {C : Set (Circle × Circle)} (hC : BoundsDisk C) (p : Circle × Circle) :
    ∃ W : Set (Circle × Circle), IsOpen W ∧ Disjoint W C ∧ p ∉ W ∧ closure W ⊆ W ∪ C ∪ {p} ∧
      ∃ k, IsOfType W 1 0 k := by
  classical
  obtain ⟨J, R, hR, hJ, rfl⟩ := exists_isOpenEmbedding_torus hC
  obtain ⟨h, -⟩ := NormalSurfaces.SeifertClass.exists_homeomorph_compl_disc hR.le (lt_add_one R) hJ
  have h₁ : IsOfType ↥((J '' closedBall 0 R)ᶜ) 1 0 (0 + 1) := by
    refine (isOfType_torus.compl_finset {J 0}).of_homeomorph
      ((Homeomorph.setCongr ?_).trans h)
    ext x
    exact not_congr Finset.mem_singleton
  have h₂ : IsOpen (J '' closedBall 0 R)ᶜ :=
    ((isCompact_closedBall 0 R).image hJ.continuous).isClosed.isOpen_compl
  refine ⟨(J '' closedBall 0 R)ᶜ \ {p}, h₂.sdiff isClosed_singleton,
    disjoint_left.2 fun x hx hxC => hx.1 (image_mono sphere_subset_closedBall hxC),
    fun h => h.2 rfl, fun x hx => ?_, ?_⟩
  · by_cases hxp : x = p
    · exact Or.inr hxp
    by_cases hxJ : x ∈ J '' closedBall 0 R
    · refine Or.inl (Or.inr ?_)
      obtain ⟨z, hz, rfl⟩ := hxJ
      refine ⟨z, ?_, rfl⟩
      by_contra hzs
      have hzb : z ∈ ball (0 : ℂ) R := lt_of_le_of_ne hz hzs
      obtain ⟨y, hy, hyW⟩ := mem_closure_iff.1 hx _ (hJ.isOpenMap _ isOpen_ball)
        (mem_image_of_mem J hzb)
      exact hyW.1 (image_mono ball_subset_closedBall hy)
    · exact Or.inl (Or.inl ⟨hxJ, hxp⟩)
  · by_cases hp : p ∈ (J '' closedBall 0 R)ᶜ
    · refine ⟨_, (h₁.compl_finset {⟨p, hp⟩}).of_homeomorph
        ((IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal).toHomeomorph.trans
          (Homeomorph.setCongr ?_))⟩
      ext x
      constructor
      · rintro ⟨y, rfl⟩
        exact ⟨y.1.2, fun e => y.2 (Finset.mem_singleton.2 (Subtype.ext e))⟩
      · rintro ⟨hx, hxp⟩
        exact ⟨⟨⟨x, hx⟩, fun e => hxp (congrArg Subtype.val (Finset.mem_singleton.1 e))⟩, rfl⟩
    · rw [sdiff_singleton_eq_self hp]
      exact ⟨_, h₁⟩

end FurtherTheorems.MaximalMarkings
