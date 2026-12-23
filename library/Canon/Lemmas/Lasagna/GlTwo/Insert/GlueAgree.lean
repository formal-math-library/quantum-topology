/-
The pushed reading of the whole and the glued readings of the parts agree.
-/
import Canon.Lemmas.Lasagna.GlTwo.Insert.Readings
import Canon.Lemmas.Lasagna.GlTwo.Reading.GlueValue
import Canon.Lemmas.Lasagna.GlTwo.Reading.Spun

/-!
# The pushed reading of the whole agrees with the glued one

The reading of the outer diagram and the pushed reading of the inner one, glued at the size of a
model and at ratio `1/4`, agree near the surface with the pushed reading of the whole at the last
stage of the collapse.  So both have one value.

## Main results

* `InsertPlan.Model.sphereValue_pushed_eq_glue`: one value.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Metric

noncomputable section

namespace Lasagna.GlTwo

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The place in the cap of an inner point has the offset of its vector. -/
theorem offset_glueMap (c : R3 × ℝ) (b : ℝ) (w : R3 × ℝ) :
    spaceTime.symm (glueMap c b (1 / 4) w - c) = b • capVector w := by
  rw [← smul_capVector, add_sub_cancel_left, ContinuousLinearEquiv.symm_apply_apply]

variable {ι₁ ι₂ : Type} [Fintype ι₁] [Fintype ι₂] {L₁ : ι₁ → SphereLink} {L₂ : ι₂ → SphereLink}
  {K T : SphereLink} {D₁ : Lasagna.Diagram L₁ K}
  {D₂ : Lasagna.Diagram (fun i : Option ι₂ => i.elim K L₂) T}
  {D : Lasagna.Diagram (Sum.elim L₁ L₂) T} {S : InsertPlan D₁ D₂ D} {ρ ε : ℝ}

namespace InsertPlan

/-- The distance from the middle cone point in a glued reading and the length of the offset. -/
theorem IsGood.fromCentre_bounds {hS : S.IsGood ρ ε} {hε : ε ≤ 1}
    (G : GlueSize ((hS.outerReading hε).comap (φ := fun _ : ℝ => (1 : ℝ)) contDiff_const)
      (hS.innerPushed.comap (φ := fun _ : ℝ => (1 : ℝ)) contDiff_const)) (z : R3 × ℝ) :
    G.fromCentre (0, z) ≤ ‖spaceTime.symm (z - S.outerFrame.place none 0)‖ ∧
      ‖spaceTime.symm (z - S.outerFrame.place none 0)‖ ≤ 2 * G.fromCentre (0, z) := by
  rw [show G.fromCentre (0, z) = ‖z - S.outerFrame.place none 0‖ from dist_eq_norm _ _]
  refine ⟨?_, norm_spaceTime_symm_le _⟩
  conv_lhs => rw [← spaceTime.apply_symm_apply (z - S.outerFrame.place none 0)]
  exact norm_spaceTime_le _

/-- Near the cone point of the middle ball the offsets are in the inner half of the radius. -/
theorem IsGood.two_mul_offset_le {hS : S.IsGood ρ ε} {hε : ε ≤ 1}
    (G : GlueSize ((hS.outerReading hε).comap (φ := fun _ : ℝ => (1 : ℝ)) contDiff_const)
      (hS.innerPushed.comap (φ := fun _ : ℝ => (1 : ℝ)) contDiff_const)) {z : R3 × ℝ}
    (hz : G.fromCentre (0, z) < (hS.outerReading hε).eta 1 / 2) :
    2 * ‖spaceTime.symm (z - S.outerFrame.place none 0)‖ ≤ S.outerRadius none := by
  have h1 : 4 * (hS.outerReading hε).eta 1 ≤ S.outerRadius none :=
    ((hS.outerSetup.ballRadius_spec 1).2 none).1
  linarith [(IsGood.fromCentre_bounds G z).2, (hS.outerReading hε).eta_pos' 1]

namespace Model

variable (M : S.Model ρ ε) (hS : S.IsGood ρ ε) (hε : ε ≤ 1)
  (h : IsInsertion D₁ D₂.ball D₂.surface D.ball D.surface)
include hS hε h

variable {G : GlueSize ((hS.outerReading hε).comap (φ := fun _ : ℝ => (1 : ℝ)) contDiff_const)
    (hS.innerPushed.comap (φ := fun _ : ℝ => (1 : ℝ)) contDiff_const)}
  (hsize : G.size = fun _ => M.size) (hratio : G.ratio = fun _ => 1 / 4)
  (hb : 16 * M.size ≤ (hS.outerReading hε).eta 1)
include hsize hratio hb

omit h hb in
theorem pull_eq (z : R3 × ℝ) :
    G.pull (0, z) = (0, glueInv (S.outerFrame.place none 0) M.size (1 / 4) z) := by
  rw [GlueSize.pull, hsize, hratio]
  rfl

omit h hsize hratio in
/-- Away from it they are outside the cap. -/
theorem four_mul_size_lt {z : R3 × ℝ}
    (hz : (hS.outerReading hε).eta 1 / 2 ≤ G.fromCentre (0, z)) :
    4 * M.size < ‖ConeSetup.offset S.outerFrame none (1, z)‖ := by
  show 4 * M.size < ‖spaceTime.symm (z - S.outerFrame.place none 0)‖
  linarith [(IsGood.fromCentre_bounds G z).1, (hS.outerReading hε).eta_pos' 1]

omit hb in
/-- In the half ball the glued surface is where the inner map meets the surface. -/
theorem mem_iff_of_lt {z : R3 × ℝ}
    (hz : G.fromCentre (0, z) < (hS.outerReading hε).eta 1 / 2) :
    ((0, z) ∈ G.domain ∧ G.map (0, z) ∈ D.surface.carrier ↔
      ((1 : ℝ), z) ∈ (M.pushed hS h).dom ∧ M.wholeMap hS z ∈ D.surface.carrier) ∧
    ((0, z) ∈ G.domain ∧ G.map (0, z) ∈ D.surface.carrier →
      ∀ᶠ z' in 𝓝 z, M.wholeMap hS z' = G.map (0, z')) := by
  set c := S.outerFrame.place none 0
  have hbd := IsGood.two_mul_offset_le G hz
  set w := glueInv c M.size (1 / 4) z
  have hzw : glueMap c M.size (1 / 4) w = z :=
    glueMap_glueInv M.size_pos (by norm_num) (by norm_num) z
  have hv : spaceTime.symm (z - c) = M.size • capVector w := by rw [← hzw, offset_glueMap]
  have hio : ∀ p, (hS.innerPushed.comap (φ := fun _ : ℝ => (1 : ℝ)) contDiff_const).output p =
      ((hS.outerReading hε).comap (φ := fun _ : ℝ => (1 : ℝ)) contDiff_const).input none p :=
    fun _ => hS.output_eq_input hε 1
  have hglue : (0, z) ∈ G.domain ∧ G.map (0, z) ∈ D.surface.carrier ↔
      ConeSetup.IsOff S.innerFrame (1, w) ∧ hS.innerMap w ∈ D₁.surface.carrier := by
    refine (G.mem_glue_iff hio h (0, z)).trans (Iff.trans (or_iff_left fun hh =>
      (not_lt.2 hh.1) hz) ((and_iff_right hz).trans ?_))
    rw [GlueSize.OnInner, M.pull_eq hS hε hsize hratio z]
    rfl
  refine ⟨hglue.trans ⟨fun ⟨ho, hm⟩ => ?_, fun ⟨ho, hm⟩ => ?_⟩, fun hm => ?_⟩
  · have hseen := (hS.eventually_isSeen M.rho_pos hm).self_of_nhds
    obtain ⟨hiff, heq⟩ := M.wholeMap_inner hS h (by rwa [← hv]) hseen
    rw [hzw] at hiff heq
    refine ⟨hiff.2 ho, ?_⟩
    rw [heq ho]
    exact (mem_insertion_iff h (hS.innerPushed.mem_region' (1, w) ho).1).2 hm
  · obtain ⟨w', hw', hseen⟩ := M.exists_isSeen hS h hbd
      (by rwa [ContinuousLinearEquiv.apply_symm_apply, add_sub_cancel])
    obtain rfl : w' = w := by
      have e : glueMap c M.size (1 / 4) w' = z := by
        rw [← smul_capVector, ← hw', ContinuousLinearEquiv.apply_symm_apply, add_sub_cancel]
      simp only [w, ← e]
      exact (glueInv_glueMap M.size_pos (by norm_num) (by norm_num) w').symm
    obtain ⟨hiff, heq⟩ := M.wholeMap_inner hS h (by rwa [← hv]) hseen
    rw [hzw] at hiff heq
    have ho' := hiff.1 ho
    rw [heq ho'] at hm
    exact ⟨ho', (mem_insertion_iff h (hS.innerPushed.mem_region' (1, w) ho').1).1 hm⟩
  · obtain ⟨ho, hm'⟩ := hglue.1 hm
    have hc : Continuous fun z' => (G.pull ((0 : ℝ), z')).2 :=
      continuous_snd.comp (G.contDiff_pull.continuous.comp (continuous_const.prodMk continuous_id))
    have hw : (G.pull ((0 : ℝ), z)).2 = w := by rw [M.pull_eq hS hε hsize hratio z]
    have hne : ∀ᶠ z' in 𝓝 z, IsSeen ρ ε (G.pull ((0 : ℝ), z')).2 ∧
        ConeSetup.IsOff S.innerFrame (1, (G.pull ((0 : ℝ), z')).2) :=
      hc.continuousAt.eventually (Filter.Eventually.and
        (show ∀ᶠ u in 𝓝 ((G.pull ((0 : ℝ), z)).2), IsSeen ρ ε u by
          rw [hw]; exact hS.eventually_isSeen M.rho_pos hm')
        ((hS.innerPushed.isOpen_dom'.preimage (continuous_const.prodMk continuous_id)).mem_nhds
          (show ((1 : ℝ), (G.pull ((0 : ℝ), z)).2) ∈ hS.innerPushed.dom by rw [hw]; exact ho)))
    filter_upwards [hne, (G.isOpen_lt_half.preimage
      (continuous_const.prodMk continuous_id)).mem_nhds (show z ∈ (fun z' => ((0 : ℝ), z')) ⁻¹'
        {q | G.fromCentre q < _} from hz)] with z' ⟨hs', ho'⟩ hz'
    rw [M.pull_eq hS hε hsize hratio z'] at hs' ho'
    set w' := glueInv c M.size (1 / 4) z'
    have hzw' : glueMap c M.size (1 / 4) w' = z' :=
      glueMap_glueInv M.size_pos (by norm_num) (by norm_num) z'
    obtain ⟨-, heq⟩ := M.wholeMap_inner hS h (w := w') (by
      have := IsGood.two_mul_offset_le G (z := z') hz'
      rwa [← hzw', offset_glueMap] at this) hs'
    rw [hzw'] at heq
    rw [G.map_of_lt (show G.fromCentre ((0 : ℝ), z') < _ from hz'), GlueSize.innerMap,
      M.pull_eq hS hε hsize hratio z', heq ho']
    rfl

omit hsize hratio in
/-- Outside the half ball the glued surface is that of the outer map. -/
theorem mem_iff_of_ge {z : R3 × ℝ}
    (hz : (hS.outerReading hε).eta 1 / 2 ≤ G.fromCentre (0, z)) :
    ((0, z) ∈ G.domain ∧ G.map (0, z) ∈ D.surface.carrier ↔
      ((1 : ℝ), z) ∈ (M.pushed hS h).dom ∧ M.wholeMap hS z ∈ D.surface.carrier) ∧
    ((0, z) ∈ G.domain ∧ G.map (0, z) ∈ D.surface.carrier →
      ∀ᶠ z' in 𝓝 z, M.wholeMap hS z' = G.map (0, z')) := by
  have hfar := M.four_mul_size_lt hS hε hb hz
  have hio : ∀ p, (hS.innerPushed.comap (φ := fun _ : ℝ => (1 : ℝ)) contDiff_const).output p =
      ((hS.outerReading hε).comap (φ := fun _ : ℝ => (1 : ℝ)) contDiff_const).input none p :=
    fun _ => hS.output_eq_input hε 1
  have hglue : (0, z) ∈ G.domain ∧ G.map (0, z) ∈ D.surface.carrier ↔ G.OnOuter (0, z) :=
    (G.mem_glue_iff hio h (0, z)).trans
      ((or_iff_right fun hh => (not_lt.2 hz) hh.1).trans (and_iff_right hz))
  have key : ConeSetup.IsOff S.outerFrame (1, z) →
      (M.wholeMap hS z ∈ D.surface.carrier ↔
        (hS.outerReading hε).toFun (1, z) ∈ D₂.surface.carrier) := fun ho => by
    rw [M.wholeMap_outer hS h hfar.le ho]
    exact mem_insertion_iff_of_mem_region h ((hS.outerReading hε).mem_region' (1, z) ho)
  refine ⟨hglue.trans ⟨fun ⟨ho, hm⟩ => ⟨(M.isOff_iff_outer hS hfar.le).2 ho, (key ho).2 hm⟩,
    fun ⟨ho, hm⟩ => ?_⟩, fun hm => ?_⟩
  · have ho' := (M.isOff_iff_outer hS hfar.le).1 ho
    exact ⟨ho', (key ho').1 hm⟩
  · have hout := hglue.1 hm
    have hc : ContinuousAt (fun z' : R3 × ℝ => ((0 : ℝ), z')) z :=
      (continuous_const.prodMk continuous_id).continuousAt
    filter_upwards [hc.eventually (G.eventually_outer hio hout hz).2,
      (isOpen_lt continuous_const
        ((ConeSetup.contDiff_offset (F := S.outerFrame) none).continuous.comp
        (continuous_const.prodMk continuous_id)).norm).mem_nhds hfar,
      (((hS.outerReading hε).isOpen_dom'.preimage
        (continuous_const.prodMk continuous_id)).mem_nhds
          (show ((1 : ℝ), z) ∈ (hS.outerReading hε).dom from hout.1))] with z' he hf ho
    rw [M.wholeMap_outer hS h (z := z') (le_of_lt hf) ho, he]
    rfl

/-- **The pushed reading of the whole has the value of the glued one.** -/
theorem sphereValue_pushed_eq_glue [LinearOrder (ι₁ ⊕ ι₂)] {k : Type} [Field k]
    {A : SpaceTheory k} (B : SphereTheory A) (Bp : BallProduct A) {d : ι₁ ⊕ ι₂ → ℤ} {m : ℤ}
    (e : ∑ i, d i = m)
    (hio : ∀ p, (hS.innerPushed.comap (φ := fun _ : ℝ => (1 : ℝ)) contDiff_const).output p =
      ((hS.outerReading hε).comap (φ := fun _ : ℝ => (1 : ℝ)) contDiff_const).input none p) :
    (M.pushed hS h).sphereValue B Bp 1 e = (G.glue hio h).sphereValue B Bp 0 e := by
  have key := fun z : R3 × ℝ =>
    (lt_or_ge (G.fromCentre (0, z)) ((hS.outerReading hε).eta 1 / 2)).elim
      (M.mem_iff_of_lt hS hε h hsize hratio) (M.mem_iff_of_ge hS hε h hb)
  refine Reading.sphereValue_congr (Ψ := G.glue hio h) (Ψ' := M.pushed hS h) B Bp ?_
    (fun z => (key z).1) (fun z h₁ h₂ => (key z).2 ⟨h₁, h₂⟩) ?_ ?_ e
  · rintro (j | i)
    · show glueMap (S.outerFrame.place none 0) (G.size 0) (G.ratio 0) (S.innerFrame.place j 1) =
        (S.wholeFrame M.view).place (.inl j) 1
      rw [hsize, hratio, (M.isSimilarOn hS 1).place_eq j,
        M.origin_add_smul (by linarith [((M.isSimilarOn hS 1).place_mem j).1])]
    · exact (M.isWholeView.place_inr hS 1 i).symm
  · rintro (j | i)
    · show AgreeRound (((S.innerTwists j).gamma 1).symm.trans (S.innerFrame.coneDir j 1))
        (((S.innerTwists j).gamma 1).symm.trans ((S.wholeFrame M.view).coneDir (.inl j) 1))
        ((((S.innerTwists j).gamma 1).symm.trans ((S.wholeFrame M.view).coneDir (.inl j) 1)) ⁻¹'
          (L₁ j).carrier)
      rw [(M.isSimilarOn hS 1).coneDir_eq j]
      exact .refl_preimage_carrier _ (L₁ j)
    · show AgreeRound (((S.outerTwists (some i)).gamma 1).symm.trans
          (S.outerFrame.coneDir (some i) 1))
        (((S.outerTwists (some i)).gamma 1).symm.trans ((S.wholeFrame M.view).coneDir (.inr i) 1))
        ((((S.outerTwists (some i)).gamma 1).symm.trans ((S.wholeFrame M.view).coneDir (.inr i) 1))
          ⁻¹' (L₂ i).carrier)
      rw [M.isWholeView.coneDir_inr hS 1 i]
      exact .refl_preimage_carrier _ (L₂ i)
  · show AgreeRound (S.view.sphereDiffeo 0) (M.view.sphereDiffeo 0)
      (M.view.sphereDiffeo 0 ⁻¹' T.carrier)
    rw [M.isWholeView.sphereDiffeo_eq hS]
    exact .refl_preimage_carrier _ T

end Model

end InsertPlan

end Lasagna.GlTwo

end
