/-
Fingers of the right β-circles beside the basepoint.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Glue.Witness
import Canon.Lemmas.FurtherProofs.BorderedGlue.Isotopy
import Canon.Lemmas.BorderedFloer.DiagramExistence.Admissibility
import Canon.Lemmas.BorderedFloer.Gluing.Admissible
import Canon.Lemmas.FloerApplications.Signs.Slide.ThinCore
import Canon.Lemmas.FloerAnalysis.MOV.GeneralPosition

/-!
# Fingers beside the basepoint

Let the chart at the puncture of the right piece extend to the closed disc.  The right β-circles
are pushed by fingers, fixed on the fixed side and on a given finite set, to tips beside the point
where the direction of the basepoint leaves the disc.  The tips and the points on the fixed side
of a witness of the first circles are a witness of the pushed ones.

## Main definitions

* `FurtherProofs.BorderedGlue.IsDiscEnd`: extensions of the chart to the closed disc.
* `FurtherProofs.BorderedGlue.exitPoint`: the point beside which the tips lie.

## Main results

* `FurtherProofs.BorderedGlue.exists_fingered_node`: the fingers and their witness.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Metric HeegaardFloer Manifold3 FloerAnalysis BorderedFloer
  BorderedFloer.Gluing
open FloerAnalysis.Isotopy (IsCircleWitness CutFamily IsWitness crossing exists_cutFamily_of_circles
  union_eq_circleSet disjoint_of_isotopy isSmoothCircleIsotopy_mono)

open FloerTheory.BorderedUniqueness.Glue

noncomputable section

namespace FurtherProofs.BorderedGlue

variable {k : ℕ} {W : PointedMatchedCircle k}
  {L : AnalyticBorderedDiagram W.reverse} [NeZero L.genus]
  {H : AnalyticBorderedDiagram W}

/-- The map `φ` extends the chart at the puncture to the closed disc, in the direction of the
basepoint the boundary is off the α-curves and is reached from outside the disc. -/
structure IsDiscEnd (H : AnalyticBorderedDiagram W) (φ : ℂ → H.Surface) : Prop where
  /-- It is continuous on the closed disc. -/
  continuousOn : ContinuousOn φ (closedBall 0 1)
  /-- It is injective there. -/
  injOn : InjOn φ (closedBall 0 1)
  /-- On the open disc it is the inverse of the chart. -/
  eqOn : EqOn φ H.endChart.symm (ball 0 1)
  /-- The exit in the direction of the basepoint is reached from outside. -/
  mem_closure : φ 1 ∈ closure (φ '' closedBall 0 1)ᶜ
  /-- It is off the α-curves. -/
  notMem_alphaSet : φ 1 ∉ H.alphaSet

variable {φ : ℂ → H.Surface}

/-- The closure of the chart is the image of the closed disc. -/
theorem IsDiscEnd.closure_eq (hφ : IsDiscEnd H φ) :
    closure H.endChart.source = φ '' closedBall 0 1 := by
  have hsrc : H.endChart.source = φ '' ball 0 1 := by
    rw [← H.endChart.symm_image_target_eq_source, H.endChart_spec.2.2.1]
    exact (image_congr hφ.eqOn).symm
  refine subset_antisymm (closure_minimal (hsrc ▸ image_mono ball_subset_closedBall)
    ((isCompact_closedBall _ _).image_of_continuousOn hφ.continuousOn).isClosed) ?_
  rw [hsrc, ← closure_ball (0 : ℂ) one_ne_zero]
  exact ContinuousOn.image_closure (by rw [closure_ball (0 : ℂ) one_ne_zero]; exact hφ.continuousOn)

/-- The point `φ 1` is in the piece. -/
theorem IsDiscEnd.one_mem_source (hφ : IsDiscEnd H φ) (L : AnalyticBorderedDiagram W.reverse) :
    φ 1 ∈ (right L H).source := by
  refine mem_piece' L H ?_
  rintro ⟨z, hz, he⟩
  have hz1 : z ∈ ball (0 : ℂ) 1 := ball_subset_ball (by norm_num) hz
  rw [← hφ.eqOn hz1] at he
  rw [hφ.injOn (ball_subset_closedBall hz1) (by simp) he] at hz
  norm_num at hz

/-- The point of the glued surface at which the direction of the basepoint leaves the disc. -/
def exitPoint (L : AnalyticBorderedDiagram W.reverse) (φ : ℂ → H.Surface) : GluedSurface L H :=
  right L H (φ 1)

omit [NeZero L.genus] in
/-- The exit is on the fixed side. -/
theorem IsDiscEnd.exitPoint_mem (hφ : IsDiscEnd H φ) : exitPoint L φ ∈ fixedSide L H := by
  rintro ⟨y, hy, he⟩
  rw [(right L H).injOn (mem_source_of_notMem_closure L H hy) (hφ.one_mem_source L) he,
    hφ.closure_eq] at hy
  exact hy ⟨1, by simp, rfl⟩

omit [NeZero L.genus] in
/-- The exit is a limit of points off the fixed side. -/
theorem IsDiscEnd.exitPoint_mem_closure (hφ : IsDiscEnd H φ) :
    exitPoint L φ ∈ closure (fixedSide L H)ᶜ := by
  rw [show (fixedSide L H)ᶜ = right L H '' (closure H.endChart.source)ᶜ from compl_compl _,
    hφ.closure_eq]
  exact ((right L H).continuousAt (hφ.one_mem_source L)).continuousWithinAt.mem_closure_image
    hφ.mem_closure

/-- The exit is off the glued lower circles. -/
theorem IsDiscEnd.exitPoint_notMem_lower (hφ : IsDiscEnd H φ) :
    exitPoint L φ ∉ circleSet (gluedBased L H).lower := by
  have hd : φ 1 ∉ H.endChart.symm '' ball 0 (1 / 2) := by
    rintro ⟨z, hz, he⟩
    have hz1 : z ∈ ball (0 : ℂ) 1 := ball_subset_ball (by norm_num) hz
    rw [← hφ.eqOn hz1] at he
    rw [hφ.injOn (ball_subset_closedBall hz1) (by simp) he] at hz
    norm_num at hz
  rw [show circleSet (gluedBased L H).lower = circleSet (lowerCircle L H) from
    circleSet_comp _ (lowerIndex L H)]
  exact fun h => hφ.notMem_alphaSet ((right_mem_lower_iff L H hd).1 h)

/-- A connected set through the basepoint and the exit off the glued lower circles and off all
upper circles that keep to their sides. -/
theorem IsDiscEnd.exists_segment (hφ : IsDiscEnd H φ) :
    ∃ S₀ : Set (GluedSurface L H), IsPreconnected S₀ ∧ gluedBasepoint L H ∈ S₀ ∧
      exitPoint L φ ∈ S₀ ∧ S₀ ⊆ fixedSide L H ∧ Disjoint S₀ (circleSet (lowerCircle L H)) ∧
      ∀ j, Disjoint S₀ (range (left L H ∘ L.beta j)) := by
  set J := (fun r => neckAt L H r 0) '' Ioo (1 / 16 : ℝ) 1
  have hJpre : IsPreconnected J :=
    isPreconnected_Ioo.image _ (continuousOn_neckAt L H continuous_const)
  have hJfix : J ⊆ fixedSide L H := by
    rintro _ ⟨r, hr, rfl⟩ ⟨y, hy, he⟩
    have hb : ‖(r : ℂ) * Complex.exp (((0 : ℝ) : ℂ) * Complex.I)‖ = r :=
      norm_neckAt (by linarith [hr.1])
    simp only [neckAt] at he
    rw [left_symm_eq_right L H (hb.symm ▸ hr.1) (hb.symm ▸ hr.2)] at he
    have hn : ‖1 / (16 * ((r : ℂ) * Complex.exp (((0 : ℝ) : ℂ) * Complex.I)))‖ = 1 / (16 * r) := by
      rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat, hb]
    have h1 : 1 / (16 * r) < 1 := by rw [div_lt_one (by linarith [hr.1])]; linarith [hr.1]
    have h2 : 1 / 16 < 1 / (16 * r) := by
      rw [lt_div_iff₀ (by linarith [hr.1])]; linarith [hr.2]
    refine hy (subset_closure ?_)
    rw [(right L H).injOn (mem_source_of_notMem_closure L H hy) ?_ he]
    · exact H.endChart.map_target (mem_endChart_target H (hn.trans_lt h1))
    · rw [right_source, symm_notMem_disc_iff H (mem_ball_zero_iff.2 (hn.trans_lt h1)), hn]
      exact h2
  have hcl : exitPoint L φ ∈ closure J := by
    have hsub : (fun u : ℝ => right L H (φ (u : ℂ))) '' Ioo (1 / 16 : ℝ) 1 ⊆ J := by
      rintro _ ⟨u, hu, rfl⟩
      have hub : (u : ℂ) ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by linarith [hu.1])]
        exact hu.2
      refine ⟨1 / (16 * u), ⟨?_, ?_⟩, ?_⟩
      · rw [lt_div_iff₀ (by linarith [hu.1])]; linarith [hu.2]
      · rw [div_lt_one (by linarith [hu.1])]; linarith [hu.1]
      · show _ = right L H (φ (u : ℂ))
        rw [hφ.eqOn hub]
        exact (right_real_eq_neckAt L H hu).symm
    refine closure_mono hsub (ContinuousWithinAt.mem_closure_image (x := (1 : ℝ)) ?_ ?_)
    · refine ((right L H).continuousAt ?_).comp_continuousWithinAt
        ((hφ.continuousOn.comp Complex.continuous_ofReal.continuousOn
          (s := Icc (1 / 16 : ℝ) 1) fun u hu => by
            rw [mem_closedBall_zero_iff, Complex.norm_real,
              Real.norm_of_nonneg (by linarith [hu.1])]
            exact hu.2).continuousWithinAt (right_mem_Icc.2 (by norm_num)) |>.mono
              Ioo_subset_Icc_self)
      simpa using hφ.one_mem_source L
    · rw [closure_Ioo (by norm_num)]
      exact right_mem_Icc.2 (by norm_num)
  refine ⟨insert (exitPoint L φ) J,
    hJpre.subset_closure (subset_insert _ _) (insert_subset hcl subset_closure),
    Or.inr ⟨1 / 4, by norm_num, rfl⟩, Or.inl rfl, insert_subset hφ.exitPoint_mem hJfix, ?_,
    fun j => ?_⟩
  · refine disjoint_insert_left.2 ⟨?_, disjoint_left.2 ?_⟩
    · rw [← circleSet_comp _ (lowerIndex L H)]
      exact hφ.exitPoint_notMem_lower
    · rintro _ ⟨r, hr, rfl⟩ hm
      exact neckAt_zero_notMem L H hr (Or.inl hm)
  · refine disjoint_insert_left.2 ⟨fun ⟨s, hs⟩ => ?_, disjoint_left.2 ?_⟩
    · exact left_ne_right L H (beta_notMem L j s) (hφ.one_mem_source L) hs
    · rintro _ ⟨r, hr, rfl⟩ ⟨s, hs⟩
      refine neckAt_zero_notMem L H hr (Or.inr (mem_iUnion.2 ⟨.inl j, ?_⟩))
      exact ⟨s, hs⟩

/-- A connected set off the glued lower circles and the left β-circles through the basepoint and
every point off the fixed side and the lower circles. -/
theorem exists_rightRegion (L : AnalyticBorderedDiagram W.reverse) (H : AnalyticBorderedDiagram W) :
    ∃ S : Set (GluedSurface L H), IsPreconnected S ∧ gluedBasepoint L H ∈ S ∧
      Disjoint S (circleSet (lowerCircle L H)) ∧
      (∀ j, Disjoint S (range (left L H ∘ L.beta j))) ∧
      (fixedSide L H)ᶜ \ circleSet (lowerCircle L H) ⊆ S := by
  set O := (H.endChart.symm '' ball 0 (1 / 2))ᶜ \ H.alphaSet
  have hO : IsPreconnected O := isPreconnected_outside H (alphaSet_radial H) (by
    rw [union_eq_right.2 (singleton_subset_iff.2 (.inl (.inl rfl)))]
    exact H.connected.1.isPreconnected)
  set J := (fun r => neckAt L H r 0) '' Ioo (1 / 16 : ℝ) 1
  have hJ : IsPreconnected J :=
    isPreconnected_Ioo.image _ (continuousOn_neckAt L H continuous_const)
  set y₀ := H.endChart.symm ((1 / 2 : ℝ) : ℂ)
  have hr₀ : (1 / 2 : ℝ) ∈ Ioo (1 / 16 : ℝ) 1 := by norm_num
  have hy₀ : right L H y₀ ∈ J :=
    ⟨1 / (16 * (1 / 2)), by norm_num, (right_real_eq_neckAt L H hr₀).symm⟩
  have hy₀O : y₀ ∈ O := by
    refine ⟨?_, (DomainFiniteness.baseRay_subset H ⟨1 / 2, by norm_num, rfl⟩).2⟩
    rintro ⟨z, hz, he⟩
    rw [mem_ball_zero_iff] at hz
    rw [H.endChart.symm.injOn (mem_endChart_target H (hz.trans (by norm_num)))
      (mem_endChart_target H (by simp; norm_num)) he] at hz
    simp at hz
  refine ⟨J ∪ right L H '' O, hJ.union' ⟨right L H y₀, hy₀, mem_image_of_mem _ hy₀O⟩
      (hO.image _ ((right L H).continuousOn.mono fun y hy => mem_piece' L H hy.1)),
    Or.inl ⟨1 / 4, by norm_num, rfl⟩, disjoint_union_left.2 ⟨disjoint_left.2 ?_,
      disjoint_left.2 ?_⟩, fun j => disjoint_union_left.2 ⟨disjoint_left.2 ?_,
      disjoint_left.2 ?_⟩, ?_⟩
  · rintro _ ⟨r, hr, rfl⟩ hm
    exact neckAt_zero_notMem L H hr (Or.inl hm)
  · rintro _ ⟨y, hy, rfl⟩ hm
    exact hy.2 ((right_mem_lower_iff L H hy.1).1 hm)
  · rintro _ ⟨r, hr, rfl⟩ ⟨s, hs⟩
    exact neckAt_zero_notMem L H hr (Or.inr (mem_iUnion.2 ⟨.inl j, s, hs⟩))
  · rintro _ ⟨y, hy, rfl⟩ ⟨s, hs⟩
    exact left_ne_right L H (beta_notMem L j s) (mem_piece' L H hy.1) hs
  · rintro p ⟨hp, hpl⟩
    obtain ⟨hpt, hps⟩ := symm_notMem_closure L H hp
    have hd : (right L H).symm p ∉ H.endChart.symm '' ball 0 (1 / 2) :=
      notMem_disc H (fun h => hps (subset_closure h)) (ball_subset_ball (by norm_num))
    exact Or.inr ⟨_, ⟨hd, fun hA => hpl (by
      have := (right_mem_lower_iff L H hd).2 hA
      rwa [(right L H).right_inv hpt] at this)⟩, (right L H).right_inv hpt⟩

variable {c : Fin H.genus → Circle → GluedSurface L H}

/-- Off a system of the right piece the glued surface is connected, also without the fixed side
and finitely many points. -/
theorem IsRightSystem.isPreconnected_compl (h : IsRightSystem L H c) (hx : CrossesLower L H c)
    (hφ : IsDiscEnd H φ) {P₀ : Set (GluedSurface L H)} (hP₀ : P₀.Finite) :
    IsPreconnected (circleSet c)ᶜ ∧
      IsPreconnected ((circleSet c)ᶜ \ (fixedSide L H ∪ P₀)) := by
  set H' := rightDiagram h hx
  constructor
  · obtain ⟨G, hG⟩ := exists_cutFamily_of_circles (gluedBased L H').upper_isSmoothEmbedding
      (gluedBased L H').upper_disjoint
    have hu : G.union = circleSet (upperWith L H c) := by
      rw [← upper_gluedBased h hx]
      exact union_eq_circleSet (congrArg range (funext hG))
    have hp : IsPreconnected (circleSet (upperWith L H c))ᶜ := by
      rw [← upper_gluedBased h hx]
      show IsPreconnected (circleSet (upperCircle L H' ∘ upperIndex L H'))ᶜ
      rw [circleSet_comp _ (upperIndex L H')]
      exact (isPreconnected_compl_upperCircle L H').1
    refine hp.subset_closure (compl_subset_compl.2 (iUnion_subset fun j x hxj => ?_))
      fun x _ => hu ▸ G.dense_compl_union x
    exact mem_iUnion.2 ⟨(upperIndex L H).symm (.inr j), by
      show x ∈ range (Sum.elim _ _ (upperIndex L H ((upperIndex L H).symm (.inr j))))
      rwa [Equiv.apply_symm_apply]⟩
  · have : IsManifold 𝓘(ℝ, ℂ) ∞ (GluedSurface L H) :=
      HeegaardFloer.SmoothEmbedding.isManifold_real (GluedSurface L H)
    have hset : (circleSet c)ᶜ \ fixedSide L H = right L H ''
        (H'.betaSetᶜ \ φ '' closedBall 0 1) := by
      rw [← hφ.closure_eq]
      ext p
      constructor
      · rintro ⟨hpc, hpf⟩
        obtain ⟨hpt, hps⟩ := symm_notMem_closure L H hpf
        refine ⟨_, ⟨fun hb => hpc ?_, hps⟩, (right L H).right_inv hpt⟩
        obtain ⟨j, u, hu⟩ := mem_iUnion.1 hb
        refine mem_iUnion.2 ⟨j, u, ?_⟩
        exact (right L H).symm.injOn (h.mem_target j u).1 hpt hu
      · rintro ⟨y, ⟨hyb, hys⟩, rfl⟩
        refine ⟨fun hm => hyb ?_, not_not.2 ⟨y, hys, rfl⟩⟩
        obtain ⟨j, u, hu⟩ := mem_iUnion.1 hm
        exact mem_iUnion.2 ⟨j, u, by
          show (right L H).symm (c j u) = y
          rw [hu, (right L H).left_inv (mem_source_of_notMem_closure L H hys)]⟩
    have hsub : φ '' closedBall 0 1 ⊆ H'.betaSetᶜ := by
      rw [← hφ.closure_eq]
      intro y hy hb
      obtain ⟨j, u, rfl⟩ := mem_iUnion.1 hb
      exact (h.mem_target j u).2 hy
    have hW : IsPreconnected ((circleSet c)ᶜ \ fixedSide L H) := by
      rw [hset]
      refine (Manifold.isPreconnected_sdiff_image_closedBall
        (DomainFiniteness.isClosed_betaSet H').isOpen_compl H'.isPreconnected_compl_betaSet
        hφ.continuousOn hφ.injOn hsub).image _ ((right L H).continuousOn.mono fun y hy => ?_)
      exact mem_source_of_notMem_closure L H (hφ.closure_eq ▸ hy.2)
    rw [← sdiff_sdiff]
    refine Manifold.isPreconnected_diff_finite (I := 𝓘(ℝ, ℂ))
      (by rw [Complex.rank_real_complex]; exact Nat.one_lt_ofNat) ?_ hW
      (fun _ _ => BoundarylessManifold.isInteriorPoint (I := 𝓘(ℝ, ℂ))) hP₀
    exact (isClosed_iUnion_of_finite fun j =>
      (isCompact_range (h.isSmoothEmbedding j).isEmbedding.continuous).isClosed).isOpen_compl.sdiff
        (isClosed_fixedSide L H)

variable {Q₀ : Set (GluedSurface L H)}

/-- **Fingers with a witness.**  The system moves, fixed on the fixed side and a finite set, to a
node with a witness that consists of finitely many points of the open set about the exit and of
the points on the fixed side of a witness of the system. -/
theorem exists_fingered_node (hφ : IsDiscEnd H φ) (h : IsRightSystem L H c)
    (hx : CrossesLower L H c)
    (hw : ∀ F G : CutFamily (GluedSurface L H) (Fin (gluedBased L H).d),
      range F.curve = range (range ∘ (gluedBased L H).lower) →
      range G.curve = range (range ∘ upperWith L H c) →
      IsWitness F G (range (gluedBased L H).w) Q₀)
    (hQ₀ : Disjoint Q₀ (circleSet (gluedBased L H).lower ∪ circleSet (upperWith L H c)))
    {U : Set (GluedSurface L H)} (hU : IsOpen U) (hUe : exitPoint L φ ∈ U)
    {P₀ : Set (GluedSurface L H)} (hP₀ : P₀.Finite) (hcP : Disjoint P₀ (circleSet c)) :
    ∃ (c' : Fin H.genus → Circle → GluedSurface L H) (T : Set (GluedSurface L H)),
      T.Finite ∧ T ⊆ U ∧ Disjoint T (fixedSide L H) ∧
      IsSmoothCircleIsotopy (fixedSide L H ∪ P₀) c c' ∧
      IsRightNode L H (T ∪ (Q₀ ∩ fixedSide L H)) c' := by
  classical
  have hcs : CompactSpace (GluedSurface L H) := (gluedBased L H).isOfType.compactSpace
  have : IsManifold 𝓘(ℝ, ℂ) ∞ (GluedSurface L H) :=
    HeegaardFloer.SmoothEmbedding.isManifold_real (GluedSurface L H)
  have : LocallyPathConnectedSpace (GluedSurface L H) :=
    ChartedSpace.locallyPathConnectedSpace ℂ (GluedSurface L H)
  obtain ⟨S₀, hS₀, hbS₀, heS₀, hS₀fix, hS₀low, hS₀left⟩ := hφ.exists_segment (L := L)
  have hlowset : circleSet (gluedBased L H).lower = circleSet (lowerCircle L H) :=
    circleSet_comp _ (lowerIndex L H)
  -- the neighbourhood of the exit
  set Lft := circleSet (fun j => left L H ∘ L.beta j)
  have hLft : IsClosed Lft := isClosed_iUnion_of_finite fun j =>
    (isCompact_range ((upperCircle_spec L H).1 (.inl j)).isEmbedding.continuous).isClosed
  have hlow : IsClosed (circleSet (gluedBased L H).lower) :=
    isClosed_iUnion_of_finite fun i => ((gluedBased L H).isClosed_circles i).1
  set U' := U ∩ ((circleSet (gluedBased L H).lower)ᶜ ∩ Lftᶜ)
  have hU' : IsOpen U' := hU.inter (hlow.isOpen_compl.inter hLft.isOpen_compl)
  have hUe' : exitPoint L φ ∈ U' := ⟨hUe, hφ.exitPoint_notMem_lower, fun hm => by
    obtain ⟨j, hj⟩ := mem_iUnion.1 hm
    exact disjoint_left.1 (hS₀left j) heS₀ hj⟩
  -- the fingers
  obtain ⟨F₀, hF₀⟩ := exists_cutFamily_of_circles h.isSmoothEmbedding h.disjoint
  have hF₀u : F₀.union = circleSet c := union_eq_circleSet (congrArg range (funext hF₀))
  obtain ⟨hpre, hpre'⟩ := h.isPreconnected_compl hx hφ hP₀
  set K := fixedSide L H ∪ P₀
  have hK : IsClosed K := (isClosed_fixedSide L H).union hP₀.isClosed
  have hKc : Disjoint K (circleSet c) := disjoint_union_left.2 ⟨h.notMem, hcP⟩
  have heK : exitPoint L φ ∈ K := Or.inl hφ.exitPoint_mem
  have hec : exitPoint L φ ∈ (circleSet c)ᶜ := disjoint_left.1 hKc heK
  have hecl : exitPoint L φ ∈ closure Kᶜ := by
    rw [show Kᶜ = (fixedSide L H)ᶜ ∩ P₀ᶜ from compl_union _ _]
    exact closure_minimal ((Isotopy.dense_compl_of_finite 𝓘(ℝ, ℂ) hP₀).open_subset_closure_inter
      (isClosed_fixedSide L H).isOpen_compl) isClosed_closure hφ.exitPoint_mem_closure
  have hcomp : connectedComponentIn (circleSet c)ᶜ (exitPoint L φ) = (circleSet c)ᶜ :=
    hpre.connectedComponentIn hec
  have hjoin : ∀ x, x ∉ F₀.union → ∃ y ∈ ({exitPoint L φ} : Set (GluedSurface L H)),
      JoinedIn F₀.unionᶜ y x := fun x hx' => ⟨_, rfl,
    (F₀.isClosed_union.isOpen_compl.isConnected_iff_isPathConnected.1
      ⟨⟨_, hF₀u ▸ hec⟩, hF₀u ▸ hpre⟩).joinedIn _ (hF₀u ▸ hec) x hx'⟩
  obtain ⟨Lc, -, A, T, hT, hTK, hTF, hfing⟩ := Isotopy.exists_fingers_of_isClosed (I := 𝓘(ℝ, ℂ))
    (by rw [Complex.rank_real_complex]; exact Nat.one_lt_ofNat) F₀ hK
    (singleton_subset_iff.2 heK) (singleton_subset_iff.2 hecl) (hF₀u ▸ hKc)
    (fun x hx' => by rw [mem_singleton_iff.1 hx', hF₀u, hcomp]; exact hpre')
    hjoin (U := fun _ => U') fun x hx' => ⟨hU', (mem_singleton_iff.1 hx').symm ▸ hUe'⟩
  set c₁ : Fin H.genus → Circle → GluedSurface L H := fun j => A.map 1 ∘ c j with hc₁
  have hAfix : ∀ t, ∀ x ∈ K, A.map t x = x := fun t x hx' => A.map_eq_self t x (Or.inl hx')
  have hemb₁ : ∀ j, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (c₁ j) := fun j =>
    (h.isSmoothEmbedding j).diffeomorph_comp (A.map 1)
  have hdis₁ : ∀ t, Pairwise fun i j => Disjoint (range (A.map t ∘ c i)) (range (A.map t ∘ c j)) :=
    fun t i j hij => by
      simp only [range_comp]
      exact disjoint_image_of_injective (A.map t).injective (h.disjoint hij)
  set F₁ := F₀.comap (A.back 1)
  have hF₁c : ∀ j, F₁.curve j = range (c₁ j) := fun j => by
    ext x
    show A.back 1 x ∈ F₀.curve j ↔ _
    rw [hF₀]
    exact ⟨fun ⟨u, hu⟩ => ⟨u, by show A.map 1 (c j u) = x; rw [hu, A.map_back_one]⟩,
      fun ⟨u, hu⟩ => ⟨u, by rw [← hu]; exact (A.back_one_map _).symm⟩⟩
  have hiso₁ : IsSmoothCircleIsotopy K c c₁ := by
    refine ⟨fun j p => A.map p.1 (c j p.2), fun j => A.contMDiff_map.comp
      (contMDiff_fst.prodMk ((h.isSmoothEmbedding j).contMDiff.comp contMDiff_snd)),
      congrArg range (funext fun j => by simp [A.map_zero, Function.comp_apply]), rfl,
      fun t _ => ⟨fun j => ⟨(h.isSmoothEmbedding j).diffeomorph_comp (A.map t), ?_⟩, hdis₁ t⟩⟩
    refine disjoint_left.2 ?_
    rintro _ ⟨u, rfl⟩ hu
    have := (A.map t).injective (hAfix t _ hu)
    exact disjoint_left.1 hKc (this ▸ hu) (mem_iUnion.2 ⟨j, u, rfl⟩)
  set T' := T ∩ U'
  have hT' : T'.Finite := hT.inter_of_left _
  -- general position
  have hK₁ : IsClosed (K ∪ T') := hK.union hT'.isClosed
  have hc₁K : ∀ j, Disjoint (range (c₁ j)) (K ∪ T') := fun j =>
    disjoint_union_right.2 ⟨((disjoint_of_isotopy hiso₁).mono_right
      (subset_iUnion (fun j => range (c₁ j)) j)).symm, (hTF.mono inter_subset_left fun x hx' =>
        (CutFamily.mem_union _).2 ⟨j, (hF₁c j).symm ▸ hx'⟩).symm⟩
  obtain ⟨c', e, hemb, hdis, hc'K, hiso₂, hcr, he, he0, heK', he1⟩ :=
    MOV.exists_transverse_translate hemb₁ (hdis₁ 1) hK₁ hc₁K (b := lowerCircle L H ∘ lowerIndex L H)
      fun i => ((lowerCircle_spec L H).1 _).contMDiff
  have hiso : IsSmoothCircleIsotopy K c c' :=
    MOV.isSmoothCircleIsotopy_trans hiso₁ (isSmoothCircleIsotopy_mono hiso₂ subset_union_left)
  have hx' : CrossesLower L H c' := fun q j s t hst => by
    rw [← (lowerIndex L H).apply_symm_apply q] at hst ⊢
    exact FarFloer.Signs.im_conj_mul_ne_zero_symm (hcr j ((lowerIndex L H).symm q) t s hst.symm)
  have hsys : IsRightSystem L H c' :=
    h.move (isSmoothCircleIsotopy_mono hiso subset_union_left) hemb hdis
  set F₂ := F₁.comap (e 1).symm
  have hF₂c : ∀ j, F₂.curve j = range (c' j) := fun j => by
    show (e 1).symm ⁻¹' F₁.curve j = _
    rw [hF₁c, ← (e 1).image_eq_preimage_symm, he1]
  have hinv : Continuous fun p : unitInterval × GluedSurface L H => (e p.1).symm p.2 := by
    let Φ : unitInterval × GluedSurface L H ≃ₜ unitInterval × GluedSurface L H :=
      Continuous.homeoOfEquivCompactToT2 (f := Equiv.prodCongrRight fun t => (e t).toEquiv)
        (continuous_fst.prodMk he)
    exact continuous_snd.comp Φ.symm.continuous
  -- the cuts of all upper circles, before and after
  obtain ⟨A₀, hA₀⟩ := exists_cutFamily_of_circles
    (fun j => (upperCircle_spec L H).1 (.inl j)) fun i j hij =>
      (upperCircle_spec L H).2 fun he => hij (Sum.inl_injective he)
  have hA₀u : A₀.union = Lft := union_eq_circleSet (congrArg range (funext hA₀))
  have hsides : ∀ {d : Fin H.genus → Circle → GluedSurface L H}
      (B : CutFamily (GluedSurface L H) (Fin H.genus)), (∀ j, B.curve j = range (d j)) →
      Disjoint (fixedSide L H) (circleSet d) → ∀ i j, Disjoint (A₀.curve i) (B.curve j) :=
    fun {d} B hB hd i j => by
      rw [hA₀, hB]
      refine hd.mono ?_ fun x hxj => mem_iUnion.2 ⟨j, hxj⟩
      rintro _ ⟨s, rfl⟩
      exact left_mem_fixedSide L H (beta_notMem L i s)
  have hrange : ∀ {d : Fin H.genus → Circle → GluedSurface L H}
      (B : CutFamily (GluedSurface L H) (Fin H.genus)) (hB : ∀ j, B.curve j = range (d j))
      (hd : Disjoint (fixedSide L H) (circleSet d)),
      range (pairCuts A₀ B (hsides B hB hd) (upperIndex L H)).curve =
        range (range ∘ upperWith L H d) := fun {d} B hB hd => by
    refine congrArg range (funext fun i => ?_)
    show Sum.elim A₀.curve B.curve (upperIndex L H i) =
      range (Sum.elim _ d (upperIndex L H i))
    generalize upperIndex L H i = x
    rcases x with j | j
    exacts [hA₀ j, hB j]
  obtain ⟨F, hF⟩ := exists_cutFamily_of_circles (gluedBased L H).lower_isSmoothEmbedding
    (gluedBased L H).lower_disjoint
  have hFr : range F.curve = range (range ∘ (gluedBased L H).lower) := congrArg range (funext hF)
  have hFu : F.union = circleSet (gluedBased L H).lower := union_eq_circleSet hFr
  obtain ⟨S, hS, hbS, hSlow, hSleft, hSout⟩ := exists_rightRegion L H
  have hSA : Disjoint S Lft := disjoint_iUnion_right.2 hSleft
  have hS₀A : Disjoint S₀ Lft := disjoint_iUnion_right.2 hS₀left
  have hwit : IsWitness F (pairCuts A₀ F₂ (hsides F₂ hF₂c hsys.notMem) (upperIndex L H))
      (range (gluedBased L H).w) (T' ∪ (Q₀ ∩ fixedSide L H)) := by
    refine isWitness_pairCuts (h' := hsides F₀ hF₀ h.notMem)
      (hw F _ hFr (hrange F₀ hF₀ h.notMem)) hS₀ ⟨_, hbS₀, ⟨⟨0, Nat.one_pos⟩, rfl⟩⟩ ?_
      (fun j s hs => ?_) hS ⟨_, hbS, ⟨⟨0, Nat.one_pos⟩, rfl⟩⟩ ?_ fun q hq => ?_
    · erw [hFu, hlowset, hA₀u, union_eq_circleSet (congrArg range (funext hF₂c))]
      exact disjoint_union_right.2 ⟨disjoint_union_right.2 ⟨hS₀low, hS₀A⟩,
        hsys.notMem.mono_left hS₀fix⟩
    · obtain ⟨w, hw', y, hy, hyU, γ, hγ, h1, h2⟩ := hfing j s hs
      obtain rfl : w = exitPoint L φ := hw'
      have hkeep : ∀ i, crossing (F₂.isCut i) γ = crossing (F₁.isCut i) γ := fun i =>
        Isotopy.crossing_comp_eq_self (e := fun t => (e t).symm) hinv
          (fun z => (Homeomorph.symm_apply_eq _).2 (he0 z).symm) (F₁.isCut i)
          (fun t => (Homeomorph.symm_apply_eq _).2 (heK' t _ (Or.inl heK)).symm)
          (fun t => (Homeomorph.symm_apply_eq _).2 (heK' t _ (Or.inr ⟨hy, hyU⟩)).symm) γ
      refine ⟨_, heS₀, y, Or.inl ⟨hy, hyU⟩, γ, fun t => ?_, (hkeep j).trans h1,
        fun i hi => (hkeep i).trans (h2 i hi)⟩
      erw [hFu, hA₀u]
      exact fun hm => hm.elim (hγ t).2.1 (hγ t).2.2
    · erw [hFu, hlowset, hA₀u]
      exact disjoint_union_right.2 ⟨hSlow, hSA⟩
    · by_cases hqf : q ∈ fixedSide L H
      · exact Or.inl (Or.inr ⟨hq, hqf⟩)
      · exact Or.inr (hSout ⟨hqf, fun hm =>
          disjoint_left.1 hQ₀ hq (Or.inl (hlowset.symm ▸ hm))⟩)
  refine ⟨c', T', hT', fun x hx' => hx'.2.1, disjoint_left.2 fun x hx' hxf =>
    disjoint_left.1 hTK hx'.1 (Or.inl hxf), hiso, hsys, hx', ?_,
    F, _, hFr, hrange F₂ hF₂c hsys.notMem, hwit⟩
  -- the witness is off the circles
  have hwoff : Disjoint (range (gluedBased L H).w)
      (circleSet (gluedBased L H).lower ∪ circleSet (upperWith L H c')) := by
    rw [← upper_gluedBased hsys hx', disjoint_left]
    rintro _ ⟨k, rfl⟩ hm
    refine (gluedBased L (rightDiagram hsys hx')).w_notMem k ?_
    exact hm
  refine disjoint_union_left.2 ⟨hwoff, disjoint_union_right.2 ⟨?_, ?_⟩⟩
  · exact disjoint_union_left.2 ⟨disjoint_left.2 fun x hx' => hx'.2.2.1,
      (disjoint_union_right.1 hQ₀).1.mono_left inter_subset_left⟩
  · refine disjoint_left.2 fun x hx' hm => ?_
    obtain ⟨i, hi⟩ := mem_iUnion.1 hm
    change x ∈ range (Sum.elim (fun j => left L H ∘ L.beta j) c' (upperIndex L H i)) at hi
    revert hi
    generalize hy : upperIndex L H i = z
    rcases z with j | j <;> intro hi <;> simp only [Sum.elim_inl, Sum.elim_inr] at hi
    · rcases hx' with hx' | hx'
      · exact hx'.2.2.2 (mem_iUnion.2 ⟨j, hi⟩)
      · refine disjoint_left.1 hQ₀ hx'.1 (Or.inr (mem_iUnion.2 ⟨i, ?_⟩))
        show x ∈ range (Sum.elim (fun j => left L H ∘ L.beta j) c (upperIndex L H i))
        rw [hy]
        exact hi
    · rcases hx' with hx' | hx'
      · exact disjoint_left.1 (hc'K j) hi (Or.inr hx')
      · exact disjoint_left.1 (hc'K j) hi (Or.inl (Or.inl hx'.2))

end FurtherProofs.BorderedGlue

end
