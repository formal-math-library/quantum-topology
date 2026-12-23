/-
The two faces of the first piece as a splitting of a level.
-/
import Canon.Bridge.Proofs.Heegaard.SmoothSides
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Class.LevelCopy
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Faces.Sides
import Canon.Lemmas.HandleCalculus.Trisection.Basic
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold3.TunnelFilling.Splitting

/-!
# The faces of the first piece in a level

When the pieces of a wall system are a trisection, the face between the first two pieces and the
face between the third piece and the first, carried along the flow, are a smooth Heegaard splitting
of any copy of the level of the second wall, so the side of the surface there is a splitting set.

## Main results

* `HandleCalculus.Trisect.exists_isLevelHandlebody_of_face`: a handlebody in a level may be
  parametrised near it in the level;
* `HandleCalculus.Trisect.IsLevelCopy.exists_param`: read in a copy of the level;
* `HandleCalculus.Trisect.IsWallSystem.exists_isMorseFunction_isSplittingSet`: the splitting.
-/

noncomputable section

open Set Filter Function Canon
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Trisect

open Cerf

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] {X : M → EuclideanSpace ℝ (Fin 4)} {φ : ℝ → M → M} {a : M → ℝ} {g : ℕ}

omit [T2Space M] in
/-- A handlebody in the level of a cut is parametrised by a map of a neighbourhood into the
level. -/
theorem exists_isLevelHandlebody_of_face (hφ : IsFlowOf φ X) (ha : IsFlowCut X a)
    {hh : EuclideanSpace ℝ (Fin 3) → M} {U : Set (EuclideanSpace ℝ (Fin 3))} (hU : IsOpen U)
    (hHU : Manifold3.smoothHandlebody g ⊆ U) (hs : ContMDiffOn (𝓡 3) (𝓡 4) ∞ hh U)
    (himm : ∀ x ∈ Manifold3.smoothHandlebody g, Injective (mfderiv (𝓡 3) (𝓡 4) hh x))
    (hinj : InjOn hh (Manifold3.smoothHandlebody g))
    (hlev : ∀ x ∈ Manifold3.smoothHandlebody g, a (hh x) = 0) :
    IsLevelHandlebody g a (hh '' Manifold3.smoothHandlebody g)
      (hh '' frontier (Manifold3.smoothHandlebody g)) := by
  set H := Manifold3.smoothHandlebody g
  set U' := U ∩ hh ⁻¹' IsFlowCut.crossed φ a
  have hfix : ∀ x ∈ H, crossPoint φ a (hh x) = hh x := fun x hx =>
    (crossPoint_eq_of_flow_eq ha hφ (hφ.map_zero _) (hlev x hx)).2
  have hHU' : H ⊆ U' := fun x hx =>
    ⟨hHU hx, (crossPoint_eq_of_flow_eq ha hφ (hφ.map_zero _) (hlev x hx)).1⟩
  have hU' : IsOpen U' := hs.continuousOn.isOpen_inter_preimage hU (isOpen_crossed ha hφ)
  set f := crossPoint φ a ∘ hh
  have hf : ContMDiffOn (𝓡 3) (𝓡 4) ∞ f U' := fun x hx =>
    ((contMDiffAt_crossPoint ha hφ hx.2).comp x
      (hs.contMDiffAt (hU.mem_nhds hx.1))).contMDiffWithinAt
  refine ⟨f, U', hU', hHU', hf, fun x hx => apply_crossPoint hx.2, fun x hx => ?_,
    fun p hp q hq e => hinj hp hq (by rw [← hfix p hp, ← hfix q hq]; exact e),
    image_congr hfix, image_congr fun x hx =>
      hfix x ((Manifold3.isClosed_smoothHandlebody g).frontier_subset hx)⟩
  -- both parametrisations have one differential on the handlebody
  let χ := chartAt (EuclideanSpace ℝ (Fin 4)) (hh x)
  have hχ : ContMDiffAt (𝓡 4) (𝓡 4) ∞ χ (hh x) :=
    contMDiffOn_chart.contMDiffAt (χ.open_source.mem_nhds (mem_chart_source _ _))
  have hfx : f x = hh x := hfix x hx
  have hhx := hs.contMDiffAt (hU.mem_nhds (hHU hx))
  have hfx' := hf.contMDiffAt (hU'.mem_nhds (hHU' hx))
  have hA := (hχ.comp x hhx).contDiffAt
  have hA' : ContDiffAt ℝ ∞ (χ ∘ f) x :=
    ((hfx.symm ▸ hχ : ContMDiffAt (𝓡 4) (𝓡 4) ∞ χ (f x)).comp x hfx').contDiffAt
  have : (𝓝[interior H] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1
    (Manifold3.TunnelFilling.subset_closure_interior_smoothHandlebody g hx)
  have hd : fderiv ℝ (χ ∘ hh) x = fderiv ℝ (χ ∘ f) x := by
    refine tendsto_nhds_unique_of_eventuallyEq
      (((hA.fderiv_right (m := 0) (by simp)).continuousAt).tendsto.mono_left nhdsWithin_le_nhds)
      (((hA'.fderiv_right (m := 0) (by simp)).continuousAt).tendsto.mono_left nhdsWithin_le_nhds)
      (f := fderiv ℝ (χ ∘ hh)) (g := fderiv ℝ (χ ∘ f)) (l := 𝓝[interior H] x) ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    refine Filter.EventuallyEq.fderiv_eq ?_
    filter_upwards [isOpen_interior.mem_nhds hy] with z hz
    exact congrArg χ (hfix z (interior_subset hz)).symm
  have e₁ := mfderiv_comp (I := 𝓡 3) x (hχ.mdifferentiableAt (by simp))
    (hhx.mdifferentiableAt (by simp))
  have e₂ := mfderiv_comp (I := 𝓡 3) x
    ((hfx.symm ▸ hχ : ContMDiffAt (𝓡 4) (𝓡 4) ∞ χ (f x)).mdifferentiableAt (by simp))
    (hfx'.mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at e₁ e₂
  intro v w hvw
  refine himm x hx (((mdifferentiable_chart (hh x)).mfderiv_injective
    (mem_chart_source _ (hh x))) ?_)
  have key : ∀ u, mfderiv (𝓡 4) (𝓡 4) χ (hh x) (mfderiv (𝓡 3) (𝓡 4) hh x u) =
      mfderiv (𝓡 4) (𝓡 4) χ (f x) (mfderiv (𝓡 3) (𝓡 4) f x u) := fun u =>
    (DFunLike.congr_fun e₁ u).symm.trans ((DFunLike.congr_fun hd u).trans (DFunLike.congr_fun e₂ u))
  rw [key v, key w, hvw]

variable {N : ClosedOrientedManifold 3} {κ : N.carrier → M}

omit [T2Space M] in
/-- A handlebody in a level is, in a copy of the level, the image of the standard one under a map
which is a local diffeomorphism there. -/
theorem IsLevelCopy.exists_param [Nonempty N.carrier] (hκ : IsLevelCopy κ a) (ha : IsFlowCut X a)
    {F S : Set M} (hF : IsLevelHandlebody g a F S) :
    ∃ e : EuclideanSpace ℝ (Fin 3) → N.carrier,
      IsLocalDiffeomorphOn (𝓡 3) (𝓡 3) ∞ e (Manifold3.smoothHandlebody g) ∧
        InjOn e (Manifold3.smoothHandlebody g) ∧ e '' Manifold3.smoothHandlebody g = κ ⁻¹' F ∧
        e '' frontier (Manifold3.smoothHandlebody g) = κ ⁻¹' S := by
  obtain ⟨f, U, hU, hHU, hf, hmem, himm, hinj, rfl, rfl⟩ := hF
  have hs : ContMDiffOn (𝓡 3) (𝓡 3) ∞ (invFun κ ∘ f) U := hκ.contMDiffOn_invFun ha hf hmem
  have hlift : ∀ y ∈ U, κ (invFun κ (f y)) = f y := fun y hy => hκ.apply_invFun (hmem hy)
  have himage : ∀ A ⊆ U, (invFun κ ∘ f) '' A = κ ⁻¹' (f '' A) := fun A hA => by
    ext q
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y, hy, (hlift y (hA hy)).symm⟩
    · rintro ⟨y, hy, e⟩
      exact ⟨y, hy, by rw [comp_apply, e, hκ.invFun_apply]⟩
  refine ⟨invFun κ ∘ f, fun ⟨y, hy⟩ => ?_, fun p hp q hq e => hinj hp hq ?_, himage _ hHU,
    himage _ ((Manifold3.isClosed_smoothHandlebody g).frontier_subset.trans hHU)⟩
  · refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint
      ((hU.eventually_mem (hHU hy)).mono fun z hz => hs.contMDiffAt (hU.mem_nhds hz)) ?_
    set D : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      mfderiv (𝓡 3) (𝓡 3) (invFun κ ∘ f) y
    have hev : κ ∘ (invFun κ ∘ f) =ᶠ[𝓝 y] f :=
      (hU.eventually_mem (hHU hy)).mono fun z hz => hlift z hz
    have hc := mfderiv_comp y (hκ.contMDiff.mdifferentiableAt (by simp))
      ((hs.contMDiffAt (hU.mem_nhds (hHU hy))).mdifferentiableAt (by simp))
    rw [hev.mfderiv_eq] at hc
    have hinjD : Injective D := fun v w e => himm y hy (by
      rw [hc]
      exact congrArg (mfderiv (𝓡 3) (𝓡 4) κ ((invFun κ ∘ f) y)) e)
    exact ⟨hinjD, (LinearMap.injective_iff_surjective (f := D.toLinearMap)).1 hinjD⟩
  · rw [← hlift p (hHU hp), ← hlift q (hHU hq)]
    exact congrArg κ e

variable {W : WallTriple M} {k : Fin 3 → ℕ}

omit [T2Space M] in
/-- **The splitting of the level.** When the pieces of a wall system are a trisection, the side of
the surface in a copy of the level of the second wall is a splitting set, and the face between
the first two pieces parametrises its closure. -/
theorem IsWallSystem.exists_isMorseFunction_isSplittingSet [Nonempty N.carrier]
    (hW : IsWallSystem X φ W) (hT : IsTrisection g k W.piece) (hκ : IsLevelCopy κ W.right) :
    ConnectedSpace N.carrier ∧
      (∃ f, IsMorseFunction (𝓡 3) f ∧ IsSplittingSet f {q | W.left (κ q) < 0}) ∧
      IsLevelHandlebody g W.right (W.piece 0 ∩ W.piece 1) W.surface := by
  have hreg := hW.isRegular
  obtain ⟨hA, UA, hUA, hHUA, hsA, himA, hiA, himgA, hfrA⟩ := hT.inter 1
  obtain ⟨hB, UB, hUB, hHUB, hsB, himB, hiB, himgB, hfrB⟩ := hT.inter 0
  rw [show (1 : Fin 3) + 2 = 0 from rfl] at himgA
  rw [show (0 : Fin 3) + 2 = 2 from rfl] at himgB
  rw [hreg.iInter_piece] at hfrA hfrB
  have hFA : IsLevelHandlebody g W.right (W.piece 0 ∩ W.piece 1) W.surface := by
    rw [← himgA, ← hfrA]
    refine exists_isLevelHandlebody_of_face hW.isFlow hW.cut_right hUA hHUA hsA himA hiA
      fun x hx => ?_
    have h := himgA.subset (mem_image_of_mem hA hx)
    rw [hreg.piece_zero_inter_one] at h
    exact h.1
  have hFB : IsLevelHandlebody g W.left (W.piece 2 ∩ W.piece 0) W.surface := by
    rw [← himgB, ← hfrB]
    refine exists_isLevelHandlebody_of_face hW.isFlow hW.cut_left hUB hHUB hsB himB hiB
      fun x hx => ?_
    have h := himgB.subset (mem_image_of_mem hB hx)
    rw [hreg.piece_two_inter_zero] at h
    exact h.1
  have hcont : ∀ {u : M → ℝ}, IsFlowCut X u → ∀ x, Continuous fun t => u (φ t x) := fun hu x =>
    hu.contMDiff.continuous.comp (hW.isFlow.continuous.comp (continuous_id.prodMk continuous_const))
  have hsame : ∀ p, X p = 0 → (W.left p < 0 ↔ W.right p < 0) := fun p hp => by
    obtain ⟨i, hi⟩ := hW.isLinearZero p hp
    rw [hW.left_neg_iff p i hi, hW.right_neg_iff p i hi]
  -- forwards from the face between the third piece and the first one reaches the level
  have hfwd : ∀ z, W.left z = 0 → W.right z ≤ 0 →
      ∃ t, W.right (φ t z) = 0 ∧ 0 ≤ W.left (φ t z) := fun z hza hzb => by
    obtain ⟨p, hp, hlim⟩ := hW.exists_tendsto_atTop z
    have hap : ¬W.left p < 0 := fun hneg => by
      obtain ⟨t, ht, ht0⟩ := ((((hW.cut_left.contMDiff.continuous.tendsto p).comp hlim).eventually
        (eventually_lt_nhds hneg)).and (eventually_gt_atTop 0)).exists
      have := hW.cut_left.pos_of_lt hW.isFlow (s := 0) (x := z)
        (by rw [hW.isFlow.map_zero, hza]) ht0
      exact lt_irrefl _ (this.trans ht)
    have hbp : 0 < W.right p :=
      (hW.cut_right.ne_zero_of_field_eq_zero hp).lt_or_gt.resolve_left
        fun hneg => hap ((hsame p hp).2 hneg)
    obtain ⟨s, hs, hs0⟩ := ((((hW.cut_right.contMDiff.continuous.tendsto p).comp hlim).eventually
      (eventually_gt_nhds hbp)).and (eventually_ge_atTop 0)).exists
    obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc hs0 (hcont hW.cut_right z).continuousOn
      (show (0 : ℝ) ∈ Icc _ _ from ⟨by rw [hW.isFlow.map_zero]; exact hzb, hs.le⟩)
    refine ⟨t, ht0, ?_⟩
    rcases ht.1.eq_or_lt with e | e
    · rw [← e, hW.isFlow.map_zero, hza]
    · exact (hW.cut_left.pos_of_lt hW.isFlow (s := 0) (by rw [hW.isFlow.map_zero, hza]) e).le
  have hcross : W.piece 2 ∩ W.piece 0 ⊆ IsFlowCut.crossed φ W.right := fun z hz => by
    rw [hreg.piece_two_inter_zero] at hz
    obtain ⟨t, ht, -⟩ := hfwd z hz.1 hz.2
    exact (crossPoint_eq_of_flow_eq hW.cut_right hW.isFlow rfl ht).1
  have hFB' := hFB.image_crossPoint hW.isFlow hW.cut_left hW.cut_right hcross
  have him : crossPoint φ W.right '' (W.piece 2 ∩ W.piece 0) =
      {y | W.right y = 0 ∧ 0 ≤ W.left y} := by
    rw [hreg.piece_two_inter_zero]
    ext y
    constructor
    · rintro ⟨z, ⟨hza, hzb⟩, rfl⟩
      obtain ⟨t, ht, ht'⟩ := hfwd z hza hzb
      rw [(crossPoint_eq_of_flow_eq hW.cut_right hW.isFlow rfl ht).2]
      exact ⟨ht, ht'⟩
    · rintro ⟨hyb, hya⟩
      obtain ⟨p, hp, hlim⟩ := hW.exists_tendsto_atBot y
      have hbp : W.right p < 0 :=
        (hW.cut_right.ne_zero_of_field_eq_zero hp).lt_or_gt.resolve_right fun hpos => by
          obtain ⟨s, hs, hs0⟩ := ((((hW.cut_right.contMDiff.continuous.tendsto p).comp
            hlim).eventually (eventually_gt_nhds hpos)).and (eventually_lt_atBot 0)).exists
          have := hW.cut_right.pos_of_lt hW.isFlow (le_of_lt hs) hs0
          rw [hW.isFlow.map_zero, hyb] at this
          exact lt_irrefl _ this
      obtain ⟨s, hs, hs0⟩ := ((((hW.cut_left.contMDiff.continuous.tendsto p).comp hlim).eventually
        (eventually_lt_nhds ((hsame p hp).2 hbp))).and (eventually_le_atBot 0)).exists
      obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc hs0 (hcont hW.cut_left y).continuousOn
        (show (0 : ℝ) ∈ Icc _ _ from ⟨hs.le, by rw [hW.isFlow.map_zero]; exact hya⟩)
      refine ⟨φ t y, ⟨ht0, ?_⟩, (crossPoint_eq_of_flow_eq hW.cut_right hW.isFlow (t := -t)
        (by rw [← hW.isFlow.map_add, neg_add_cancel, hW.isFlow.map_zero]) hyb).2⟩
      rcases ht.2.eq_or_lt with e | e
      · rw [e, hW.isFlow.map_zero, hyb]
      · by_contra hpos
        have := hW.cut_right.pos_of_lt hW.isFlow (le_of_lt (not_le.1 hpos)) e
        rw [hW.isFlow.map_zero, hyb] at this
        exact lt_irrefl _ this
  have himS : crossPoint φ W.right '' W.surface = W.surface :=
    (image_congr fun x hx => (crossPoint_eq_of_flow_eq hW.cut_right hW.isFlow
      (hW.isFlow.map_zero x) hx.2).2).trans (image_id' _)
  rw [him, himS] at hFB'
  obtain ⟨eA, heA, heAi, himeA, hfreA⟩ := hκ.exists_param hW.cut_right hFA
  obtain ⟨eB, heB, heBi, himeB, hfreB⟩ := hκ.exists_param hW.cut_right hFB'
  set H₁ := {q | W.left (κ q) ≤ 0}
  set H₂ := {q | 0 ≤ W.left (κ q)}
  have hH₁ : κ ⁻¹' (W.piece 0 ∩ W.piece 1) = H₁ := by
    rw [hreg.piece_zero_inter_one]
    exact Set.ext fun q => and_iff_right (hκ.apply_eq_zero q)
  have hH₂ : κ ⁻¹' {y | W.right y = 0 ∧ 0 ≤ W.left y} = H₂ :=
    Set.ext fun q => and_iff_right (hκ.apply_eq_zero q)
  have hS : κ ⁻¹' W.surface = H₁ ∩ H₂ := Set.ext fun q =>
    ⟨fun h => ⟨h.1.le, h.1.ge⟩, fun h => ⟨le_antisymm h.1 h.2, hκ.apply_eq_zero q⟩⟩
  rw [hH₁] at himeA
  rw [hH₂] at himeB
  rw [hS, Manifold3.frontier_smoothHandlebody] at hfreA hfreB
  have hfA : H₁ ∩ H₂ = frontier H₁ := by
    rw [← hfreA]
    exact ((congrArg frontier himeA.symm).trans
      (Manifold3.IsSmoothHandlebody.frontier_eq heA heAi)).symm
  have hfB : H₁ ∩ H₂ = frontier H₂ := by
    rw [← hfreB]
    exact ((congrArg frontier himeB.symm).trans
      (Manifold3.IsSmoothHandlebody.frontier_eq heB heBi)).symm
  have hsplit : Manifold3.IsSmoothHeegaardSplitting g H₁ H₂ :=
    ⟨⟨eA, heA, heAi, himeA⟩, ⟨eB, heB, heBi, himeB⟩,
      eq_univ_of_forall fun q => show W.left (κ q) ≤ 0 ∨ 0 ≤ W.left (κ q) from le_total _ _,
      hfA, hfB⟩
  have hconn : ConnectedSpace N.carrier :=
    (Bridge.isHeegaardSplitting_of_smooth hsplit).connectedSpace
  obtain ⟨P, -, hP₁, hP₂⟩ := Bridge.exists_node_of_isSmoothHeegaardSplitting hsplit
  obtain ⟨f, hf, hfU, -⟩ := P.middle.exists_isMorseFunction_isSplittingSet
  refine ⟨hconn, ⟨f, hf, ?_⟩, hFA⟩
  rwa [show {q | W.left (κ q) < 0} = P.middle.lowSide by
    rw [← compl_compl P.middle.lowSide, hP₂]
    exact Set.ext fun q => show W.left (κ q) < 0 ↔ ¬0 ≤ W.left (κ q) from not_le.symm]

end HandleCalculus.Trisect

end
