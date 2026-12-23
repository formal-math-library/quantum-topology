/-
Ribbon graphs in cylinders over surfaces.
-/
import Canon.FurtherTheory.GraphHQFT.RibbonGraph
import Canon.Lemmas.FurtherTheory.GraphHQFT.CouponOrientation
import Canon.Lemmas.HQFT.StateSum.Cylinder.Construct
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.Manifold.Orientation.Frame
import Canon.Lemmas.Manifold.SmoothDomain
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Ribbon graphs in cylinders over surfaces

Over every point of a surface a box is embedded into the cylinder so that it runs from the bottom
to the top.  It is the thickening of a ribbon graph with one arc, and it also contains a graph with
a coupon and an arc on either side of it.

## Main definitions

* `FurtherTheory.GraphHQFT.column`: the graph with one arc in a box from boundary to boundary.
* `FurtherTheory.GraphHQFT.bead`: the graph with a coupon in the middle of such a box.

## Main results

* `FurtherTheory.GraphHQFT.isThick_or_mirror`: a map with a smooth left inverse embeds the box, or
  its mirror image does.
* `FurtherTheory.GraphHQFT.IsThick.comp_subBox`: parts of embedded boxes.
* `FurtherTheory.GraphHQFT.exists_column`: boxes in cylinders over surfaces.
-/

open Set RibbonGraphB
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherTheory.GraphHQFT

open FieldTheoryResults.SurgeryHQFT (box portPlace)

variable {W : HQFT.Cobordism.{0} 2} {F F' : Set Bool} {f : ℝ × ℝ × ℝ → W.W}

theorem convex_within (F : Set Bool) : Convex ℝ (within F) := by
  rintro p hp q hq a b ha hb hab
  obtain rfl : b = 1 - a := by linarith
  constructor <;> intro h
  · have h₁ := hp.1 h
    have h₂ := hq.1 h
    simp only [Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst, smul_eq_mul]
    positivity
  · have h₁ := hp.2 h
    have h₂ := hq.2 h
    simp only [Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst, smul_eq_mul]
    nlinarith

/-- A point within the levels in `F` that is on none of them is an interior one. -/
theorem mem_interior_within {p : ℝ × ℝ × ℝ} (hp : p ∈ within F) (h : ∀ e ∈ F, p.2.1 ≠ level e) :
    p ∈ interior (within F) := by
  have hc : Continuous fun q : ℝ × ℝ × ℝ => q.2.1 := by fun_prop
  refine mem_interior_iff_mem_nhds.2 (Filter.inter_mem (f := 𝓝 p)
    (s := {p : ℝ × ℝ × ℝ | false ∈ F → 0 ≤ p.2.1})
    (t := {p : ℝ × ℝ × ℝ | true ∈ F → p.2.1 ≤ 1}) ?_ ?_)
  · by_cases hf : false ∈ F
    · exact Filter.mem_of_superset ((isOpen_Ioi.preimage hc).mem_nhds
        (lt_of_le_of_ne (hp.1 hf) (h _ hf).symm)) fun p hp _ => le_of_lt hp
    · exact Filter.mem_of_superset Filter.univ_mem fun p _ h => absurd h hf
  · by_cases hf : true ∈ F
    · exact Filter.mem_of_superset ((isOpen_Iio.preimage hc).mem_nhds
        (lt_of_le_of_ne (hp.2 hf) (h _ hf))) fun p hp _ => le_of_lt hp
    · exact Filter.mem_of_superset Filter.univ_mem fun p _ h => absurd h hf

theorem centre_mem_interior_within : ((1 / 2, 1 / 2, 0) : ℝ × ℝ × ℝ) ∈ interior (within F) :=
  mem_interior_within ⟨fun _ => by norm_num, fun _ => by norm_num⟩ fun e _ => by
    cases e <;> norm_num [level]

theorem uniqueMDiffOn_within (F : Set Bool) :
    UniqueMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (within F) :=
  (uniqueDiffOn_convex (convex_within F) ⟨_, centre_mem_interior_within⟩).uniqueMDiffOn


/-- The mirror image of the box, with right and left exchanged. -/
def mirror (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (1 - p.1, p.2)

theorem hasFDerivAt_mirror (p : ℝ × ℝ × ℝ) : HasFDerivAt mirror
    ((-ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) p :=
  (hasFDerivAt_fst.const_sub 1).prodMk hasFDerivAt_snd

theorem not_preservesAt_mirror (p : ℝ × ℝ × ℝ) :
    ¬ (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation) mirror p := by
  intro h
  refine h.not_neg (Manifold.Orientation.preservesAt_neg_of_basis_det_neg (n := 3) finrank_space
    finrank_space (Module.Basis.ofEquivFun spaceCoord) (Module.Basis.ofEquivFun spaceCoord)
    rfl rfl ?_)
  rw [mfderiv_eq_fderiv, (hasFDerivAt_mirror p).fderiv]
  set L := (-ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) with hL
  have hdet : LinearMap.det (L : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ × ℝ) = -1 := by
    rw [← LinearMap.det_toMatrix (Module.Basis.ofEquivFun spaceCoord), Matrix.det_fin_three]
    simp [L, LinearMap.toMatrix_apply, spaceCoord]
  have h := Module.Basis.det_comp (Module.Basis.ofEquivFun spaceCoord)
    (L : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ × ℝ) (Module.Basis.ofEquivFun spaceCoord)
  rw [Module.Basis.det_self, hdet] at h
  exact h.trans_lt (by norm_num)

section LeftInverse

variable {g : W.W → ℝ × ℝ × ℝ}
  (hs : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ f (within F))
  (hg : ∀ p ∈ within F, MDifferentiableAt (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) g (f p))
  (hgf : LeftInvOn g f (within F))

include hs hg hgf in
theorem injective_mfderivWithin {p : ℝ × ℝ × ℝ} (hp : p ∈ within F) :
    Function.Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) f (within F) p) := by
  have h := mfderiv_comp_mfderivWithin p (hg p hp)
    ((hs p hp).mdifferentiableWithinAt (by simp)) (uniqueMDiffOn_within F p hp)
  rw [mfderivWithin_congr (f₁ := g ∘ f) (f := id) hgf (hgf hp),
    mfderivWithin_id (uniqueMDiffOn_within F p hp)] at h
  intro v w hvw
  have h' := congrArg (mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) g (f p)) hvw
  exact (DFunLike.congr_fun h v).trans (h'.trans (DFunLike.congr_fun h w).symm)

include hs in
theorem contMDiffAt_of_mem_interior {p : ℝ × ℝ × ℝ} (hp : p ∈ interior (within F)) :
    ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ f p :=
  (hs p (interior_subset hp)).contMDiffAt (mem_interior_iff_mem_nhds.1 hp)

include hs hg hgf in
theorem bijective_mfderiv {p : ℝ × ℝ × ℝ} (hp : p ∈ interior (within F)) :
    Function.Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) f p) := by
  have h := injective_mfderivWithin hs hg hgf (interior_subset hp)
  rw [mfderivWithin_eq_mfderiv ((uniqueMDiffOn_within F) p (interior_subset hp))
    ((contMDiffAt_of_mem_interior hs hp).mdifferentiableAt (by simp))] at h
  let L : (ℝ × ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
    mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) f p
  exact ⟨h, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (L : (ℝ × ℝ × ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin (2 + 1))))
      (by rw [finrank_space]; simp)).1 h⟩

variable (hb : ∀ p ∈ within F, f p ∈ (𝓡∂ (2 + 1)).boundary W.W ↔ ∃ e ∈ F, p.2.1 = level e)

include hs hg hgf hb in
/-- A map with a smooth left inverse that preserves the orientation in the middle of the box embeds
the box. -/
theorem IsThick.of_leftInvOn
    (ho : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      W.orientation.toOrientation f (1 / 2, 1 / 2, 0)) : IsThick W F f := by
  refine ⟨univ, isOpen_univ, subset_univ _, by rwa [univ_inter], by
    rw [univ_inter]; exact hgf.injOn, fun p hp =>
      ⟨injective_mfderivWithin hs hg hgf hp.2, hb p hp.2, fun hpi => ?_⟩⟩
  refine preservesAt_swap_iff.2 <| ho.of_isPreconnected
    (convex_within F).interior.isPreconnected
    (fun q hq => (contMDiffAt_of_mem_interior hs hq).of_le (by simp))
    (fun q hq => bijective_mfderiv hs hg hgf hq) centre_mem_interior_within
    (mem_interior_within hp.2 fun e he hpe => ?_)
  rw [← ModelWithCorners.compl_boundary] at hpi
  exact hpi ((hb p hp.2).2 ⟨e, he, hpe⟩)

include hs hg hgf hb in
/-- A map with a smooth left inverse embeds the box, or its mirror image does. -/
theorem isThick_or_mirror : IsThick W F f ∨ IsThick W F (f ∘ mirror) := by
  have hm : ∀ p, mirror (mirror p) = p := fun p => Prod.ext (sub_sub_cancel 1 p.1) rfl
  have hmw : MapsTo mirror (within F) (within F) := fun p hp => hp
  have hms : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ mirror :=
    (ContDiff.prodMk (by fun_prop) (by fun_prop) : ContDiff ℝ ∞ mirror).contMDiff
  have hc : mirror (1 / 2, 1 / 2, 0) = (1 / 2, 1 / 2, 0) := by norm_num [mirror]
  have hs' := hs.comp hms.contMDiffOn hmw
  have hg' : ∀ p ∈ within F, MDifferentiableAt (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) (mirror ∘ g)
      ((f ∘ mirror) p) := fun p hp =>
    (hms.mdifferentiableAt (by simp)).comp _ (hg _ (hmw hp))
  have hgf' : LeftInvOn (mirror ∘ g) (f ∘ mirror) (within F) := fun p hp => by
    simp only [Function.comp_apply]
    rw [hgf (hmw hp), hm]
  rcases Manifold.Orientation.preservesAt_or_neg
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation) W.orientation.toOrientation
    (bijective_mfderiv hs hg hgf centre_mem_interior_within) with h | h
  · exact .inl (.of_leftInvOn hs hg hgf hb h)
  rcases Manifold.Orientation.preservesAt_or_neg
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation) W.orientation.toOrientation
    (bijective_mfderiv hs' hg' hgf' centre_mem_interior_within) with h' | h'
  · exact .inr (.of_leftInvOn hs' hg' hgf' (fun p hp => hb _ (hmw hp)) h')
  · refine absurd (Manifold.Orientation.PreservesAt.of_comp_left (hc.symm ▸ h) h' ?_
      (hms.mdifferentiableAt (by simp))) (not_preservesAt_mirror _)
    rw [hc]
    exact (contMDiffAt_of_mem_interior hs centre_mem_interior_within).mdifferentiableAt (by simp)

end LeftInverse

/-- A part of a box: the box `[a, a + b] × [c, c + d] × [-1, 1]` for positive `b` and `d`, which is
upside down if both are negative. -/
def subBox (a b c d : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (a + b * p.1, c + d * p.2.1, p.2.2)

theorem hasFDerivAt_subBox (a b c d : ℝ) (p : ℝ × ℝ × ℝ) : HasFDerivAt (subBox a b c d)
    ((b • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
      ((d • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))) p :=
  ((hasFDerivAt_fst.const_mul b).const_add a).prodMk
    (((hasFDerivAt_fst.comp p hasFDerivAt_snd).const_mul d |>.const_add c).prodMk
      (hasFDerivAt_snd.comp p hasFDerivAt_snd))

theorem det_fderiv_subBox (a b c d : ℝ) (p : ℝ × ℝ × ℝ) :
    (fderiv ℝ (subBox a b c d) p).det = b * d := by
  rw [(hasFDerivAt_subBox a b c d p).fderiv, ContinuousLinearMap.det,
    ← LinearMap.det_toMatrix (Module.Basis.ofEquivFun spaceCoord), Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply, spaceCoord]

/-- A map that preserves the orientation makes an embedded box of another one, if the ends are at
the levels in `F'`. -/
theorem IsThick.comp_of_det_pos (h : IsThick W F f) {A : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hA : ContDiff ℝ ∞ A) (hAi : Function.Injective A) (hAd : ∀ p, 0 < (fderiv ℝ A p).det)
    (hbox : MapsTo A box box) {V : Set (ℝ × ℝ × ℝ)} (hV : IsOpen V) (hbV : box ⊆ V)
    (hw : ∀ p ∈ V ∩ within F', A p ∈ within F ∧
      ((∃ e ∈ F, (A p).2.1 = level e) ↔ ∃ e ∈ F', p.2.1 = level e)) :
    IsThick W F' (f ∘ A) := by
  obtain ⟨U, hU, hbU, hs, hi, H⟩ := h
  have hAm : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ A := hA.contMDiff
  have hO : IsOpen (V ∩ A ⁻¹' U) := hV.inter (hU.preimage hA.continuous)
  have hm : MapsTo A (V ∩ A ⁻¹' U ∩ within F') (U ∩ within F) :=
    fun p hp => ⟨hp.1.2, (hw p ⟨hp.1.1, hp.2⟩).1⟩
  refine ⟨V ∩ A ⁻¹' U, hO, fun p hp => ⟨hbV hp, hbU (hbox hp)⟩, hs.comp hAm.contMDiffOn hm,
    hi.comp hAi.injOn hm, fun p hp => ?_⟩
  obtain ⟨hi', hb', ho'⟩ := H _ (hm hp)
  have hnU : U ∈ 𝓝 (A p) := hU.mem_nhds hp.1.2
  refine ⟨?_, hb'.trans (hw p ⟨hp.1.1, hp.2⟩).2, fun hpi => ?_⟩
  · have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ × ℝ × ℝ) (V ∩ A ⁻¹' U ∩ within F') p := by
      rw [inter_comm]
      exact (uniqueMDiffOn_within F').inter hO p ⟨hp.2, hp.1⟩
    have h₁ := mfderivWithin_comp p ((hs _ (hm hp)).mdifferentiableWithinAt (by simp))
      (hAm.mdifferentiableAt (by simp)).mdifferentiableWithinAt hm hu
    rw [inter_comm, mfderivWithin_inter (hO.mem_nhds hp.1), inter_comm U,
      mfderivWithin_inter hnU] at h₁
    rw [h₁]
    refine hi'.comp ?_
    rw [inter_comm, mfderivWithin_eq_mfderiv hu (hAm.mdifferentiableAt (by simp)),
      mfderiv_eq_fderiv]
    exact (LinearMap.equivOfDetNeZero _ (hAd p).ne').injective
  · have hq : A p ∈ interior (within F) :=
      mem_interior_within (hm hp).2 fun e he h => by
        rw [← ModelWithCorners.compl_boundary] at hpi
        exact hpi (hb'.2 ⟨e, he, h⟩)
    refine (ho' hpi).comp (Manifold.Orientation.preservesAt_ofModel_of_det_pos _ (hAd p)) ?_
      (hAm.mdifferentiableAt (by simp))
    exact ((hs _ (hm hp)).contMDiffAt
      (Filter.inter_mem hnU (mem_interior_iff_mem_nhds.1 hq))).mdifferentiableAt (by simp)

/-- A part of an embedded box is one, if its ends are at the levels in `F'`. -/
theorem IsThick.comp_subBox (h : IsThick W F f) {a b c d : ℝ} (hbd : 0 < b * d)
    (hbox : MapsTo (subBox a b c d) box box) {V : Set (ℝ × ℝ × ℝ)} (hV : IsOpen V) (hbV : box ⊆ V)
    (hw : ∀ p ∈ V ∩ within F', subBox a b c d p ∈ within F ∧
      ((∃ e ∈ F, c + d * p.2.1 = level e) ↔ ∃ e ∈ F', p.2.1 = level e)) :
    IsThick W F' (f ∘ subBox a b c d) := by
  refine h.comp_of_det_pos (ContDiff.prodMk (by fun_prop) (ContDiff.prodMk (by fun_prop)
    (by fun_prop))) ?_ (fun p => by rwa [det_fderiv_subBox]) hbox hV hbV hw
  intro p q hpq
  have hb : b ≠ 0 := left_ne_zero_of_mul hbd.ne'
  have hd : d ≠ 0 := right_ne_zero_of_mul hbd.ne'
  simp only [subBox, Prod.mk.injEq] at hpq
  exact Prod.ext (mul_left_cancel₀ hb (add_left_cancel hpq.1))
    (Prod.ext (mul_left_cancel₀ hd (add_left_cancel hpq.2.1)) hpq.2.2)

/-- Every point of a surface lies in the middle of a smoothly embedded plane. -/
theorem exists_plane {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
    [IsManifold (𝓡 2) ∞ M] (a : M) {V : Set M} (hV : V ∈ 𝓝 a) :
    ∃ (i : ℝ × ℝ → M) (r : M → ℝ × ℝ), ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ i ∧
      (∀ q, MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℝ × ℝ) r (i q)) ∧ Function.LeftInverse r i ∧
        i (1 / 2, 0) = a ∧ ∀ q, i q ∈ V := by
  have hT : (extChartAt (𝓡 2) a).target ∩ (extChartAt (𝓡 2) a).symm ⁻¹' V ∈
      𝓝 (extChartAt (𝓡 2) a a) := by
    refine Filter.inter_mem ((isOpen_extChartAt_target a).mem_nhds (mem_extChartAt_target a)) ?_
    exact (continuousAt_extChartAt_symm a).preimage_mem_nhds (by rwa [extChartAt_to_inv])
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 hT
  set B := OpenPartialHomeomorph.univBall (extChartAt (𝓡 2) a a) ε with hB
  have hBm : ∀ z, B z ∈ Metric.ball (extChartAt (𝓡 2) a a) ε := fun z => by
    have h := B.map_source (x := z) (by simp [hB])
    rwa [hB, OpenPartialHomeomorph.univBall_target _ hε] at h
  let e : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := fun q => !₂[q.1 - 1 / 2, q.2]
  let e' : EuclideanSpace ℝ (Fin 2) → ℝ × ℝ := fun z => (z 0 + 1 / 2, z 1)
  have he : ContDiff ℝ ∞ e := by
    refine contDiff_euclidean.2 fun i => ?_
    fin_cases i <;> simp [e] <;> fun_prop
  have he' : ContDiff ℝ ∞ e' := by fun_prop
  have hr : ∀ q, (extChartAt (𝓡 2) a) ((extChartAt (𝓡 2) a).symm (B (e q))) = B (e q) := fun q =>
    (extChartAt (𝓡 2) a).right_inv (hb (hBm _)).1
  refine ⟨fun q => (extChartAt (𝓡 2) a).symm (B (e q)),
    fun m => e' (B.symm (extChartAt (𝓡 2) a m)), ?_, fun q => ?_, fun q => ?_, ?_, fun q => ?_⟩
  · have h : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ ((extChartAt (𝓡 2) a).symm ∘ (B ∘ e)) univ :=
      (contMDiffOn_extChartAt_symm a).comp
        (OpenPartialHomeomorph.contDiff_univBall.comp he).contMDiff.contMDiffOn
        fun q _ => (hb (hBm (e q))).1
    exact contMDiffOn_univ.1 h
  · have h₁ : ContMDiffAt (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ (extChartAt (𝓡 2) a)
        ((extChartAt (𝓡 2) a).symm (B (e q))) :=
      contMDiffAt_extChartAt' (by
        simpa using (extChartAt (𝓡 2) a).map_target (hb (hBm (e q))).1)
    have h₂ : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, ℝ × ℝ) ∞ (e' ∘ B.symm)
        (extChartAt (𝓡 2) a ((extChartAt (𝓡 2) a).symm (B (e q)))) := by
      rw [hr]
      exact (he'.comp_contDiffOn OpenPartialHomeomorph.contDiffOn_univBall_symm).contDiffAt
        (Metric.isOpen_ball.mem_nhds (hBm _)) |>.contMDiffAt
    exact (h₂.comp _ h₁).mdifferentiableAt (by simp)
  · change e' (B.symm _) = q
    rw [hr, B.left_inv (by simp [hB])]
    simp [e, e']
  · have h0 : e (1 / 2, 0) = 0 := by ext i; fin_cases i <;> simp [e]
    change (extChartAt (𝓡 2) a).symm (B (e (1 / 2, 0))) = a
    rw [h0, hB, OpenPartialHomeomorph.univBall_apply_zero, extChartAt_to_inv]
  · exact (hb (hBm _)).2

/-- Over every point of a surface a box is embedded into the cylinder that runs from the bottom to
the top, as the product of a square in the surface with the interval. -/
theorem exists_straight_column {X : Type*} [TopologicalSpace X] {x : X}
    (M : HQFT.XManifold.{0} X x 2) (a : M.M) {V : Set M.M} (hV : V ∈ 𝓝 a) :
    ∃ i : ℝ × ℝ → M.M, Continuous i ∧ Function.Injective i ∧ i (1 / 2, 0) = a ∧ (∀ q, i q ∈ V) ∧
      IsThick M.cylinderCobordism.toCobordism univ fun p =>
        M.slice (projIcc 0 1 zero_le_one p.2.1) (i (p.1, p.2.2)) := by
  obtain ⟨i, r, hi, hr, hri, hia, hiV⟩ := exists_plane a hV
  let D := Manifold.ProdOverHalfSpace.diffeomorph 2 (Icc (0 : ℝ) 1 × M.M) ∞
  let f : ℝ × ℝ × ℝ → M.cylinderCobordism.W := fun p =>
    M.slice (projIcc 0 1 zero_le_one p.2.1) (i (p.1, p.2.2))
  let g : M.cylinderCobordism.W → ℝ × ℝ × ℝ := fun w =>
    ((r (D.symm w).2).1, (D.symm w).1, (r (D.symm w).2).2)
  have hw : ∀ p ∈ within univ, p.2.1 ∈ Icc (0 : ℝ) 1 := fun p hp => ⟨hp.1 trivial, hp.2 trivial⟩
  have hD : ∀ t m, D.symm (M.slice t m) = (t, m) := fun t m => D.symm_apply_apply (t, m)
  have hf : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ f (within univ) := by
    refine D.contMDiff.comp_contMDiffOn (ContMDiffOn.prodMk
      (contMDiffOn_projIcc.comp (t := Icc (0 : ℝ) 1) ?_ hw) ?_)
    · exact (by fun_prop : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => p.2.1).contMDiff.contMDiffOn
    · exact (hi.comp (by fun_prop : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ =>
        (p.1, p.2.2)).contMDiff).contMDiffOn
  have hg : ∀ p ∈ within univ, MDifferentiableAt (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) g (f p) := by
    intro p hp
    have h₀ : MDifferentiableAt (𝓡∂ (2 + 1)) ((𝓡∂ 1).prod (𝓡 2)) D.symm (f p) :=
      D.symm.contMDiff.mdifferentiableAt (by simp)
    have hfp : (D.symm (f p)).2 = i (p.1, p.2.2) := by simp only [f, hD]
    have h₁ : MDifferentiableAt (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ) (fun w => ((D.symm w).1 : ℝ)) (f p) :=
      (contMDiff_subtypeVal_Icc (n := ∞).mdifferentiableAt (by simp)).comp (f p)
        (mdifferentiableAt_fst.comp (f p) h₀)
    have h₂ : MDifferentiableAt (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ) (fun w => r (D.symm w).2) (f p) :=
      MDifferentiableAt.comp (f p) (by rw [hfp]; exact hr _) (mdifferentiableAt_snd.comp (f p) h₀)
    have h₃ : MDifferentiableAt (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ) (fun w => (r (D.symm w).2).1) (f p) :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).mdifferentiableAt.comp (f p) h₂
    have h₄ : MDifferentiableAt (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ) (fun w => (r (D.symm w).2).2) (f p) :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).mdifferentiableAt.comp (f p) h₂
    exact h₃.prodMk_space (h₁.prodMk_space h₄)
  have hgf : LeftInvOn g f (within univ) := by
    intro p hp
    simp only [g, f, hD, hri _, projIcc_of_mem _ (hw p hp)]
  have hb : ∀ p ∈ within univ, f p ∈ (𝓡∂ (2 + 1)).boundary M.cylinderCobordism.W ↔
      ∃ e ∈ univ, p.2.1 = level e := by
    intro p hp
    have h : ∀ t m, f p = M.slice t m → p.2.1 = t := fun t m h => by
      have h := congrArg (fun w => ((D.symm w).1 : ℝ)) h
      simpa only [f, hD, projIcc_of_mem _ (hw p hp)] using h
    have h' : ∀ t : Icc (0 : ℝ) 1, p.2.1 = t → f p = M.slice t (i (p.1, p.2.2)) := fun t ht =>
      congrArg (fun t => M.slice t (i (p.1, p.2.2))) (by rw [ht, projIcc_val])
    rw [← M.cylinderCobordism.range_union]
    constructor
    · rintro (⟨m, hm⟩ | ⟨m, hm⟩)
      · exact ⟨false, trivial, h _ m hm.symm⟩
      · exact ⟨true, trivial, h _ m hm.symm⟩
    · rintro ⟨_ | _, -, he⟩
      · exact .inl ⟨_, (h' ⊥ he).symm⟩
      · exact .inr ⟨_, (h' ⊤ he).symm⟩
  rcases isThick_or_mirror (W := M.cylinderCobordism.toCobordism) hf hg hgf hb with h | h
  · exact ⟨i, hi.continuous, hri.injective, hia, hiV, h⟩
  · have hm : Function.Injective fun q : ℝ × ℝ => (1 - q.1, q.2) := fun q q' h =>
      Prod.ext (sub_right_injective (Prod.ext_iff.1 h).1) (Prod.ext_iff.1 h).2
    have := hi.continuous
    exact ⟨fun q => i (1 - q.1, q.2), by fun_prop, hri.injective.comp hm, by
      norm_num [hia], fun q => hiV _, h⟩

/-- Over every point of a surface a box is embedded into the cylinder that runs from the bottom to
the top. -/
theorem exists_column {X : Type*} [TopologicalSpace X] {x : X} (M : HQFT.XManifold.{0} X x 2)
    (a : M.M) {V : Set M.M} (hV : V ∈ 𝓝 a) :
    ∃ f : ℝ × ℝ × ℝ → M.cylinderCobordism.W, IsThick M.cylinderCobordism.toCobordism univ f ∧
      (∀ t, f (1 / 2, t, 0) = M.slice (projIcc 0 1 zero_le_one t) a) ∧
      ∀ p, ∃ m ∈ V, f p = M.slice (projIcc 0 1 zero_le_one p.2.1) m := by
  obtain ⟨i, -, -, hia, hiV, h⟩ := exists_straight_column M a hV
  exact ⟨_, h, fun t => congrArg (M.slice _) hia, fun p => ⟨_, hiV _, rfl⟩⟩

/-- The ends of the segment over a point that is no base point are no base points. -/
theorem slice_notMem_boundaryPoints {X : Type*} [TopologicalSpace X] {x : X}
    (M : HQFT.XManifold.{0} X x 2) {a : M.M} (ha : a ∉ M.basepoints) (t : Icc (0 : ℝ) 1) :
    M.slice t a ∉ boundaryPoints M.cylinderCobordism.toCobordism := by
  have h : ∀ t' m, M.slice t' m = M.slice t a → m = a := fun t' m h =>
    (Prod.ext_iff.1 (congrArg Manifold.ProdOverHalfSpace.toProd h)).2
  rintro (⟨m, hm, h'⟩ | ⟨m, hm, h'⟩)
  · exact ha (h ⊥ m h' ▸ hm)
  · exact ha (h ⊤ m h' ▸ hm)

theorem IsThick.injOn_box (h : IsThick W F f) : InjOn f box := by
  obtain ⟨U, -, hU, -, hi, -⟩ := h
  refine hi.mono ?_
  exact fun p hp => ⟨hU hp, fun _ => hp.2.1.1, fun _ => hp.2.1.2⟩

/-- The graph with one arc, from the boundary to the boundary. -/
def column (hf : IsThick W univ f) (h : ∀ e, f (1 / 2, level e, 0) ∉ boundaryPoints W) :
    RibbonGraph W where
  arcs := 1
  coupons := 0
  legs c := c.elim0
  arc _ := f
  coupon c := c.elim0
  isThick_arc _ := by
    rwa [show {e | ∀ c : Fin 0, _} = (univ : Set Bool) from eq_univ_of_forall fun _ c => c.elim0]
  isThick_coupon c := c.elim0
  arc_eq_coupon c := c.elim0
  coupon_disjoint c := c.elim0
  arc_disjoint r r' h := absurd (Subsingleton.elim r r') h
  arc_coupon _ c := c.elim0
  end_notMem _ e _ := h e

/-- The box of an arc that joins the end `top` of a column to a coupon in its middle, attached by
its end `e`. -/
def beadPart (e top : Bool) : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ :=
  if e = top then subBox (2 / 3) (-1 / 3) (3 / 7 + 4 / 7 * level top) (-3 / 7)
  else subBox (1 / 3) (1 / 3) (4 / 7 * level top) (3 / 7)

theorem beadPart_mem (e top : Bool) {p : ℝ × ℝ × ℝ} (hp : p ∈ box) :
    beadPart e top p ∈ Icc (1 / 3 : ℝ) (2 / 3) ×ˢ
      Icc (4 / 7 * level top) (3 / 7 + 4 / 7 * level top) ×ˢ Icc (-1 : ℝ) 1 := by
  obtain ⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩, h₅⟩ := hp
  unfold beadPart
  split_ifs <;> refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, h₅⟩ <;> simp only [subBox] <;> linarith

theorem mapsTo_beadPart (e top : Bool) : MapsTo (beadPart e top) box box := by
  intro p hp
  obtain ⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩, h₅⟩ := beadPart_mem e top hp
  refine ⟨⟨by linarith, by linarith⟩, ⟨?_, ?_⟩, h₅⟩ <;> cases top <;> simp only [level] at * <;>
    norm_num at * <;> linarith

theorem level_false : level false = 0 := rfl

theorem level_true : level true = 1 := rfl

theorem isOpen_tall : IsOpen {p : ℝ × ℝ × ℝ | |p.2.1| < 5 / 4} :=
  isOpen_lt (by fun_prop) continuous_const

theorem box_subset_tall : box ⊆ {p : ℝ × ℝ × ℝ | |p.2.1| < 5 / 4} := fun p hp =>
  (abs_le.2 ⟨by linarith [hp.2.1.1], hp.2.1.2⟩ : |p.2.1| ≤ 1).trans_lt (by norm_num)

theorem isThick_beadPart (hf : IsThick W univ f) (e top : Bool) :
    IsThick W {!e} (f ∘ beadPart e top) := by
  have hm := mapsTo_beadPart e top
  cases e <;> cases top <;>
    simp only [beadPart, level_false, level_true, if_true, Bool.false_eq_true, if_false,
      reduceCtorEq] at hm ⊢ <;>
    refine hf.comp_subBox (by norm_num) hm isOpen_tall box_subset_tall ?_ <;>
    rintro p ⟨hp, hp₀, hp₁⟩ <;> obtain ⟨hp₂, hp₃⟩ := abs_lt.1 (mem_ofPred.1 hp) <;>
    simp only [Bool.not_false, Bool.not_true, mem_singleton_iff, reduceCtorEq, false_imp_iff,
      true_imp_iff] at hp₀ hp₁ <;>
    refine ⟨⟨fun _ => by simp only [subBox]; linarith, fun _ => by simp only [subBox]; linarith⟩,
      ?_⟩ <;>
    simp only [mem_univ, true_and, Bool.exists_bool, mem_singleton_iff, exists_eq_left,
      Bool.not_false, Bool.not_true, level_false, level_true] <;>
    refine ⟨fun h => by rcases h with h | h <;> linarith, fun h => ?_⟩
  · exact .inl (by linarith)
  · exact .inr (by linarith)
  · exact .inl (by linarith)
  · exact .inr (by linarith)

theorem mapsTo_middle : MapsTo (subBox 0 1 (3 / 7) (1 / 7)) box box := by
  rintro p ⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩, h₅⟩
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, h₅⟩ <;> simp only [subBox] <;> linarith

/-- The middle of a column as a coupon, a seventh as long. -/
theorem isThick_middle (hf : IsThick W univ f) : IsThick W ∅ (f ∘ subBox 0 1 (3 / 7) (1 / 7)) := by
  refine hf.comp_subBox (by norm_num) mapsTo_middle isOpen_tall box_subset_tall ?_
  rintro p ⟨hp, -⟩
  obtain ⟨hp₁, hp₂⟩ := abs_lt.1 (mem_ofPred.1 hp)
  simp only [within, subBox, level_false, level_true, mem_univ, true_and, true_imp_iff, mem_ofPred,
    Bool.exists_bool, mem_empty_iff_false, false_and, exists_false, iff_false, not_or]
  exact ⟨⟨by linarith, by linarith⟩, fun h => by linarith, fun h => by linarith⟩

/-- The graph with a coupon in the middle of a column and an arc on each side of it, the one on the
base `top` being attached by its end `o top`. -/
def bead (hf : IsThick W univ f) (h : ∀ e, f (1 / 2, level e, 0) ∉ boundaryPoints W)
    (o : Bool → Bool) : RibbonGraph W where
  arcs := 2
  coupons := 1
  legs _ top := [(if top then 1 else 0, o top)]
  arc r := f ∘ beadPart (o (r = 1)) (r = 1)
  coupon _ := f ∘ subBox 0 1 (3 / 7) (1 / 7)
  isThick_arc r := by
    convert isThick_beadPart hf (o (r = 1)) (r = 1) using 1
    ext e
    fin_cases r <;> cases e <;> cases o false <;> cases o true <;> simp
  isThick_coupon _ := isThick_middle hf
  arc_eq_coupon c top i := by
    obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) i 0
    refine ⟨1, one_pos, fun s _ z _ t _ => congrArg f ?_⟩
    cases top <;> cases h : o false <;> cases h' : o true <;>
      simp [h, h', beadPart, joint, portPlace, subBox, level_false, level_true] <;>
      constructor <;> ring
  coupon_disjoint c c' h := absurd (Subsingleton.elim c c') h
  arc_disjoint r r' h := by
    refine disjoint_left.2 ?_
    rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, h'⟩
    have hpq := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1)
      (hf.injOn_box (mapsTo_beadPart _ _ hq) (mapsTo_beadPart _ _ hp) h')
    have h₁ := (beadPart_mem (o (r = 1)) (r = 1) hp).2.1
    have h₂ := (beadPart_mem (o (r' = 1)) (r' = 1) hq).2.1
    fin_cases r <;> fin_cases r' <;> simp [level_false, level_true] at h h₁ h₂ hpq <;> linarith
  arc_coupon r c p hp q hq h := by
    have hpq := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1)
      (hf.injOn_box (mapsTo_beadPart _ _ hp) (mapsTo_middle hq) h)
    refine ⟨o (r = 1), r = 1, ?_, ?_⟩
    · fin_cases r <;> simp
    · have h₀ := hp.2.1.1
      have h₁ := hp.2.1.2
      have h₂ := hq.2.1.1
      have h₃ := hq.2.1.2
      fin_cases r <;> cases h : o false <;> cases h' : o true <;>
        simp [h, h', beadPart, subBox, level_false, level_true] at hpq ⊢ <;> linarith
  end_notMem r e he := by
    have he' : e = !o (r = 1) := by
      have h₁ := he 0 (r = 1)
      fin_cases r <;> simpa [Bool.eq_not] using h₁
    subst he'
    have h₁ := h (r = 1)
    fin_cases r <;> cases h : o false <;> cases h' : o true <;>
      simp [h, h', beadPart, subBox, level_false, level_true] at h₁ ⊢ <;> norm_num at h₁ ⊢ <;>
      exact h₁

end FurtherTheory.GraphHQFT
