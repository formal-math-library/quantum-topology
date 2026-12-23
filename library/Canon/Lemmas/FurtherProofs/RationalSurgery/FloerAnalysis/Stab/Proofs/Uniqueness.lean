/-
Stabilisations at two points of one region give diffeomorphic diagrams.
-/
import Canon.Lemmas.FloerAnalysis.Stab.CrossChart
import Canon.Lemmas.FloerAnalysis.Stab.ModelStabilisation
import Canon.Lemmas.FloerAnalysis.Stab.PuncturedImplant
import Canon.Lemmas.FloerAnalysis.Stab.RegionCharts
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.Stab.Proofs.PuncturedGerm

/-!
# Uniqueness of stabilisations

Two stabilisations of a diagram at one point are diffeomorphic.  Near the two pairs of new circles
a diffeomorphism is given by the charts of the crosses.  Read in the old surface it is a germ at
the point of the connected sum, which extends to a diffeomorphism of the punctured surface that
moves nothing outside the region of the point; the two pieces fit.  As a point may be moved inside
its region, stabilisations at two points of one region are diffeomorphic.

## Main results

* `FloerAnalysis.Stab.eventually_mem_of_compl_target`: near the point, the values are near what
  the target omits.
* `FloerAnalysis.PointedDiagram.IsStabilisationMap.exists_diffeomorph`: the diffeomorphism.
* `FloerAnalysis.PointedDiagram.IsStabilisationAt.areDiffeomorphic`: the theorem at one point.
* `FloerAnalysis.PointedDiagram.IsStabilisationAt.areDiffeomorphic_of_mem`: the theorem in one
  region.
-/

open Set Filter Function Topology Complex HeegaardFloer HeegaardFloer.CurveFamily
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis

open _root_.FloerAnalysis
open FurtherProofs.RationalSurgery

namespace Stab

/-- Near the point that a homeomorphism onto part of a compact space omits, its values are in any
given open set about what the target omits. -/
theorem eventually_mem_of_compl_target {X Y : Type*} [TopologicalSpace X] [T2Space X]
    [TopologicalSpace Y] [CompactSpace Y] (f : OpenPartialHomeomorph X Y) {p : X}
    (hsrc : f.source = {p}ᶜ) {U : Set Y} (hU : IsOpen U) (hUt : f.targetᶜ ⊆ U) :
    ∀ᶠ x in 𝓝[≠] p, f x ∈ U := by
  have hKt : Uᶜ ⊆ f.target := fun y hy => by_contra fun h => hy (hUt h)
  have hK : IsCompact (f.symm '' Uᶜ) :=
    hU.isClosed_compl.isCompact.image_of_continuousOn (f.continuousOn_symm.mono hKt)
  have hp : p ∉ f.symm '' Uᶜ := by
    rintro ⟨y, hy, he⟩
    have h := f.map_target (hKt hy)
    rw [he, hsrc] at h
    exact h rfl
  filter_upwards [mem_nhdsWithin_of_mem_nhds (hK.isClosed.isOpen_compl.mem_nhds hp),
    self_mem_nhdsWithin] with x hx hxp
  by_contra h
  exact hx ⟨f x, h, f.left_inv (hsrc ▸ hxp)⟩

/-- An open neighbourhood of the omitted point gives an open set about what the target omits,
whose points of the target come from the neighbourhood. -/
theorem exists_isOpen_compl_target {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [T2Space Y] (f : OpenPartialHomeomorph X Y) {p : X}
    (hsrc : f.source = {p}ᶜ) {N : Set X} (hN : IsOpen N) (hpN : p ∈ N) :
    ∃ U : Set Y, IsOpen U ∧ f.targetᶜ ⊆ U ∧ ∀ y ∈ U ∩ f.target, f.symm y ∈ N := by
  have hsub : Nᶜ ⊆ f.source := fun x hx => hsrc ▸ fun h => hx (h ▸ hpN)
  refine ⟨(f '' Nᶜ)ᶜ, (hN.isClosed_compl.isCompact.image_of_continuousOn
    (f.continuousOn.mono hsub)).isClosed.isOpen_compl, ?_, fun y hy => ?_⟩
  · rintro y hy ⟨x, hx, rfl⟩
    exact hy (f.map_source (hsub hx))
  · by_contra h
    exact hy.1 ⟨f.symm y, h, f.right_inv hy.2⟩

/-- A partial diffeomorphism between surfaces that preserves orientation has orientation
preserving inverse. -/
theorem det_mfderiv_symm_pos {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [RiemannSurface X] [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y]
    (f : OpenPartialHomeomorph X Y) (hf : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f f.source)
    (hf' : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f.symm f.target)
    (hor : IsOrientationPreservingOn f f.source) {y : Y} (hy : y ∈ f.target) :
    0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f.symm y : ℂ →L[ℝ] ℂ).det := by
  have hx := f.map_target hy
  have h := det_mfderiv_pos_of_leftInverse (g := f.symm) (f := f) (x := f.symm y)
    (by rw [f.right_inv hy]
        exact (hf'.contMDiffAt (f.open_target.mem_nhds hy)).mdifferentiableAt (by simp))
    ((hf.contMDiffAt (f.open_source.mem_nhds hx)).mdifferentiableAt (by simp))
    (eventually_of_mem (f.open_source.mem_nhds hx) fun x hx => f.left_inv hx) (hor _ hx)
  rwa [f.right_inv hy] at h

end Stab

namespace PointedDiagram

open _root_.FloerAnalysis.PointedDiagram

variable (D : PointedDiagram)

/-- One circle of the lower family is a curve family with smooth parametrisation. -/
theorem isCurveFamily_lower_single (i : Fin D.d) :
    IsCurveFamily (fun _ : Fin 1 => D.lower i) ∧
      ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => D.lower i (Circle.exp θ) := by
  have := SmoothEmbedding.isManifold_real D.Surface
  exact ⟨⟨fun _ => D.isCurveFamily_lower.injective i,
    fun j k h => absurd (Subsingleton.elim j k) h,
    fun _ => D.isCurveFamily_lower.contMDiff i,
    fun _ => D.isCurveFamily_lower.velocity_ne_zero i⟩,
    (D.lower_isSmoothEmbedding i).contMDiff.comp contMDiff_circleExp⟩

/-- One circle of the upper family is a curve family with smooth parametrisation. -/
theorem isCurveFamily_upper_single (i : Fin D.d) :
    IsCurveFamily (fun _ : Fin 1 => D.upper i) ∧
      ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => D.upper i (Circle.exp θ) := by
  have := SmoothEmbedding.isManifold_real D.Surface
  exact ⟨⟨fun _ => D.isCurveFamily_upper.injective i,
    fun j k h => absurd (Subsingleton.elim j k) h,
    fun _ => D.isCurveFamily_upper.contMDiff i,
    fun _ => D.isCurveFamily_upper.velocity_ne_zero i⟩,
    (D.upper_isSmoothEmbedding i).contMDiff.comp contMDiff_circleExp⟩

/-- The circles, the basepoints and a closed set of further points form a closed set. -/
theorem isClosed_union_points {z : Set D.Surface} (hz : IsClosed z) :
    IsClosed ((⋃ i, range (D.lower i)) ∪ (⋃ j, range (D.upper j)) ∪ range D.w ∪ z) :=
  (((isClosed_iUnion_of_finite fun i => (D.isClosed_circles i).1).union
    (isClosed_iUnion_of_finite fun i => (D.isClosed_circles i).2)).union
      (finite_range D.w).isClosed).union hz

variable {D} {z : Set D.Surface} {D₁ D₂ : PointedDiagram} {z₁ : Set D₁.Surface}
  {z₂ : Set D₂.Surface} {p q : D.Surface}

/-- **Two maps forming a connected sum at one point differ by a diffeomorphism.**  It moves
nothing on the circles, the basepoints and a closed set off the point. -/
theorem IsStabilisationMap.exists_diffeomorph (hz : IsClosed z) (hpz : p ∉ z)
    {f₁ : OpenPartialHomeomorph D.Surface D₁.Surface}
    {f₂ : OpenPartialHomeomorph D.Surface D₂.Surface}
    (h₁ : IsStabilisationMap D D₁ p f₁) (h₂ : IsStabilisationMap D D₂ p f₂) :
    ∃ Φ : D₁.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D₂.Surface, IsOrientationPreservingOn Φ univ ∧
      range (fun i => range (Φ ∘ D₁.lower i)) = range (range ∘ D₂.lower) ∧
      range (fun i => range (Φ ∘ D₁.upper i)) = range (range ∘ D₂.upper) ∧
      ∀ x ∈ (⋃ i, range (D.lower i)) ∪ (⋃ j, range (D.upper j)) ∪ range D.w ∪ z,
        Φ (f₁ x) = f₂ x := by
  classical
  obtain ⟨a₁, b₁, c₁, hp', hc₁, hsrc₁, htgt₁, hf₁, hf₁', hor₁, hl₁, hu₁⟩ := h₁
  obtain ⟨a₂, b₂, c₂, -, hc₂, hsrc₂, htgt₂, hf₂, hf₂', hor₂, hl₂, hu₂⟩ := h₂
  have hp : p ∉ (⋃ i, range (D.lower i)) ∪ (⋃ j, range (D.upper j)) ∪ range D.w ∪ z :=
    fun h => h.elim hp' hpz
  set O : Set D.Surface :=
    ((⋃ i, range (D.lower i)) ∪ (⋃ j, range (D.upper j)) ∪ range D.w ∪ z)ᶜ
  have hO : IsOpen O := (D.isClosed_union_points hz).isOpen_compl
  -- the diffeomorphism near the new circles
  obtain ⟨⟨sa, hsa⟩, tb, htb⟩ : c₁ ∈ range (D₁.lower a₁) ∧ c₁ ∈ range (D₁.upper b₁) :=
    hc₁.ge rfl
  obtain ⟨⟨sa', hsa'⟩, tb', htb'⟩ : c₂ ∈ range (D₂.lower a₂) ∧ c₂ ∈ range (D₂.upper b₂) :=
    hc₂.ge rfl
  obtain ⟨E, hEs, hE, hE', hEd, hEa, hEb⟩ := Stab.exists_crossGerm
    (D₁.isCurveFamily_lower_single a₁).1 (D₁.isCurveFamily_upper_single b₁).1
    (D₁.isCurveFamily_lower_single a₁).2 (D₁.isCurveFamily_upper_single b₁).2
    (hsa.trans htb.symm) (hsa ▸ hc₁) (D₁.transverse _ _ _ _ (hsa.trans htb.symm))
    (D₂.isCurveFamily_lower_single a₂).1 (D₂.isCurveFamily_upper_single b₂).1
    (D₂.isCurveFamily_lower_single a₂).2 (D₂.isCurveFamily_upper_single b₂).2
    (hsa'.trans htb'.symm) (hsa' ▸ hc₂) (D₂.transverse _ _ _ _ (hsa'.trans htb'.symm))
  set A₁ : Set D₁.Surface := range (D₁.lower a₁) ∪ range (D₁.upper b₁) with hA₁
  set A₂ : Set D₂.Surface := range (D₂.lower a₂) ∪ range (D₂.upper b₂) with hA₂
  have hEA : E '' A₁ = A₂ := by rw [hA₁, hA₂, image_union, hEa, hEb]
  -- read in the old surface it is a germ at the point
  set h : D.Surface → D.Surface := fun x => f₂.symm (E (f₁ x)) with hh
  have hgood : ∀ x, x ≠ p → f₁ x ∈ E.source →
      E (f₁ x) ∈ f₂.target ∧ h x ≠ p := by
    intro x hxp hxE
    have hmem : E (f₁ x) ∈ f₂.target := by
      rw [htgt₂, mem_compl_iff, ← hEA]
      rintro ⟨y, hy, he⟩
      obtain rfl := E.injOn (hEs hy) hxE he
      exact (htgt₁ ▸ f₁.map_source (hsrc₁ ▸ hxp) : f₁ x ∈ A₁ᶜ) hy
    exact ⟨hmem, fun e => (hsrc₂ ▸ f₂.map_target hmem : h x ∈ ({p}ᶜ : Set _)) e⟩
  have hnear : ∀ᶠ x in 𝓝[≠] p, f₁ x ∈ E.source :=
    Stab.eventually_mem_of_compl_target f₁ hsrc₁ E.open_source
      (by rw [htgt₁, compl_compl]; exact hEs)
  have hlim : Tendsto h (𝓝[≠] p) (𝓝 p) := by
    refine tendsto_nhds.2 fun V hV hpV => ?_
    obtain ⟨U₂, hU₂, hA₂U, hU₂V⟩ := Stab.exists_isOpen_compl_target f₂ hsrc₂ hV hpV
    have hev := Stab.eventually_mem_of_compl_target f₁ hsrc₁
      (E.isOpen_inter_preimage hU₂) (fun y hy => ?_)
    · filter_upwards [hev, self_mem_nhdsWithin] with x hx hxp
      exact hU₂V _ ⟨hx.2, (hgood x hxp hx.1).1⟩
    · rw [htgt₁, compl_compl] at hy
      refine ⟨hEs hy, hA₂U ?_⟩
      rw [htgt₂, compl_compl]
      exact hEA.le (mem_image_of_mem E hy)
  -- a plane about the point inside its region
  obtain ⟨e, hes, he0, heO, he, he', hed, hed'⟩ :=
    Stab.exists_planeParametrisation (hO.mem_nhds hp)
  have hl : ∀ w, e.symm (e w) = w := fun w => e.left_inv (hes ▸ mem_univ w)
  have het : ∀ w, e w ∈ e.target := fun w => e.map_source (hes ▸ mem_univ w)
  have hep : ∀ w, w ≠ 0 → e w ≠ p := fun w hw h0 =>
    hw (by simpa [hl] using congrArg e.symm (h0.trans he0.symm))
  have hpt : p ∈ e.target := he0 ▸ het 0
  obtain ⟨M, hMp, hM, hMgood⟩ : ∃ M : Set D.Surface, p ∈ M ∧ IsOpen M ∧
      ∀ x ∈ M, x ≠ p → f₁ x ∈ E.source ∧ h x ∈ e.target := by
    obtain ⟨M, hM, hMo, hpM⟩ := eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1
      (hnear.and (hlim.eventually (e.open_target.mem_nhds hpt))))
    exact ⟨M, hpM, hMo, hM⟩
  set g : ℂ → ℂ := fun w => e.symm (h (e w)) with hg
  set W : Set ℂ := e ⁻¹' M with hW
  have hWo : IsOpen W := hM.preimage he.continuous
  have h0W : (0 : ℂ) ∈ W := show e 0 ∈ M from he0 ▸ hMp
  have hgd : ∀ w ∈ W, w ≠ 0 →
      ContDiffAt ℝ ∞ g w ∧ 0 < (fderiv ℝ g w).det ∧ g w ≠ 0 ∧ e (g w) = h (e w) := by
    intro w hw hw0
    obtain ⟨hxE, hxt⟩ := hMgood _ hw (hep w hw0)
    obtain ⟨hEt, hhp⟩ := hgood _ (hep w hw0) hxE
    have hxs : e w ∈ f₁.source := hsrc₁ ▸ hep w hw0
    have d1 := he.contMDiffAt (x := w)
    have d2 := hf₁.contMDiffAt (f₁.open_source.mem_nhds hxs)
    have d3 := hE.contMDiffAt (E.open_source.mem_nhds hxE)
    have d4 := hf₂'.contMDiffAt (f₂.open_target.mem_nhds hEt)
    have d5 := he'.contMDiffAt (e.open_target.mem_nhds hxt)
    have c3 := (d2.comp w d1)
    have c4 := (d3.comp w c3)
    have c5 := (d4.comp w c4)
    refine ⟨contMDiffAt_iff_contDiffAt.1 (d5.comp w c5), ?_, ?_, ?_⟩
    · have n : (∞ : WithTop ℕ∞) ≠ 0 := by simp
      have m1 := det_mfderiv_comp (g := e.symm) (f := f₂.symm ∘ (E ∘ (f₁ ∘ e))) (x := w)
        (d5.mdifferentiableAt n) (c5.mdifferentiableAt n)
      have m2 := det_mfderiv_comp (g := f₂.symm) (f := E ∘ (f₁ ∘ e)) (x := w)
        (d4.mdifferentiableAt n) (c4.mdifferentiableAt n)
      have m3 := det_mfderiv_comp (g := E) (f := f₁ ∘ e) (x := w)
        (d3.mdifferentiableAt n) (c3.mdifferentiableAt n)
      have m4 := det_mfderiv_comp (g := f₁) (f := e) (x := w)
        (d2.mdifferentiableAt n) (d1.mdifferentiableAt n)
      have key : 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g w : ℂ →L[ℝ] ℂ).det := by
        refine lt_of_lt_of_eq ?_ m1.symm
        refine mul_pos (hed' _ hxt) (lt_of_lt_of_eq ?_ m2.symm)
        refine mul_pos (Stab.det_mfderiv_symm_pos f₂ hf₂ hf₂' hor₂ hEt)
          (lt_of_lt_of_eq ?_ m3.symm)
        exact mul_pos (hEd _ hxE) (lt_of_lt_of_eq (mul_pos (hor₁ _ hxs) (hed w)) m4.symm)
      rwa [mfderiv_eq_fderiv] at key
    · intro h0
      refine hhp ?_
      rw [← e.right_inv hxt, show e.symm (h (e w)) = 0 from h0, he0]
    · exact e.right_inv hxt
  have hginj : InjOn g (W \ {0}) := by
    intro u hu v hv huv
    obtain ⟨hu1, hu2⟩ := hMgood _ hu.1 (hep u hu.2)
    obtain ⟨hv1, hv2⟩ := hMgood _ hv.1 (hep v hv.2)
    have e1 : h (e u) = h (e v) := e.symm.injOn hu2 hv2 huv
    have e2 := f₂.symm.injOn (hgood _ (hep u hu.2) hu1).1 (hgood _ (hep v hv.2) hv1).1 e1
    have e3 := f₁.injOn (hsrc₁ ▸ hep u hu.2) (hsrc₁ ▸ hep v hv.2) (E.injOn hu1 hv1 e2)
    simpa [hl] using congrArg e.symm e3
  have hglim : Tendsto g (𝓝[≠] 0) (𝓝 0) := by
    have h1 : Tendsto e (𝓝[≠] 0) (𝓝[≠] p) := tendsto_nhdsWithin_iff.2
      ⟨(he.continuous.tendsto' 0 p he0).mono_left nhdsWithin_le_nhds,
        eventually_mem_nhdsWithin.mono fun w hw => hep w hw⟩
    have h2 := (e.continuousAt_symm hpt).tendsto
    rw [show e.symm p = 0 by rw [← he0, hl]] at h2
    exact h2.comp (hlim.comp h1)
  obtain ⟨H, hH0, hHg, hHd, hHd', C, hC, hCid⟩ := exists_homeomorph_puncturedGerm
    (hWo.mem_nhds h0W) (fun w hw => (hgd w hw.1 hw.2).1.contDiffWithinAt) hginj
    (fun w hw hw0 => (hgd w (interior_subset hw) hw0).2.1)
    (fun w hw hw0 => (hgd w hw hw0).2.2.1) hglim
  obtain ⟨T, hTs, hTt, hT, hT', hTd, hTe, hTid⟩ :=
    Stab.exists_puncturedImplant e hes he he' hed hed' H hH0 hHd hHd' hC hCid
  rw [he0] at hTs hTt
  obtain ⟨N, hpN, hN, hNeq⟩ : ∃ N : Set D.Surface, p ∈ N ∧ IsOpen N ∧
      ∀ x ∈ N, x ≠ p → T x = h x ∧ f₁ x ∈ E.source := by
    obtain ⟨V, hV, hVo, h0V⟩ := eventually_nhds_iff.1
      (eventually_nhdsWithin_iff.1 (hHg.and (eventually_mem_nhdsWithin.and
        (mem_nhdsWithin_of_mem_nhds (hWo.mem_nhds h0W)))))
    refine ⟨e '' V, he0 ▸ mem_image_of_mem e h0V,
      e.isOpen_image_of_subset_source hVo (hes ▸ subset_univ V), ?_⟩
    rintro _ ⟨w, hw, rfl⟩ hwp
    have hw0 : w ≠ 0 := fun e' => hwp (e' ▸ he0)
    obtain ⟨hHw, -, hwW⟩ := hV w hw hw0
    refine ⟨?_, (hMgood _ hwW hwp).1⟩
    rw [hTe, hHw, (hgd w hwW hw0).2.2.2]
  -- glue the two pieces
  obtain ⟨U, hU, hAU, hUN⟩ := Stab.exists_isOpen_compl_target f₁ hsrc₁ hN hpN
  set inner := E.restrOpen U hU with hinner
  set outer := f₁.symm ≫ₕ (T ≫ₕ f₂) with houter
  have hos : outer.source = f₁.target := by
    ext y
    refine ⟨fun hy => hy.1, fun hy => ⟨hy, ?_⟩⟩
    have h1 : f₁.symm y ∈ T.source := by rw [hTs, ← hsrc₁]; exact f₁.map_target hy
    refine ⟨h1, ?_⟩
    show T (f₁.symm y) ∈ f₂.source
    rw [hsrc₂, ← hTt]
    exact T.map_source h1
  have hot : outer.target = f₂.target := by
    ext y
    refine ⟨fun hy => hy.1.1, fun hy => ?_⟩
    have h1 : f₂.symm y ∈ T.target := by rw [hTt, ← hsrc₂]; exact f₂.map_target hy
    refine ⟨⟨hy, h1⟩, ?_⟩
    show T.symm (f₂.symm y) ∈ f₁.source
    rw [hsrc₁, ← hTs]
    exact T.map_target h1
  have hA₁U : A₁ ⊆ U := fun y hy => hAU (by rw [htgt₁, compl_compl]; exact hy)
  have hagree : EqOn outer inner (outer.source ∩ inner.source) := by
    rintro y ⟨hy, hyE, hyU⟩
    rw [hos] at hy
    have hxp : f₁.symm y ≠ p := by
      have := f₁.map_target hy
      rwa [hsrc₁] at this
    obtain ⟨e1, -⟩ := hNeq _ (hUN y ⟨hyU, hy⟩) hxp
    show f₂ (T (f₁.symm y)) = E y
    rw [e1]
    show f₂ (f₂.symm (E (f₁ (f₁.symm y)))) = E y
    have := (hgood _ hxp (by rw [f₁.right_inv hy]; exact hyE)).1
    rw [f₁.right_inv hy] at this ⊢
    exact f₂.right_inv this
  obtain ⟨F, hFs, hFt, hFo, hFi, hFo', hFi'⟩ := Stab.exists_glue outer inner hagree (by
    rintro x hx y hy hxy
    by_cases hyA : y ∈ A₁
    · have : E y ∈ A₂ := hEA ▸ mem_image_of_mem E hyA
      have hmem : outer x ∈ f₂.target := hot ▸ outer.map_source hx
      rw [hxy, htgt₂] at hmem
      exact absurd this hmem
    · have hyo : y ∈ outer.source := by rw [hos, htgt₁]; exact hyA
      exact outer.injOn hx hyo (hxy.trans (hagree ⟨hyo, hy⟩).symm))
  have hFsu : F.source = univ := by
    rw [hFs, hos, htgt₁]
    refine eq_univ_of_forall fun y => ?_
    by_cases hy : y ∈ A₁
    exacts [Or.inr ⟨hEs hy, hA₁U hy⟩, Or.inl hy]
  have hFtu : F.target = univ := by
    rw [hFt, hot, htgt₂]
    refine eq_univ_of_forall fun y => ?_
    by_cases hy : y ∈ A₂
    · rw [← hEA] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      exact Or.inr (inner.map_source ⟨hEs hx, hA₁U hx⟩)
    · exact Or.inl hy
  have ho : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ outer outer.source :=
    (hf₂.comp (hT.mono inter_subset_left) fun _ hx => hx.2).comp
      (hf₁'.mono inter_subset_left) fun _ hx => hx.2
  have ho' : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ outer.symm outer.target :=
    hf₁.comp ((hT'.comp (hf₂'.mono inter_subset_left) fun _ hx => hx.2).mono inter_subset_left)
      fun _ hx => hx.2
  have hFsm : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ F := contMDiffOn_univ.1 (hFsu ▸ hFs ▸
    (ho.congr hFo).union_of_isOpen ((hE.mono inter_subset_left).congr hFi)
      outer.open_source inner.open_source)
  have hFsm' : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ F.symm := contMDiffOn_univ.1 (hFtu ▸ hFt ▸
    (ho'.congr hFo').union_of_isOpen ((hE'.mono inter_subset_left).congr hFi')
      outer.open_target inner.open_target)
  let Φ : D₁.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D₂.Surface :=
    { toFun := F
      invFun := F.symm
      left_inv := fun x => F.left_inv (hFsu ▸ mem_univ x)
      right_inv := fun y => F.right_inv (hFtu ▸ mem_univ y)
      contMDiff_toFun := hFsm
      contMDiff_invFun := hFsm' }
  -- off the region nothing moves
  have hfix : ∀ x ∉ O, Φ (f₁ x) = f₂ x := by
    intro x hx
    have hxs : x ∈ f₁.source := hsrc₁ ▸ fun h' => hx (h' ▸ hp)
    show F (f₁ x) = f₂ x
    rw [hFo (by rw [hos]; exact f₁.map_source hxs)]
    show f₂ (T (f₁.symm (f₁ x))) = f₂ x
    rw [f₁.left_inv hxs, hTid x fun h' => hx (heO h')]
  have himg : ∀ S ⊆ Oᶜ, Φ '' (f₁ '' S) = f₂ '' S := fun S hS => by
    rw [image_image]
    exact image_congr fun x hx => hfix x (hS hx)
  have hnew : ∀ {B : Set D₁.Surface}, B ⊆ A₁ → Φ '' B = E '' B := fun {B} hB =>
    image_congr fun y hy => hFi ⟨hEs (hB hy), hA₁U (hB hy)⟩
  refine ⟨Φ, fun y _ => ?_, ?_, ?_, fun x hx => hfix x fun h => h hx⟩
  · show 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) F y : ℂ →L[ℝ] ℂ).det
    rcases (hFs ▸ hFsu.symm ▸ mem_univ y : y ∈ outer.source ∪ inner.source) with hy | hy
    · rw [(eventuallyEq_of_mem (outer.open_source.mem_nhds hy) hFo).mfderiv_eq]
      obtain ⟨hy1, hy2, hy3⟩ := hy
      have d1 := (hf₁'.contMDiffAt (f₁.open_target.mem_nhds hy1)).mdifferentiableAt (by simp)
      have d2 := (hT.contMDiffAt (T.open_source.mem_nhds hy2)).mdifferentiableAt (by simp)
      have d3 := (hf₂.contMDiffAt (f₂.open_source.mem_nhds hy3)).mdifferentiableAt (by simp)
      refine lt_of_lt_of_eq (mul_pos (hor₂ _ hy3) (lt_of_lt_of_eq
        (mul_pos (hTd _ hy2) (Stab.det_mfderiv_symm_pos f₁ hf₁ hf₁' hor₁ hy1))
          (det_mfderiv_comp d2 d1).symm))
        (det_mfderiv_comp (g := f₂) (f := T ∘ f₁.symm) (x := y) d3 (d2.comp y d1)).symm
    · rw [(eventuallyEq_of_mem (inner.open_source.mem_nhds hy) hFi).mfderiv_eq]
      exact hEd y hy.1
  · calc range (fun i => range (Φ ∘ D₁.lower i))
        = (Φ '' ·) '' range (range ∘ D₁.lower) := by
          rw [← range_comp]; exact congrArg range (funext fun i => range_comp _ _)
      _ = range (range ∘ D₂.lower) := by
          rw [hl₁, hl₂, image_insert_eq, hnew subset_union_left, hEa, ← range_comp]
          refine congrArg (insert _) (congrArg range (funext fun i => ?_))
          rw [comp_apply, range_comp f₁, range_comp f₂]
          exact himg _ fun x hx hxO => hxO (Or.inl (Or.inl (Or.inl (mem_iUnion.2 ⟨i, hx⟩))))
  · calc range (fun i => range (Φ ∘ D₁.upper i))
        = (Φ '' ·) '' range (range ∘ D₁.upper) := by
          rw [← range_comp]; exact congrArg range (funext fun i => range_comp _ _)
      _ = range (range ∘ D₂.upper) := by
          rw [hu₁, hu₂, image_insert_eq, hnew subset_union_right, hEb, ← range_comp]
          refine congrArg (insert _) (congrArg range (funext fun i => ?_))
          rw [comp_apply, range_comp f₁, range_comp f₂]
          exact himg _ fun x hx hxO => hxO (Or.inl (Or.inl (Or.inr (mem_iUnion.2 ⟨i, hx⟩))))

/-- **Two stabilisations at one point are diffeomorphic.** -/
theorem IsStabilisationAt.areDiffeomorphic (hz : IsClosed z)
    (h₁ : IsStabilisationAt D z D₁ z₁ p) (h₂ : IsStabilisationAt D z D₂ z₂ p) :
    AreDiffeomorphic D₁ z₁ D₂ z₂ := by
  obtain ⟨f₁, hf₁, hpz, hw₁, hzz₁⟩ := (isStabilisationAt_iff _ _ _ _).1 h₁
  obtain ⟨f₂, hf₂, -, hw₂, hzz₂⟩ := (isStabilisationAt_iff _ _ _ _).1 h₂
  obtain ⟨Φ, hor, hl, hu, hfix⟩ := hf₁.exists_diffeomorph hz hpz hf₂
  refine ⟨Φ, ⟨hor, hl, hu, ?_⟩, ?_⟩
  · rw [← hw₁, ← hw₂, image_image]
    exact image_congr fun x hx => hfix x (Or.inl (Or.inr hx))
  · rw [← hzz₁, ← hzz₂, image_image]
    exact image_congr fun x hx => hfix x (Or.inr hx)

/-- **Uniqueness of stabilisations.**  Stabilisations at two points of one region, off the
circles, the basepoints and the further points, are diffeomorphic. -/
theorem IsStabilisationAt.areDiffeomorphic_of_mem (hz : IsClosed z)
    (h₁ : IsStabilisationAt D z D₁ z₁ p) (h₂ : IsStabilisationAt D z D₂ z₂ q)
    (hq : q ∈ connectedComponentIn
      ((⋃ i, range (D.lower i)) ∪ (⋃ j, range (D.upper j)) ∪ range D.w ∪ z)ᶜ p) :
    AreDiffeomorphic D₁ z₁ D₂ z₂ := by
  have hp : p ∈ ((⋃ i, range (D.lower i)) ∪ (⋃ j, range (D.upper j)) ∪ range D.w ∪ z)ᶜ :=
    connectedComponentIn_nonempty_iff.1 ⟨q, hq⟩
  have : LocallyConnectedSpace D.Surface := ChartedSpace.locallyConnectedSpace ℂ D.Surface
  obtain ⟨m, hmd, hmp, hmfix⟩ := Stab.exists_diffeomorph_moving
    (D.isClosed_union_points hz).isOpen_compl.connectedComponentIn
    isPreconnected_connectedComponentIn (mem_connectedComponentIn hp) hq
  exact h₁.areDiffeomorphic hz (h₂.of_diffeomorph m (fun x _ => hmd x)
    (fun x hx => hmfix x fun h => connectedComponentIn_subset _ _ h hx) hmp)

end PointedDiagram

end FurtherProofs.RationalSurgery.FloerAnalysis
