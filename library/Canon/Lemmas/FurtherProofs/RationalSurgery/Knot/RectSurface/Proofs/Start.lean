/-
A knot is carried by an embedding of the spine of the model of its genus.
-/
import Canon.Lemmas.Knot.CarrierRange
import Canon.Lemmas.Knot.OrientedImage
import Canon.Lemmas.Knot.RectSurface.Realise
import Canon.Lemmas.Knot.SeifertIsotopy
import Canon.Lemmas.Knot.SeifertTwoSided
import Canon.Lemmas.FurtherProofs.RationalSurgery.Knot.RectSurface.Model.Proofs.Body
import Canon.Lemmas.FurtherProofs.RationalSurgery.Knot.SeifertExistence
import Canon.Lemmas.FurtherProofs.RationalSurgery.Surface.Proofs.BorderedClassification

/-!
# The model over a Seifert surface

A Seifert surface of least genus is diffeomorphic to a model body, with the knot going to the
outermost level curve.  Extended off the curve, the diffeomorphism is an embedding of the spine
whose knots of the level curves near the spine have the knot's type
(`Knot.SpineModel.exists_spineEmbedding_of_knot`).

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Function Complex
open scoped Manifold ContDiff Real Topology ComplexConjugate

noncomputable section

namespace FurtherProofs.RationalSurgery.Knot.SpineModel

open _root_.Knot _root_.Knot.SpineModel

variable {g : ℕ} {a : ℕ → ℝ} {k : ℕ}

/-- The point of the circle number `k` with the coordinate `η`. -/
def point (g : ℕ) (a : ℕ → ℝ) (k : ℕ) (η : ℂ) : ℂ × ℂ :=
  ((mid a k : ℂ) - rad a k * ((η + η⁻¹) / 2),
    rad a k * ((η⁻¹ - η) * I / 2) * sheet g a k ((mid a k : ℂ) - rad a k * ((η + η⁻¹) / 2)))

theorem point_exp (g : ℕ) (a : ℕ → ℝ) (k : ℕ) (ζ : ℂ) :
    point g a k (exp (ζ * I)) = loop g a k ζ := by
  have h : (exp (ζ * I))⁻¹ = exp (-ζ * I) := by rw [neg_mul, exp_neg]
  simp only [point, loop, loopX, cos, sin, h]

theorem point_eta (hr : IsRoots g a) (hk : k < 2 * g) {q : ℂ × ℂ}
    (hq : q ∈ curve g a) (hx : q.1 ∈ domain g a k) : point g a k (SpineModel.eta g a k q) = q := by
  obtain ⟨h0, h⟩ := eta_ne_zero_and_loop_eq hr hk hq hx
  conv_rhs => rw [← h, ← point_exp]
  congr 1
  rw [show -I * log (SpineModel.eta g a k q) * I = -(I * I) * log (SpineModel.eta g a k q) by ring,
      I_mul_I, neg_neg,
    one_mul, exp_log h0]

theorem contDiffAt_point {η : ℂ} (h0 : η ≠ 0) (hx : (point g a k η).1 ∈ domain g a k) :
    ContDiffAt ℂ ω (point g a k) η := by
  have hi : ContDiffAt ℂ ω (fun η : ℂ => η⁻¹) η := contDiffAt_inv ℂ h0
  have h1 : ContDiffAt ℂ ω (fun η => (mid a k : ℂ) - rad a k * ((η + η⁻¹) / 2)) η :=
    contDiffAt_const.sub (contDiffAt_const.mul ((contDiffAt_id.add hi).div_const _))
  exact h1.prodMk ((contDiffAt_const.mul (((hi.sub contDiffAt_id).mul contDiffAt_const).div_const
    _)).mul (ContDiffAt.comp (g := sheet g a k) η (contDiffAt_sheet hx) h1))

theorem point_mem_curve (hk : k < 2 * g) {η : ℂ} (h0 : η ≠ 0)
    (hx : (point g a k η).1 ∈ domain g a k) : point g a k η ∈ curve g a := by
  have he : exp (-I * log η * I) = η := by
    rw [show -I * log η * I = -(I * I) * log η by ring, I_mul_I, neg_neg, one_mul, exp_log h0]
  rw [← he, point_exp] at hx ⊢
  exact loop_mem_curve hk hx

/-! ### The extension of a map of a body -/

/-- A map of a body, extended by zero. -/
def extend (e : body g a 1 → EuclideanSpace ℝ (Fin 3)) (q : ℂ × ℂ) : EuclideanSpace ℝ (Fin 3) :=
  open scoped Classical in if h : q ∈ body g a 1 then e ⟨q, h⟩ else 0

theorem extend_of_mem (e : body g a 1 → EuclideanSpace ℝ (Fin 3)) {q : ℂ × ℂ}
    (h : q ∈ body g a 1) : extend e q = e ⟨q, h⟩ := dif_pos h

theorem level_mem_body (hr : IsRoots g a) {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) 1) (θ : ℝ) :
    level g a u θ ∈ body g a 1 := by
  refine ⟨level_mem_curve hr hu.1 θ, ?_⟩
  rcases hu.2.lt_or_eq with h | h
  · exact (height_collar_pos (by rw [re_level_arg]; exact hu.1)
      (by rw [re_level_arg]; exact h)).le
  · exact (height_collar_eq_zero one_pos (by rw [re_level_arg, h])).ge

variable [ChartedSpace (EuclideanHalfSpace 2) (body g a 1)]

/-- The composite of a map of a body with a map that lands in the body near a point. -/
theorem extend_comp_smooth (hsd : Manifold.IsSmoothDomain (𝓡∂ 2) (Subtype.val : body g a 1 → ℂ × ℂ))
    {e : body g a 1 → EuclideanSpace ℝ (Fin 3)}
    (he : ContMDiff (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ e)
    (hed : ∀ x, Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) e x))
    {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {f : Z → ℂ × ℂ} {z : Z}
    (hf : ContDiffAt ℝ ∞ f z) (hmem : ∀ᶠ y in 𝓝 z, f y ∈ body g a 1) :
    ContDiffAt ℝ ∞ (extend e ∘ f) z ∧
      ∀ v, fderiv ℝ (extend e ∘ f) z v = 0 → fderiv ℝ f z v = 0 := by
  classical
  have hz := hmem.self_of_nhds
  let C : Z → body g a 1 := fun y => if h : f y ∈ body g a 1 then ⟨f y, h⟩ else ⟨f z, hz⟩
  have hC : (Subtype.val : body g a 1 → ℂ × ℂ) ∘ C =ᶠ[𝓝 z] f := by
    filter_upwards [hmem] with y hy
    simp [C, hy]
  have hCs : ContMDiffAt 𝓘(ℝ, Z) (𝓡∂ 2) ∞ C z :=
    hsd.lift 𝓘(ℝ, Z) C z ((contMDiffAt_iff_contDiffAt.2 hf).congr_of_eventuallyEq hC)
  have heq : extend e ∘ f =ᶠ[𝓝 z] e ∘ C := by
    filter_upwards [hmem] with y hy
    simp [C, hy, extend]
  refine ⟨(contMDiffAt_iff_contDiffAt.1 ((he _).comp z hCs)).congr_of_eventuallyEq heq,
    fun v hv => ?_⟩
  have h1 : mfderiv 𝓘(ℝ, Z) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (e ∘ C) z v = 0 := by
    rw [mfderiv_eq_fderiv, ← heq.fderiv_eq]
    exact hv
  rw [mfderiv_comp z ((he _).mdifferentiableAt (by simp)) (hCs.mdifferentiableAt (by simp))] at h1
  have h2 : mfderiv 𝓘(ℝ, Z) (𝓡∂ 2) C z v = 0 := hed _ (h1.trans (map_zero _).symm)
  have h3 : mfderiv 𝓘(ℝ, Z) 𝓘(ℝ, ℂ × ℂ) ((Subtype.val : body g a 1 → ℂ × ℂ) ∘ C) z v = 0 := by
    rw [mfderiv_comp z ((hsd.contMDiff _).mdifferentiableAt (by simp))
      (hCs.mdifferentiableAt (by simp))]
    show mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ × ℂ) (Subtype.val : body g a 1 → ℂ × ℂ) (C z)
      (mfderiv 𝓘(ℝ, Z) (𝓡∂ 2) C z v) = 0
    rw [h2]
    exact ContinuousLinearMap.map_zero _
  rw [mfderiv_eq_fderiv, hC.fderiv_eq] at h3
  exact h3

/-- **The knot of the boundary is that of the curves near the spine**, for a smooth embedding of a
body; the embedding extends to an embedding of the spine. -/
theorem exists_spineEmbedding_of_embedding (hr : IsRoots g a)
    (hsd : Manifold.IsSmoothDomain (𝓡∂ 2) (Subtype.val : body g a 1 → ℂ × ℂ))
    {e : body g a 1 → EuclideanSpace ℝ (Fin 3)}
    (he : ContMDiff (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ e) (hei : Injective e)
    (hed : ∀ x, Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) e x))
    {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (hL : ∀ θ, L 0 θ = extend e (level g a 1 θ)) :
    ∃ (f : ℂ × ℂ → EuclideanSpace ℝ (Fin 3)) (O : Set (ℂ × ℂ)), IsOpen O ∧ spine g a ⊆ O ∧
      ContDiffOn ℝ ∞ f O ∧ IsSpineEmbedding g a f ∧ ∃ u₀ > 0, ∀ u ∈ Ioc 0 u₀,
        ∃ L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1,
          (∀ θ, L' 0 θ = f (level g a u θ)) ∧ L'.IsotopicB L := by
  classical
  obtain ⟨δ, hδ⟩ : ∃ δ, IsWindow g a δ := by
    have hne : (Finset.range (2 * g)).Nonempty :=
      ⟨0, Finset.mem_range.2 (by have := hr.genus_pos; omega)⟩
    obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image (Finset.range (2 * g))
      (fun i => a (i + 1) - a i) hne
    have hpos : 0 < a (i + 1) - a i := sub_pos.2 (hr.lt i.lt_succ_self (Finset.mem_range.1 hi))
    exact ⟨(a (i + 1) - a i) / 3, by linarith,
      fun j hj => by linarith [hmin j (Finset.mem_range.2 hj)]⟩
  set W : ℕ → ℝ → ℝ := fun i x =>
    edgeWeight g a δ i x + if i + 1 < 2 * g then vertexWeight g a δ i x else 0 with hWdef
  have hWs : ∀ i, ContDiff ℝ ∞ (W i) := fun i => by
    refine (contDiff_edgeWeight g a δ i).add ?_
    by_cases h : i + 1 < 2 * g
    · simp only [h, if_true]
      exact contDiff_vertexWeight g a δ i
    · simp only [h, if_false]
      exact contDiff_const
  have hWsum : ∀ x, ∑ i ∈ Finset.range (2 * g), W i x = 1 := fun x => by
    rw [Finset.sum_add_distrib, ← sum_weights hr hδ x]
    congr 1
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  set S : ℕ → Set ℝ := fun i => edgeSupport g a δ i ∪
    {x | i + 1 < 2 * g ∧ |x - a (i + 1)| ≤ δ} with hSdef
  have hScl : ∀ i, IsClosed (S i) := fun i =>
    ((isClosed_const.union (isClosed_le continuous_const continuous_id)).inter
      (isClosed_const.union (isClosed_le continuous_id continuous_const))).union
      (isClosed_const.inter (isClosed_le (continuous_id.sub continuous_const).abs continuous_const))
  have hW0 : ∀ i x, x ∉ S i → W i x = 0 := fun i x hx => by
    simp only [hSdef, mem_union, mem_ofPred_eq, not_or, not_and, not_le] at hx
    simp only [hWdef]
    rw [edgeWeight_eq_zero hδ hx.1, zero_add]
    split_ifs with h
    exacts [vertexWeight_eq_zero hδ h (hx.2 h).le, rfl]
  -- the good points
  set P : ℕ → Set (ℂ × ℂ) := fun i => {q | q.1 ∈ domain g a i ∧ SpineModel.eta g a i q ≠ 0 ∧
    (point g a i (SpineModel.eta g a i q)).1 ∈ domain g a i ∧ 0 < height 1 (point g a i
        (SpineModel.eta g a i q))}
  have hPo : ∀ i < 2 * g, IsOpen (P i) := by
    intro i hi
    rw [isOpen_iff_mem_nhds]
    rintro q ⟨h1, h2, h3, h4⟩
    have hc := (contDiffAt_eta hr hi h1).continuousAt
    have hp : ContinuousAt (fun q => point g a i (SpineModel.eta g a i q)) q :=
      (contDiffAt_point h2 h3).continuousAt.comp hc
    filter_upwards [((isOpen_domain g a i).preimage continuous_fst).mem_nhds h1,
      hc.eventually_ne h2,
      (continuous_fst.continuousAt.comp hp).preimage_mem_nhds ((isOpen_domain g a i).mem_nhds h3),
      ((contDiff_height 1).continuous.continuousAt.comp hp).eventually (eventually_gt_nhds h4)]
      with y e1 e2 e3 e4
    exact ⟨e1, e2, e3, e4⟩
  set O : Set (ℂ × ℂ) := {q | ∀ i < 2 * g, q.1.re ∈ S i → q ∈ P i} with hOdef
  have hO : IsOpen O := by
    have h : O = ⋂ i ∈ Finset.range (2 * g), ((fun q : ℂ × ℂ => q.1.re) ⁻¹' S i)ᶜ ∪ P i := by
      ext q
      simp only [hOdef, mem_ofPred_eq, mem_iInter, Finset.mem_range, mem_union, mem_compl_iff,
        mem_preimage, imp_iff_not_or]
    rw [h]
    exact isOpen_biInter_finset fun i hi =>
      ((hScl i).preimage (by fun_prop)).isOpen_compl.union (hPo i (Finset.mem_range.1 hi))
  have hdom : ∀ i < 2 * g, ∀ x : ℂ, x.re ∈ Icc (-1 : ℝ) 1 → x.re ∈ S i → x ∈ domain g a i := by
    intro i hi x hx hxS
    rcases hxS with h | ⟨h1, h2⟩
    · exact mem_domain_of_re hr hi (mem_Icc_of_mem_edgeSupport hr hδ hx h)
    · intro j hj
      obtain ⟨hj1, hj2⟩ := mem_others.1 hj
      rw [abs_le] at h2
      split_ifs with h
      · linarith [hr.le h.le (by omega : i ≤ 2 * g), hδ.2 i hi, h2.1, hδ.1]
      · linarith [hr.le (show i + 2 ≤ j by omega) hj1, hδ.2 (i + 1) h1, h2.2, hδ.1]
  have hsO : spine g a ⊆ O := by
    intro q hq i hi hS
    have hx := hdom i hi q.1 hq.2.2 hS
    have h0 := point_eta hr hi hq.1 hx
    refine ⟨hx, (eta_ne_zero_and_loop_eq hr hi hq.1 hx).1, ?_, ?_⟩ <;> rw [h0]
    exacts [hx, height_pos_of_mem_spine one_pos hq]
  set f : ℂ × ℂ → EuclideanSpace ℝ (Fin 3) := fun q =>
    ∑ i ∈ Finset.range (2 * g), W i q.1.re • extend e (point g a i
        (SpineModel.eta g a i q)) with hfdef
  have hfs : ContDiffOn ℝ ∞ f O := by
    intro q hq
    refine ContDiffAt.contDiffWithinAt (ContDiffAt.sum fun i hi => ?_)
    have hi' := Finset.mem_range.1 hi
    by_cases h : q.1.re ∈ S i
    · obtain ⟨h1, h2, h3, h4⟩ := hq i hi' h
      have hw : ContDiffAt ℝ ∞ (fun q : ℂ × ℂ => W i q.1.re) q :=
        ((hWs i).comp (reCLM.contDiff.comp contDiff_fst)).contDiffAt
      refine hw.smul ?_
      refine (extend_comp_smooth hsd he hed (f := fun q => point g a i (SpineModel.eta g a i q)) ?_
          ?_).1
      · exact ((((contDiffAt_point h2 h3).restrict_scalars ℝ).of_le (by simp)).comp q
          (((contDiffAt_eta hr hi' h1).restrict_scalars ℝ).of_le (by simp)))
      · filter_upwards [(hPo i hi').mem_nhds ⟨h1, h2, h3, h4⟩] with y hy
        exact ⟨point_mem_curve hi' hy.2.1 hy.2.2.1, hy.2.2.2.le⟩
    · refine (contDiffAt_const (c := (0 : EuclideanSpace ℝ (Fin 3)))).congr_of_eventuallyEq ?_
      filter_upwards [((hScl i).preimage (f := fun q : ℂ × ℂ => q.1.re)
        (by fun_prop)).isOpen_compl.mem_nhds h] with y hy
      rw [hW0 i _ hy, zero_smul]
  -- on the curve the map is the embedding
  have hfeq : ∀ q ∈ O, q ∈ curve g a → f q = extend e q := by
    intro q hq hc
    simp only [hfdef]
    rw [Finset.sum_congr rfl (g := fun i => W i q.1.re • extend e q) fun i hi => ?_,
      ← Finset.sum_smul, hWsum, one_smul]
    by_cases h : q.1.re ∈ S i
    · rw [point_eta hr (Finset.mem_range.1 hi) hc (hq i (Finset.mem_range.1 hi) h).1]
    · rw [hW0 i _ h, zero_smul, zero_smul]
  have hspine : ∀ q ∈ spine g a, q ∈ body g a 1 := fun q hq =>
    ⟨hq.1, (height_pos_of_mem_spine one_pos hq).le⟩
  have hemb : IsSpineEmbedding g a f := by
    refine ⟨fun i hi j hj θ φ h => ?_, fun i hi θ => ?_⟩
    · have h1 := loop_mem_spine hr hi θ
      have h2 := loop_mem_spine hr hj φ
      rw [hfeq _ (hsO h1) h1.1, hfeq _ (hsO h2) h2.1, extend_of_mem e (hspine _ h1),
        extend_of_mem e (hspine _ h2)] at h
      exact congrArg Subtype.val (hei h)
    · have hζ := ofReal_mem_loopDomain hr hi θ
      have hl : ContDiffAt ℝ ∞ (loop g a i) (θ : ℂ) :=
        ((contDiffAt_loop hζ).restrict_scalars ℝ).of_le (by simp)
      have hev : ∀ᶠ z in 𝓝 (θ : ℂ), loop g a i z ∈ body g a 1 ∧
          f (loop g a i z) = extend e (loop g a i z) := by
        filter_upwards [(isOpen_loopDomain g a i).mem_nhds hζ,
          hl.continuousAt.preimage_mem_nhds (hO.mem_nhds (hsO (loop_mem_spine hr hi θ))),
          hl.continuousAt.preimage_mem_nhds ((isOpen_lt continuous_const
            (contDiff_height 1).continuous).mem_nhds
              (height_pos_of_mem_spine one_pos (loop_mem_spine hr hi θ)))] with z e1 e2 e3
        exact ⟨⟨loop_mem_curve hi e1, le_of_lt e3⟩, hfeq _ e2 (loop_mem_curve hi e1)⟩
      have heq : f ∘ loop g a i =ᶠ[𝓝 (θ : ℂ)] extend e ∘ loop g a i := hev.mono fun z hz => hz.2
      rw [heq.fderiv_eq]
      refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      have h3 := (extend_comp_smooth hsd he hed hl (hev.mono fun z hz => hz.1)).2 v hv
      rw [fderiv_real_loop hr hi θ] at h3
      exact (smul_eq_zero.1 h3).resolve_right (deriv_loop_ne_zero hr hi hζ)
  refine ⟨f, O, hO, hsO, hfs, hemb, ?_⟩
  obtain ⟨u₁, hu₁, hlim⟩ := exists_level_mem hr (hO.mem_nhdsSet.2 hsO)
  refine ⟨min u₁ 1, lt_min hu₁ one_pos, fun u hu => ?_⟩
  -- the level curves between `u` and the boundary
  set φ : ℝ → ℝ := fun s => u + (1 - u) * Real.smoothTransition s with hφdef
  have hu1 : u ≤ 1 := hu.2.trans (min_le_right _ _)
  have hφm : ∀ s, φ s ∈ Ioc (0 : ℝ) 1 := fun s => by
    constructor <;> simp only [hφdef] <;>
      nlinarith [Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s, hu.1]
  have hlev : ∀ p : ℝ × ℝ, ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => level g a (φ p.1) p.2) p := fun p =>
    ContDiffAt.comp (g := uncurry (level g a)) p (contDiffAt_uncurry_level (hφm p.1).1)
      ((contDiff_const.add (contDiff_const.mul Real.smoothTransition.contDiff)).comp
        contDiff_fst |>.prodMk contDiff_snd).contDiffAt
  have hsm : ContDiff ℝ ∞ fun p : ℝ × ℝ => extend e (level g a (φ p.1) p.2) :=
    contDiff_iff_contDiffAt.2 fun p => (extend_comp_smooth hsd he hed (hlev p)
      (Eventually.of_forall fun y => level_mem_body hr (hφm y.1) y.2)).1
  have hsm₁ : ∀ s, ContDiff ℝ ∞ fun θ => extend e (level g a (φ s) θ) := fun s =>
    contDiff_iff_contDiffAt.2 fun θ => (extend_comp_smooth hsd he hed (f := level g a (φ s))
      (contDiff_level (hφm s).1).contDiffAt
      (Eventually.of_forall fun y => level_mem_body hr (hφm s) y)).1
  let F : ℝ → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 := fun s =>
    { toFun := fun _ θ => extend e (level g a (φ s) θ)
      contMDiff' := fun _ => contMDiff_iff_contDiff.2 (hsm₁ s)
      periodic' := fun _ θ => congrArg (extend e) (periodic_level g a (φ s) θ)
      mfderiv_ne_zero' := fun _ θ h => by
        have hls : ContDiffAt ℝ ∞ (level g a (φ s)) θ := (contDiff_level (hφm s).1).contDiffAt
        have h1 : fderiv ℝ (extend e ∘ level g a (φ s)) θ 1 = 0 := by
          rw [mfderiv_eq_fderiv] at h
          exact congrArg (fun T : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) => T 1) h
        have h2 := (extend_comp_smooth hsd he hed hls
          (Eventually.of_forall fun y => level_mem_body hr (hφm s) y)).2 1 h1
        rw [fderiv_apply_one_eq_deriv] at h2
        exact deriv_level_ne_zero (hφm s).1 θ h2
      injective' := fun i j x y h => by
        rw [extend_of_mem e (level_mem_body hr (hφm s) x),
          extend_of_mem e (level_mem_body hr (hφm s) y)] at h
        exact ⟨Subsingleton.elim i j, level_eq_level (hφm s).1 (congrArg Subtype.val (hei h))⟩ }
  refine ⟨F 0, fun θ => ?_, ?_⟩
  · show extend e (level g a (φ 0) θ) = _
    simp only [hφdef, Real.smoothTransition.zero, mul_zero, add_zero]
    exact (hfeq _ (hlim u ⟨hu.1, hu.2.trans (min_le_left _ _)⟩ θ) (level_mem_curve hr hu.1 θ)).symm
  · have h := Link.isotopic_of_isSmoothFamily (F := F) (fun _ => by
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, contMDiff_iff_contDiff]
      exact hsm) 0 1
    have hF1 : F 1 = L := link_eq_of_forall fun θ => by
      show extend e (level g a (φ 1) θ) = L 0 θ
      rw [hL θ]
      simp [hφdef, Real.smoothTransition.one]
    rwa [hF1] at h

omit [ChartedSpace (EuclideanHalfSpace 2) (body g a 1)] in
/-- **A knot of positive genus is carried by an embedding of the spine of the model.** -/
theorem exists_spineEmbedding_of_knot
    (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (hg : 0 < genus K) :
    ∃ (a : ℕ → ℝ) (f : ℂ × ℂ → EuclideanSpace ℝ (Fin 3)) (O : Set (ℂ × ℂ)),
      IsRoots (genus K) a ∧ IsOpen O ∧ spine (genus K) a ⊆ O ∧ ContDiffOn ℝ ∞ f O ∧
      IsSpineEmbedding (genus K) a f ∧ ∃ u₀ > 0, ∀ u ∈ Ioc 0 u₀,
        ∃ L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1,
          (∀ θ, L 0 θ = f (level (genus K) a u θ)) ∧ L.toSphere.IsotopicB K := by
  classical
  -- a Seifert surface of least genus in space
  obtain ⟨k₀, hk₀⟩ := K.exists_isotopic_toSphere
  have hmem : ∃ G, IsSeifertSurface k₀.toSphere G ∧ Surface.IsOfType G (genus K) 1 0 := by
    have hne : {n | ∃ G, IsSeifertSurface k₀.toSphere G ∧ Surface.IsOfType G n 1 0}.Nonempty := by
      obtain ⟨G, hG⟩ := exists_isSeifertSurface_sphere k₀.toSphere
      obtain ⟨n, hn⟩ := hG.1
      exact ⟨n, G, hG, hn⟩
    rw [genus_eq_of_isotopic_sphere hk₀]
    exact Nat.sInf_mem hne
  obtain ⟨G, hG, hGt⟩ := hmem
  obtain ⟨k, F, hk, hF, hFt⟩ := exists_isotopic_isSeifertSurface_of_toSphere hG hGt
  have hkK : k.toSphere.IsotopicB K :=
    ((Link.isotopic_toSphere_iff.2 hk).symm).trans hk₀.symm
  obtain ⟨ν, hν⟩ := hF.exists_isOrientedSpan
  obtain ⟨csF, hmF, hsdF, hinjF, hbdF⟩ := exists_chartedSpace_of_isSurfaceAt hF.2.1 hF.2.2
  let b : Module.Basis (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) + 1)) ℝ
      (EuclideanSpace ℝ (Fin 3)) :=
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.reindex (finCongr (by simp))
  have hι : ContMDiff (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 1
      (Subtype.val : F → EuclideanSpace ℝ (Fin 3)) := hsdF.contMDiff.of_le (by simp)
  have hNc : Continuous fun x : F => ν x := hν.continuousOn.domRestrict
  let oF : Manifold.Orientation (𝓡∂ 2) F :=
    Manifold.Orientation.ofTransverse b hι hNc hinjF (hν.notMem_range_mfderiv hsdF)
  -- the model
  obtain ⟨a, hr, hbody⟩ := exists_body hg
  obtain ⟨csM, hmM, hsd, hinjM, hbdM, ⟨oM⟩, hMt⟩ := hbody 1 one_pos
  obtain ⟨Φ, -⟩ := Surface.exists_diffeomorph_of_isOfType_bordered oM oF hMt hFt
  set e : body (genus K) a 1 → EuclideanSpace ℝ (Fin 3) := fun x => (Φ x : F) with hedef
  have he : ContMDiff (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ e :=
    hsdF.contMDiff.comp Φ.contMDiff
  have hei : Injective e := Subtype.val_injective.comp Φ.injective
  have hed : ∀ x, Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) e x) := fun x => by
    rw [show e = Subtype.val ∘ Φ from rfl, mfderiv_comp x
      ((hsdF.contMDiff _).mdifferentiableAt (by simp)) (Φ.mdifferentiable (by simp) x)]
    exact (hinjF _).comp (Φ.mfderivToContinuousLinearEquiv (by simp) x).injective
  -- the conjugation of the body
  have hconj : ∀ q : ℂ × ℂ, q ∈ body (genus K) a 1 → (conj q.1, conj q.2) ∈ body (genus K) a 1 := by
    rintro ⟨x, w⟩ ⟨hq, hh⟩
    refine ⟨?_, by simpa [height, neg_div] using hh⟩
    rw [mem_curve] at hq ⊢
    rw [show (conj w * conj w : ℂ) = conj (w * w) by simp, hq]
    simp [poly, map_prod]
  let ι : body (genus K) a 1 → body (genus K) a 1 := fun x =>
    ⟨(conj x.1.1, conj x.1.2), hconj _ x.2⟩
  have hιs : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ ι := hsd.contMDiff_of_comp <| by
    exact ((conjCLE : ℂ →L[ℝ] ℂ).prodMap (conjCLE : ℂ →L[ℝ] ℂ)).contMDiff.comp hsd.contMDiff
  have hιinv : ∀ x, ι (ι x) = x := fun x =>
    Subtype.ext (Prod.ext (Complex.conj_conj _) (Complex.conj_conj _))
  have hιd : ∀ x, Injective (mfderiv (𝓡∂ 2) (𝓡∂ 2) ι x) := fun x => by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have h1 : mfderiv (𝓡∂ 2) (𝓡∂ 2) (ι ∘ ι) x v = 0 := by
      rw [mfderiv_comp x ((hιs _).mdifferentiableAt (by simp))
        ((hιs x).mdifferentiableAt (by simp))]
      show mfderiv (𝓡∂ 2) (𝓡∂ 2) ι (ι x) (mfderiv (𝓡∂ 2) (𝓡∂ 2) ι x v) = 0
      rw [hv]
      exact ContinuousLinearMap.map_zero _
    rw [show ι ∘ ι = id from funext hιinv, mfderiv_id] at h1
    exact h1
  -- the boundary of the body goes to the knot
  have hlev1 : ∀ θ, level (genus K) a 1 θ ∈ body (genus K) a 1 :=
    level_mem_body hr ⟨one_pos, le_rfl⟩
  have hcar : k.carrier = range (fun θ => extend e (level (genus K) a 1 θ)) := by
    ext p
    constructor
    · intro hp
      let x : F := ⟨p, hF.carrier_subset hp⟩
      have hx : (𝓡∂ 2).IsBoundaryPoint x := by
        show x ∈ (𝓡∂ 2).boundary F
        rw [hbdF]
        exact hp
      have hy : Φ.symm x ∈ (𝓡∂ 2).boundary (body (genus K) a 1) := by
        show (𝓡∂ 2).IsBoundaryPoint (Φ.symm x)
        rw [(𝓡∂ 2).isBoundaryPoint_iff_not_isInteriorPoint] at hx ⊢
        rwa [(Φ.symm.isLocalDiffeomorph x).isInteriorPoint_iff (by simp)] at hx
      rw [hbdM] at hy
      obtain ⟨θ, hθ⟩ := hy
      refine ⟨θ, ?_⟩
      show extend e (level (genus K) a 1 θ) = p
      rw [extend_of_mem e (hlev1 θ)]
      show ((Φ ⟨level (genus K) a 1 θ, hlev1 θ⟩ : F) : EuclideanSpace ℝ (Fin 3)) = p
      rw [show (⟨level (genus K) a 1 θ, hlev1 θ⟩ : body (genus K) a 1) = Φ.symm x from
        Subtype.ext hθ, Φ.apply_symm_apply]
    · rintro ⟨θ, rfl⟩
      have hy : (⟨level (genus K) a 1 θ, hlev1 θ⟩ : body (genus K) a 1) ∈
          (𝓡∂ 2).boundary (body (genus K) a 1) := by
        rw [hbdM]
        exact ⟨θ, rfl⟩
      have hx : (𝓡∂ 2).IsBoundaryPoint (Φ ⟨level (genus K) a 1 θ, hlev1 θ⟩) := by
        rw [(𝓡∂ 2).isBoundaryPoint_iff_not_isInteriorPoint]
        intro hi
        rw [← (Φ.isLocalDiffeomorph _).isInteriorPoint_iff (by simp)] at hi
        exact ((𝓡∂ 2).isBoundaryPoint_iff_not_isInteriorPoint _).1 hy hi
      have : Φ ⟨level (genus K) a 1 θ, hlev1 θ⟩ ∈ (𝓡∂ 2).boundary F := hx
      rw [hbdF] at this
      show extend e (level (genus K) a 1 θ) ∈ k.carrier
      rw [extend_of_mem e (hlev1 θ)]
      exact this
  have hsmooth : ∀ θ, ContDiffAt ℝ ∞ (extend e ∘ level (genus K) a 1) θ ∧
      ∀ v, fderiv ℝ (extend e ∘ level (genus K) a 1) θ v = 0 →
        fderiv ℝ (level (genus K) a 1) θ v = 0 := fun θ =>
    extend_comp_smooth hsd he hed (contDiff_level one_pos).contDiffAt
      (Eventually.of_forall hlev1)
  obtain ⟨L, hL⟩ : ∃ L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1,
      ∀ θ, L 0 θ = extend e (level (genus K) a 1 θ) :=
    ⟨{toFun := fun _ θ => extend e (level (genus K) a 1 θ)
      contMDiff' := fun _ => contMDiff_iff_contDiff.2
        (contDiff_iff_contDiffAt.2 fun θ => (hsmooth θ).1)
      periodic' := fun _ θ => congrArg (extend e) (periodic_level (genus K) a 1 θ)
      mfderiv_ne_zero' := fun _ θ h => by
        rw [mfderiv_eq_fderiv] at h
        have h1 : fderiv ℝ (extend e ∘ level (genus K) a 1) θ 1 = 0 :=
          congrArg (fun T : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) => T 1) h
        have h2 := (hsmooth θ).2 1 h1
        rw [fderiv_apply_one_eq_deriv] at h2
        exact deriv_level_ne_zero one_pos θ h2
      injective' := fun i j x y h => by
        rw [extend_of_mem e (hlev1 x), extend_of_mem e (hlev1 y)] at h
        exact ⟨Subsingleton.elim i j, level_eq_level one_pos (congrArg Subtype.val (hei h))⟩ },
      fun _ => rfl⟩
  have hcar' : L.carrier = k.carrier := by
    rw [hcar, Link.carrier_eq_range L]
    exact congrArg range (funext hL)
  rcases Link.unorientedEquivalent_iff.1 (Link.unorientedEquivalent_of_carrier_eq L k hcar')
    with hiso | hiso
  · obtain ⟨f, O, hO, hsO, hfs, hf, u₀, hu₀, hu⟩ :=
      exists_spineEmbedding_of_embedding hr hsd he hei hed hL
    exact ⟨a, f, O, hr, hO, hsO, hfs, hf, u₀, hu₀, fun u hu' => by
      obtain ⟨L', h1, h2⟩ := hu u hu'
      exact ⟨L', h1, (Link.isotopic_toSphere_iff.2 (h2.trans hiso)).trans hkK⟩⟩
  · have hι1 : ∀ θ, (ι ⟨level (genus K) a 1 θ, hlev1 θ⟩ : ℂ × ℂ) =
        level (genus K) a 1 (-θ) := fun θ => by
      have := (collar_conj (g := genus K) (a := a)
        (z := (1 : ℝ) + 2 * (θ : ℂ) * I) (by rw [re_level_arg]; exact one_pos)).symm
      refine this.trans (congrArg (collar (genus K) a) ?_)
      simp only [map_add, map_mul, map_ofNat, conj_ofReal, conj_I]
      push_cast
      ring
    have hLr : ∀ θ, L.reverse 0 θ = extend (e ∘ ι) (level (genus K) a 1 θ) := fun θ => by
      show L 0 (-θ) = _
      rw [hL, extend_of_mem e (hlev1 _), extend_of_mem (e ∘ ι) (hlev1 _)]
      exact congrArg e (Subtype.ext (hι1 θ).symm)
    have hed' : ∀ x, Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (e ∘ ι) x) :=
      fun x => by
        rw [mfderiv_comp x ((he _).mdifferentiableAt (by simp))
          ((hιs x).mdifferentiableAt (by simp))]
        exact (hed _).comp (hιd x)
    obtain ⟨f, O, hO, hsO, hfs, hf, u₀, hu₀, hu⟩ := exists_spineEmbedding_of_embedding hr hsd
      (he.comp hιs) (hei.comp (Function.LeftInverse.injective hιinv)) hed' hLr
    exact ⟨a, f, O, hr, hO, hsO, hfs, hf, u₀, hu₀, fun u hu' => by
      obtain ⟨L', h1, h2⟩ := hu u hu'
      exact ⟨L', h1, (Link.isotopic_toSphere_iff.2 (h2.trans hiso)).trans hkK⟩⟩

end FurtherProofs.RationalSurgery.Knot.SpineModel

end
