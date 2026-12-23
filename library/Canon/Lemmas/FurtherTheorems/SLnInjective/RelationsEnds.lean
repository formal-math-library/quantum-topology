/-
Framed tangles with pictures, moved together to given end points.
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.RelationsContext
import Canon.Lemmas.FurtherTheorems.SLnInjective.RelationsPicture
import Canon.Lemmas.Manifold.Orientation.EuclideanBasis

/-!
# Framed tangles with pictures at given end points

Framed tangles in one box with the same end points are moved by one diffeomorphism of the box to
the box and the end points of another framed tangle with the same words of signs.  Pictures inside
them move along.

## Main results

* `FurtherTheorems.SLnInjective.exists_isIncrDiffeo_face`: the end points on one face.
* `FurtherTheorems.SLnInjective.ShowsPictures.exists_sameEnds`: the framed tangles moved together.
-/

open scoped Manifold ContDiff
open Set Skein TangleB

noncomputable section

namespace FurtherTheorems.SLnInjective

variable {a c a' c' : ℕ}

/-- The directions of a tangle with vertical ends at a face: upwards at the points where an arc
leaves the bottom or reaches the top, downwards at the others. -/
theorem mem_face_iff {T : TangleB a c} (hv : T.HasVerticalEnds) (top : Bool) (x : ℝ)
    (v : ℝ × ℝ × ℝ) :
    ((x, 0, if top = true then T.height else 0), v) ∈ T.orientedCarrier ↔
      ∃ s : Bool, (∃ i, T.arc i (if s = top then 0 else 1) =
        (x, 0, if top = true then T.height else 0)) ∧ v.1 = 0 ∧ v.2.1 = 0 ∧
          0 < if s = true then -v.2.2 else v.2.2 := by
  have hz : (if top = true then T.height else 0) = 0 ∨
      (if top = true then T.height else 0) = T.height := by
    cases top
    · exact Or.inl rfl
    · exact Or.inr rfl
  -- the sign of the vertical velocity
  have hs (s : Bool) (i : Fin a) (hi : T.arc i (if s = top then 0 else 1) =
      (x, 0, if top = true then T.height else 0)) :
      (deriv (T.arc i) (if s = top then 0 else 1)).1 = 0 ∧
        (deriv (T.arc i) (if s = top then 0 else 1)).2.1 = 0 ∧
          0 < if s = true then -(deriv (T.arc i) (if s = top then 0 else 1)).2.2
            else (deriv (T.arc i) (if s = top then 0 else 1)).2.2 := by
    have he := hv.deriv_ends i
    have h0 := T.arc_deriv_ne_zero i 0 (by simp)
    have h1 := T.arc_deriv_ne_zero i 1 (by simp)
    have hne {w : ℝ × ℝ × ℝ} (hw : w ≠ 0) (h1 : w.1 = 0) (h2 : w.2.1 = 0) : w.2.2 ≠ 0 :=
      fun h3 => hw (Prod.ext h1 (Prod.ext h2 h3))
    have hb := T.deriv_arc_snd_snd_of_bot i
    have ht := T.deriv_arc_snd_snd_of_top i
    have hz' := congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) hi
    cases s <;> cases top
    · exact ⟨he.1.1, he.1.2, (hb.1 hz').lt_of_ne' (hne h0 he.1.1 he.1.2)⟩
    · exact ⟨he.2.1, he.2.2, (ht.2 hz').lt_of_ne' (hne h1 he.2.1 he.2.2)⟩
    · exact ⟨he.2.1, he.2.2, neg_pos.2 ((hb.2 hz').lt_of_ne (hne h1 he.2.1 he.2.2))⟩
    · exact ⟨he.1.1, he.1.2, neg_pos.2 ((ht.1 hz').lt_of_ne (hne h0 he.1.1 he.1.2))⟩
  rw [T.mem_orientedCarrier_face_iff hz]
  constructor
  · rintro ⟨i, t, ht, hp, k, hk, rfl⟩
    obtain ⟨s, rfl⟩ : ∃ s : Bool, t = if s = top then 0 else 1 := by
      obtain rfl | rfl := ht
      · exact ⟨top, by simp⟩
      · exact ⟨!top, by simp⟩
    obtain ⟨h1, h2, h3⟩ := hs s i hp
    refine ⟨s, ⟨i, hp⟩, by simp [h1], by simp [h2], ?_⟩
    cases s
    · exact mul_pos hk h3
    · exact (mul_pos hk h3).trans_eq (mul_neg _ _)
  · rintro ⟨s, ⟨i, hi⟩, h1, h2, h3⟩
    obtain ⟨h4, h5, h6⟩ := hs s i hi
    refine ⟨i, _, ite_zero_one_eq _, hi, (exists_pos_smul_iff_of_vertical ⟨h1, h2⟩ ⟨h4, h5⟩ ?_ v).1
      ⟨1, one_pos, (one_smul ℝ v).symm⟩⟩
    cases s
    · exact mul_pos h3 h6
    · exact (mul_pos h3 h6).trans_eq (neg_mul_neg _ _)

/-- If two tangles have the same word of signs on a face, then a rescaling of the width carries the
end points of the first on this face to those of the second, with the same directions, and the
width of the first to that of the second. -/
theorem exists_isIncrDiffeo_face (T : TangleB a c) (T' : TangleB a' c') (top : Bool)
    (h : T.faceWord top = T'.faceWord top) :
    ∃ f : ℝ → ℝ, IsIncrDiffeo f ∧ f 0 = 0 ∧ f T.width = T'.width ∧
      ∀ (x : ℝ) (s : Bool), (∃ i, T.arc i (if s = top then 0 else 1) =
          (x, 0, if top = true then T.height else 0)) ↔
        ∃ i, T'.arc i (if s = top then 0 else 1) =
          (f x, 0, if top = true then T'.height else 0) := by
  obtain ⟨L, hs, hm, hw⟩ := T.exists_list_faceWord_eq_map_snd top
  obtain ⟨L', hs', hm', hw'⟩ := T'.exists_list_faceWord_eq_map_snd top
  have hsnd : L.map Prod.snd = L'.map Prod.snd := by rw [← hw, ← hw', h]
  have hlen : L.length = L'.length := by simpa using congrArg List.length hsnd
  have hpos : ∀ p ∈ L, 0 < p.1 ∧ p.1 < T.width := by
    rintro ⟨x, s⟩ hp
    obtain ⟨i, hi⟩ := (hm x s).1 hp
    exact T.fst_mem_Ioo_of_arc_eq hi
  have hpos' : ∀ p ∈ L', 0 < p.1 ∧ p.1 < T'.width := by
    rintro ⟨x, s⟩ hp
    obtain ⟨i, hi⟩ := (hm' x s).1 hp
    exact T'.fst_mem_Ioo_of_arc_eq hi
  obtain ⟨f, hf, hf0, hfm⟩ := exists_isIncrDiffeo_map_eq (L.map Prod.fst ++ [T.width])
    (L'.map Prod.fst ++ [T'.width]) 0 (by simp [hlen])
    (pairwise_cons_map_fst_append T.width_pos hs hpos)
    (pairwise_cons_map_fst_append T'.width_pos hs' hpos')
  rw [List.map_append] at hfm
  obtain ⟨e1, e2⟩ := List.append_inj hfm (by simp [hlen])
  have hL : L' = L.map fun p => (f p.1, p.2) := by
    have z : List.zip (L'.map Prod.fst) (L'.map Prod.snd) = L' := by
      rw [List.zip_map']
      simp
    rw [← z, ← e1, ← hsnd, List.map_map, List.zip_map']
    rfl
  refine ⟨f, hf, hf0 0 le_rfl, by simpa using e2, fun x s => ?_⟩
  rw [← hm, ← hm', hL, List.mem_map]
  refine ⟨fun hx => ⟨(x, s), hx, rfl⟩, ?_⟩
  rintro ⟨⟨x', s'⟩, hx', e⟩
  obtain ⟨e1, rfl⟩ := Prod.mk.inj e
  rwa [← hf.strictMono.injective e1]

/-- An arc begins or ends at a point of a face, in a given direction, if this direction is one of
the tangle. -/
theorem exists_arc_iff_mem {T : TangleB a c} (hv : T.HasVerticalEnds) (top s : Bool) (x : ℝ) :
    (∃ i, T.arc i (if s = top then 0 else 1) = (x, 0, if top = true then T.height else 0)) ↔
      ((x, 0, if top = true then T.height else 0), (0, 0, if s = true then -1 else 1)) ∈
        T.orientedCarrier := by
  rw [mem_face_iff hv]
  refine ⟨fun h => ⟨s, h, rfl, rfl, by cases s <;> simp⟩, ?_⟩
  rintro ⟨s', h, -, -, h'⟩
  obtain rfl : s' = s := by
    cases s <;> cases s' <;> first | rfl | norm_num at h'
  exact h

/-- A map that keeps the levels of a tangle and is increasing along them preserves the
orientation. -/
theorem preserves_boxMap {X : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hX : Differentiable ℝ X)
    (h : ∀ z, ∃ α β γ : ℝ, 0 < α ∧ 0 < γ ∧
      ∀ v, fderiv ℝ X z v = (α * v.1 + β * v.2.2, v.2.1, γ * v.2.2)) :
    (Manifold.Orientation.euclidean 3).Preserves (Manifold.Orientation.euclidean 3)
      (boxMap X) := by
  intro p
  obtain ⟨z, rfl⟩ := boxCoord.surjective p
  obtain ⟨α, β, γ, hα, hγ, hv⟩ := h z
  have hd (v : ℝ × ℝ × ℝ) : fderiv ℝ (boxMap X) (boxCoord z) (boxCoord v) =
      !₂[γ * v.2.2, -(α * v.1 + β * v.2.2), -v.2.1] := by
    rw [← mfderiv_eq_fderiv]
    exact (mfderiv_boxMap hX z v).trans (congrArg boxCoord (hv v))
  have e0 : EuclideanSpace.single (0 : Fin 3) (1 : ℝ) = boxCoord (0, 0, 1) := by
    ext i; fin_cases i <;> simp [boxCoord_apply]
  have e1 : EuclideanSpace.single (1 : Fin 3) (1 : ℝ) = boxCoord (-1, 0, 0) := by
    ext i; fin_cases i <;> simp [boxCoord_apply]
  have e2 : EuclideanSpace.single (2 : Fin 3) (1 : ℝ) = boxCoord (0, -1, 0) := by
    ext i; fin_cases i <;> simp [boxCoord_apply]
  rw [Manifold.Orientation.euclidean_preservesAt_iff_det_pos, Module.Basis.det_apply,
    Matrix.det_fin_three]
  simp only [Module.Basis.toMatrix_apply, e0, e1, e2, hd]
  simp
  positivity

section Move

variable {ι : Type*} {N M : ι → ℕ} {ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
  {T : ∀ i, FramedTangleB (N i) (M i)} {P : ι → Picture}

/-- Rescaled framed tangles show the same pictures. -/
theorem ShowsPictures.rescale (h : ShowsPictures ψ T P) {f g : ℝ → ℝ} (hf : IsIncrDiffeo f)
    (hg : IsIncrDiffeo g) (hf0 : f 0 = 0) (hg0 : g 0 = 0) :
    ShowsPictures (boxMap (fun q => (f q.1, q.2.1, g q.2.2)) ∘ ψ)
      (fun i => (T i).rescale f g hf hg hf0 hg0) P := by
  have hd (z : ℝ × ℝ × ℝ) : HasFDerivAt (fun q : ℝ × ℝ × ℝ => (f q.1, q.2.1, g q.2.2))
      ((deriv f z.1 • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
        (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
          (deriv g z.2.2 • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
            (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))) z := by
    refine ((hf.hasDerivAt z.1).comp_hasFDerivAt z hasFDerivAt_fst).prodMk
      (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.prodMk
          ((hg.hasDerivAt z.2.2).comp_hasFDerivAt z ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
            (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt))
  have hv (z v : ℝ × ℝ × ℝ) : fderiv ℝ (fun q : ℝ × ℝ × ℝ => (f q.1, q.2.1, g q.2.2)) z v =
      (deriv f z.1 * v.1, v.2.1, deriv g z.2.2 * v.2.2) := by
    rw [(hd z).fderiv]
    rfl
  refine h.push (X := fun q => (f q.1, q.2.1, g q.2.2)) (A := ∅) (B := ∅) ?_ ?_
    (preserves_boxMap (fun z => (hd z).differentiableAt) fun z =>
      ⟨deriv f z.1, 0, deriv g z.2.2, hf.deriv_pos _, hg.deriv_pos _, fun v => ?_⟩)
    (fun i => ?_) (fun i => ?_) fun i z hz => ⟨?_, by simp, by simp⟩
  · exact (hf.contDiff.comp contDiff_fst).prodMk
      (contDiff_snd.fst.prodMk (hg.contDiff.comp contDiff_snd.snd))
  · intro p q hpq
    simp only [Prod.mk.injEq] at hpq
    exact Prod.ext (hf.strictMono.injective hpq.1)
      (Prod.ext hpq.2.1 (hg.strictMono.injective hpq.2.2))
  · rw [hv, zero_mul, add_zero]
  · rw [empty_union]
    refine (orientedCarrier_rescale (T i).toTangleB hf hg hf0 hg0).trans (image_congr fun q _ => ?_)
    rw [pushed, hv]
  · rw [empty_union]
    refine (FramedTangleB.framing_rescale (T i) hf hg hf0 hg0).trans (image_congr fun q _ => ?_)
    rw [pushed, hv]
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hz
    exact ⟨hf0.symm.trans_lt (hf.strictMono h1), hf.strictMono h2, h3, h4,
      hg0.symm.trans_lt (hg.strictMono h5), hg.strictMono h6⟩

/-- Sheared framed tangles show the same pictures. -/
theorem ShowsPictures.xShear (h : ShowsPictures ψ T P) {χ : ℝ × ℝ → ℝ}
    (hχ : ∀ i, IsXShear χ (T i).width) {w : ℝ} (hw : IsXShear χ w) :
    ShowsPictures (boxMap (xShearMap χ) ∘ ψ) (fun i => (T i).xShear χ (hχ i)) P := by
  have hd (z : ℝ × ℝ × ℝ) : DifferentiableAt ℝ (xShearMap χ) z :=
    (contDiff_xShearMap hw.contDiff contDiff_id).differentiable (by simp) z
  have hv (z v : ℝ × ℝ × ℝ) : fderiv ℝ (xShearMap χ) z v = xShearVec χ z v := by
    have h1 : HasDerivAt (fun t : ℝ => z + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z
    have h2 := (hd _).hasFDerivAt.comp_hasDerivAt 0 h1
    have h3 := h2.unique (hasDerivAt_xShearMap hw.contDiff h1)
    rwa [zero_smul, add_zero] at h3
  refine h.push (X := xShearMap χ) (A := ∅) (B := ∅)
    (contDiff_xShearMap hw.contDiff contDiff_id) hw.xShearMap_injective
    (preserves_boxMap hd fun z =>
      ⟨deriv (fun x => χ (x, z.2.2)) z.1, fderiv ℝ χ (z.1, z.2.2) (0, 1), 1,
        (hw.isIncrDiffeo _).deriv_pos _, one_pos, fun v => ?_⟩)
    (fun i => ?_) (fun i => ?_) fun i z hz =>
      ⟨(hχ i).xShearMap_mem_openBox hz, by simp, by simp⟩
  · have e : (v.1, v.2.2) = (v.1, (0 : ℝ)) + v.2.2 • ((0 : ℝ), (1 : ℝ)) := by simp
    rw [hv, xShearVec, e, map_add, map_smul, fderiv_apply_fst_zero hw.contDiff, one_mul,
      smul_eq_mul, mul_comm v.1, mul_comm v.2.2]
  · rw [empty_union]
    refine (orientedCarrier_xShear (T i).toTangleB (hχ i)).trans (image_congr fun q _ => ?_)
    rw [pushed, hv]
  · rw [empty_union]
    refine (FramedTangleB.framing_xShear (T i) (hχ i)).trans (image_congr fun q _ => ?_)
    rw [pushed, hv]

/-- **Framed tangles moved together to given end points.**  Framed tangles in one box with the same
plain ends are moved together into the box of another framed tangle with the same words of signs,
so that they get its end points.  They show the same pictures as before. -/
theorem ShowsPictures.exists_sameEnds [Nonempty ι] (h : ShowsPictures ψ T P)
    (hp : ∀ i, IsPlain (T i)) (hs : ∀ i j, SameEnds (T i) (T j)) {v w : List Bool}
    (he : ∀ i, (T i).HasEnds v w) {T₀ : FramedTangleB a c} (h₀ : T₀.toTangleB.HasVerticalEnds)
    (he₀ : T₀.HasEnds v w) :
    ∃ (ψ' : _) (T' : ∀ i, FramedTangleB (N i) (M i)), ShowsPictures ψ' T' P ∧
      (∀ i, (T i).FreeEndIsotopic (T' i)) ∧ (∀ i, SameEnds T₀ (T' i)) ∧
      (∀ i, (T' i).toTangleB.HasVerticalEnds) ∧ ∀ i, (T' i).HasBlackboardEnds := by
  have i₀ : ι := Classical.arbitrary ι
  obtain ⟨f, hf, hf0, hfw, hfm⟩ := exists_isIncrDiffeo_face (T i₀).toTangleB T₀.toTangleB false
    ((he i₀).1.trans he₀.1.symm)
  obtain ⟨f₁, hf₁, hf₁0, hf₁w, hf₁m⟩ := exists_isIncrDiffeo_face (T i₀).toTangleB T₀.toTangleB true
    ((he i₀).2.trans he₀.2.symm)
  have hh := T₀.height_pos
  have hh' := (T i₀).height_pos
  -- the height
  have hg : IsIncrDiffeo fun z => T₀.height / (T i₀).height * z :=
    FramedTangleB.isIncrDiffeo_const_mul (div_pos hh hh')
  have hg0 : T₀.height / (T i₀).height * 0 = 0 := mul_zero _
  have hgh (i : ι) : T₀.height / (T i₀).height * (T i).height = T₀.height := by
    rw [← (hs i₀ i).height, div_mul_cancel₀ _ hh'.ne']
  -- the shear
  have hk : IsIncrDiffeo fun x => f₁ (Function.invFun f x) := hf₁.comp hf.invFun
  have hk0 : f₁ (Function.invFun f 0) = 0 := by rw [hf.invFun_zero hf0, hf₁0]
  have hkw : f₁ (Function.invFun f T₀.width) = T₀.width := by
    rw [← hfw, hf.invFun_apply, hf₁w, hfw]
  let ρ (z : ℝ) : ℝ := Real.smoothTransition ((3 * z - T₀.height) / T₀.height)
  have hρ : ContDiff ℝ ∞ ρ := Real.smoothTransition.contDiff.comp
    (((contDiff_const.mul contDiff_id).sub contDiff_const).div_const _)
  have hρ01 (z : ℝ) : ρ z ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hρlo (z : ℝ) (hz : z ≤ T₀.height / 3) : ρ z = 0 :=
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hh.le)
  have hρhi (z : ℝ) (hz : 2 * T₀.height / 3 ≤ z) : ρ z = 1 :=
    Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ hh]; linarith)
  have hχ := isXShear_lerp isIncrDiffeo_id hk rfl rfl hk0 hkw hρ hρ01
  let χ (p : ℝ × ℝ) : ℝ := (1 - ρ p.2) * p.1 + ρ p.2 * f₁ (Function.invFun f p.1)
  have hχlo (x z : ℝ) (hz : z ≤ T₀.height / 3) : χ (x, z) = x := by
    simp only [χ, hρlo z hz]
    ring
  have hχhi (x z : ℝ) (hz : 2 * T₀.height / 3 ≤ z) : χ (x, z) = f₁ (Function.invFun f x) := by
    simp only [χ, hρhi z hz]
    ring
  have hw (i : ι) : f (T i).width = T₀.width := by rw [← (hs i₀ i).width, hfw]
  -- the tangles
  have h₁ := h.rescale hf hg hf0 hg0
  have hχ' (i : ι) : IsXShear χ ((T i).rescale f _ hf hg hf0 hg0).width := by
    have e : ((T i).rescale f _ hf hg hf0 hg0).width = T₀.width := hw i
    rw [e]
    exact hχ
  have h₂ := h₁.xShear hχ' hχ
  have hv' (i : ι) :
      (((T i).rescale f _ hf hg hf0 hg0).xShear χ (hχ' i)).toTangleB.HasVerticalEnds := by
    refine ((hp i).vertical.rescale hf hg hf0 hg0).xShear (hχ' i) (δ := T₀.height / 3)
      (by linarith) (fun x z hz => ?_) fun x z hz => ?_
    · rw [hχlo x z hz, hχlo x 0 (by linarith)]
    · have e : ((T i).toTangleB.rescale f _ hf hg hf0 hg0).height = T₀.height := hgh i
      rw [e] at hz ⊢
      rw [hχhi x z (by linarith), hχhi x _ (by linarith)]
  -- the end points
  let r : ℝ := T₀.height / (T i₀).height
  have hr : r ≠ 0 := (div_pos hh hh').ne'
  have hbot (a : ℝ × ℝ × ℝ) (x : ℝ) :
      a = (x, 0, 0) ↔ (χ (f a.1, r * a.2.2), a.2.1, r * a.2.2) = (f x, 0, 0) := by
    constructor
    · rintro rfl
      dsimp only
      rw [mul_zero, hχlo _ _ (by linarith)]
    · intro e
      obtain ⟨e1, e'⟩ := Prod.mk.inj e
      obtain ⟨e2, e3⟩ := Prod.mk.inj e'
      rw [e3, hχlo _ _ (by linarith)] at e1
      exact Prod.ext (hf.strictMono.injective e1)
        (Prod.ext e2 ((mul_eq_zero.1 e3).resolve_left hr))
  have htop (i : ι) (a : ℝ × ℝ × ℝ) (x : ℝ) : a = (x, 0, (T i).height) ↔
      (χ (f a.1, r * a.2.2), a.2.1, r * a.2.2) = (f₁ x, 0, r * (T i).height) := by
    constructor
    · rintro rfl
      dsimp only
      rw [hχhi _ _ (by rw [hgh]; linarith), hf.invFun_apply]
    · intro e
      obtain ⟨e1, e'⟩ := Prod.mk.inj e
      obtain ⟨e2, e3⟩ := Prod.mk.inj e'
      rw [e3, hχhi _ _ (by rw [hgh]; linarith), hf.invFun_apply] at e1
      exact Prod.ext (hf₁.strictMono.injective e1) (Prod.ext e2 (mul_left_cancel₀ hr e3))
  refine ⟨_, fun i => ((T i).rescale f _ hf hg hf0 hg0).xShear χ (hχ' i), h₂, fun i => ?_,
    fun i => ⟨(hw i).symm, (hgh i).symm, fun x v => ?_, fun x v => ?_⟩, hv', fun i => ?_⟩
  · exact (FramedTangleB.isRescaling_rescale _ hf hg hf0 hg0).isotopic.freeEndIsotopic.trans
      (FramedTangleB.freeEndIsotopic_xShear _ (hχ' i))
  · refine (mem_face_iff h₀ false x v).trans (Iff.trans ?_ (mem_face_iff (hv' i) false x v).symm)
    refine exists_congr fun s => and_congr_left fun _ => ?_
    obtain ⟨x, rfl⟩ := hf.surjective x
    exact (hfm x s).symm.trans ((exists_arc_iff_mem (hp i₀).vertical false s x).trans
      (((hs i₀ i).bot x _).trans ((exists_arc_iff_mem (hp i).vertical false s x).symm.trans
        (exists_congr fun j => hbot _ x))))
  · refine (mem_face_iff h₀ true x v).trans (Iff.trans ?_ (mem_face_iff (hv' i) true x v).symm)
    refine exists_congr fun s => and_congr_left fun _ => ?_
    obtain ⟨x, rfl⟩ := hf₁.surjective x
    exact (hf₁m x s).symm.trans ((exists_arc_iff_mem (hp i₀).vertical true s x).trans
      (((hs i₀ i).top x _).trans ((exists_arc_iff_mem (hp i).vertical true s x).symm.trans
        (exists_congr fun j => htop i _ x))))
  · exact ((hp i).blackboard.rescale hf hg hf0 hg0).xShear _

end Move

end FurtherTheorems.SLnInjective
