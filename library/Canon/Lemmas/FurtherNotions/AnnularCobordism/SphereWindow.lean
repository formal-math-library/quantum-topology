/-
A sphere in a window.
-/
import Canon.Lemmas.FurtherNotions.AnnularCobordism.Cell
import Canon.Lemmas.FurtherNotions.AnnularCobordism.Models
import Canon.Lemmas.FurtherNotions.AnnularCobordism.Revolution

/-!
# Spheres in a window

The closed surface between two caps that face each other is a sphere which bounds a ball, in the
sense of the relations of Bar-Natan.  Beside a cylinder such a sphere is `1` if it carries exactly
one dot, and otherwise `0`.

## Main results

* `FurtherNotions.AnnularCobordism.exists_sphereWindow`: the window.
* `FurtherNotions.AnnularCobordism.relation_of_sphere`: the value of the sphere.
-/

open Set TopologicalSpace Function Manifold
open scoped ContDiff Topology

noncomputable section

namespace FurtherNotions.AnnularCobordism

open DottedSurface

variable {M : Opens ℂ} {C : Curve M} {k : Type*} [CommRing k]

/-- A window moved by an embedding. -/
theorem IsWindow.comp {O O' : Set (ℂ × ℝ)} {e f : ℂ × ℝ → ℂ × ℝ} (he : IsWindow O e)
    (hf : ContDiff ℝ ∞ f) (hinj : Injective f) (hd : ∀ q, Bijective (fderiv ℝ f q))
    (hO : MapsTo f O O') : IsWindow O' (f ∘ e) where
  contDiff := hf.comp he.contDiff
  injective := hinj.comp he.injective
  bijective_fderiv q := by
    rw [fderiv_comp q (hf.differentiable (by simp) _) (he.contDiff.differentiable (by simp) q)]
    exact (hd _).comp (he.bijective_fderiv q)
  range_subset := by
    rintro _ ⟨q, rfl⟩
    exact hO (he.range_subset (mem_range_self q))

/-- A round ball is the image of a window. -/
theorem exists_ballWindow : ∃ e : ℂ × ℝ → ℂ × ℝ,
    IsWindow (Metric.ball 0 2 ×ˢ Ioo (-2) 2) e ∧ e '' sphere = sphere := by
  obtain ⟨φ, hφ, hφi, hφd, hφr, hφ1⟩ := exists_embedding_ball (0 : WithLp 2 (ℂ × ℝ))
    one_pos one_lt_two
  let L : WithLp 2 (ℂ × ℝ) ≃L[ℝ] ℂ × ℝ := WithLp.prodContinuousLinearEquiv 2 ℝ ℂ ℝ
  have hL : ∀ x, ‖x‖ ^ 2 = ‖(L x).1‖ ^ 2 + (L x).2 ^ 2 := fun x => by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    simp [L]
  refine ⟨L ∘ φ ∘ L.symm, ⟨?_, ?_, fun q => ?_, ?_⟩, ?_⟩
  · exact L.contDiff.comp (hφ.comp L.symm.contDiff)
  · exact L.injective.comp (hφi.comp L.symm.injective)
  · have h1 : HasFDerivAt (L ∘ φ ∘ L.symm) _ q := L.hasFDerivAt.comp q
      ((hφ.differentiable (by simp) _).hasFDerivAt.comp q L.symm.hasFDerivAt)
    rw [h1.fderiv]
    exact L.bijective.comp ((hφd _).comp L.symm.bijective)
  · rintro _ ⟨q, rfl⟩
    have h1 := mem_ball_zero_iff.1 (hφr (mem_range_self (L.symm q)))
    have h2 := hL (φ (L.symm q))
    have h3 := sq_nonneg ‖(L (φ (L.symm q))).1‖
    have h4 := sq_nonneg (L (φ (L.symm q))).2
    have h5 : ‖φ (L.symm q)‖ ^ 2 < 2 ^ 2 := by gcongr
    show L (φ (L.symm q)) ∈ _
    exact ⟨mem_ball_zero_iff.2 (abs_lt_of_sq_lt_sq' (by linarith) zero_le_two).2,
      abs_lt_of_sq_lt_sq' (by linarith) zero_le_two⟩
  · have h1 : ∀ q ∈ sphere, (L ∘ φ ∘ L.symm) q = q := fun q hq => by
      have h2 : ‖L.symm q‖ ^ 2 = 1 := by rw [hL, L.apply_symm_apply]; exact hq
      have h3 : ‖L.symm q‖ ≤ 1 := by nlinarith [norm_nonneg (L.symm q)]
      simp [hφ1 _ (mem_closedBall_zero_iff.2 h3)]
    rw [image_congr h1, image_id']

/-- The closed surface between two caps that face each other. -/
theorem exists_sphereWindow : ∃ e : ℂ × ℝ → ℂ × ℝ,
    IsWindow (Metric.ball 0 2 ×ˢ Ioo 0 1) e ∧
      e '' sphere = {q | |8 * q.2 - 4| < 2 ∧ ‖q.1‖ ^ 2 = capProfile (2 - |8 * q.2 - 4|)} := by
  -- the squared radius of one cap, continued by a negative function
  let H : ℝ → ℝ := fun s => -1 + Real.smoothTransition (8 * s) * (capProfile s + 1)
  have hH : ContDiff ℝ ∞ H := contDiff_const.add ((Real.smoothTransition.contDiff.comp
    (contDiff_const.mul contDiff_id)).mul (contDiff_capProfile.add contDiff_const))
  have hH1 : ∀ s, 1 / 8 ≤ s → H s = capProfile s := fun s hs => by
    simp only [H]
    rw [Real.smoothTransition.one_of_one_le (by linarith)]
    ring
  have hH2 : ∀ s, s < 1 / 4 → H s < 0 := fun s hs => by
    simp only [H]
    rcases le_or_gt s 0 with h | h
    · rw [Real.smoothTransition.zero_of_nonpos (by linarith)]
      norm_num
    · have h1 := Real.smoothTransition.le_one (8 * s)
      have h2 := Real.smoothTransition.nonneg (8 * s)
      rw [capProfile_of_le (by nlinarith)]
      nlinarith
  have hH3 : ∀ s, 1 / 4 < s → 0 < H s := fun s hs => by
    rw [hH1 s (by linarith)]
    exact capProfile_pos hs
  have hH4 : ∀ s, 1 / 2 ≤ s → H s = 1 := fun s hs => by
    rw [hH1 s (by linarith), capProfile_of_ge (by nlinarith)]
  have hH5 : HasDerivAt H 8 (1 / 4) := by
    have h1 : HasDerivAt (fun s : ℝ => 16 * s ^ 2 - 1) 8 (1 / 4) := by
      refine (((hasDerivAt_pow 2 _).const_mul 16).sub_const 1).congr_deriv ?_
      norm_num
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds (show (1 / 8 : ℝ) < 1 / 4 by norm_num)
      (show (1 / 4 : ℝ) < 3 / 8 by norm_num)] with s hs
    rw [hH1 s hs.1.le, capProfile_of_le (by nlinarith [hs.1, hs.2])]
  have hH6 : H (1 / 4) = 0 := by
    rw [hH1 _ (by norm_num), capProfile_of_le (by norm_num)]
    norm_num
  let f : ℝ → ℝ := fun t => H (8 * t - 2) + H (6 - 8 * t) - 1
  have hf1 : ∀ t, t ≤ 1 / 2 → f t = H (8 * t - 2) := fun t ht => by
    simp only [f, hH4 (6 - 8 * t) (by linarith), add_sub_cancel_right]
  have hf2 : ∀ t, 1 / 2 ≤ t → f t = H (6 - 8 * t) := fun t ht => by
    simp only [f, hH4 (8 * t - 2) (by linarith), add_sub_cancel_left]
  have hf : ContDiff ℝ ∞ f := ((hH.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)).add
    (hH.comp (contDiff_const.sub (contDiff_const.mul contDiff_id)))).sub contDiff_const
  have hf3 : ∀ t, f t ≤ 3 := fun t => by
    have h1 : ∀ s, H s ≤ 3 := fun s => by
      simp only [H]
      nlinarith [capProfile_le_three s, Real.smoothTransition.le_one (8 * s),
        Real.smoothTransition.nonneg (8 * s)]
    rcases le_total t (1 / 2) with h | h
    exacts [(hf1 t h).trans_le (h1 _), (hf2 t h).trans_le (h1 _)]
  let g : ℝ → ℝ := fun t => 1 - ((t - 1 / 2) * (32 / 7)) ^ 2
  have hg : ContDiff ℝ ∞ g :=
    contDiff_const.sub (((contDiff_id.sub contDiff_const).mul contDiff_const).pow 2)
  have hg1 : ∀ t, g t ≤ 1 := fun t => sub_le_self _ (sq_nonneg _)
  -- the signs
  have hneg : ∀ t, t < 9 / 32 ∨ 23 / 32 < t → f t < 0 ∧ g t < 0 := by
    rintro t (ht | ht)
    · exact ⟨by rw [hf1 t (by linarith)]; exact hH2 _ (by linarith), by simp only [g]; nlinarith⟩
    · exact ⟨by rw [hf2 t (by linarith)]; exact hH2 _ (by linarith), by simp only [g]; nlinarith⟩
  have hpos : ∀ t, 9 / 32 < t → t < 23 / 32 → 0 < f t ∧ 0 < g t := fun t h1 h2 => by
    refine ⟨?_, by simp only [g]; nlinarith⟩
    rcases le_total t (1 / 2) with h | h
    · rw [hf1 t h]
      exact hH3 _ (by linarith)
    · rw [hf2 t h]
      exact hH3 _ (by linarith)
  have hgd : ∀ t, HasDerivAt g (-(2 * (t - 1 / 2) * (32 / 7) ^ 2)) t := fun t => by
    refine (((((hasDerivAt_id t).sub_const (1 / 2)).mul_const (32 / 7)).pow 2).const_sub
      1).congr_deriv ?_
    simp
    ring
  have hsign : ∀ t, 0 < f t ∧ 0 < g t ∨ f t < 0 ∧ g t < 0 ∨
      f t = 0 ∧ g t = 0 ∧ 0 < deriv f t * deriv g t := fun t => by
    rcases lt_trichotomy t (9 / 32) with h | rfl | h
    · exact Or.inr (Or.inl (hneg t (Or.inl h)))
    · refine Or.inr (Or.inr ⟨?_, by simp only [g]; norm_num, ?_⟩)
      · rw [hf1 _ (by norm_num), ← hH6]
        norm_num
      · have h1 : HasDerivAt f (8 * 8) (9 / 32) := by
          have h2 : HasDerivAt (fun t : ℝ => 8 * t - 2) 8 (9 / 32) := by
            simpa using ((hasDerivAt_id (9 / 32 : ℝ)).const_mul 8).sub_const 2
          have h3 : (8 * (9 / 32) - 2 : ℝ) = 1 / 4 := by norm_num
          refine (HasDerivAt.comp (9 / 32 : ℝ) (h₂ := H) (h3 ▸ hH5) h2).congr_of_eventuallyEq ?_
          filter_upwards [Iio_mem_nhds (show (9 / 32 : ℝ) < 1 / 2 by norm_num)] with s hs
          exact hf1 s hs.le
        rw [h1.deriv, (hgd _).deriv]
        norm_num
    rcases lt_trichotomy t (23 / 32) with h' | rfl | h'
    · exact Or.inl (hpos t h h')
    · refine Or.inr (Or.inr ⟨?_, by simp only [g]; norm_num, ?_⟩)
      · rw [hf2 _ (by norm_num), ← hH6]
        norm_num
      · have h1 : HasDerivAt f (8 * -8) (23 / 32) := by
          have h2 : HasDerivAt (fun t : ℝ => 6 - 8 * t) (-8) (23 / 32) := by
            simpa using ((hasDerivAt_id (23 / 32 : ℝ)).const_mul 8).const_sub 6
          have h3 : (6 - 8 * (23 / 32) : ℝ) = 1 / 4 := by norm_num
          refine (HasDerivAt.comp (23 / 32 : ℝ) (h₂ := H) (h3 ▸ hH5) h2).congr_of_eventuallyEq ?_
          filter_upwards [Ioi_mem_nhds (show (1 / 2 : ℝ) < 23 / 32 by norm_num)] with s hs
          exact hf2 s hs.le
        rw [h1.deriv, (hgd _).deriv]
        norm_num
    · exact Or.inr (Or.inl (hneg t (Or.inr h')))
  have hneg' : ∀ t ∉ Icc (1 / 4 : ℝ) (3 / 4), f t < 0 ∧ g t < 0 := fun t ht => hneg t (by
    rw [mem_Icc, not_and_or, not_le, not_le] at ht
    exact ht.imp (by intro; linarith) (by intro; linarith))
  have hsub : Metric.closedBall (0 : ℂ) (7 / 4) ×ˢ Icc (1 / 4 : ℝ) (3 / 4) ⊆
      Metric.ball 0 2 ×ˢ Ioo 0 1 := prod_mono (Metric.closedBall_subset_ball (by norm_num))
    (Icc_subset_Ioo (by norm_num) (by norm_num))
  obtain ⟨Θ, hΘ, hΘf⟩ := exists_isSupportedFamily_revolution hf hg
    (Metric.isOpen_ball.prod isOpen_Ioo) hsub (by norm_num)
    (fun t _ => ⟨(hf3 t).trans (by norm_num), (hg1 t).trans (by norm_num)⟩) hneg' hsign
  obtain ⟨Θ', hΘ', hinv⟩ := hΘ.exists_inverse
  obtain ⟨e, he, hes⟩ := exists_ballWindow
  have he' : IsWindow (Metric.ball 0 2 ×ˢ Ioo 0 1) (squeeze (7 / 32) (1 / 2) ∘ e) :=
    he.comp (contDiff_squeeze _ _) (injective_squeeze (by norm_num) _)
      (bijective_fderiv_squeeze (by norm_num) _) fun q hq => ⟨hq.1, by
        have := hq.2.1
        have := hq.2.2
        constructor <;> simp only [squeeze] <;> linarith⟩
  refine ⟨_, he'.comp (hΘ'.contDiff 1) (hΘ'.bijective 1).1 (hΘ'.bijective_fderiv 1)
    (hΘ'.mapsTo 1), ?_⟩
  have h1 : squeeze (7 / 32) (1 / 2) '' sphere = {q | ‖q.1‖ ^ 2 = g q.2} := by
    ext q
    constructor
    · rintro ⟨p, hp, rfl⟩
      have hp : ‖p.1‖ ^ 2 + p.2 ^ 2 = 1 := hp
      simp only [squeeze, g, mem_ofPred_eq]
      linarith
    · intro hq
      have hq : ‖q.1‖ ^ 2 = 1 - ((q.2 - 1 / 2) * (32 / 7)) ^ 2 := hq
      refine ⟨(q.1, (q.2 - 1 / 2) * (32 / 7)), ?_, Prod.ext rfl ?_⟩
      · show ‖q.1‖ ^ 2 + _ = _
        rw [hq, sub_add_cancel]
      · show 7 / 32 * ((q.2 - 1 / 2) * (32 / 7)) + 1 / 2 = q.2
        ring
  rw [image_comp, image_comp, hes, h1, ← hΘf, ← image_comp,
    show Θ' 1 ∘ Θ 1 = id from funext fun q => (hinv 1 q).1, image_id]
  ext q
  have h2 : f q.2 = H (2 - |8 * q.2 - 4|) := by
    rcases le_total q.2 (1 / 2) with h | h
    · rw [hf1 _ h, abs_of_nonpos (by linarith)]
      ring_nf
    · rw [hf2 _ h, abs_of_nonneg (by linarith)]
      ring_nf
  have h3 := sq_nonneg ‖q.1‖
  simp only [mem_ofPred_eq, h2]
  rcases lt_or_ge (2 - |8 * q.2 - 4|) (1 / 4) with h | h
  · refine iff_of_false (fun h' => (hH2 _ h).not_ge (h' ▸ h3)) fun h' => ?_
    rw [capProfile_of_le (by nlinarith [h'.1])] at h'
    nlinarith [h'.1, h'.2]
  · rw [hH1 _ (by linarith)]
    exact ⟨fun h' => ⟨by linarith, h'⟩, And.right⟩

/-- The points of the unit sphere are joined in it. -/
theorem joinedIn_sphere {x y : ℂ × ℝ} (hx : x ∈ sphere) (hy : y ∈ sphere) :
    JoinedIn sphere x y := by
  let L : WithLp 2 (ℂ × ℝ) ≃L[ℝ] ℂ × ℝ := WithLp.prodContinuousLinearEquiv 2 ℝ ℂ ℝ
  have hL : ∀ x, L.symm x ∈ Metric.sphere (0 : WithLp 2 (ℂ × ℝ)) 1 ↔ x ∈ sphere := fun x => by
    have h1 : ‖L.symm x‖ ^ 2 = ‖x.1‖ ^ 2 + x.2 ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      simp [L]
    rw [mem_sphere_zero_iff_norm, ← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, h1]
    rfl
  have hr : 1 < Module.rank ℝ (WithLp 2 (ℂ × ℝ)) := by
    rw [L.toLinearEquiv.rank_eq, rank_prod', Complex.rank_real_complex, Module.rank_self]
    norm_num
  have h1 := (isPathConnected_sphere hr 0 zero_le_one).joinedIn _ ((hL x).2 hx) _ ((hL y).2 hy)
  simpa using (h1.map L.continuous).mono
    (image_subset_iff.2 fun z hz => (hL _).1 ((L.symm_apply_apply z).symm ▸ hz))

/-- A sphere off the rest of a cylinder is `1` with one dot, and otherwise `0`. -/
theorem relation_of_sphere {W : DottedSurface C C} {e : ℂ × ℝ → ℂ × ℝ} (he : IsWindow (slab M) e)
    (hW : W.carrier = C.carrier ×ˢ univ ∪ e '' sphere) (hC : Disjoint (C.carrier ×ˢ univ) (range e))
    (hP : W.dots ⊆ e '' sphere) :
    Relation k (.single W 1 - if W.dots.ncard = 1 then .single (cylinder C) 1 else 0) := by
  have h1 : e ⁻¹' W.carrier = sphere := by
    ext q
    rw [mem_preimage, hW, mem_union, or_iff_right (disjoint_right.1 hC (mem_range_self q)),
      he.injective.mem_set_image]
  rcases lt_trichotomy W.dots.ncard 1 with h | h | h
  · rw [if_neg h.ne, sub_zero]
    have h2 : W.dots = ∅ := (ncard_eq_zero W.finite_dots).1 (Nat.lt_one_iff.1 h)
    exact .sphere W e he ⟨h1, by rw [h2, preimage_empty]⟩
  · rw [if_pos h]
    obtain ⟨x, hx⟩ := ncard_eq_one.1 h
    obtain ⟨y, hy, rfl⟩ := hP (hx ▸ mem_singleton x)
    refine .dottedSphere W (cylinder C) e he y ⟨h1, ?_⟩ ⟨preimage_eq_empty hC, preimage_empty⟩
      ⟨?_, ?_⟩
    · rw [hx, ← image_singleton, preimage_image_eq _ he.injective]
    · rw [hW, union_sdiff_distrib, sdiff_eq_empty.2 (image_subset_range _ _), union_empty]
      rfl
    · rw [hx, sdiff_eq_empty.2 (singleton_subset_iff.2 (mem_range_self y))]
      exact (empty_sdiff _).symm
  · rw [if_neg h.ne', sub_zero]
    obtain ⟨p, hp, q, hq, hpq⟩ := (one_lt_ncard W.finite_dots).1 h
    refine .twoDots W p q hp hq hpq ?_
    obtain ⟨x, hx, rfl⟩ := hP hp
    obtain ⟨y, hy, rfl⟩ := hP hq
    exact ((joinedIn_sphere hx hy).map he.contDiff.continuous).mono (hW ▸ subset_union_right)

end FurtherNotions.AnnularCobordism
