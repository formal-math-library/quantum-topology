/-
The two cylinders of a standard cobordism as parts of the product of the line with its ends.
-/
import Canon.Lemmas.TopologicalTheories.Excision.StandardEnds
import Canon.Lemmas.FurtherProofs.Excision.StandardFrame.ProductPiece

/-!
# The two sides of a standard cobordism

The early end of a standard cobordism embeds the line times the complement of the tori, and at
negative times all of the manifold; the late end embeds all of the manifold at positive times.  On
the neck both are read through the square.

## Main results

* `FarTopology.Excision.isProductPart_left`, `FarTopology.Excision.isProductPart_right`.
* `FarTopology.Excision.neck_eq_left`, `FarTopology.Excision.neck_eq_right`: the neck on the sides.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace FarTopology.Excision

variable {X X' : TwistedLink} {D : TorusExcision X X'} (S : D.StandardCobordism)

/-- The points of the neck over the axes are off the first piece. -/
theorem neck_ne_body {θ : Circle × Circle} {z : ℂ} (hz : (z ^ 2).im = 0) {t : ℝ} {y : X.Y}
    (hy : y ∉ D.tori) : S.neck (θ, z) ≠ S.body (t, y) := fun h =>
  S.neck_notMem θ z hz ⟨(t, y), ⟨trivial, hy⟩, h.symm⟩

/-- The first piece is embedded. -/
theorem body_eq_body_iff {t t' : ℝ} {y y' : X.Y} (hy : y ∉ D.tori) (hy' : y' ∉ D.tori) :
    S.body (t, y) = S.body (t', y') ↔ t = t' ∧ y = y' :=
  (S.injOn_body.eq_iff (show (t, y) ∈ univ ×ˢ D.toriᶜ from ⟨trivial, hy⟩)
    (show (t', y') ∈ univ ×ˢ D.toriᶜ from ⟨trivial, hy'⟩)).trans Prod.mk_inj

/-- On the first piece the surface is the line times the link. -/
theorem body_mem_surface_iff {t : ℝ} {y : X.Y} (hy : y ∉ D.tori) :
    S.body (t, y) ∈ S.surface ↔ y ∈ X.link := by
  refine ⟨?_, fun h => ⟨(t, y), ⟨trivial, h⟩, rfl⟩⟩
  rintro ⟨⟨t', y'⟩, ⟨-, hy'⟩, e⟩
  exact ((body_eq_body_iff S (D.isCollarPair.notMem_coreTori_of_mem_link hy') hy).1 e).2 ▸ hy'

/-- The surface misses the neck. -/
theorem neck_notMem_surface (q : (Circle × Circle) × ℂ) : S.neck q ∉ S.surface := by
  obtain ⟨θ, z⟩ := q
  by_cases hz : (z ^ 2).im = 0
  · rintro ⟨⟨t, y⟩, ⟨-, hy⟩, e⟩
    exact neck_ne_body S hz (D.isCollarPair.notMem_coreTori_of_mem_link hy) e.symm
  · rw [S.neck_eq θ z hz, body_mem_surface_iff S (D.isCollarPair.notMem_coreTori _ θ hz)]
    exact disjoint_left.1 (D.isCollarPair.1 _).2.2.2.1 ⟨_, rfl⟩

/-- The early tori lie over the imaginary rays. -/
theorem im_sq_left (k : Fin 2) (t : ℝ) :
    (((if k = 0 then Complex.I else -Complex.I) * (Real.sqrt |t| : ℂ)) ^ 2).im = 0 := by
  split_ifs <;> simp [mul_pow, ← Complex.ofReal_pow]

/-- The early end embeds its part. -/
theorem isProductPart_left :
    IsProductPart S.left {q | q.1 < 0 ∨ q.2 ∉ D.tori} X.link S.surface where
  injOn := by
    rintro ⟨t, y⟩ h ⟨t', y'⟩ h' e
    by_cases hy : y ∈ D.tori <;> by_cases hy' : y' ∈ D.tori
    · obtain ⟨k, θ, rfl⟩ := mem_iUnion.1 hy
      obtain ⟨k', θ', rfl⟩ := mem_iUnion.1 hy'
      have ht : t < 0 := h.resolve_right (not_not.2 hy)
      have ht' : t' < 0 := h'.resolve_right (not_not.2 hy')
      change S.left (t, D.collar k (θ, 0)) = S.left (t', D.collar k' (θ', 0)) at e
      rw [left_of_core, left_of_core] at e
      obtain ⟨hθ, hz⟩ := Prod.ext_iff.1 (S.injective_neck e)
      have h1 := congrArg Complex.im hz
      have hp := Real.sqrt_pos.2 (abs_pos.2 ht.ne)
      have hp' := Real.sqrt_pos.2 (abs_pos.2 ht'.ne)
      obtain ⟨rfl, h2⟩ : k = k' ∧ Real.sqrt |t| = Real.sqrt |t'| := by
        fin_cases k <;> fin_cases k' <;> simp at h1 ⊢ <;> linarith
      rw [Real.sqrt_inj (abs_nonneg _) (abs_nonneg _), abs_of_neg ht, abs_of_neg ht', neg_inj] at h2
      exact Prod.ext h2 (congrArg (fun q => D.collar k (q, 0)) hθ)
    · obtain ⟨k, θ, rfl⟩ := mem_iUnion.1 hy
      rw [left_of_off S t' hy'] at e
      exact absurd ((left_of_core S t k θ).symm.trans e) (neck_ne_body S (im_sq_left k t) hy')
    · obtain ⟨k, θ, rfl⟩ := mem_iUnion.1 hy'
      rw [left_of_off S t hy] at e
      exact absurd ((left_of_core S t' k θ).symm.trans e.symm)
        (neck_ne_body S (im_sq_left k t') hy)
    · rw [left_of_off S t hy, left_of_off S t' hy'] at e
      exact Prod.mk_inj.2 ((body_eq_body_iff S hy hy').1 e)
  isLocalDiffeomorphAt := by
    rintro ⟨t, y⟩ h
    by_cases hy : y ∈ D.tori
    · exact isLocalDiffeomorphAt_left S (h.resolve_right (not_not.2 hy)) y
    · refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
        (S.isLocalDiffeomorphOn_body ⟨(t, y), ⟨trivial, hy⟩⟩) ?_
      filter_upwards [continuous_snd.continuousAt.eventually
        ((isClosed_tori D).isOpen_compl.mem_nhds hy)] with q hq
      exact (left_of_off S q.1 hq).symm
  mem_iff := by
    rintro ⟨t, y⟩ -
    by_cases hy : y ∈ D.tori
    · refine iff_of_false ?_ fun h => D.isCollarPair.notMem_coreTori_of_mem_link h hy
      obtain ⟨k, θ, rfl⟩ := mem_iUnion.1 hy
      exact (left_of_core S t k θ).symm ▸ neck_notMem_surface S _
    · rw [left_of_off S t hy, body_mem_surface_iff S hy]

/-- The late end embeds its part. -/
theorem isProductPart_right :
    IsProductPart S.right {q | 0 < q.1} X'.link S.surface where
  injOn _ hp _ hq := injOn_standardRight S ⟨hp, trivial⟩ ⟨hq, trivial⟩
  isLocalDiffeomorphAt q hq := isLocalDiffeomorphAt_right S hq q.2
  mem_iff := by
    rintro ⟨t, y⟩ -
    by_cases hy : y ∈ D.symm.tori
    · refine iff_of_false ?_ fun h => D.isCollarPair'.notMem_coreTori_of_mem_link h hy
      obtain ⟨k, θ, rfl⟩ := mem_iUnion.1 hy
      exact (right_of_core S t k θ).symm ▸ neck_notMem_surface S _
    · rw [right_of_off S t hy, body_mem_surface_iff S (D.mapsTo_uncut hy)]
      have h1 : D.uncut y ∈ X.link → y ∈ X'.link := fun h =>
        D.image_link.subset ⟨_, h, D.cut_uncut y hy⟩
      have h2 : y ∈ X'.link → D.uncut y ∈ X.link := fun h =>
        D.symm.image_link.subset ⟨_, h, rfl⟩
      exact ⟨h1, h2⟩

/-- The neck on the early side. -/
theorem neck_eq_left (θ : Circle × Circle) {z : ℂ} (hz : (z ^ 2).re < 0 ∨ (z ^ 2).im ≠ 0) :
    S.neck (θ, z) =
      S.left ((z ^ 2).re, D.collar (if 0 < z.im then 0 else 1) (θ, (z ^ 2).im)) := by
  by_cases him : (z ^ 2).im = 0
  · have ht := hz.resolve_right (not_not.2 him)
    rw [left_collar_eq_neck S ht]
    refine congrArg S.neck (Prod.ext rfl ?_)
    have hre : 0 < (-(⟨(z ^ 2).re, (z ^ 2).im⟩ : ℂ)).re := by simpa using ht
    have h0 := re_sqrt_pos hre
    have hI : (if (if 0 < z.im then (0 : Fin 2) else 1) = 0 then Complex.I else -Complex.I) ^ 2 =
        -1 := by
      split_ifs <;> simp
    have hsq : ((if (if 0 < z.im then (0 : Fin 2) else 1) = 0 then Complex.I else -Complex.I) *
        Complex.sqrt (-⟨(z ^ 2).re, (z ^ 2).im⟩)) ^ 2 = z ^ 2 := by
      rw [mul_pow, hI, Complex.sqrt, show ((2 : ℂ)⁻¹) = ((2 : ℕ) : ℂ)⁻¹ by norm_num,
        Complex.cpow_nat_inv_pow _ two_ne_zero]
      simp
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with h | h
    · exact h.symm
    · exfalso
      generalize Complex.sqrt (-⟨(z ^ 2).re, (z ^ 2).im⟩) = w at h h0
      have h1 := congrArg Complex.im h
      by_cases h2 : 0 < z.im <;> simp [h2] at h1 <;> linarith
  · rw [S.neck_eq θ z him, left_of_off S _ (D.isCollarPair.notMem_coreTori _ θ him)]

/-- The neck on the late side. -/
theorem neck_eq_right (θ : Circle × Circle) {z : ℂ} (hz : 0 < (z ^ 2).re) :
    S.neck (θ, z) =
      S.right ((z ^ 2).re, D.collar' (if z.re < 0 then 0 else 1) (θ, (z ^ 2).im)) := by
  rw [right_collar_eq_neck S hz]
  refine congrArg S.neck (Prod.ext rfl ?_)
  have h0 := re_sqrt_pos (a := ⟨(z ^ 2).re, (z ^ 2).im⟩) hz
  have hI : (if (if z.re < 0 then (0 : Fin 2) else 1) = 0 then (-1 : ℂ) else 1) ^ 2 = 1 := by
    split_ifs <;> simp
  have hsq : ((if (if z.re < 0 then (0 : Fin 2) else 1) = 0 then (-1 : ℂ) else 1) *
      Complex.sqrt ⟨(z ^ 2).re, (z ^ 2).im⟩) ^ 2 = z ^ 2 := by
    rw [mul_pow, hI, Complex.sqrt, show ((2 : ℂ)⁻¹) = ((2 : ℕ) : ℂ)⁻¹ by norm_num,
      Complex.cpow_nat_inv_pow _ two_ne_zero, one_mul]
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with h | h
  · exact h.symm
  · exfalso
    generalize Complex.sqrt ⟨(z ^ 2).re, (z ^ 2).im⟩ = w at h h0
    have h1 := congrArg Complex.re h
    by_cases h2 : z.re < 0 <;> simp [h2] at h1 <;> linarith

/-- The common points of the neck and of the early side. -/
theorem eq_of_neck_eq_left {θ : Circle × Circle} {z : ℂ} {t : ℝ} {y : X.Y}
    (h : t < 0 ∨ y ∉ D.tori) (e : S.neck (θ, z) = S.left (t, y)) :
    ((z ^ 2).re < 0 ∨ (z ^ 2).im ≠ 0) ∧ t = (z ^ 2).re ∧
      y = D.collar (if 0 < z.im then 0 else 1) (θ, (z ^ 2).im) := by
  have hz : (z ^ 2).re < 0 ∨ (z ^ 2).im ≠ 0 := by
    by_cases hy : y ∈ D.tori
    · obtain ⟨k, θ', rfl⟩ := mem_iUnion.1 hy
      have ht : t < 0 := h.resolve_right (not_not.2 hy)
      have h1 := congrArg Prod.snd (S.injective_neck (e.trans (left_of_core S t k θ')))
      left
      rw [show z = _ from h1]
      split_ifs <;> simpa [mul_pow, ← Complex.ofReal_pow] using ht.ne
    · refine Or.inr fun h0 => neck_ne_body S h0 hy (e.trans (left_of_off S t hy))
  have hm : (z ^ 2).re < 0 ∨ D.collar (if 0 < z.im then 0 else 1) (θ, (z ^ 2).im) ∉ D.tori :=
    hz.imp_right fun h => D.isCollarPair.notMem_coreTori _ θ h
  exact ⟨hz, Prod.mk_inj.1 ((isProductPart_left S).injOn h hm (e.symm.trans (neck_eq_left S θ hz)))⟩

/-- The common points of the neck and of the late side. -/
theorem eq_of_neck_eq_right {θ : Circle × Circle} {z : ℂ} {t : ℝ} {y : X'.Y} (h : 0 < t)
    (e : S.neck (θ, z) = S.right (t, y)) :
    0 < (z ^ 2).re ∧ t = (z ^ 2).re ∧
      y = D.collar' (if z.re < 0 then 0 else 1) (θ, (z ^ 2).im) := by
  have hz : 0 < (z ^ 2).re := by
    by_cases hy : y ∈ D.symm.tori
    · obtain ⟨k, θ', rfl⟩ := mem_iUnion.1 hy
      have h1 := congrArg Prod.snd (S.injective_neck (e.trans (right_of_core S t k θ')))
      rw [show z = _ from h1]
      split_ifs <;> simpa [mul_pow, ← Complex.ofReal_pow] using h.ne'
    · have e' := e.trans (right_of_off S t hy)
      have h0 : (z ^ 2).im ≠ 0 := fun h0 => neck_ne_body S h0 (D.mapsTo_uncut hy) e'
      rw [S.neck_eq θ z h0] at e'
      exact ((body_eq_body_iff S (D.isCollarPair.notMem_coreTori _ θ h0)
        (D.mapsTo_uncut hy)).1 e').1 ▸ h
  exact ⟨hz, Prod.mk_inj.1
    ((isProductPart_right S).injOn h hz (e.symm.trans (neck_eq_right S θ hz)))⟩

/-- The common points of the two sides. -/
theorem eq_of_left_eq_right {t t' : ℝ} {y : X.Y} {y' : X'.Y} (h : t < 0 ∨ y ∉ D.tori) (h' : 0 < t')
    (e : S.left (t, y) = S.right (t', y')) : t = t' ∧ y ∉ D.tori ∧ y' = D.cut y := by
  by_cases hy' : y' ∈ D.symm.tori
  · obtain ⟨k, θ, rfl⟩ := mem_iUnion.1 hy'
    obtain ⟨h1, -⟩ := eq_of_neck_eq_left S h ((right_of_core S t' k θ).symm.trans e.symm)
    exfalso
    split_ifs at h1 <;> simp [← Complex.ofReal_pow] at h1 <;> linarith [abs_nonneg t']
  · have e' := e.trans (right_of_off S t' hy')
    by_cases hy : y ∈ D.tori
    · obtain ⟨k, θ, rfl⟩ := mem_iUnion.1 hy
      exact absurd ((left_of_core S t k θ).symm.trans e')
        (neck_ne_body S (im_sq_left k t) (D.mapsTo_uncut hy'))
    · rw [left_of_off S t hy] at e'
      obtain ⟨rfl, rfl⟩ := (body_eq_body_iff S hy (D.mapsTo_uncut hy')).1 e'
      exact ⟨rfl, hy, (D.cut_uncut y' hy').symm⟩

end FarTopology.Excision
