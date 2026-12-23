/-
The image of a framed tangle and of its ribbon under a diffeomorphism of space.
-/
import Canon.Lemmas.FurtherNotions.RelativeHandlebody.Standard
import Canon.Lemmas.Tangle.MapImage

/-!
# Framed tangles moved by a diffeomorphism

A diffeomorphism of space that keeps the box of a framed tangle, and moves the ends of the tangle
along the two lines on which the ends lie, carries the framed tangle to a framed tangle.  The
framing vectors are moved by the differential.

## Main definitions

* `FurtherNotions.KirbySteps.IsMovedTo Φ T T'`: the framed tangle `T'` is the image of `T` under `Φ`.

## Main results

* `FurtherNotions.KirbySteps.exists_isMovedTo`: the image exists.
* `FurtherNotions.KirbySteps.IsMovedTo.isThin`: the image of a thin ribbon is a thin ribbon, when `Φ` is
  affine along the segments of the ribbon.
-/

open Set Function TangleB
open scoped ContDiff

noncomputable section

namespace FurtherNotions.KirbySteps

open RelativeHandlebody

variable {a c : ℕ} {T T' : FramedTangleB a c} {Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}

/-- The framed tangle `T'` is the image of `T` under the diffeomorphism `Φ` and its differential. -/
structure IsMovedTo (Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (T T' : FramedTangleB a c) : Prop where
  contDiff : ContDiff ℝ ∞ Φ
  injective : Injective Φ
  injective_fderiv : ∀ p, Injective (fderiv ℝ Φ p)
  width_eq : T'.width = T.width
  height_eq : T'.height = T.height
  arc : ∀ i t, T'.arc i t = Φ (T.arc i t)
  circle : ∀ j t, T'.circle j t = Φ (T.circle j t)
  arcFrame : ∀ i t, T'.arcFrame i t = fderiv ℝ Φ (T.arc i t) (T.arcFrame i t)
  circleFrame : ∀ j t, T'.circleFrame j t = fderiv ℝ Φ (T.circle j t) (T.circleFrame j t)

/-- The velocity of the image of a curve. -/
theorem deriv_comp_curve (hΦ : ContDiff ℝ ∞ Φ) {γ : ℝ → ℝ × ℝ × ℝ} (hγ : ContDiff ℝ ∞ γ) (t : ℝ) :
    deriv (fun s => Φ (γ s)) t = fderiv ℝ Φ (γ t) (deriv γ t) :=
  ((hΦ.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
    (hγ.differentiable (by simp) t).hasDerivAt).deriv

/-- **The image of a framed tangle** under a diffeomorphism that keeps the box and moves the ends
along the lines on which they lie. -/
theorem exists_isMovedTo (T : FramedTangleB a c) (hΦ : ContDiff ℝ ∞ Φ) (hinj : Injective Φ)
    (hd : ∀ p, Injective (fderiv ℝ Φ p))
    (hbox : ∀ p ∈ T.carrier, p ∈ openBox T.width T.height → Φ p ∈ openBox T.width T.height)
    (hends : ∀ p ∈ T.carrier, p ∈ endLines T.width T.height →
      Φ p ∈ endLines T.width T.height ∧ fderiv ℝ Φ p (0, -1, 0) = (0, -1, 0)) :
    ∃ T' : FramedTangleB a c, IsMovedTo Φ T T' := by
  have hz : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have ho : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have h0 := fun i => hends _ (T.toTangleB.arc_mem_carrier i hz) (T.arc_zero_mem i)
  have h1 := fun i => hends _ (T.toTangleB.arc_mem_carrier i ho) (T.arc_one_mem i)
  have hne : ∀ p v, v ≠ 0 → fderiv ℝ Φ p v ≠ 0 := fun p v hv h =>
    hv (hd p (by rw [h, map_zero]))
  have htan : ∀ p ν v, (∀ r : ℝ, ν ≠ r • v) → ∀ r : ℝ, fderiv ℝ Φ p ν ≠ r • fderiv ℝ Φ p v :=
    fun p ν v h r e => h r (hd p (by rw [e, map_smul]))
  refine ⟨{
    width := T.width
    height := T.height
    width_pos := T.width_pos
    height_pos := T.height_pos
    arc := fun i t => Φ (T.arc i t)
    circle := fun j t => Φ (T.circle j t)
    arc_contDiff := fun i => hΦ.comp (T.arc_contDiff i)
    circle_contDiff := fun j => hΦ.comp (T.circle_contDiff j)
    circle_periodic := fun j t => congrArg Φ (T.circle_periodic j t)
    arc_deriv_ne_zero := fun i t ht => by
      rw [deriv_comp_curve hΦ (T.arc_contDiff i)]
      exact hne _ _ (T.arc_deriv_ne_zero i t ht)
    circle_deriv_ne_zero := fun j t => by
      rw [deriv_comp_curve hΦ (T.circle_contDiff j)]
      exact hne _ _ (T.circle_deriv_ne_zero j t)
    arc_injective := fun i i' t ht t' ht' h => T.arc_injective i i' t ht t' ht' (hinj h)
    circle_injective := fun j j' t ht t' ht' h => T.circle_injective j j' t ht t' ht' (hinj h)
    arc_ne_circle := fun i j t ht t' h => T.arc_ne_circle i j t ht t' (hinj h)
    arc_mem_openBox := fun i t ht =>
      hbox _ (T.toTangleB.arc_mem_carrier i (Ioo_subset_Icc_self ht)) (T.arc_mem_openBox i t ht)
    circle_mem_openBox := fun j t =>
      hbox _ (T.toTangleB.circle_mem_carrier j t) (T.circle_mem_openBox j t)
    arc_zero_mem := fun i => (h0 i).1
    arc_one_mem := fun i => (h1 i).1
    arcFrame := fun i t => fderiv ℝ Φ (T.arc i t) (T.arcFrame i t)
    circleFrame := fun j t => fderiv ℝ Φ (T.circle j t) (T.circleFrame j t)
    arcFrame_not_tangent := fun i t ht r => by
      rw [deriv_comp_curve hΦ (T.arc_contDiff i)]
      exact htan _ _ _ (T.arcFrame_not_tangent i t ht) r
    arcFrame_zero := fun i => by
      rw [T.arcFrame_zero]
      exact (h0 i).2
    arcFrame_one := fun i => by
      rw [T.arcFrame_one]
      exact (h1 i).2
    arcFrame_contDiff := fun i =>
      ((hΦ.fderiv_right (m := ∞) (by simp)).comp (T.arc_contDiff i)).clm_apply
        (T.arcFrame_contDiff i)
    circleFrame_not_tangent := fun j t r => by
      rw [deriv_comp_curve hΦ (T.circle_contDiff j)]
      exact htan _ _ _ (T.circleFrame_not_tangent j t) r
    circleFrame_periodic := fun j t => by
      show fderiv ℝ Φ (T.circle j (t + 1)) (T.circleFrame j (t + 1)) = _
      rw [T.circle_periodic j t, T.circleFrame_periodic j t]
    circleFrame_contDiff := fun j =>
      ((hΦ.fderiv_right (m := ∞) (by simp)).comp (T.circle_contDiff j)).clm_apply
        (T.circleFrame_contDiff j) },
    hΦ, hinj, hd, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

namespace IsMovedTo

/-- The oriented image of the image. -/
theorem orientedCarrier_eq (h : IsMovedTo Φ T T') : T'.toTangleB.orientedCarrier =
    (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => (Φ q.1, fderiv ℝ Φ q.1 q.2)) ''
      T.toTangleB.orientedCarrier := by
  have ha : ∀ i t, deriv (T'.arc i) t = fderiv ℝ Φ (T.arc i t) (deriv (T.arc i) t) := fun i t => by
    rw [← deriv_comp_curve h.contDiff (T.arc_contDiff i), funext (h.arc i)]
  have hc : ∀ j t, deriv (T'.circle j) t = fderiv ℝ Φ (T.circle j t) (deriv (T.circle j) t) :=
    fun j t => by
      rw [← deriv_comp_curve h.contDiff (T.circle_contDiff j), funext (h.circle j)]
  ext q
  constructor
  · rintro (⟨i, t, ht, k, hk, rfl⟩ | ⟨j, t, k, hk, rfl⟩)
    · exact ⟨_, Or.inl ⟨i, t, ht, k, hk, rfl⟩, by simp only [ha, h.arc, map_smul]⟩
    · exact ⟨_, Or.inr ⟨j, t, k, hk, rfl⟩, by simp only [hc, h.circle, map_smul]⟩
  · rintro ⟨_, ⟨i, t, ht, k, hk, rfl⟩ | ⟨j, t, k, hk, rfl⟩, rfl⟩
    · exact Or.inl ⟨i, t, ht, k, hk, by simp only [ha, h.arc, map_smul]⟩
    · exact Or.inr ⟨j, t, k, hk, by simp only [hc, h.circle, map_smul]⟩

/-- The framing of the image. -/
theorem framing_eq (h : IsMovedTo Φ T T') : T'.framing =
    (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => (Φ q.1, fderiv ℝ Φ q.1 q.2)) '' T.framing := by
  ext q
  constructor
  · rintro (⟨i, t, ht, rfl⟩ | ⟨j, t, rfl⟩)
    · exact ⟨_, Or.inl ⟨i, t, ht, rfl⟩, by simp only [h.arcFrame, h.arc]⟩
    · exact ⟨_, Or.inr ⟨j, t, rfl⟩, by simp only [h.circleFrame, h.circle]⟩
  · rintro ⟨_, ⟨i, t, ht, rfl⟩ | ⟨j, t, rfl⟩, rfl⟩
    · exact Or.inl ⟨i, t, ht, by simp only [h.arcFrame, h.arc]⟩
    · exact Or.inr ⟨j, t, by simp only [h.circleFrame, h.circle]⟩

variable {ε : ℝ} (h : IsMovedTo Φ T T')
  (haff : ∀ q ∈ T.framing, ∀ r, |r| ≤ ε → Φ (q.1 + r • q.2) = Φ q.1 + r • fderiv ℝ Φ q.1 q.2)
include h haff

/-- The ribbon of the image is the image of the ribbon. -/
theorem mem_ribbon_iff {p : Space} : p ∈ ribbon ε T' ↔
    ∃ p' ∈ ribbon ε T, (p 0, p 1, p 2) = Φ (p' 0, p' 1, p' 2) := by
  constructor
  · rintro ⟨q, hq, r, hr, e⟩
    rw [h.framing_eq] at hq
    obtain ⟨q, hq, rfl⟩ := hq
    refine ⟨!₂[(q.1 + r • q.2).1, (q.1 + r • q.2).2.1, (q.1 + r • q.2).2.2],
      ⟨q, hq, r, hr, rfl⟩, ?_⟩
    rw [e]
    exact (haff q hq r hr).symm
  · rintro ⟨p', ⟨q, hq, r, hr, e'⟩, e⟩
    refine ⟨(Φ q.1, fderiv ℝ Φ q.1 q.2), ?_, r, hr, ?_⟩
    · rw [h.framing_eq]
      exact mem_image_of_mem _ hq
    · rw [e, e', haff q hq r hr]

/-- The differential is constant along the segments of the ribbon. -/
theorem fderiv_eq (hε : 0 < ε) {q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} (hq : q ∈ T.framing) {r : ℝ}
    (hr : |r| ≤ ε) : fderiv ℝ Φ (q.1 + r • q.2) q.2 = fderiv ℝ Φ q.1 q.2 := by
  have hr' : r ∈ Icc (-ε) ε := abs_le.1 hr
  have h1 : HasDerivAt (fun r : ℝ => Φ (q.1 + r • q.2)) (fderiv ℝ Φ (q.1 + r • q.2) q.2) r := by
    have h2 : HasDerivAt (fun r : ℝ => q.1 + r • q.2) q.2 r := by
      simpa using ((hasDerivAt_id r).smul_const q.2).const_add q.1
    exact (h.contDiff.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt r h2
  have h3 : HasDerivAt (fun r : ℝ => Φ q.1 + r • fderiv ℝ Φ q.1 q.2) (fderiv ℝ Φ q.1 q.2) r := by
    simpa using ((hasDerivAt_id r).smul_const (fderiv ℝ Φ q.1 q.2)).const_add (Φ q.1)
  exact (uniqueDiffOn_Icc (by linarith) r hr').eq_deriv _ (h1.hasDerivWithinAt.congr
    (fun x hx => (haff q hq x (abs_le.2 hx)).symm) (haff q hq r hr).symm) h3.hasDerivWithinAt

/-- A curve in the ribbon of the image is immersed transversally to the segments where the curve in
the given ribbon is. -/
theorem deriv_add_eq (hε : 0 < ε) {γ ν γ' ν' : ℝ → ℝ × ℝ × ℝ} (hγ : ContDiff ℝ ∞ γ)
    (hν : ContDiff ℝ ∞ ν) (hγ' : ContDiff ℝ ∞ γ') (hν' : ContDiff ℝ ∞ ν') {s : Set ℝ}
    (hs : UniqueDiffOn ℝ s) (hγΦ : ∀ t ∈ s, γ' t = Φ (γ t))
    (hνΦ : ∀ t ∈ s, ν' t = fderiv ℝ Φ (γ t) (ν t)) (hmem : ∀ t ∈ s, (γ t, ν t) ∈ T.framing)
    {t r x : ℝ} (ht : t ∈ s) (hr : |r| ≤ ε) (e : deriv γ' t + r • deriv ν' t = x • ν' t) :
    deriv γ t + r • deriv ν t = x • ν t := by
  have hd : ∀ {f : ℝ → ℝ × ℝ × ℝ}, ContDiff ℝ ∞ f → HasDerivAt f (deriv f t) t := fun hf =>
    (hf.differentiable (by simp) t).hasDerivAt
  have h1 : HasDerivWithinAt (fun t => γ' t + r • ν' t) (deriv γ' t + r • deriv ν' t) s t :=
    ((hd hγ').add ((hd hν').const_smul r)).hasDerivWithinAt
  have h2 : HasDerivAt (fun t => Φ (γ t + r • ν t))
      (fderiv ℝ Φ (γ t + r • ν t) (deriv γ t + r • deriv ν t)) t :=
    (h.contDiff.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
      ((hd hγ).add ((hd hν).const_smul r))
  have h3 : ∀ t ∈ s, γ' t + r • ν' t = Φ (γ t + r • ν t) := fun t ht => by
    rw [hγΦ t ht, hνΦ t ht]
    exact (haff _ (hmem t ht) r hr).symm
  have h4 := (hs t ht).eq_deriv _ h1 (h2.hasDerivWithinAt.congr h3 (h3 t ht))
  rw [e, hνΦ t ht, ← h.fderiv_eq haff hε (hmem t ht) hr, ← map_smul] at h4
  exact (h.injective_fderiv _ h4).symm

/-- **The image of a thin ribbon is thin.** -/
theorem isThin (hT : IsThin ε T)
    (hbox : ∀ p ∈ ribbon ε T, 0 < (Φ (p 0, p 1, p 2)).1 ∧ (Φ (p 0, p 1, p 2)).1 < T.width ∧
      |(Φ (p 0, p 1, p 2)).2.1| < 1 ∧ 0 ≤ (Φ (p 0, p 1, p 2)).2.2 ∧
      (Φ (p 0, p 1, p 2)).2.2 ≤ T.height) : IsThin ε T' where
  pos := hT.pos
  mem_box p hp := by
    obtain ⟨p', hp', e⟩ := (h.mem_ribbon_iff haff).1 hp
    have := hbox p' hp'
    rw [← e] at this
    rw [h.width_eq, h.height_eq]
    exact this
  injective q hq q' hq' r r' hr hr' e := by
    rw [h.framing_eq] at hq hq'
    obtain ⟨q, hq, rfl⟩ := hq
    obtain ⟨q', hq', rfl⟩ := hq'
    simp only at e
    rw [← haff q hq r hr, ← haff q' hq' r' hr'] at e
    obtain ⟨rfl, rfl⟩ := hT.injective q hq q' hq' r r' hr hr' (h.injective e)
    exact ⟨rfl, rfl⟩
  arc_immersed i t ht r hr x e := hT.arc_immersed i t ht r hr x <|
    h.deriv_add_eq haff hT.pos (T.arc_contDiff i) (T.arcFrame_contDiff i) (T'.arc_contDiff i)
      (T'.arcFrame_contDiff i) (uniqueDiffOn_Icc zero_lt_one) (fun t _ => h.arc i t)
      (fun t _ => h.arcFrame i t) (fun t ht => Or.inl ⟨i, t, ht, rfl⟩) ht hr e
  circle_immersed j t r hr x e := hT.circle_immersed j t r hr x <|
    h.deriv_add_eq haff hT.pos (T.circle_contDiff j) (T.circleFrame_contDiff j)
      (T'.circle_contDiff j) (T'.circleFrame_contDiff j) uniqueDiffOn_univ (fun t _ => h.circle j t)
      (fun t _ => h.circleFrame j t) (fun t _ => Or.inr ⟨j, t, rfl⟩) (mem_univ t) hr e

end IsMovedTo

end FurtherNotions.KirbySteps

end
