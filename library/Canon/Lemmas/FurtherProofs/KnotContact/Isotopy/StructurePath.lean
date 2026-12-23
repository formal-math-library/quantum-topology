/-
Any two admissible almost complex structures are joined by a path.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Cobordism.Exists
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.Invariance
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Paths of admissible structures

If `J` and `J'` are complex structures compatible with `dp ∧ dq`, then so is `N J' N⁻¹` for every
`N = a J + b J'` with `a`, `b` not negative and not both zero.  It is `J` for `a = b` and `J'` for
`a = 0`, so it joins the two.

## Main definitions

* `KnotContact.between a b J J'`: the structure `N J' N⁻¹`.

## Main results

* `KnotContact.IsCompatible.conjugate`: it is compatible with `dp ∧ dq`.
* `KnotContact.exists_isStructurePath`: a path joins any two admissible structures.
-/

open Set
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace KnotContact

section Linear

variable {J J' : Phase →L[ℝ] Phase} {a b : ℝ}

/-- A compatible structure is skew for `dp ∧ dq`. -/
theorem IsCompatible.pairing_apply_left (hJ : IsCompatible J) (u v : Phase) :
    liouvillePairing (J u) v = -liouvillePairing u (J v) := by
  rw [← hJ.pairing_map u, hJ.apply_apply, liouvillePairing_neg_right, neg_neg]

/-- Between two compatible structures `J`, `J'` lies the compatible structure `N J' N⁻¹`, where
`N = a J + b J'` with `a`, `b` not negative and not both zero. -/
theorem IsCompatible.conjugate {J J' : Phase →L[ℝ] Phase} (hJ : IsCompatible J)
    (hJ' : IsCompatible J') {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a + b) :
    (a • J + b • J').IsInvertible ∧
      IsCompatible ((a • J + b • J').comp (J'.comp (a • J + b • J').inverse)) := by
  have hinv : (a • J + b • J').IsInvertible := by
    refine isInvertible_of_injective fun v hv => ?_
    by_contra hne
    have h1 : liouvillePairing v ((a • J + b • J') v) = 0 := by rw [hv]; simp [liouvillePairing]
    simp only [add_apply, smul_apply, liouvillePairing_add_right,
      liouvillePairing_smul_right] at h1
    have h2 := hJ.pairing_pos v hne
    have h3 := hJ'.pairing_pos v hne
    rcases ha.eq_or_lt with rfl | ha'
    · nlinarith
    · nlinarith [mul_nonneg hb h3.le, mul_pos ha' h2]
  have hsurj (v : Phase) : ∃ u, (a • J + b • J') u = v := ⟨_, hinv.self_apply_inverse v⟩
  refine ⟨hinv, ⟨fun v => ?_, fun v hv => ?_⟩, fun v w => ?_⟩
  · obtain ⟨u, rfl⟩ := hsurj v
    simp only [ContinuousLinearMap.comp_apply, hinv.inverse_apply_self, hJ'.apply_apply, map_neg]
  · obtain ⟨u, rfl⟩ := hsurj v
    have hu : u ≠ 0 := by
      rintro rfl
      exact hv (map_zero _)
    have h1 := hJ'.pairing_pos u hu
    have h2 := hJ.pairing_pos u hu
    have h3 := hJ.pairing_pos (J' u) fun h => h1.ne' (by rw [h]; simp [liouvillePairing])
    have h4 : 0 < a ^ 2 + b ^ 2 := by nlinarith [sq_nonneg (a - b)]
    have h5 : liouvillePairing ((a • J + b • J') u) ((a • J + b • J') (J' u)) =
        (a ^ 2 + b ^ 2) * liouvillePairing u (J' u) +
          a * b * (liouvillePairing u (J u) + liouvillePairing (J' u) (J (J' u))) := by
      simp only [add_apply, smul_apply, hJ'.apply_apply, liouvillePairing_add_left,
        liouvillePairing_add_right, liouvillePairing_smul_left, liouvillePairing_smul_right,
        liouvillePairing_neg_right, hJ.pairing_map, hJ.pairing_apply_left u u,
        hJ'.pairing_apply_left u u]
      ring
    simp only [ContinuousLinearMap.comp_apply, hinv.inverse_apply_self, h5]
    exact add_pos_of_pos_of_nonneg (mul_pos h4 h1)
      (mul_nonneg (mul_nonneg ha hb) (add_pos h2 h3).le)
  · obtain ⟨u, rfl⟩ := hsurj v
    obtain ⟨u', rfl⟩ := hsurj w
    have h1 := hJ.pairing_apply_left (J' u) u'
    have h2 := hJ.pairing_apply_left u (J' u')
    simp only [ContinuousLinearMap.comp_apply, hinv.inverse_apply_self]
    simp only [add_apply, smul_apply, hJ'.apply_apply, liouvillePairing_add_left,
      liouvillePairing_add_right, liouvillePairing_smul_left, liouvillePairing_smul_right,
      liouvillePairing_neg_left, liouvillePairing_neg_right, hJ.pairing_map, hJ'.pairing_map, h1,
      h2]
    ring

/-- The structure `N J' N⁻¹` for `N = a J + b J'`. -/
def between (a b : ℝ) (J J' : Phase →L[ℝ] Phase) : Phase →L[ℝ] Phase :=
  (a • J + b • J').comp (J'.comp (a • J + b • J').inverse)

theorem between_apply (h : (a • J + b • J').IsInvertible) (u : Phase) :
    between a b J J' ((a • J + b • J') u) = (a • J + b • J') (J' u) := by
  simp only [between, ContinuousLinearMap.comp_apply, h.inverse_apply_self]

/-- Where `J` and `J'` agree, so does the structure between them. -/
theorem between_apply_of_eq (h : (a • J + b • J').IsInvertible) (hab : a + b ≠ 0)
    (hJ : ∀ v, J (J v) = -v) (hJ' : ∀ v, J' (J' v) = -v) {u : Phase} (hu : J u = J' u) :
    between a b J J' u = J' u := by
  have h1 : (a • J + b • J') (J' u) = -((a + b) • u) := by
    rw [add_apply, smul_apply, smul_apply, hJ', ← hu, hJ]
    module
  have h2 := between_apply h (J' u)
  rw [h1, hJ', map_neg, map_neg, neg_inj, map_smul, add_apply, smul_apply, smul_apply, hu,
    ← add_smul] at h2
  exact smul_right_injective _ hab h2

/-- With equal weights nothing changes. -/
theorem between_self (h : (a • J + a • J').IsInvertible) (hJ : ∀ v, J (J v) = -v)
    (hJ' : ∀ v, J' (J' v) = -v) : between a a J J' = J := by
  refine DFunLike.ext _ _ fun v => ?_
  obtain ⟨u, rfl⟩ : ∃ u, (a • J + a • J') u = v := ⟨_, h.self_apply_inverse v⟩
  rw [between_apply h]
  simp only [add_apply, smul_apply, map_add, map_smul, hJ, hJ']
  abel

/-- Without `J` one gets `J'`. -/
theorem between_zero (h : ((0 : ℝ) • J + b • J').IsInvertible) : between 0 b J J' = J' := by
  refine DFunLike.ext _ _ fun v => ?_
  obtain ⟨u, rfl⟩ : ∃ u, ((0 : ℝ) • J + b • J') u = v := ⟨_, h.self_apply_inverse v⟩
  rw [between_apply h]
  simp only [add_apply, smul_apply, zero_smul, zero_add, map_smul]

/-- A linear map that carries `J` and `J'` to others carries what lies between them along. -/
theorem map_between {A A' : Phase →L[ℝ] Phase} (h : (a • J + b • J').IsInvertible)
    (hA : (a • A + b • A').IsInvertible) {D : Phase →L[ℝ] Phase} (hD : ∀ v, A (D v) = D (J v))
    (hD' : ∀ v, A' (D v) = D (J' v)) (v : Phase) :
    between a b A A' (D v) = D (between a b J J' v) := by
  have h1 (u : Phase) : D ((a • J + b • J') u) = (a • A + b • A') (D u) := by
    simp only [add_apply, smul_apply, map_add, map_smul, hD, hD']
  obtain ⟨u, rfl⟩ : ∃ u, (a • J + b • J') u = v := ⟨_, h.self_apply_inverse v⟩
  rw [between_apply h, h1, h1, between_apply hA, hD']

end Linear

variable {J J' : Phase → Phase →L[ℝ] Phase} {a b : ℝ}

/-- Vectors of the contact planes are those orthogonal to `(p, 0)` and `(0, p)`. -/
theorem mem_contactSpace_iff {x v : Phase} :
    v ∈ contactSpace x ↔ liouvillePairing v (0, x.2) = 0 ∧ liouvillePairing v (x.2, 0) = 0 := by
  simp [contactSpace, liouvillePairing, real_inner_comm]

/-- What lies between two smooth fields of structures is smooth. -/
theorem contDiffOn_between {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E}
    {a b : E → ℝ} {A A' : E → Phase →L[ℝ] Phase} (ha : ContDiffOn ℝ ∞ a s)
    (hb : ContDiffOn ℝ ∞ b s) (hA : ContDiffOn ℝ ∞ A s) (hA' : ContDiffOn ℝ ∞ A' s)
    (h : ∀ x ∈ s, (a x • A x + b x • A' x).IsInvertible) :
    ContDiffOn ℝ ∞ (fun x => between (a x) (b x) (A x) (A' x)) s := by
  have h1 : ContDiffOn ℝ ∞ (fun x => a x • A x + b x • A' x) s := (ha.smul hA).add (hb.smul hA')
  exact h1.clm_comp (hA'.clm_comp (contDiffOn_inverse h1 h))

/-- A smooth field of compatible structures is cylindrical if it has the right value on the radial
direction and does not depend on the length of the covectors. -/
theorem isCylindrical_of_isCompatible (hJ : ContDiffOn ℝ ∞ J {x | x.2 ≠ 0})
    (hc : ∀ x : Phase, x.2 ≠ 0 → IsCompatible (J x))
    (hr : ∀ x : Phase, x.2 ≠ 0 → J x (0, x.2) = (‖x.2‖⁻¹ • x.2, 0))
    (hs : ∀ (x : Phase) (c : ℝ), x.2 ≠ 0 → 0 < c → ∀ v : Phase,
      J (x.1, c • x.2) (v.1, c • v.2) = ((J x v).1, c • (J x v).2)) : IsCylindrical J := by
  refine ⟨hJ, fun x hx => (hc x hx).apply_apply, hr, fun x hx v hv => ?_,
    fun x hx v _ => (hc x hx).pairing_pos v, fun x hx v _ w _ => (hc x hx).pairing_map v w, hs⟩
  have h1 : (‖x.2‖⁻¹ • x.2, (0 : Space)) = ‖x.2‖⁻¹ • ((x.2, 0) : Phase) := by simp
  have h2 := hr x hx
  rw [h1] at h2
  rw [mem_contactSpace_iff] at hv ⊢
  have h3 := (hc x hx).pairing_apply_left v (0, x.2)
  have h4 := (hc x hx).pairing_map v (0, x.2)
  rw [h2, liouvillePairing_smul_right, hv.2, mul_zero, neg_zero] at h3
  rw [h2, liouvillePairing_smul_right, hv.1] at h4
  exact ⟨h3, (mul_eq_zero.1 h4).resolve_left (inv_ne_zero (norm_ne_zero_iff.2 hx))⟩

/-- **Between two cylindrical structures lies a cylindrical one**, also for weights that depend on
the point but not on the length of the covectors. -/
theorem isCylindrical_between (hJ : IsCylindrical J) (hJ' : IsCylindrical J') {a b : Phase → ℝ}
    (ha : ContDiffOn ℝ ∞ a {x | x.2 ≠ 0}) (hb : ContDiffOn ℝ ∞ b {x | x.2 ≠ 0})
    (h : ∀ x, 0 ≤ a x ∧ 0 ≤ b x ∧ 0 < a x + b x)
    (hs : ∀ (x : Phase) (c : ℝ), 0 < c → a (x.1, c • x.2) = a x ∧ b (x.1, c • x.2) = b x) :
    IsCylindrical fun x => between (a x) (b x) (J x) (J' x) := by
  have hc {x : Phase} (hx : x.2 ≠ 0) := (hJ.isCompatible hx).conjugate (hJ'.isCompatible hx)
    (h x).1 (h x).2.1 (h x).2.2
  refine isCylindrical_of_isCompatible (contDiffOn_between ha hb hJ.contDiffOn hJ'.contDiffOn
    fun x hx => (hc hx).1) (fun x hx => (hc hx).2) (fun x hx => ?_) fun x c hx hc0 v => ?_
  · rw [between_apply_of_eq (hc hx).1 (h x).2.2.ne' (hJ.apply_apply x hx) (hJ'.apply_apply x hx)
      ((hJ.apply_radial x hx).trans (hJ'.apply_radial x hx).symm), hJ'.apply_radial x hx]
  · have h1 := (hc (x := (x.1, c • x.2)) (smul_ne_zero hc0.ne' hx)).1
    rw [(hs x c hc0).1, (hs x c hc0).2] at h1 ⊢
    exact map_between (D := (ContinuousLinearMap.id ℝ Space).prodMap
      (c • ContinuousLinearMap.id ℝ Space)) (hc hx).1 h1
      (fun v => hJ.apply_scale x c hx hc0 v) (fun v => hJ'.apply_scale x c hx hc0 v) v

/-- Between two admissible structures lies an admissible one. -/
theorem isAdmissible_between (hJ : IsAdmissible J) (hJ' : IsAdmissible J') (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hab : 0 < a + b) : IsAdmissible fun x => between a b (J x) (J' x) := by
  refine ⟨isCylindrical_between hJ.1 hJ'.1 contDiffOn_const contDiffOn_const
    (fun _ => ⟨ha, hb, hab⟩) fun _ _ _ => ⟨rfl, rfl⟩, ?_⟩
  obtain ⟨R, hR⟩ := hJ.2
  obtain ⟨R', hR'⟩ := hJ'.2
  refine ⟨max R R', fun x hx h v => ?_⟩
  have h1 := hR x hx ((le_max_left _ _).trans h) v
  have h2 := hR' x hx ((le_max_right _ _).trans h) v
  rw [between_apply_of_eq ((hJ.1.isCompatible hx).conjugate (hJ'.1.isCompatible hx) ha hb hab).1
    hab.ne' (hJ.1.apply_apply x hx) (hJ'.1.apply_apply x hx) (h1.trans h2.symm), h2]

/-- **Paths of structures.** Any two admissible structures are joined by a path. -/
theorem exists_isStructurePath {J J' : Phase → Phase →L[ℝ] Phase} (hJ : IsAdmissible J)
    (hJ' : IsAdmissible J') :
    ∃ (R : ℝ) (S : ℝ → Phase → Phase →L[ℝ] Phase), IsStructurePath R S ∧
      EqOn J (S 0) {x | x.2 ≠ 0} ∧ EqOn J' (S 1) {x | x.2 ≠ 0} := by
  obtain ⟨R, hR⟩ := hJ.2
  obtain ⟨R', hR'⟩ := hJ'.2
  let a (t : ℝ) : ℝ := 1 - Real.smoothTransition t
  have ha (t : ℝ) : 0 ≤ a t := sub_nonneg.2 (Real.smoothTransition.le_one t)
  have hpos (t : ℝ) : 0 < a t + 1 := by linarith [ha t]
  have hinv (t : ℝ) {x : Phase} (hx : x.2 ≠ 0) : (a t • J x + (1 : ℝ) • J' x).IsInvertible :=
    ((hJ.1.isCompatible hx).conjugate (hJ'.1.isCompatible hx) (ha t) zero_le_one (hpos t)).1
  have hfar (t : ℝ) {x : Phase} (hx : x.2 ≠ 0) (h : max R R' ≤ ‖x.1‖) :
      between (a t) 1 (J x) (J' x) = J' x := by
    refine DFunLike.ext _ _ fun v => between_apply_of_eq (hinv t hx) (hpos t).ne'
      (hJ.1.apply_apply x hx) (hJ'.1.apply_apply x hx) ?_
    rw [hR x hx ((le_max_left _ _).trans h), hR' x hx ((le_max_right _ _).trans h)]
  refine ⟨max R R', fun t x => between (a t) 1 (J x) (J' x), ⟨?_, fun t _ =>
    isAdmissible_between hJ hJ' (ha t) zero_le_one (hpos t), fun t _ x hx h => ?_⟩,
    fun x hx => ?_, fun x hx => ?_⟩
  · refine contDiffOn_between ?_ contDiffOn_const
      (hJ.1.contDiffOn.comp contDiff_snd.contDiffOn fun z hz => hz.2)
      (hJ'.1.contDiffOn.comp contDiff_snd.contDiffOn fun z hz => hz.2) fun z hz => hinv _ hz.2
    exact (contDiff_const.sub (Real.smoothTransition.contDiff.comp contDiff_fst)).contDiffOn
  · rw [hfar t hx h, hfar 0 hx h]
  · have h1 : a 0 = 1 := by simp [a]
    have h2 := hinv 0 hx
    rw [h1] at h2
    simp only [h1]
    exact (between_self h2 (hJ.1.apply_apply x hx) (hJ'.1.apply_apply x hx)).symm
  · have h1 : a 1 = 0 := by simp [a]
    have h2 := hinv 1 hx
    rw [h1] at h2
    simp only [h1]
    exact (between_zero h2).symm

end KnotContact
