/-
Actions of even sign changes of coordinates by rotations.
-/
import Canon.Lemmas.TopologicalTheories.Excision.FrameHolonomy
import Canon.Lemmas.GaugeAnalysis.WebElliptic.Covariance
import Canon.Lemmas.FurtherProofs.Orbifold.Official.AxisTurns
import Canon.Lemmas.FurtherProofs.Orbifold.Official.Space

/-!
# Actions of sign changes

The stabiliser of a point of a bifold consists of the even sign changes of at most four axes.  It
acts on the fibre of a bifold bundle by rotations, and the changes of two signs act nontrivially.
These are half turns with orthogonal axes, so all such actions are conjugate.

## Main definitions

* `FurtherProofs.Orbifold.Official.twoSigns`: the changes of two signs.
* `FurtherProofs.Orbifold.Official.IsSignAction`: the actions.

## Main results

* `FurtherProofs.Orbifold.Official.exists_nhds_signAct`: sign changes which return near a point
  fix it.
* `FurtherProofs.Orbifold.Official.IsSignAction.exists_mul_eq`: all actions are conjugate.
-/

open scoped RealInnerProductSpace Topology
open Set InstantonWeb Gauge.CylinderDecay
open FarTopology.Excision.FrameHolonomy (mul_star_of_isRotation)
open GaugeAnalysis (rotation_left_cancel)
open GaugeAnalysis.Marking (isRotation_iff_isRot tripleProduct_eq_det)

noncomputable section

namespace FurtherProofs.Orbifold.Official

/-- Unit vectors in the directions of the vectors which a linear map keeps. -/
private theorem exists_norm_eq_one {h : End3} {v : EuclideanSpace ℝ (Fin 3)} (hv : v ≠ 0)
    (hh : h v = v) : ∃ (c : ℝ) (a : EuclideanSpace ℝ (Fin 3)), ‖a‖ = 1 ∧ h a = a ∧ a = c • v :=
  ⟨‖v‖⁻¹, ‖v‖⁻¹ • v, norm_smul_inv_norm hv, by rw [map_smul, hh], rfl⟩

/-- A rotation of square one other than the identity is a half turn. -/
private theorem exists_axis {h : End3} (hh : IsRotation h) (h2 : h * h = 1) (h1 : h ≠ 1) :
    ∃ a : EuclideanSpace ℝ (Fin 3), ‖a‖ = 1 ∧ ∀ v, h v = (2 * ⟪a, v⟫) • a - v := by
  have hr := isRotation_iff_isRot.1 hh
  have h3 (v : EuclideanSpace ℝ (Fin 3)) : h (v + h v) = v + h v := by
    rw [map_add, add_comm]
    exact congrArg (fun g : End3 => g v + h v) h2
  obtain ⟨v, hv⟩ : ∃ v, v + h v ≠ 0 := by
    by_contra! h0
    have h4 (v) : h v = -v := eq_neg_of_add_eq_zero_right (h0 v)
    have h5 := hr.map_br (.single 0 1) (.single 1 1)
    rw [h4, h4, h4, map_neg, map_neg, neg_apply, neg_neg] at h5
    have h6 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h5
    simp [br_apply_apply] at h6
    norm_num at h6
  obtain ⟨-, a, ha, ha', -⟩ := exists_norm_eq_one hv (h3 v)
  -- the vectors which are kept are multiples of this one
  have h4 {x} (hx : h x = x) : x = ⟪a, x⟫ • a := by
    by_contra h0
    obtain ⟨c, z, hz, hz', rfl⟩ := exists_norm_eq_one (h := h) (sub_ne_zero.2 h0) (by
      rw [map_sub, map_smul, hx, ha'])
    have h5 := mul_columnMap hh a (c • (x - ⟪a, x⟫ • a))
    have h6 := isRotation_columnMap ha hz (by simp [inner_smul_right, inner_sub_right, ha])
    rw [hz', ha'] at h5
    refine h1 ((mul_one h).symm.trans ?_)
    rw [← mul_star_of_isRotation h6, ← mul_assoc, h5]
  refine ⟨a, ha, fun v => eq_sub_of_add_eq' ?_⟩
  have h5 := hr.inner_map a v
  rw [ha'] at h5
  rw [h4 (h3 v), inner_add_right, h5, two_mul]

/-- Half turns which commute have orthogonal axes. -/
private theorem inner_eq_zero {h k : End3} {a b : EuclideanSpace ℝ (Fin 3)} (ha : ‖a‖ = 1)
    (hb : ‖b‖ = 1) (hh : ∀ v, h v = (2 * ⟪a, v⟫) • a - v) (hk : ∀ v, k v = (2 * ⟪b, v⟫) • b - v)
    (hc : h * k = k * h) (h1 : h ≠ k) : ⟪a, b⟫ = 0 := by
  by_contra h0
  have h2 : h (k b) = k (h b) := congrArg (fun g : End3 => g b) hc
  simp only [hh, hk, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hb,
    real_inner_comm a b] at h2
  have h3 : a = ⟪a, b⟫ • b := by
    refine smul_right_injective _ (mul_ne_zero four_ne_zero h0) ?_
    linear_combination (norm := module) h2
  have h4 : ⟪a, b⟫ * ⟪a, b⟫ = 1 := by
    rw [← real_inner_smul_right, ← h3, real_inner_self_eq_norm_sq, ha, one_pow]
  refine h1 (ContinuousLinearMap.ext fun v => ?_)
  rw [hh, hk, h3, real_inner_smul_left, smul_smul]
  congr 2
  linear_combination 2 * ⟪b, v⟫ * h4

/-- Orthonormal vectors are carried to others by a rotation, up to a common sign. -/
private theorem exists_isRotation {κ : Type*} [Fintype κ] (hκ : Fintype.card κ ≤ 3)
    {a b : κ → EuclideanSpace ℝ (Fin 3)} (ha : Orthonormal ℝ a) (hb : Orthonormal ℝ b) :
    ∃ (u : End3) (c : ℝ), IsRotation u ∧ c * c = 1 ∧ ∀ k, u (a k) = c • b k := by
  obtain ⟨e⟩ : Nonempty (κ ↪ Fin 3) := Function.Embedding.nonempty_of_card_le (by simpa)
  have h1 {a : κ → EuclideanSpace ℝ (Fin 3)} (ha : Orthonormal ℝ a) :
      ∃ b : OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)), ∀ k, b (e k) = a k := by
    have h2 : (range e).domRestrict (Function.extend e a 0) = a ∘ e.toEquivRange.symm := by
      ext1 ⟨_, k, rfl⟩
      exact (e.injective.extend_apply a 0 k).trans
        (congrArg a (e.toEquivRange.symm_apply_apply k).symm)
    obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq (ι := Fin 3)
      (by simp) (h2 ▸ ha.comp _ e.toEquivRange.symm.injective)
    exact ⟨b, fun k => (hb _ ⟨k, rfl⟩).trans (e.injective.extend_apply a 0 k)⟩
  obtain ⟨v, hv⟩ := h1 ha
  obtain ⟨w, hw⟩ := h1 hb
  let f := v.equiv w (.refl _)
  let L : End3 := f.toContinuousLinearEquiv
  have hL (k : κ) : L (a k) = b k := by
    rw [← hv, ← hw]
    exact v.equiv_apply_basis w _ _
  have h2 : tripleProduct L ≠ 0 := by
    rw [tripleProduct_eq_det]
    exact (LinearEquiv.isUnit_det' f.toLinearEquiv).ne_zero
  rcases lt_or_gt_of_ne h2 with h3 | h3
  · refine ⟨-L, -1, isRotation_iff_isRot.2 (isRot_of_isometry (fun x y => ?_) ?_), by norm_num,
      fun k => ?_⟩
    · rw [neg_apply, neg_apply, inner_neg_neg]
      exact f.inner_map_map x y
    · simpa [tripleProduct] using h3
    · rw [neg_apply, hL, neg_one_smul]
  · exact ⟨L, 1, isRotation_iff_isRot.2 (isRot_of_isometry f.inner_map_map h3), one_mul 1,
      fun k => by rw [hL, one_smul]⟩

variable {n : ℕ}

/-- Near each point of a chart only the sign changes which fix it return. -/
theorem exists_nhds_signAct (x : Coord n) :
    ∃ W ∈ 𝓝 x, ∀ s : Fin n → ℤˣ, ∀ u ∈ W, signAct s u ∈ W → signAct s x = x := by
  have h1 (s : Fin n → ℤˣ) : ∃ W ∈ 𝓝 x, ∀ u ∈ W, signAct s u ∈ W → signAct s x = x := by
    by_cases h : signAct s x = x
    · exact ⟨univ, Filter.univ_mem, fun _ _ _ => h⟩
    · obtain ⟨U, V, hU, hV, h2, h3, h4⟩ := t2_separation h
      refine ⟨signAct s ⁻¹' U ∩ V, Filter.inter_mem
        ((GaugeAnalysis.continuous_signAct s).continuousAt (hU.mem_nhds h2)) (hV.mem_nhds h3),
        fun u hu hsu => (disjoint_left.1 h4 hu.1 hsu.2).elim⟩
  choose W hW h using h1
  exact ⟨⋂ s, W s, (Filter.iInter_mem).2 hW, fun s u hu hsu =>
    h s u (mem_iInter.1 hu s) (mem_iInter.1 hsu s)⟩

/-- The change of the signs of the axes `j` and `k`. -/
def twoSigns (j k : Fin n) : Fin n → ℤˣ := Pi.mulSingle j (-1) * Pi.mulSingle k (-1)

theorem twoSigns_mem {J : Finset (Fin n)} {j k : Fin n} (hj : j ∈ J) (hk : k ∈ J) :
    twoSigns j k ∈ signGroup J := by
  refine ⟨fun l hl => ?_, ?_⟩
  · simp [twoSigns, Pi.mulSingle_eq_of_ne (ne_of_mem_of_not_mem hj hl).symm,
      Pi.mulSingle_eq_of_ne (ne_of_mem_of_not_mem hk hl).symm]
  · simp [twoSigns, Finset.prod_mul_distrib]

private theorem twoSigns_self (j : Fin n) : twoSigns j j = 1 := by
  rw [twoSigns, ← Pi.mulSingle_mul]
  simp

private theorem twoSigns_mul (j k l : Fin n) : twoSigns j k * twoSigns j l = twoSigns k l := by
  rw [← one_mul (twoSigns k l), ← twoSigns_self j]
  exact mul_mul_mul_comm _ _ _ _

/-- The even sign changes of the axes in `J` act by the rotations `ρ` on the fibre, and the changes
of two signs act nontrivially. -/
structure IsSignAction (J : Finset (Fin n)) (ρ : (Fin n → ℤˣ) → End3) : Prop where
  isRotation {s : Fin n → ℤˣ} : s ∈ signGroup J → IsRotation (ρ s)
  map_mul {s t : Fin n → ℤˣ} : s ∈ signGroup J → t ∈ signGroup J → ρ (s * t) = ρ s * ρ t
  ne_one {j k : Fin n} : j ∈ J → k ∈ J → j ≠ k → ρ (twoSigns j k) ≠ 1

namespace IsSignAction

variable {J : Finset (Fin n)} {ρ σ : (Fin n → ℤˣ) → End3}

private theorem map_one (hρ : IsSignAction J ρ) : ρ 1 = 1 := by
  have h1 : (1 : Fin n → ℤˣ) ∈ signGroup J := FlatModel.one_mem_signGroup J
  refine rotation_left_cancel (hρ.isRotation h1) ?_
  rw [← hρ.map_mul h1 h1, mul_one, mul_one]

/-- The axes of the changes of two signs. -/
private theorem exists_axes (hρ : IsSignAction J ρ) {j : Fin n} (hj : j ∈ J) :
    ∃ a : J.erase j → EuclideanSpace ℝ (Fin 3), Orthonormal ℝ a ∧
      ∀ (k : J.erase j) v, ρ (twoSigns j k) v = (2 * ⟪a k, v⟫) • a k - v := by
  have h1 (k : J.erase j) : twoSigns j k.1 ∈ signGroup J :=
    twoSigns_mem hj (Finset.mem_of_mem_erase k.2)
  have h2 (k l : J.erase j) : ρ (twoSigns j k) * ρ (twoSigns j l) = ρ (twoSigns k.1 l) := by
    rw [← hρ.map_mul (h1 k) (h1 l), twoSigns_mul]
  have h3 (k : J.erase j) : ρ (twoSigns j k) * ρ (twoSigns j k) = 1 := by
    rw [h2, ← hρ.map_one]
    exact congrArg ρ (twoSigns_self k.1)
  choose a ha ha' using fun k : J.erase j => exists_axis (hρ.isRotation (h1 k)) (h3 k)
    (hρ.ne_one hj (Finset.mem_of_mem_erase k.2) (Finset.ne_of_mem_erase k.2).symm)
  refine ⟨a, ⟨ha, fun k l hkl => inner_eq_zero (ha k) (ha l) (ha' k) (ha' l) ?_ fun h => ?_⟩, ha'⟩
  · rw [← hρ.map_mul (h1 k) (h1 l), mul_comm, hρ.map_mul (h1 l) (h1 k)]
  · refine hρ.ne_one (Finset.mem_of_mem_erase k.2) (Finset.mem_of_mem_erase l.2)
      (fun h => hkl (Subtype.ext h)) ?_
    rw [← h2, ← h, h3]

/-- **Actions of sign changes** of at most four axes are conjugate. -/
theorem exists_mul_eq (hJ : J.card ≤ 4) (hρ : IsSignAction J ρ) (hσ : IsSignAction J σ) :
    ∃ u, IsRotation u ∧ ∀ s ∈ signGroup J, u * ρ s = σ s * u := by
  obtain rfl | ⟨j, hj⟩ := J.eq_empty_or_nonempty
  · refine ⟨1, FlatModel.isRotation_one, fun s hs => ?_⟩
    rw [FlatModel.mem_signGroup_empty.1 hs, hρ.map_one, hσ.map_one]
  obtain ⟨a, ha, haρ⟩ := hρ.exists_axes hj
  obtain ⟨b, hb, hbσ⟩ := hσ.exists_axes hj
  obtain ⟨u, c, hu, hc, hab⟩ := exists_isRotation (by
    rw [Fintype.card_coe, Finset.card_erase_of_mem hj]
    lia) ha hb
  refine ⟨u, hu, fun s hs => ?_⟩
  have h1 {k : Fin n} (hk : k ∈ J) : u * ρ (twoSigns j k) = σ (twoSigns j k) * u := by
    by_cases h : k = j
    · rw [h, twoSigns_self, hρ.map_one, hσ.map_one, mul_one, one_mul]
    have hk' : k ∈ J.erase j := Finset.mem_erase.2 ⟨h, hk⟩
    refine ContinuousLinearMap.ext fun v => ?_
    have h2 := (isRotation_iff_isRot.1 hu).inner_map (a ⟨k, hk'⟩) v
    show u (ρ (twoSigns j k) v) = σ (twoSigns j k) (u v)
    rw [hab, real_inner_smul_left] at h2
    rw [haρ ⟨k, hk'⟩, hbσ ⟨k, hk'⟩, map_sub, map_smul, hab, ← h2, smul_smul]
    congr 2
    linear_combination 2 * ⟪b ⟨k, hk'⟩, u v⟫ * hc
  have h2 : s = ∏ k, (Pi.mulSingle j (s k) * Pi.mulSingle k (s k)) := by
    have h2 : ∏ k, Pi.mulSingle j (s k) = (Pi.mulSingle j (∏ k, s k) : Fin n → ℤˣ) :=
      (map_prod (MonoidHom.mulSingle (fun _ : Fin n => ℤˣ) j) s Finset.univ).symm
    rw [Finset.prod_mul_distrib, Finset.univ_prod_mulSingle, h2, hs.2, Pi.mulSingle_one, one_mul]
  suffices h : s ∈ signGroup J ∧ u * ρ s = σ s * u from h.2
  rw [h2]
  refine Finset.prod_induction _ (fun s => s ∈ signGroup J ∧ u * ρ s = σ s * u) ?_ ?_ ?_
  · rintro s t ⟨hs, hs'⟩ ⟨ht, ht'⟩
    refine ⟨(signs J).mul_mem hs ht, ?_⟩
    rw [hρ.map_mul hs ht, hσ.map_mul hs ht, ← mul_assoc, hs', mul_assoc, ht', mul_assoc]
  · exact ⟨FlatModel.one_mem_signGroup J, by rw [hρ.map_one, hσ.map_one, mul_one, one_mul]⟩
  · intro k _
    rcases Int.units_eq_one_or (s k) with h | h
    · rw [h, Pi.mulSingle_one, Pi.mulSingle_one, mul_one]
      exact ⟨FlatModel.one_mem_signGroup J, by rw [hρ.map_one, hσ.map_one, mul_one, one_mul]⟩
    · have hk : k ∈ J := by
        by_contra hk
        rw [hs.1 k hk] at h
        exact absurd h (by decide)
      rw [h]
      exact ⟨twoSigns_mem hj hk, h1 hk⟩

end IsSignAction

end FurtherProofs.Orbifold.Official
