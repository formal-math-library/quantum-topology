/-
Families of planes given by their caps.
-/
import Canon.Lemmas.Hyperbolic.Reflection.Recognition
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.RingTheory.Finiteness.Cardinality

/-!
# Families of planes given by their caps

An oriented plane is determined by its cap, and two planes with disjoint caps, other than the two
sides of one plane, are positively placed.  A locally finite family in which any two planes are
orthogonal or positively placed and apart has a chamber: the planes with non-positive function at
a point are finitely many and pairwise orthogonal, and near their common part there is a point on
all positive sides.

## Main results

* `Hyperbolic.Wall.ext_of_cap`: a plane is determined by its cap.
* `Hyperbolic.Wall.value_add_pos_of_disjoint_cap`: disjoint caps are positively placed.
* `Hyperbolic.Wall.exists_base_of_pairwise`: a point of the chamber.
* `Hyperbolic.Wall.finite_near_of_finite_dist`: local finiteness from discreteness.
-/

open Filter Topology Set Metric Complex ComplexConjugate
open scoped OnePoint

noncomputable section

namespace Hyperbolic

open UpperHalfSpace

namespace Wall

variable (u v : Wall)

/-- The closure of a cap lies where the ideal value is not positive. -/
theorem idealValue_nonpos_of_mem_closure_cap {w : OnePoint ℂ} (h : w ∈ closure u.cap) :
    u.idealValue w ≤ 0 := by
  refine not_lt.1 fun hpos => ?_
  obtain ⟨x, hx, hxu⟩ := mem_closure_iff.1 h _ u.neg.isOpen_cap
    (show u.neg.idealValue w < 0 by rw [idealValue_neg]; linarith)
  have h1 : u.neg.idealValue x < 0 := hx
  have h2 : u.idealValue x < 0 := hxu
  rw [idealValue_neg] at h1
  linarith

/-- A plane whose boundary circle lies in that of another is the other one with one of its two
orientations. -/
theorem eq_or_eq_neg_of_idealValue {u v : Wall}
    (h : ∀ w, u.idealValue w = 0 → v.idealValue w = 0) : v = u ∨ v = u.neg := by
  have hu := u.normal
  have hv := v.normal
  suffices ∃ c : ℝ, v.a = c * u.a ∧ v.b = c * u.b ∧ v.d = c * u.d by
    obtain ⟨c, ha, hb, hd⟩ := this
    have hc : c * c = 1 := by
      rw [ha, hb, hd, normSq_mul, normSq_ofReal] at hv
      linear_combination hv - c * c * hu
    rcases mul_self_eq_one_iff.1 hc with rfl | rfl
    · exact Or.inl (Wall.ext (by simpa using ha) (by simpa using hb) (by simpa using hd))
    · exact Or.inr (Wall.ext (by simpa [neg] using ha) (by simpa [neg] using hb)
        (by simpa [neg] using hd))
  simp only [normSq_apply] at hu hv
  rcases eq_or_ne u.a 0 with ha | ha
  · have hva : v.a = 0 := h ∞ ha
    set z : ℝ → ℂ := fun r => ((-u.d / 2 : ℝ) + (r : ℂ) * I) * u.b with hz
    have hline : ∀ r, v.boundaryValue (z r) = 0 := fun r => h (z r : OnePoint ℂ) (by
      rw [idealValue_coe]
      simp only [hz, boundaryValue, ha, mul_re, mul_im, add_re, add_im, conj_re, conj_im,
        ofReal_re, ofReal_im, I_re, I_im] at hu ⊢
      linear_combination (-u.d) * hu)
    have h0 := hline 0
    have h1 := hline 1
    simp only [hz, boundaryValue, hva, mul_re, mul_im, add_re, add_im, conj_re, conj_im,
      ofReal_re, ofReal_im, I_re, I_im] at h0 h1
    simp only [ha, zero_mul, sub_zero] at hu
    refine ⟨v.b.re * u.b.re + v.b.im * u.b.im, by rw [hva, ha, mul_zero], ?_, ?_⟩
    · apply Complex.ext <;> simp only [mul_re, mul_im, ofReal_re, ofReal_im]
      · linear_combination (-v.b.re) * hu + (-u.b.im / 2) * (h1 - h0)
      · linear_combination (-v.b.im) * hu + (u.b.re / 2) * (h1 - h0)
    · linear_combination h0
  · set z : ℂ → ℂ := fun e => (e - u.b) / (u.a : ℂ) with hz
    have hcircle : ∀ e : ℂ, normSq e = 1 → v.boundaryValue (z e) = 0 := fun e he =>
      h (z e : OnePoint ℂ) (by
        rw [idealValue_coe]
        simp only [hz, boundaryValue, normSq_apply, sub_re, sub_im, mul_re, conj_re, conj_im,
          div_ofReal_re, div_ofReal_im] at he ⊢
        field_simp
        linear_combination he - hu)
    have h1 := hcircle 1 (by simp)
    have h2 := hcircle (-1) (by simp)
    have h3 := hcircle I (by simp)
    simp only [hz, boundaryValue, normSq_apply, sub_re, sub_im, mul_re, conj_re, conj_im,
      div_ofReal_re, div_ofReal_im, one_re, one_im, neg_re, neg_im, I_re, I_im] at h1 h2 h3
    field_simp at h1 h2 h3
    have hre : v.b.re * u.a = v.a * u.b.re := by
      linear_combination (1 / 4 : ℝ) * h1 - (1 / 4 : ℝ) * h2
    have him : v.b.im * u.a = v.a * u.b.im := by
      linear_combination (1 / 2 : ℝ) * h3 - (1 / 4 : ℝ) * h1 - (1 / 4 : ℝ) * h2
    refine ⟨v.a / u.a, by field_simp, ?_, ?_⟩
    · apply Complex.ext <;> simp only [mul_re, mul_im, ofReal_re, ofReal_im] <;> field_simp
      · linear_combination hre
      · linear_combination him
    · field_simp
      exact mul_left_cancel₀ ha (by
        linear_combination (1 / 2 : ℝ) * h1 + (1 / 2 : ℝ) * h2 + 2 * u.b.re * hre +
          2 * u.b.im * him + v.a * hu)

/-- **A plane is determined by its cap.** -/
theorem ext_of_cap {u v : Wall} (h : u.cap = v.cap) : u = v := by
  have hzero : ∀ w, u.idealValue w = 0 → v.idealValue w = 0 := fun w hw => by
    have hle : v.idealValue w ≤ 0 :=
      v.idealValue_nonpos_of_mem_closure_cap (h ▸ u.mem_closure_cap hw)
    refine hle.antisymm (not_lt.1 fun hlt => ?_)
    have : u.idealValue w < 0 := (show w ∈ u.cap by rw [h]; exact hlt)
    linarith
  rcases eq_or_eq_neg_of_idealValue hzero with rfl | rfl
  · rfl
  · obtain ⟨x, hx⟩ := u.nonempty_cap (UpperHalfSpace.mk 0 1 one_pos)
    have h1 : u.idealValue x < 0 := hx
    have h2 : u.neg.idealValue x < 0 := (h ▸ hx : x ∈ u.neg.cap)
    rw [idealValue_neg] at h2
    linarith

/-- A plane is determined by its function. -/
theorem ext_of_value {u v : Wall} (h : ∀ p, u.value p = v.value p) : u = v := by
  refine ext_of_cap ?_
  rw [cap, cap, ← innerShadow_value_neg, ← innerShadow_value_neg]
  simp only [h]

/-- **Planes with disjoint caps** that are not the two sides of one plane are positively placed:
the sum of their functions is positive. -/
theorem value_add_pos_of_disjoint_cap {u v : Wall} (h : Disjoint u.cap v.cap) (hne : v ≠ u.neg)
    (p : UpperHalfSpace) : 0 < u.value p + v.value p := by
  have hc := inner_le_of_disjoint_cap h
  by_contra hp
  rcases (not_lt.1 hp).lt_or_eq with hp | hp
  · have hneg : u.neg.inner v.neg ≤ -1 := by
      convert hc using 1
      simp only [inner, neg, map_neg, neg_mul_neg]
    have hzero : ∀ w, u.idealValue w = 0 → v.idealValue w = 0 := fun w hw => by
      have hsum := idealValue_add_nonneg hneg (o := p)
        (by rw [value_neg, value_neg]; linarith) w
      rw [idealValue_neg, idealValue_neg, hw] at hsum
      refine le_antisymm (by linarith) (not_lt.1 fun hlt => ?_)
      obtain ⟨x, hxv, hxu⟩ := mem_closure_iff.1 (u.mem_closure_cap hw) _ v.isOpen_cap hlt
      exact Set.disjoint_left.1 h hxu hxv
    rcases eq_or_eq_neg_of_idealValue hzero with rfl | rfl
    · rw [inner_self] at hc
      linarith
    · exact hne rfl
  · refine hne (ext_of_value fun q => ?_)
    rw [value_neg]
    by_contra hq
    rcases lt_or_gt_of_ne hq with hq | hq
    · have := value_add_pos (u := u.neg) (v := v.neg) p
        (by convert hc using 1; simp only [inner, neg, map_neg, neg_mul_neg]) (o := q)
        (by rw [value_neg, value_neg]; linarith)
      rw [value_neg, value_neg] at this
      linarith
    · exact (value_add_pos p hc (o := q) (by linarith)).ne' hp

/-- From a point of a plane, a short step along its normal: the functions of all planes change
by the product with the plane, up to a common factor. -/
theorem exists_step {q : UpperHalfSpace} (hq : u.value q = 0) {η : ℝ} (hη : 0 < η) :
    ∃ r, dist q r < η ∧ ∃ k > 0, ∃ δ > 0,
      ∀ v : Wall, v.value r = k * (v.value q + 2 * δ * u.inner v) := by
  have hn := u.normal
  obtain ⟨M, hM1, hM⟩ : ∃ M, 1 < M ∧ M < Real.cosh η :=
    exists_between (Real.one_lt_cosh.2 hη.ne')
  set D := coordD q with hD
  have hD0 : 0 < D := one_div_pos.2 q.t_pos
  set δ := min (min (D / (2 * (|u.a| + 1))) (1 / 2)) ((1 - M⁻¹) / 2) with hδ
  have hMi : 0 < 1 - M⁻¹ := sub_pos.2 (inv_lt_one_of_one_lt₀ hM1)
  have hδ0 : 0 < δ := lt_min (lt_min (by positivity) (by norm_num)) (half_pos hMi)
  have hδ1 : δ ≤ 1 / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hδ2 : δ ≤ (1 - M⁻¹) / 2 := min_le_right _ _
  have hδ3 : δ * (2 * (|u.a| + 1)) ≤ D :=
    (le_div_iff₀ (by positivity)).1 ((min_le_left _ _).trans (min_le_left _ _))
  have hD' : 0 < D - δ * u.a := by nlinarith [le_abs_self u.a, abs_nonneg u.a]
  set m := √(1 - δ ^ 2)
  have hm0 : 0 < 1 - δ ^ 2 := by nlinarith
  have hm : 0 < m := Real.sqrt_pos.2 hm0
  have hm2 : m ^ 2 = 1 - δ ^ 2 := Real.sq_sqrt hm0.le
  set D' := D - δ * u.a with hD'def
  set W := coordW q + (δ : ℂ) * u.b with hW
  set r := UpperHalfSpace.mk (W / D') (m / D') (div_pos hm hD') with hr
  have hq0 : u.a * coordN q + 2 * (conj u.b * coordW q).re + u.d * coordD q = 0 := hq
  have h1 : coordN q * D - normSq (coordW q) = 1 := by
    have := q.t_pos.ne'
    simp only [hD, coordN, coordD, coordW, normSq_apply, div_ofReal_re, div_ofReal_im]
    field_simp
    ring
  have hN : normSq W + m ^ 2 = (coordN q - δ * u.d) * D' := by
    simp only [hW, hD'def, hm2, normSq_apply, add_re, add_im, mul_re, mul_im, conj_re, conj_im,
      ofReal_re, ofReal_im, ← hD] at hn h1 hq0 ⊢
    linear_combination δ ^ 2 * hn - h1 + δ * hq0
  have hcN : coordN r = (coordN q - δ * u.d) / m := by
    rw [show coordN r = (normSq (W / D') + (m / D') ^ 2) / (m / D') from rfl, normSq_div,
      normSq_ofReal]
    field_simp
    linear_combination hN
  have hcD : coordD r = D' / m := by simp [hr, coordD]
  have hcW : coordW r = W / (m : ℂ) := by
    simp only [hr, coordW, mk_z, mk_t, ofReal_div]
    rw [div_div_div_cancel_right₀ (ofReal_ne_zero.2 hD'.ne')]
  refine ⟨r, ?_, m⁻¹, inv_pos.2 hm, δ, hδ0, fun v => ?_⟩
  · have e : Real.cosh (dist q r) = 1 / m := by
      rw [cosh_dist_coord, hcN, hcD, hcW]
      simp only [hW, hD'def, normSq_apply, add_re, add_im, mul_re, mul_im, conj_re, conj_im,
        div_ofReal_re, div_ofReal_im, ofReal_re, ofReal_im, ← hD] at h1 hq0 ⊢
      field_simp
      linear_combination 2 * h1 - δ * hq0
    have hlt : 1 / m < Real.cosh η := by
      refine lt_of_le_of_lt ?_ hM
      have hM0 : 0 < M := by linarith
      rw [div_le_iff₀ hm]
      have hm1 : m ≤ 1 := Real.sqrt_le_one.2 (by nlinarith)
      have hMm : M⁻¹ ≤ m := by nlinarith
      calc (1 : ℝ) = M * M⁻¹ := (mul_inv_cancel₀ hM0.ne').symm
        _ ≤ M * m := mul_le_mul_of_nonneg_left hMm hM0.le
    rw [← e, Real.cosh_lt_cosh, abs_of_nonneg dist_nonneg, abs_of_pos hη] at hlt
    exact hlt
  · simp only [value, inner, hcN, hcD, hcW, hW, hD'def, add_re, add_im, mul_re, mul_im, conj_re,
      conj_im, div_ofReal_re, div_ofReal_im, ofReal_re, ofReal_im, ← hD]
    field_simp
    ring

/-- Planes pairwise orthogonal are finitely many. -/
theorem finite_of_pairwise_inner_eq_zero {ι : Type*} (wall : ι → Wall) (S : Set ι)
    (h : S.Pairwise fun i j => (wall i).inner (wall j) = 0) : S.Finite := by
  let vec : Wall → ℝ × ℂ × ℝ := fun w => (w.a, w.b, w.d)
  let pair : Wall → (ℝ × ℂ × ℝ →ₗ[ℝ] ℝ) := fun w =>
    { toFun := fun x => (conj w.b * x.2.1).re - (w.a * x.2.2 + x.1 * w.d) / 2
      map_add' := fun x y => by
        simp only [Prod.fst_add, Prod.snd_add, mul_add, add_re]
        ring
      map_smul' := fun c x => by
        simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, real_smul, RingHom.id_apply,
          mul_re, mul_im, ofReal_re, ofReal_im, conj_re, conj_im]
        ring }
  have hli : LinearIndependent ℝ fun i : S => vec (wall i) := by
    rw [linearIndependent_iff']
    intro s g hg i hi
    have := congrArg (pair (wall i)) hg
    rw [map_sum, map_zero, Finset.sum_eq_single i] at this
    · rw [map_smul, smul_eq_mul, show pair (wall i) (vec (wall i)) = 1 from (wall i).inner_self,
        mul_one] at this
      exact this
    · intro j _ hj
      rw [map_smul, smul_eq_mul, show pair (wall i) (vec (wall j)) = 0 from
        h i.2 j.2 (fun e => hj (Subtype.ext e.symm)), mul_zero]
    · exact fun hc => absurd hi hc
  have : Finite S := hli.finite
  exact Set.toFinite S

/-- **A point of the chamber.** A locally finite family of planes, any two orthogonal or apart
and positively placed, has a point on all positive sides. -/
theorem exists_base_of_pairwise {ι : Type*} (wall : ι → Wall)
    (hpair : ∀ i j, i ≠ j → (wall i).inner (wall j) = 0 ∨
      ((wall i).inner (wall j) ≤ -1 ∧ ∀ p, 0 < (wall i).value p + (wall j).value p))
    (hfin : ∀ p R, {i | |(wall i).value p| ≤ R}.Finite) :
    ∃ p, ∀ i, 0 < (wall i).value p := by
  set p₀ := UpperHalfSpace.mk 0 1 one_pos
  set T := {i | (wall i).value p₀ ≤ 0}
  have hT : T.Pairwise fun i j => (wall i).inner (wall j) = 0 :=
    fun i hi j hj hij => (hpair i j hij).resolve_right fun h => by
      have hi' : (wall i).value p₀ ≤ 0 := hi
      have hj' : (wall j).value p₀ ≤ 0 := hj
      linarith [h.2 p₀]
  have hTfin := finite_of_pairwise_inner_eq_zero wall T hT
  have hzero : ∀ S ⊆ T, ∃ q, (∀ i ∈ S, (wall i).value q = 0) ∧
      (∀ i ∈ T, (wall i).value q ≤ 0) ∧ ∀ k ∉ T, 0 < (wall k).value q := by
    intro S hS
    induction S, hTfin.subset hS using Set.Finite.induction_on with
    | empty => exact ⟨p₀, by simp, fun i hi => hi, fun k hk => not_le.1 hk⟩
    | @insert i S hiS _ ih =>
      obtain ⟨q, hqS, hqT, hqK⟩ := ih (subset_trans (subset_insert i S) hS)
      have hiT : i ∈ T := hS (mem_insert i S)
      obtain ⟨q', hq', k, hk, hval⟩ := (wall i).exists_value_eq_zero q
      have hTq' : ∀ j ∈ T, j ≠ i → (wall j).value q' = k * (wall j).value q :=
        fun j hj hji => by rw [hval, hT hiT hj hji.symm, zero_mul, sub_zero]
      refine ⟨q', fun j hj => ?_, fun j hj => ?_, fun j hj => ?_⟩
      · rcases hj with rfl | hj
        · exact hq'
        · rw [hTq' j (hS (mem_insert_of_mem i hj)) fun e => hiS (e ▸ hj), hqS j hj, mul_zero]
      · rcases eq_or_ne j i with rfl | hji
        · exact hq'.le
        · rw [hTq' j hj hji]
          exact mul_nonpos_of_nonneg_of_nonpos hk.le (hqT j hj)
      · rcases hpair i j (fun e => hj (e ▸ hiT)) with h | h
        · rw [hval, h, zero_mul, sub_zero]
          exact mul_pos hk (hqK j hj)
        · linarith [h.2 q']
  obtain ⟨q₀, hq₀T, -, hq₀K⟩ := hzero T subset_rfl
  suffices h : ∀ S ⊆ T, ∃ q, (∀ i ∈ S, 0 < (wall i).value q) ∧
      (∀ i ∈ T \ S, (wall i).value q = 0) ∧ ∀ k ∉ T, 0 < (wall k).value q by
    obtain ⟨q, hqT, -, hqK⟩ := h T subset_rfl
    exact ⟨q, fun i => (em (i ∈ T)).elim (hqT i) (hqK i)⟩
  intro S hS
  induction S, hTfin.subset hS using Set.Finite.induction_on with
  | empty => exact ⟨q₀, by simp, fun i hi => hq₀T i hi.1, hq₀K⟩
  | @insert i S hiS _ ih =>
    obtain ⟨q, hqS, hqT, hqK⟩ := ih (subset_trans (subset_insert i S) hS)
    have hiT : i ∈ T := hS (mem_insert i S)
    obtain ⟨η, hη, hball⟩ := exists_ball_forall_pos (wall := fun k : (Tᶜ : Set ι) => wall k)
      (fun R => (hfin q R).preimage Subtype.coe_injective.injOn) fun k => hqK k k.2
    obtain ⟨r, hr, k, hk, δ, hδ, hval⟩ := (wall i).exists_step (hqT i ⟨hiT, hiS⟩) hη
    have hTr : ∀ j ∈ T, j ≠ i → (wall j).value r = k * (wall j).value q := fun j hj hji => by
      rw [hval, hT hiT hj hji.symm, mul_zero, add_zero]
    refine ⟨r, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_⟩
    · rcases hj with rfl | hj
      · rw [hval, hqT _ ⟨hiT, hiS⟩, inner_self]
        positivity
      · rw [hTr j (hS (mem_insert_of_mem i hj)) fun e => hiS (e ▸ hj)]
        exact mul_pos hk (hqS j hj)
    · rw [hTr j hj.1 fun e => hj.2 (e ▸ mem_insert i S),
        hqT j ⟨hj.1, fun h' => hj.2 (mem_insert_of_mem i h')⟩, mul_zero]
    · exact hball r (by rwa [mem_ball, dist_comm]) ⟨j, hj⟩

/-- **Local finiteness from discreteness.** Planes whose reflections are different elements of a
group with finitely many elements of bounded displacement form a locally finite family. -/
theorem finite_near_of_finite_dist {ι : Type*} (wall : ι → Wall)
    (hinj : Function.Injective fun i => (wall i).refl)
    {Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)} (hmem : ∀ i, (wall i).refl ∈ Γ)
    (hΓ : ∀ p r, {g | g ∈ Γ ∧ dist (g p) p ≤ r}.Finite) (p : UpperHalfSpace) (R : ℝ) :
    {i | |(wall i).value p| ≤ R}.Finite := by
  refine ((hΓ p (1 + R ^ 2 / 2)).preimage hinj.injOn).subset fun i (hi : |_| ≤ R) => ?_
  refine ⟨hmem i, ?_⟩
  have hc := (wall i).cosh_dist_refl p p
  rw [dist_self, Real.cosh_zero] at hc
  have h1 : dist ((wall i).refl p) p ≤ Real.cosh (dist ((wall i).refl p) p) :=
    (Real.self_le_sinh_iff.2 dist_nonneg).trans (Real.sinh_lt_cosh (x := _)).le
  nlinarith [sq_abs ((wall i).value p), abs_nonneg ((wall i).value p)]

end Wall

end Hyperbolic
