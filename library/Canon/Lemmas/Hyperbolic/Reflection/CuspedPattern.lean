/-
The ideal vertices of a right-angled chamber of finite volume.
-/
import Canon.Hyperbolic.CuspCompactification
import Canon.Lemmas.Hyperbolic.CommutingPair
import Canon.Lemmas.Hyperbolic.Reflection.Horofunction

/-!
# Cusped patterns of planes

A family of planes is a cusped pattern when every point of the sphere at infinity is covered by a
negative side or is a cusp: the inward normals of the planes through it lie in no closed
half-plane.  This is the hypothesis of the criterion of finite volume.  Two of the planes through
an uncovered point are tangent there, so there are finitely many uncovered points, every translate
of one is fixed by a parabolic element of the group, and the chamber enters a small horoball at
each of them.

## Main results

* `Hyperbolic.RightAngledWalls.IsCuspedPattern`: the condition.
* `Hyperbolic.RightAngledWalls.finite_uncovered`: finitely many points are uncovered.
* `Hyperbolic.RightAngledWalls.isParabolicFixedPoint_sphereMap`: they are parabolic fixed points.
* `Hyperbolic.RightAngledWalls.eventually_mem_horoball`: the chamber ends in horoballs at them.
-/

open Set Complex ComplexConjugate Filter Topology
open scoped OnePoint MatrixGroups

noncomputable section

namespace Hyperbolic

open UpperHalfSpace

namespace Wall

variable (u v : Wall)

/-- The inward normal of a plane at one of its points at infinity. -/
def idealNormal (x : OnePoint ℂ) : ℂ := x.elim u.b u.normalAt

/-- The normal at a point of the plane is a unit. -/
theorem normSq_idealNormal {x : OnePoint ℂ} (h : u.idealValue x = 0) :
    normSq (u.idealNormal x) = 1 := by
  have hn := u.normal
  induction x using OnePoint.rec with
  | infty =>
    rw [idealValue_infty] at h
    simpa [idealNormal, h] using hn
  | coe x =>
    simp only [idealValue_coe, boundaryValue, idealNormal, OnePoint.elim_some, normalAt,
      normSq_apply, mul_re, mul_im, add_re, add_im, conj_re, conj_im, ofReal_re,
      ofReal_im] at h hn ⊢
    linear_combination hn + u.a * h

/-- The product of two planes through a point at infinity is that of their normals there. -/
theorem inner_eq_re_idealNormal {x : OnePoint ℂ} (hu : u.idealValue x = 0)
    (hv : v.idealValue x = 0) :
    u.inner v = (conj (u.idealNormal x) * v.idealNormal x).re := by
  induction x using OnePoint.rec with
  | infty =>
    rw [idealValue_infty] at hu hv
    simp [inner, idealNormal, hu, hv]
  | coe x =>
    simp only [idealValue_coe, boundaryValue, idealNormal, OnePoint.elim_some, normalAt, inner,
      normSq_apply, mul_re, mul_im, add_re, add_im, conj_re, conj_im, ofReal_re,
      ofReal_im] at hu hv ⊢
    linear_combination (-(v.a / 2)) * hu + (-(u.a / 2)) * hv

/-- Two tangent or disjoint planes, positively placed, share at most one point at infinity. -/
theorem eq_of_idealValue_eq_zero {u v : Wall} (h : u.inner v ≤ -1) {o : UpperHalfSpace}
    (ho : 0 < u.value o + v.value o) {x y : OnePoint ℂ} (hxu : u.idealValue x = 0)
    (hxv : v.idealValue x = 0) (hyu : u.idealValue y = 0) (hyv : v.idealValue y = 0) : x = y := by
  set A := u.a + v.a with hA
  set B := u.b + v.b with hB
  have hdet : normSq B ≤ A * (u.d + v.d) := by
    have e : normSq B = normSq u.b + normSq v.b + 2 * (conj u.b * v.b).re := by
      simp only [hB, normSq_apply, add_re, add_im, mul_re, conj_re, conj_im]
      ring
    simp only [inner] at h
    nlinarith [u.normal, v.normal, e]
  have key : ∀ z : ℂ, u.boundaryValue z = 0 → v.boundaryValue z = 0 →
      A ≠ 0 ∧ z = -B / A := fun z h1 h2 => by
    have hsum : A * normSq z + 2 * (conj B * z).re + (u.d + v.d) = 0 := by
      simp only [boundaryValue, hA, hB, map_add, add_mul, add_re] at h1 h2 ⊢
      linear_combination h1 + h2
    rcases eq_or_ne A 0 with h0 | h0
    · exfalso
      have hB0 : B = 0 := normSq_eq_zero.1 (le_antisymm (by simpa [h0] using hdet)
        (normSq_nonneg B))
      simp only [h0, hB0, map_zero, zero_mul, zero_re, mul_zero, zero_add, add_zero] at hsum
      have hb : u.b + v.b = 0 := hB0
      have ha : u.a + v.a = 0 := h0
      have : u.value o + v.value o = (u.a + v.a) * coordN o +
          2 * (conj (u.b + v.b) * coordW o).re + (u.d + v.d) * coordD o := by
        simp only [value, map_add, add_mul, add_re]
        ring
      rw [this, ha, hb, hsum] at ho
      simp at ho
    · refine ⟨h0, ?_⟩
      have e : normSq ((A : ℂ) * z + B) + (A * (u.d + v.d) - normSq B) = 0 := by
        have := congrArg (A * ·) hsum
        simp only [mul_zero, normSq_apply, add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im,
          conj_re, conj_im] at this ⊢
        linear_combination this
      have hz : (A : ℂ) * z + B = 0 :=
        normSq_eq_zero.1 (le_antisymm (by linarith) (normSq_nonneg _))
      exact eq_div_of_mul_eq (ofReal_ne_zero.2 h0) (by linear_combination hz)
  induction x using OnePoint.rec with
  | infty =>
    induction y using OnePoint.rec with
    | infty => rfl
    | coe y =>
      rw [idealValue_infty] at hxu hxv
      exact absurd (show A = 0 by rw [hA, hxu, hxv, add_zero]) (key y hyu hyv).1
  | coe x =>
    induction y using OnePoint.rec with
    | infty =>
      rw [idealValue_infty] at hyu hyv
      exact absurd (show A = 0 by rw [hA, hyu, hyv, add_zero]) (key x hxu hxv).1
    | coe y => rw [(key x hxu hxv).2, (key y hyu hyv).2]

/-- The product of the reflections in two planes is the extension of a matrix of trace twice
their product. -/
theorem exists_moebius_eq_refl_mul_refl :
    ∃ A : SL(2, ℂ), moebius A = u.refl * v.refl ∧ A.val.trace = 2 * (u.inner v : ℂ) := by
  refine ⟨u.reflMatrix * Matrix.SpecialLinearGroup.map (starRingEnd ℂ) v.reflMatrix, ?_, ?_⟩
  · rw [map_mul, ← reflection_mul_moebius_mul_reflection, refl, refl]
    simp only [mul_assoc]
  · have e : ∀ i j, Matrix.SpecialLinearGroup.map (starRingEnd ℂ) v.reflMatrix i j =
        conj (v.reflMatrix i j) := fun _ _ => rfl
    simp only [Matrix.trace_fin_two, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply,
      Fin.sum_univ_two, e]
    simp only [reflMatrix, Matrix.SpecialLinearGroup.coe_mk, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, inner, map_mul, map_neg,
      conj_I, conj_conj, conj_ofReal]
    have hre : ((conj u.b * v.b).re : ℂ) = (conj u.b * v.b + u.b * conj v.b) / 2 := by
      rw [re_eq_add_conj]
      simp
    push_cast [hre]
    linear_combination (-(u.b * conj v.b + conj u.b * v.b - u.a * v.d - v.a * u.d : ℂ)) * I_sq

end Wall

/-- A matrix of trace `±2` that moves some point of hyperbolic space is parabolic. -/
theorem isParabolic_of_trace_sq {A : SL(2, ℂ)} (ht : A.val.trace ^ 2 = 4) (hA : moebius A ≠ 1) :
    (A : Matrix (Fin 2) (Fin 2) ℂ).IsParabolic := by
  refine ⟨?_, ?_⟩
  · rintro ⟨c, hc⟩
    refine hA ((moebius_eq_one_iff A).2 ?_)
    have e : ∀ i j, A i j = if i = j then c else 0 := fun i j => by
      rw [← hc]
      fin_cases i <;> fin_cases j <;> simp
    have hdet := A.det_coe
    rw [Matrix.det_fin_two, e, e, e, e] at hdet
    simp only [if_true, if_neg (show (0 : Fin 2) ≠ 1 by decide),
      if_neg (show (1 : Fin 2) ≠ 0 by decide), mul_zero, sub_zero] at hdet
    rcases mul_self_eq_one_iff.1 hdet with h | h
    · exact Or.inl (Matrix.SpecialLinearGroup.ext _ _ fun i j => by
        rw [e]; fin_cases i <;> fin_cases j <;> simp [h])
    · exact Or.inr (Matrix.SpecialLinearGroup.ext _ _ fun i j => by
        rw [e]; fin_cases i <;> fin_cases j <;> simp [h])
  · rw [Matrix.discr_fin_two, A.det_coe, ht]
    norm_num

namespace RightAngledWalls

variable {ι : Type*} (P : RightAngledWalls ι)

/-- Every point at infinity is covered by a negative side or is a cusp: the normals of the planes
through it lie in no closed half-plane. -/
def IsCuspedPattern : Prop :=
  ∀ x : OnePoint ℂ, (∃ i, (P.wall i).idealValue x < 0) ∨
    ∀ z : ℂ, z ≠ 0 → ∃ i, (P.wall i).idealValue x = 0 ∧
      (conj ((P.wall i).idealNormal x) * z).re < 0

/-- The points at infinity of the closed chamber. -/
def uncovered : Set (OnePoint ℂ) := {x | ∀ i, 0 ≤ (P.wall i).idealValue x}

/-- The hypothesis of the criterion of finite volume gives a cusped pattern. -/
theorem isCuspedPattern_of_covered_or_cusp
    (hinf : (∃ i, (P.wall i).a < 0) ∨
      ∀ z : ℂ, z ≠ 0 → ∃ i, (P.wall i).a = 0 ∧ (conj (P.wall i).b * z).re < 0)
    (hfin : ∀ x : ℂ, (∃ i, (P.wall i).boundaryValue x < 0) ∨
      ∀ z : ℂ, z ≠ 0 → ∃ i, (P.wall i).boundaryValue x = 0 ∧
        (conj ((P.wall i).normalAt x) * z).re < 0) :
    P.IsCuspedPattern := fun x => by
  induction x using OnePoint.rec with
  | infty => exact hinf
  | coe x => exact hfin x

variable {P}

/-- An uncovered point of a cusped pattern is a cusp. -/
theorem IsCuspedPattern.cusp (hP : P.IsCuspedPattern) {x : OnePoint ℂ} (hx : x ∈ P.uncovered)
    {z : ℂ} (hz : z ≠ 0) :
    ∃ i, (P.wall i).idealValue x = 0 ∧ (conj ((P.wall i).idealNormal x) * z).re < 0 :=
  (hP x).resolve_left (fun ⟨i, hi⟩ => (hx i).not_gt hi) z hz

/-- A cusped pattern has a plane. -/
theorem IsCuspedPattern.nonempty (hP : P.IsCuspedPattern) : Nonempty ι := by
  rcases hP ∞ with ⟨i, -⟩ | h
  · exact ⟨i⟩
  · exact ⟨(h 1 one_ne_zero).choose⟩

/-- Two planes through an uncovered point are tangent there. -/
theorem IsCuspedPattern.exists_tangent (hP : P.IsCuspedPattern) {x : OnePoint ℂ}
    (hx : x ∈ P.uncovered) :
    ∃ i j, (P.wall i).idealValue x = 0 ∧ (P.wall j).idealValue x = 0 ∧
      (P.wall i).inner (P.wall j) = -1 := by
  obtain ⟨i, hi, -⟩ := hP.cusp hx one_ne_zero
  have h1 := (P.wall i).normSq_idealNormal hi
  obtain ⟨j, hj, hlt⟩ := hP.cusp hx (z := (P.wall i).idealNormal x)
    fun e => by simp [e] at h1
  rw [← (P.wall j).inner_eq_re_idealNormal _ hj hi, Wall.inner_comm] at hlt
  have hne : i ≠ j := fun e => by
    subst e
    rw [Wall.inner_self] at hlt
    linarith
  refine ⟨i, j, hi, hj, le_antisymm ?_ ?_⟩
  · rcases P.inner_eq_zero_or_le i j hne with h | h
    · linarith
    · exact h
  · rw [(P.wall i).inner_eq_re_idealNormal _ hi hj]
    have h2 := (P.wall j).normSq_idealNormal hj
    simp only [normSq_apply, mul_re, conj_re, conj_im] at h1 h2 ⊢
    nlinarith [sq_nonneg (((P.wall i).idealNormal x).re + ((P.wall j).idealNormal x).re),
      sq_nonneg (((P.wall i).idealNormal x).im + ((P.wall j).idealNormal x).im)]

/-- A cusped pattern of finitely many planes has finitely many uncovered points. -/
theorem IsCuspedPattern.finite_uncovered [Finite ι] (hP : P.IsCuspedPattern) :
    P.uncovered.Finite := by
  choose i j hi hj hij using fun x : P.uncovered => hP.exists_tangent x.2
  refine Set.finite_coe_iff.1 (Finite.of_injective (fun x => (i x, j x)) fun x y hxy => ?_)
  obtain ⟨h1, h2⟩ := Prod.mk.injEq .. ▸ hxy
  exact Subtype.ext (Wall.eq_of_idealValue_eq_zero (hij x).le
    (add_pos (P.value_base_pos _) (P.value_base_pos _)) (hi x) (hj x)
    (h1 ▸ hi y) (h2 ▸ hj y))

/-- The translates of an uncovered point are parabolic fixed points of the reflection group. -/
theorem IsCuspedPattern.isParabolicFixedPoint_sphereMap (hP : P.IsCuspedPattern) {x : OnePoint ℂ}
    (hx : x ∈ P.uncovered) {g : UpperHalfSpace ≃ᵢ UpperHalfSpace} (hg : g ∈ P.group) :
    IsParabolicFixedPoint P.group (sphereMap g x) := by
  obtain ⟨i, j, hi, hj, hij⟩ := hP.exists_tangent hx
  obtain ⟨A, hA, htr⟩ := (P.wall i).exists_moebius_eq_refl_mul_refl (P.wall j)
  have hA1 : moebius A ≠ 1 := fun e => by
    rw [hA] at e
    have h : (P.wall i).refl P.base = (P.wall j).refl P.base := by
      have h := congrArg (fun f : UpperHalfSpace ≃ᵢ UpperHalfSpace => (P.wall i).refl (f P.base)) e
      simp only [IsometryEquiv.mul_apply, Wall.refl_refl] at h
      exact h.symm
    have h2 := congrArg (P.wall i).value h
    rw [Wall.value_refl_self, Wall.value_refl, Wall.inner_comm, hij] at h2
    linarith [P.value_base_pos i, P.value_base_pos j]
  have hAmem : moebius A ∈ P.group := by
    rw [hA]
    exact mul_mem (Subgroup.subset_closure (mem_range_self (f := fun i => (P.wall i).refl) i))
      (Subgroup.subset_closure (mem_range_self (f := fun i => (P.wall i).refl) j))
  have hAfix : sphereMap (moebius A) x = x := by
    rw [hA, sphereMap_mul, Wall.sphereMap_refl_eq_self hj, Wall.sphereMap_refl_eq_self hi]
  have ht : A.val.trace ^ 2 = 4 := by
    rw [htr, hij]
    norm_num
  obtain ⟨A', hA', ht'⟩ : ∃ A' : SL(2, ℂ),
      moebius A' = g * moebius A * g⁻¹ ∧ A'.val.trace ^ 2 = 4 := by
    obtain ⟨B, rfl | rfl⟩ := exists_moebius_eq_or_eq_mul_reflection g
    · refine ⟨B * A * B⁻¹, by rw [map_mul, map_mul, map_inv], ?_⟩
      rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.trace_mul_comm,
        ← Matrix.SpecialLinearGroup.coe_mul, ← mul_assoc, inv_mul_cancel, one_mul, ht]
    · refine ⟨B * Matrix.SpecialLinearGroup.map (starRingEnd ℂ) A * B⁻¹, ?_, ?_⟩
      · rw [map_mul, map_mul, map_inv, ← reflection_mul_moebius_mul_reflection, mul_inv_rev,
          inv_eq_of_mul_eq_one_right reflection_mul_reflection]
        simp only [mul_assoc]
      · rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.trace_mul_comm,
          ← Matrix.SpecialLinearGroup.coe_mul, ← mul_assoc, inv_mul_cancel, one_mul]
        have : (Matrix.SpecialLinearGroup.map (starRingEnd ℂ) A).val.trace =
            conj A.val.trace := by
          simp [Matrix.trace_fin_two]
        rw [this, ← map_pow, ht]
        exact map_ofNat _ 4
  refine ⟨A', ?_, isParabolic_of_trace_sq ht' ?_, ?_⟩
  · rw [hA']
    exact mul_mem (mul_mem hg hAmem) (inv_mem hg)
  · rw [hA']
    exact fun e => hA1 (conj_eq_one_iff.1 e)
  · rw [← sphereMap_moebius, hA', sphereMap_mul, sphereMap_mul, sphereMap_inv_apply, hAfix]

/-- Near an uncovered point the chamber lies in any horoball there. -/
theorem IsCuspedPattern.eventually_mem_horoball [Finite ι] (hP : P.IsCuspedPattern)
    {x : OnePoint ℂ} (hx : x ∈ P.uncovered) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p in idealNhds x, p ∈ P.closedChamber → horofunction x p < ε := by
  have key : ∀ w : ι → Wall, (∀ z : ℂ, z ≠ 0 → ∃ i, (w i).a = 0 ∧ (conj (w i).b * z).re < 0) →
      ∀ᶠ p in idealNhds (∞ : OnePoint ℂ), (∀ i, 0 ≤ (w i).value p) → horofunction ∞ p < ε := by
    intro w hcusp
    classical
    cases nonempty_fintype ι
    set S := Finset.univ.filter fun i => (w i).a = 0
    have hS : S.Nonempty := ⟨(hcusp 1 one_ne_zero).choose,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, (hcusp 1 one_ne_zero).choose_spec.1⟩⟩
    set m : ℂ → ℝ := fun z => S.inf' hS fun i => (conj (w i).b * z).re
    have hm : Continuous m := Continuous.finset_inf'_apply hS fun i _ => by fun_prop
    obtain ⟨z₀, hz₀, hmax⟩ := (isCompact_sphere (0 : ℂ) 1).exists_isMaxOn
      ⟨1, by simp⟩ hm.continuousOn
    have hneg : m z₀ < 0 := by
      obtain ⟨i, hi, hlt⟩ := hcusp z₀ (by rintro rfl; simp at hz₀)
      exact (Finset.inf'_le _ (Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩)).trans_lt hlt
    set D := ∑ i, |(w i).d|
    set R := D / (-2 * m z₀)
    have hR : 0 ≤ R := div_nonneg (Finset.sum_nonneg fun i _ => abs_nonneg _) (by linarith)
    have hout := (tendsto_idealNhds_infty_iff.1 (tendsto_id (x := idealNhds ∞))).eventually
      (((isCompact_closedBall (0 : ℂ) R).prod
        (isCompact_Icc (a := (0 : ℝ)) (b := 1 / ε))).compl_mem_cocompact)
    filter_upwards [hout] with p hp hC
    have hz : ‖p.z‖ ≤ R := by
      rcases eq_or_ne p.z 0 with h0 | h0
      · simpa [h0] using hR
      have hsph : p.z / ‖p.z‖ ∈ Metric.sphere (0 : ℂ) 1 := by simp [h0]
      obtain ⟨i, hi, hmin⟩ := S.exists_mem_eq_inf' hS fun i => (conj (w i).b * (p.z / ‖p.z‖)).re
      have hle : (conj (w i).b * (p.z / ‖p.z‖)).re ≤ m z₀ := hmin.symm.trans_le (hmax hsph)
      rw [← mul_div_assoc, div_ofReal_re, div_le_iff₀ (norm_pos_iff.2 h0)] at hle
      have hval : 0 ≤ (w i).boundaryValue p.z + (w i).a * p.t ^ 2 := by
        rw [← Wall.mul_value]
        exact mul_nonneg p.t_pos.le (hC i)
      simp only [Wall.boundaryValue, (Finset.mem_filter.1 hi).2, zero_mul, zero_add,
        add_zero] at hval
      rw [le_div_iff₀ (by linarith)]
      have hd : |(w i).d| ≤ D :=
        Finset.single_le_sum (fun j _ => abs_nonneg (w j).d) (Finset.mem_univ i)
      nlinarith [le_abs_self (w i).d]
    have ht : 1 / ε < p.t := not_le.1 fun hle => hp
      ⟨mem_closedBall_zero_iff.2 hz, p.t_pos.le, hle⟩
    rw [horofunction_infty, div_lt_iff₀ p.t_pos]
    rwa [div_lt_iff₀ hε, mul_comm] at ht
  induction x using OnePoint.rec with
  | infty => exact key P.wall fun z hz => hP.cusp hx hz
  | coe x =>
    have hw : ∀ z : ℂ, z ≠ 0 → ∃ i, ((Wall.circle x).reflect (P.wall i)).a = 0 ∧
        (conj ((Wall.circle x).reflect (P.wall i)).b * z).re < 0 := fun z hz => by
      obtain ⟨i, hi, hlt⟩ := hP.cusp hx hz
      rw [Wall.idealValue_coe] at hi
      refine ⟨i, by rw [(Wall.reflect_circle (P.wall i) x).1, hi], ?_⟩
      rw [(Wall.reflect_circle (P.wall i) x).2 hi]
      exact hlt
    have htend := tendsto_sphereMap (Wall.circle x).refl (x : OnePoint ℂ)
    rw [Wall.sphereMap_refl_pole (Wall.circle x) (by simp [Wall.circle])] at htend
    filter_upwards [htend.eventually (key _ hw)] with p hp hC
    rw [← horofunction_infty_circle_refl]
    exact hp fun i => by rw [Wall.value_reflect, Wall.refl_refl]; exact hC i

/-- Near a covered point there is no chamber. -/
theorem eventually_notMem_closedChamber {x : OnePoint ℂ} {i : ι}
    (hi : (P.wall i).idealValue x < 0) : ∀ᶠ p in idealNhds x, p ∉ P.closedChamber := by
  have h : x ∈ innerShadow {p | (P.wall i).value p < 0} := by
    rw [Wall.innerShadow_value_neg]
    exact hi
  exact (show ∀ᶠ p in idealNhds x, (P.wall i).value p < 0 from h).mono fun p hp hC =>
    (hC i).not_gt hp

end RightAngledWalls

end Hyperbolic
