/-
The corners of a bent surface.
-/
import Canon.Lemmas.Hyperbolic.Reflection.PlaneGrowth
import Canon.Lemmas.Kleinian.Gluing.Pairing.Flags

/-!
# Corners of a bent surface

Two orthogonal planes of a right-angled family meet in a line, and in linear coordinates the
vectors on the line are spanned by two null vectors. A third plane orthogonal to both separates
them; two tangent planes determine a null vector, nonnegative on every plane and zero only on the
two and the planes orthogonal to both, of which there are at most two. So the vector of a corner
is in the closed chamber and vanishes on its own planes only, and the part in the chamber of a
side of a face is spanned by the vectors of exactly two corners.

## Main results

* `Kleinian.Gluing.Pairing.IsCorner.lorentz_cornerVector_self`,
  `Kleinian.Gluing.Pairing.IsCorner.cornerVector_nonneg`,
  `Kleinian.Gluing.Pairing.IsCorner.lorentz_cornerVector_eq_zero_iff`: the vector of a corner.
* `Kleinian.Gluing.Pairing.IsFrame.mem_corners_iff`: the corners of the domain.
* `Kleinian.Gluing.Pairing.IsFrame.finite_near_corner`: near a corner only its planes matter.
* `Kleinian.Gluing.Pairing.IsFrame.exists_two_corners`: the two corners of a side.
-/

open Set Filter Topology
open Hyperbolic Hyperbolic.UpperHalfSpace
open scoped OnePoint

noncomputable section

namespace Kleinian.Gluing.Pairing

/-- A vector orthogonal to a future timelike one is spacelike. -/
private theorem lorentz_self_pos_of_orthogonal {E x : Fin 4 → ℝ} (hE : lorentz E E < 0)
    (hE0 : 0 < E 0) (h : lorentz x E = 0) (hx : x ≠ 0) : 0 < lorentz x x := by
  by_contra hle
  have e := eq_smul_of_lorentz_eq_zero hE.le hE0 (not_lt.1 hle) (by rw [lorentz_comm, h])
  rw [e, map_smul, LinearMap.smul_apply, smul_eq_mul] at h
  rw [(mul_eq_zero.1 h).resolve_right hE.ne, zero_smul] at e
  exact hx e

/-- Two future null vectors with product zero are proportional. -/
private theorem eq_smul_of_null {x y : Fin 4 → ℝ} (hx : lorentz x x = 0)
    (hy : lorentz y y = 0) (hy0 : 0 < y 0) (h : lorentz x y = 0) : x = (x 0 / y 0) • y :=
  eq_smul_of_lorentz_eq_zero hy.le hy0 hx.le (by rw [lorentz_comm, h])

/-- Two orthogonal unit spacelike vectors in a frame of the space. -/
private theorem exists_frame {a b : Fin 4 → ℝ} (ha : lorentz a a = 1) (hb : lorentz b b = 1)
    (hab : lorentz a b = 0) :
    ∃ E u, lorentz E E = -1 ∧ 0 < E 0 ∧ lorentz u u = 1 ∧ lorentz E u = 0 ∧ lorentz E a = 0 ∧
      lorentz E b = 0 ∧ lorentz u a = 0 ∧ lorentz u b = 0 ∧
      ∀ x, x = -lorentz x E • E + lorentz x u • u + lorentz x a • a + lorentz x b • b := by
  set e : Fin 4 → ℝ := ![1, 0, 0, 0]
  have he : ∀ x, lorentz x e = -x 0 := fun x => by simp [lorentz_apply, e]
  set F := e - lorentz e a • a - lorentz e b • b with hF
  have hba : lorentz b a = 0 := by rw [lorentz_comm, hab]
  have hFa : lorentz F a = 0 := by simp [hF, ha, hba]
  have hFb : lorentz F b = 0 := by simp [hF, hb, hab]
  have hFF : lorentz F F < 0 := by
    have h1 : lorentz F F = lorentz F e := by
      conv_lhs => enter [2]; rw [hF]
      simp [hFa, hFb]
    have h2 : lorentz F e = -1 - lorentz e a ^ 2 - lorentz e b ^ 2 := by
      rw [hF]
      simp [lorentz_comm a e, lorentz_comm b e, show lorentz e e = -1 by rw [he]; simp [e], sq]
    linarith [sq_nonneg (lorentz e a), sq_nonneg (lorentz e b)]
  have hF0 : 0 < F 0 := by
    have h1 : lorentz F e = lorentz F F := by
      conv_rhs => enter [2]; rw [hF]
      simp [hFa, hFb]
    linarith [he F]
  set E := (√(-lorentz F F))⁻¹ • F with hE
  have hs : 0 < √(-lorentz F F) := Real.sqrt_pos.2 (by linarith)
  have hEE : lorentz E E = -1 := by
    simp only [hE, map_smul, LinearMap.smul_apply, smul_eq_mul]
    field_simp
    rw [Real.sq_sqrt (by linarith)]
    ring
  have hE0 : 0 < E 0 := by simp [hE]; positivity
  have hEa : lorentz E a = 0 := by simp [hE, hFa]
  have hEb : lorentz E b = 0 := by simp [hE, hFb]
  let f : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) := LinearMap.pi ![lorentz E, lorentz a, lorentz b]
  obtain ⟨z, hzf, hz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := f) (by simp))
  have hz' : ∀ k, f z k = 0 := fun k => by rw [LinearMap.mem_ker.1 hzf]; rfl
  have hzE : lorentz z E = 0 := by simpa [f, lorentz_comm z] using hz' 0
  have hza : lorentz z a = 0 := by simpa [f, lorentz_comm z] using hz' 1
  have hzb : lorentz z b = 0 := by simpa [f, lorentz_comm z] using hz' 2
  have hzz := lorentz_self_pos_of_orthogonal (by linarith) hE0 hzE hz
  set u := (√(lorentz z z))⁻¹ • z with hu
  have huu : lorentz u u = 1 := by
    simp only [hu, map_smul, LinearMap.smul_apply, smul_eq_mul]
    field_simp
    rw [Real.sq_sqrt hzz.le]
  have huE : lorentz u E = 0 := by simp [hu, hzE]
  have hua : lorentz u a = 0 := by simp [hu, hza]
  have hub : lorentz u b = 0 := by simp [hu, hzb]
  have hEu : lorentz E u = 0 := by rw [lorentz_comm, huE]
  refine ⟨E, u, hEE, hE0, huu, hEu, hEa, hEb, hua, hub, fun x => ?_⟩
  have hli : LinearIndependent ℝ ![E, u, a, b] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at hc
    have h0 := congrArg (lorentz E) hc
    have h1 := congrArg (lorentz u) hc
    have h2 := congrArg (lorentz a) hc
    have h3 := congrArg (lorentz b) hc
    simp [hEE, hEu, hEa, hEb] at h0
    simp [huu, huE, hua, hub] at h1
    simp [ha, hab, lorentz_comm a E, hEa, lorentz_comm a u, hua] at h2
    simp [hb, hba, lorentz_comm b E, hEb, lorentz_comm b u, hub] at h3
    intro i
    fin_cases i
    exacts [h0, h1, h2, h3]
  refine sub_eq_zero.1 (eq_zero_of_lorentz_eq_zero hli fun j => ?_)
  fin_cases j <;>
    simp [hEE, hEu, hEa, hEb, huu, huE, hua, hub, ha, hb, hab, hba, lorentz_comm a E,
      lorentz_comm a u, lorentz_comm b E, lorentz_comm b u]

/-- A vector orthogonal to two orthogonal spacelike ones and to a null vector orthogonal to them
is a multiple of the null one. -/
private theorem eq_smul_of_orth {a b N x : Fin 4 → ℝ} (ha : lorentz a a = 1)
    (hb : lorentz b b = 1) (hab : lorentz a b = 0) (hN : lorentz N N = 0) (hN0 : 0 < N 0)
    (hNa : lorentz N a = 0) (hNb : lorentz N b = 0) (hxa : lorentz x a = 0)
    (hxb : lorentz x b = 0) (hxN : lorentz x N = 0) : x = (x 0 / N 0) • N := by
  obtain ⟨E, u, hEE, hE0, -, -, -, -, -, -, hex⟩ := exists_frame ha hb hab
  have hNne : N ≠ 0 := fun e => by simp [e] at hN0
  have hNE : lorentz N E ≠ 0 := fun e =>
    (lorentz_self_pos_of_orthogonal (by linarith) hE0 e hNne).ne' hN
  set c := lorentz x E / lorentz N E
  set d := x - c • N with hd
  have hdE : lorentz d E = 0 := by simp [hd, c, hNE]
  have hdN : lorentz d N = 0 := by simp [hd, hxN, hN]
  have hd0 : d = 0 := by
    have e := hex d
    rw [hdE, show lorentz d a = 0 by simp [hd, hxa, hNa],
      show lorentz d b = 0 by simp [hd, hxb, hNb]] at e
    simp only [neg_zero, zero_smul, zero_add, add_zero] at e
    have hNu : lorentz u N ≠ 0 := fun h0 => hNE <| by
      have e' := congrArg (lorentz N) (hex N)
      rw [hN, hNa, hNb, lorentz_comm N u, h0] at e'
      simpa using e'
    have e₂ : lorentz d u * lorentz u N = 0 := by
      have e' := congrArg (fun z => lorentz z N) e
      simp [hdN] at e'
      rcases e' with h | h <;> simp [h]
    rw [e, (mul_eq_zero.1 e₂).resolve_right hNu, zero_smul]
  have hx : x = c • N := sub_eq_zero.1 hd0
  have h0 : x 0 = c * N 0 := by rw [hx]; rfl
  rw [h0, mul_div_assoc, div_self hN0.ne', mul_one, ← hx]

variable {ι : Type*} {P : RightAngledWalls ι} {A : Set ι}

/-- The product of two normals. -/
private theorem lorentz_normal (i j : ι) :
    lorentz (P.wall i).normalVector (P.wall j).normalVector = (P.wall i).inner (P.wall j) :=
  (Wall.inner_eq_lorentz _ _).symm

/-- The product of two different planes is not positive. -/
private theorem inner_nonpos {i j : ι} (h : i ≠ j) : (P.wall i).inner (P.wall j) ≤ 0 := by
  rcases P.inner_eq_zero_or_le i j h with e | e <;> linarith

/-- Planes of product at most minus one have positive sum on future timelike vectors. -/
private theorem lorentz_add_pos {i j : ι} (h : (P.wall i).inner (P.wall j) ≤ -1)
    {v : Fin 4 → ℝ} (hv : lorentz v v < 0) (h0 : 0 < v 0) :
    0 < lorentz (P.wall i).normalVector v + lorentz (P.wall j).normalVector v := by
  set s := √(-lorentz v v) with hs_def
  have hs : 0 < s := Real.sqrt_pos.2 (by linarith)
  obtain ⟨p, hp⟩ := exists_toHyperboloid_eq (X := s⁻¹ • v) (by
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    field_simp
    rw [hs_def, Real.sq_sqrt (by linarith)]
    ring) (by simpa using mul_pos (inv_pos.2 hs) h0)
  have h' := P.value_add_pos h p
  simp only [Wall.value_eq_lorentz, hp, map_smul, smul_eq_mul] at h'
  refine pos_of_mul_pos_right (a := 2 * s⁻¹) ?_ (by positivity)
  linarith

/-- The vector of the point of tangency of two planes. -/
private theorem tangentSum {i j : ι} (h : (P.wall i).inner (P.wall j) = -1) :
    let N := -((P.wall i).normalVector + (P.wall j).normalVector)
    lorentz N N = 0 ∧ 0 < N 0 ∧
      (∀ k, lorentz (P.wall k).normalVector N =
        -((P.wall k).inner (P.wall i) + (P.wall k).inner (P.wall j))) ∧
      (∀ k, 0 ≤ lorentz (P.wall k).normalVector N) ∧
      ∀ k, lorentz (P.wall k).normalVector N = 0 ↔
        k = i ∨ k = j ∨ (IsOrth P k i ∧ IsOrth P k j) := by
  intro N
  have hv : ∀ k, lorentz (P.wall k).normalVector N =
      -((P.wall k).inner (P.wall i) + (P.wall k).inner (P.wall j)) := fun k => by
    simp [N, lorentz_normal]
  have h' : (P.wall j).inner (P.wall i) = -1 := by rwa [Wall.inner_comm]
  have hN : lorentz N N = 0 := by
    simp [N, lorentz_normal, Wall.inner_self, h, h']
  have hN0 : 0 < N 0 := by
    have hb := toHyperboloid_zero_pos P.base
    refine zero_lt_of_lorentz_neg hN.le (lorentz_toHyperboloid_self P.base ▸ by norm_num) hb.le ?_
    have hsum := P.value_add_pos h.le P.base
    rw [Wall.value_eq_lorentz, Wall.value_eq_lorentz] at hsum
    simp [N]
    linarith
  refine ⟨hN, hN0, hv, fun k => ?_, fun k => ?_⟩
  · rw [hv]
    by_cases hki : k = i
    · subst hki
      simp [Wall.inner_self, h]
    by_cases hkj : k = j
    · subst hkj
      simp [Wall.inner_self, h']
    linarith [inner_nonpos (P := P) hki, inner_nonpos (P := P) hkj]
  · rw [hv]
    by_cases hki : k = i
    · subst hki
      simp [Wall.inner_self, h]
    by_cases hkj : k = j
    · subst hkj
      simp [Wall.inner_self, h']
    refine ⟨fun e => .inr (.inr ⟨?_, ?_⟩), fun e => ?_⟩
    · show (P.wall k).inner (P.wall i) = 0
      linarith [inner_nonpos (P := P) hki, inner_nonpos (P := P) hkj]
    · show (P.wall k).inner (P.wall j) = 0
      linarith [inner_nonpos (P := P) hki, inner_nonpos (P := P) hkj]
    · rcases e with e | e | ⟨e₁, e₂⟩
      · exact absurd e hki
      · exact absurd e hkj
      · rw [show (P.wall k).inner (P.wall i) = 0 from e₁,
          show (P.wall k).inner (P.wall j) = 0 from e₂]
        norm_num

/-- Planes orthogonal to two tangent ones are tangent, and there are at most two. -/
private theorem orth_tangent_pair {a b i j : ι} (hab : (P.wall a).inner (P.wall b) = -1)
    (hia : IsOrth P i a) (hib : IsOrth P i b) (hja : IsOrth P j a) (hjb : IsOrth P j b)
    (hij : i ≠ j) :
    (P.wall i).inner (P.wall j) = -1 ∧
      ∀ k, IsOrth P k a → IsOrth P k b → k = i ∨ k = j := by
  obtain ⟨hN, hN0, hv, -, -⟩ := tangentSum hab
  set N := -((P.wall a).normalVector + (P.wall b).normalVector) with hNdef
  have hNa : lorentz N (P.wall a).normalVector = 0 := by
    rw [lorentz_comm, hv, Wall.inner_self, hab]
    norm_num
  have hNk : ∀ k, IsOrth P k a → IsOrth P k b → lorentz (P.wall k).normalVector N = 0 :=
    fun k h₁ h₂ => by
      rw [hv, show (P.wall k).inner (P.wall a) = 0 from h₁,
        show (P.wall k).inner (P.wall b) = 0 from h₂]
      norm_num
  have hNi : lorentz N (P.wall i).normalVector = 0 := by rw [lorentz_comm, hNk i hia hib]
  -- a plane orthogonal to both has normal minus that of `i`, up to a multiple of `N`
  have hform : ∀ k, IsOrth P k a → IsOrth P k b → k ≠ i →
      (P.wall k).inner (P.wall i) = -1 ∧
        ∃ t : ℝ, (P.wall k).normalVector = -(P.wall i).normalVector + t • N := by
    intro k hka hkb hki
    have hk : (P.wall k).inner (P.wall a) = 0 := hka
    have hi : (P.wall i).inner (P.wall a) = 0 := hia
    set c := (P.wall k).inner (P.wall i)
    set Y := (P.wall k).normalVector - c • (P.wall i).normalVector with hY
    have e : Y = (Y 0 / N 0) • N := eq_smul_of_orth (Wall.lorentz_normalVector_self (P.wall a))
      (Wall.lorentz_normalVector_self (P.wall i))
      ((lorentz_normal a i).trans hia.symm) hN hN0 hNa hNi
      (by simp [hY, lorentz_normal, hk, hi]) (by simp [hY, c, lorentz_normal, Wall.inner_self])
      (by simp [hY, hNk k hka hkb, hNk i hia hib])
    have hYY : lorentz Y Y = 0 := by rw [e]; simp [hN]
    have hcc : c * c = 1 := by
      simp [hY, c, lorentz_normal, Wall.inner_self, Wall.inner_comm (P.wall i) (P.wall k)] at hYY
      linarith
    have hc : c = -1 := (mul_self_eq_one_iff.1 hcc).resolve_left fun h1 => by
      have := inner_nonpos (P := P) hki
      linarith
    refine ⟨hc, Y 0 / N 0, ?_⟩
    rw [← e, hY, hc]
    module
  obtain ⟨hij', -⟩ := hform j hja hjb hij.symm
  refine ⟨by rwa [Wall.inner_comm], fun k hka hkb => ?_⟩
  by_contra! hk
  obtain ⟨-, t', ht'⟩ := hform k hka hkb hk.1
  obtain ⟨-, t, ht⟩ := hform j hja hjb hij.symm
  have e := inner_nonpos (P := P) hk.2
  rw [← lorentz_normal, ht', ht] at e
  simp [lorentz_normal, Wall.inner_self, hN, hNk i hia hib, hNi] at e
  linarith

/-- No four planes are pairwise orthogonal. -/
private theorem not_four_orth {a b i j : ι} (hab : IsOrth P a b) (hia : IsOrth P i a)
    (hib : IsOrth P i b) (hja : IsOrth P j a) (hjb : IsOrth P j b) : ¬ IsOrth P i j := by
  intro hij
  obtain ⟨E, u, hEE, -, huu, hEu, -, -, -, -, hex⟩ :=
    exists_frame (Wall.lorentz_normalVector_self (P.wall a))
      (Wall.lorentz_normalVector_self (P.wall b)) ((lorentz_normal a b).trans hab)
  have hcoord : ∀ k, IsOrth P k a → IsOrth P k b → ∀ y,
      lorentz (P.wall k).normalVector y =
        -lorentz (P.wall k).normalVector E * lorentz E y +
          lorentz (P.wall k).normalVector u * lorentz u y := by
    intro k hka hkb y
    conv_lhs => rw [hex (P.wall k).normalVector,
      (lorentz_normal k a).trans hka, (lorentz_normal k b).trans hkb]
    simp
  have hii := hcoord i hia hib (P.wall i).normalVector
  have hjj := hcoord j hja hjb (P.wall j).normalVector
  have hij' := hcoord i hia hib (P.wall j).normalVector
  rw [Wall.lorentz_normalVector_self, lorentz_comm E, lorentz_comm u] at hii hjj
  rw [(lorentz_normal i j).trans hij, lorentz_comm E, lorentz_comm u] at hij'
  nlinarith [sq_nonneg (lorentz (P.wall i).normalVector E * lorentz (P.wall j).normalVector u -
    lorentz (P.wall i).normalVector u * lorentz (P.wall j).normalVector E)]

/-- The value of a plane at the point of a future null vector vanishes with the product. -/
private theorem idealValue_nullPoint {v : Fin 4 → ℝ} (hv : lorentz v v = 0) (h0 : 0 < v 0)
    (i : ι) : ∃ c > (0 : ℝ),
      (P.wall i).idealValue (nullPoint v) = c * lorentz (P.wall i).normalVector v := by
  obtain ⟨c, hc, e⟩ := exists_smul_nullLift hv h0
  refine ⟨2 / c, by positivity, ?_⟩
  rw [Wall.idealValue_eq_lorentz]
  conv_rhs => rw [e, map_smul, smul_eq_mul]
  field_simp

/-- The planes of a corner. -/
private theorem IsCorner.exists_witness {s : Finset ι} (h : IsCorner P A s) :
    ∃ n ∈ A, ∃ a b, a ≠ b ∧ IsOrth P n a ∧ IsOrth P n b ∧
      ((IsFinite P s ∧ IsOrth P a b ∧ ∀ i, i ∈ s ↔ i = n ∨ i = a ∨ i = b) ∨
        (¬ IsFinite P s ∧ (P.wall a).inner (P.wall b) = -1 ∧
          ∀ i, i ∈ s ↔ i = a ∨ i = b ∨ (IsOrth P i a ∧ IsOrth P i b))) := by
  obtain ⟨n, hn, a, b, hab, hna, hnb, hor, hs⟩ := h
  refine ⟨n, hn, a, b, hab, hna, hnb, ?_⟩
  by_cases ho : IsOrth P a b
  · have hs' : ∀ i, i ∈ s ↔ i = n ∨ i = a ∨ i = b := fun i => by rw [hs i]; simp [ho]
    refine .inl ⟨fun i hi j hj hij => ?_, ho, hs'⟩
    rcases (hs' i).1 hi with rfl | rfl | rfl <;> rcases (hs' j).1 hj with rfl | rfl | rfl <;>
      first | exact absurd rfl hij | assumption | exact IsOrth.symm ‹_›
  · refine .inr ⟨fun hf => ho (hf a ((hs a).2 (by simp)) b ((hs b).2 (by simp)) hab),
      hor.resolve_left ho, fun i => ?_⟩
    rw [hs i]
    constructor
    · rintro (rfl | h | h | h)
      · exact .inr (.inr ⟨hna, hnb⟩)
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr h.2)
    · rintro (h | h | h)
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr ⟨ho, h⟩))

/-- **An ideal corner.** Its vector is a positive multiple of minus the sum of the normals of two
of its tangent planes. -/
theorem IsCorner.exists_tangent {s : Finset ι} (h : IsCorner P A s) (hf : ¬ IsFinite P s) :
    ∃ n ∈ A, ∃ a b, IsOrth P n a ∧ IsOrth P n b ∧ (P.wall a).inner (P.wall b) = -1 ∧
      (∀ i, i ∈ s ↔ i = a ∨ i = b ∨ (IsOrth P i a ∧ IsOrth P i b)) ∧
      ∃ r > (0 : ℝ),
        cornerVector P s = r • -((P.wall a).normalVector + (P.wall b).normalVector) := by
  classical
  obtain ⟨n, hn, a, b, hab, hna, hnb, hor⟩ := h.exists_witness
  obtain ⟨-, hab1, hs⟩ := hor.resolve_left fun h' => hf h'.1
  refine ⟨n, hn, a, b, hna, hnb, hab1, hs, ?_⟩
  obtain ⟨hN, hN0, -, -, -⟩ := tangentSum hab1
  set N := -((P.wall a).normalVector + (P.wall b).normalVector) with hNdef
  have habo : ¬ IsOrth P a b := fun e => by
    rw [show (P.wall a).inner (P.wall b) = 0 from e] at hab1
    norm_num at hab1
  rw [cornerVector, if_neg hf]
  by_cases hc : ∃ c, IsOrth P c a ∧ IsOrth P c b ∧ c ≠ n
  · obtain ⟨c, hca, hcb, hcn⟩ := hc
    obtain ⟨hnc, hpair⟩ := orth_tangent_pair hab1 hna hnb hca hcb hcn.symm
    have hnco : ¬ IsOrth P n c := fun e => by
      rw [show (P.wall n).inner (P.wall c) = 0 from e] at hnc
      norm_num at hnc
    have hset : (s.filter fun i => ∃ j ∈ s, j ≠ i ∧ ¬ IsOrth P i j) = {a, b, n, c} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, hs]
      constructor
      · rintro ⟨e | e | ⟨e₁, e₂⟩, -⟩
        · exact .inl e
        · exact .inr (.inl e)
        · exact .inr (.inr (hpair i e₁ e₂))
      · rintro (rfl | rfl | rfl | rfl)
        · exact ⟨.inl rfl, b, .inr (.inl rfl), hab.symm, habo⟩
        · exact ⟨.inr (.inl rfl), a, .inl rfl, hab, fun e => habo e.symm⟩
        · exact ⟨.inr (.inr ⟨hna, hnb⟩), c, .inr (.inr ⟨hca, hcb⟩), hcn, hnco⟩
        · exact ⟨.inr (.inr ⟨hca, hcb⟩), n, .inr (.inr ⟨hna, hnb⟩), hcn.symm,
            fun e => hnco e.symm⟩
    obtain ⟨hM, hM0, hMv, -, -⟩ := tangentSum hnc
    set M := -((P.wall n).normalVector + (P.wall c).normalVector) with hMdef
    have hMN : lorentz M N = 0 := by
      rw [hMdef, hNdef]
      simp [lorentz_normal, show (P.wall n).inner (P.wall a) = 0 from hna,
        show (P.wall n).inner (P.wall b) = 0 from hnb,
        show (P.wall c).inner (P.wall a) = 0 from hca,
        show (P.wall c).inner (P.wall b) = 0 from hcb]
    refine ⟨1 + M 0 / N 0, by positivity, ?_⟩
    rw [hset, Finset.sum_insert (by simp [hab, hna.ne.symm, hca.ne.symm]),
      Finset.sum_insert (by simp [hnb.ne.symm, hcb.ne.symm]),
      Finset.sum_pair hcn.symm, add_smul, one_smul, ← eq_smul_of_null hM hN hN0 hMN]
    simp [hMdef, hNdef]
    abel
  · push Not at hc
    have hset : (s.filter fun i => ∃ j ∈ s, j ≠ i ∧ ¬ IsOrth P i j) = {a, b} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, hs]
      constructor
      · rintro ⟨e | e | ⟨e₁, e₂⟩, j, hj, hji, hij⟩
        · exact .inl e
        · exact .inr e
        · obtain rfl := hc i e₁ e₂
          rcases hj with rfl | rfl | ⟨hj₁, hj₂⟩
          · exact absurd e₁ hij
          · exact absurd e₂ hij
          · exact absurd (hc j hj₁ hj₂) hji
      · rintro (rfl | rfl)
        · exact ⟨.inl rfl, b, .inr (.inl rfl), hab.symm, habo⟩
        · exact ⟨.inr (.inl rfl), a, .inl rfl, hab, fun e => habo e.symm⟩
    refine ⟨1, one_pos, ?_⟩
    rw [hset, Finset.sum_pair hab, one_smul]

/-- The vector of a corner of three orthogonal planes. -/
private theorem IsCorner.finite_spec {s : Finset ι} (h : IsCorner P A s) (hf : IsFinite P s) :
    lorentz (cornerVector P s) (cornerVector P s) = -1 ∧ 0 < cornerVector P s 0 ∧
      ∀ i ∈ s, lorentz (P.wall i).normalVector (cornerVector P s) = 0 := by
  obtain ⟨n, -, a, b, -, hna, hnb, hor⟩ := h.exists_witness
  obtain ⟨-, hab, hs⟩ := hor.resolve_right fun h' => h'.1 hf
  obtain ⟨E, u, hEE, hE0, -, -, hEn, hEa, -, -, hex⟩ :=
    exists_frame (Wall.lorentz_normalVector_self (P.wall n))
      (Wall.lorentz_normalVector_self (P.wall a)) ((lorentz_normal n a).trans hna)
  set ξ := (P.wall b).normalVector with hξ
  have hEb : lorentz E ξ = lorentz ξ E := lorentz_comm _ _
  set v := E - lorentz E ξ • ξ with hv
  have hξn : lorentz ξ (P.wall n).normalVector = 0 := (lorentz_normal b n).trans hnb.symm
  have hξa : lorentz ξ (P.wall a).normalVector = 0 := (lorentz_normal b a).trans hab.symm
  have hξξ : lorentz ξ ξ = 1 := Wall.lorentz_normalVector_self _
  have hvv : lorentz v v = -1 - lorentz E ξ ^ 2 := by
    simp [hv, hEE, hξξ, ← hEb]
    ring
  have hvneg : lorentz v v < 0 := by nlinarith
  have hv0 : 0 < v 0 := by
    refine zero_lt_of_lorentz_neg hvneg.le (by linarith : lorentz E E ≤ 0) hE0.le ?_
    simp [hv, hEE, ← hEb]
    nlinarith
  set w := (√(-lorentz v v))⁻¹ • v with hw
  have hex' : ∃ w, lorentz w w = -1 ∧ 0 < w 0 ∧
      ∀ i ∈ s, lorentz (P.wall i).normalVector w = 0 := by
    refine ⟨w, ?_, ?_, fun i hi => ?_⟩
    · simp only [hw, map_smul, LinearMap.smul_apply, smul_eq_mul]
      field_simp
      rw [Real.sq_sqrt (by linarith)]
      field_simp [hvneg.ne]
    · have : 0 < √(-lorentz v v) := Real.sqrt_pos.2 (by linarith)
      simp [hw]
      positivity
    · rw [hw, map_smul, smul_eq_zero]
      refine .inr ?_
      rw [hv]
      rw [lorentz_comm]
      rcases (hs i).1 hi with rfl | rfl | rfl
      · simp [hEn, hξn]
      · simp [hEa, hξa]
      · simp [← hξ, hξξ]
  rw [cornerVector, if_pos hf]
  exact Classical.epsilon_spec hex'

namespace IsCorner

variable {s t : Finset ι} (h : IsCorner P A s)
include h

/-- The vector of a corner points to the future. -/
theorem cornerVector_zero_pos : 0 < cornerVector P s 0 := by
  by_cases hf : IsFinite P s
  · exact (h.finite_spec hf).2.1
  · obtain ⟨n, -, a, b, -, -, hab, -, r, hr, e⟩ := h.exists_tangent hf
    rw [e]
    exact mul_pos hr (tangentSum hab).2.1

open Classical in
/-- It is a unit timelike vector at a finite corner and null at an ideal one. -/
theorem lorentz_cornerVector_self :
    lorentz (cornerVector P s) (cornerVector P s) = if IsFinite P s then -1 else 0 := by
  split_ifs with hf
  · exact (h.finite_spec hf).1
  · obtain ⟨n, -, a, b, -, -, hab, -, r, -, e⟩ := h.exists_tangent hf
    rw [e, map_smul, map_smul, LinearMap.smul_apply, (tangentSum hab).1, smul_zero, smul_zero]

/-- Its square is not positive. -/
theorem lorentz_cornerVector_self_nonpos :
    lorentz (cornerVector P s) (cornerVector P s) ≤ 0 := by
  classical
  rw [h.lorentz_cornerVector_self]
  split_ifs <;> norm_num

/-- It is null exactly at an ideal corner. -/
theorem lorentz_cornerVector_self_eq_zero_iff :
    lorentz (cornerVector P s) (cornerVector P s) = 0 ↔ ¬ IsFinite P s := by
  classical
  rw [h.lorentz_cornerVector_self]
  split_ifs with hf <;> simp [hf]

/-- The sign of a plane at the vector: zero on the planes of the corner and positive elsewhere. -/
private theorem sign_cornerVector (i : ι) :
    (i ∈ s → lorentz (P.wall i).normalVector (cornerVector P s) = 0) ∧
      (i ∉ s → 0 < lorentz (P.wall i).normalVector (cornerVector P s)) := by
  by_cases hf : IsFinite P s
  · obtain ⟨hvv, hv0, hzero⟩ := h.finite_spec hf
    refine ⟨hzero i, fun hi => ?_⟩
    obtain ⟨n, -, a, b, -, hna, hnb, hor⟩ := h.exists_witness
    obtain ⟨-, hab, hs⟩ := hor.resolve_right fun h' => h'.1 hf
    rw [hs] at hi
    push Not at hi
    obtain ⟨j, hj, hij⟩ : ∃ j ∈ s, (P.wall i).inner (P.wall j) ≤ -1 := by
      by_contra! hc
      have ho : ∀ j ∈ s, i ≠ j → IsOrth P i j := fun j hj hne =>
        (P.inner_eq_zero_or_le i j hne).resolve_right (not_le.2 (hc j hj))
      exact not_four_orth hab (ho a ((hs a).2 (by simp)) hi.2.1)
        (ho b ((hs b).2 (by simp)) hi.2.2) hna hnb (ho n ((hs n).2 (by simp)) hi.1)
    have := lorentz_add_pos hij (by linarith : lorentz _ _ < 0) hv0
    rwa [hzero j hj, add_zero] at this
  · obtain ⟨n, -, a, b, -, -, hab, hs, r, hr, e⟩ := h.exists_tangent hf
    obtain ⟨-, -, -, hnn, hz⟩ := tangentSum hab
    rw [hs, e, map_smul, smul_eq_mul]
    exact ⟨fun hi => by rw [(hz i).2 hi, mul_zero],
      fun hi => mul_pos hr (lt_of_le_of_ne (hnn i) fun e' => hi ((hz i).1 e'.symm))⟩

/-- **The vector of a corner vanishes on its planes only.** -/
theorem lorentz_cornerVector_eq_zero_iff {i : ι} :
    lorentz (P.wall i).normalVector (cornerVector P s) = 0 ↔ i ∈ s :=
  ⟨fun e => by_contra fun hi => ((h.sign_cornerVector i).2 hi).ne' e, (h.sign_cornerVector i).1⟩

/-- It is positive on the other planes. -/
theorem cornerVector_pos {i : ι} (hi : i ∉ s) :
    0 < lorentz (P.wall i).normalVector (cornerVector P s) := (h.sign_cornerVector i).2 hi

/-- **It is in the closed chamber.** -/
theorem cornerVector_nonneg (i : ι) :
    0 ≤ lorentz (P.wall i).normalVector (cornerVector P s) := by
  by_cases hi : i ∈ s
  · exact ((h.sign_cornerVector i).1 hi).ge
  · exact (h.cornerVector_pos hi).le

/-- Corners with proportional vectors are equal. -/
theorem eq_of_smul (ht : IsCorner P A t) {c : ℝ} (hc : c ≠ 0)
    (e : cornerVector P t = c • cornerVector P s) : s = t := by
  ext i
  rw [← h.lorentz_cornerVector_eq_zero_iff, ← ht.lorentz_cornerVector_eq_zero_iff, e, map_smul,
    smul_eq_zero, or_iff_right hc]

end IsCorner

namespace IsFrame

variable {C : ι → Fin 4 → ℝ} (h : IsFrame P A C)
include h

/-- **The corners of the domain** are the points of the ideal corners with all planes in `A`. -/
theorem mem_corners_iff {q : OnePoint ℂ} :
    q ∈ P.corners A ↔ ∃ s, IsCorner P A s ∧ ¬ IsFinite P s ∧ (s : Set ι) ⊆ A ∧
      nullPoint (cornerVector P s) = q := by
  classical
  constructor
  · rintro ⟨a, ha, b, hb, c, hc, d, hd, ⟨hab, hbc, hcd, hda, hac, hbd⟩, z₁, z₂, z₃, z₄⟩
    obtain ⟨hac', hbd', -⟩ := Wall.exists_idealValue_eq_zero_of_square hab hbc hcd hda hac hbd
      (P.value_base_pos a) (P.value_base_pos b) (P.value_base_pos c) (P.value_base_pos d)
    have hbd0 : ¬ IsOrth P b d := fun e => by
      rw [show (P.wall b).inner (P.wall d) = 0 from e] at hbd'
      norm_num at hbd'
    have hne : a ≠ c := fun e => by
      rw [e, Wall.inner_self] at hac'
      norm_num at hac'
    have hbdne : b ≠ d := fun e => by
      rw [e, Wall.inner_self] at hbd'
      norm_num at hbd'
    have hcorner : IsCorner P A {a, b, c, d} := by
      refine ⟨a, ha, b, d, hbdne, hab, IsOrth.symm hda, .inr hbd', fun i => ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (e | e | rfl | e)
        · exact .inl e
        · exact .inr (.inl e)
        · exact .inr (.inr (.inr ⟨hbd0, IsOrth.symm hbc, hcd⟩))
        · exact .inr (.inr (.inl e))
      · rintro (e | e | e | ⟨-, e₁, e₂⟩)
        · exact .inl e
        · exact .inr (.inl e)
        · exact .inr (.inr (.inr e))
        · rcases (orth_tangent_pair hbd' hab (IsOrth.symm hda) (IsOrth.symm hbc) hcd hne).2
            i e₁ e₂ with e | e
          · exact .inl e
          · exact .inr (.inr (.inl e))
    have hnf : ¬ IsFinite P ({a, b, c, d} : Finset ι) := fun hf =>
      hbd0 (hf b (by simp) d (by simp) hbdne)
    refine ⟨_, hcorner, hnf, ?_, ?_⟩
    · simp only [Finset.coe_insert, Finset.coe_singleton, insert_subset_iff, singleton_subset_iff]
      exact ⟨ha, hb, hc, hd⟩
    obtain ⟨n, -, a', b', -, -, hab', hs, r, hr, e⟩ := hcorner.exists_tangent hnf
    obtain ⟨hN, hN0, -, -, -⟩ := tangentSum hab'
    rw [e, nullPoint_smul hr.ne']
    have hzero : ∀ i ∈ ({a, b, c, d} : Finset ι),
        lorentz (P.wall i).normalVector (nullLift q) = 0 := by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      have hv : (P.wall i).idealValue q = 0 := by
        rcases hi with rfl | rfl | rfl | rfl <;> assumption
      rw [Wall.idealValue_eq_lorentz] at hv
      linarith
    have hmul := eq_smul_of_null hN (lorentz_nullLift_self q) (nullLift_zero_pos q)
      (by simp [hzero a' ((hs a').2 (by simp)), hzero b' ((hs b').2 (by simp))])
    rw [hmul, nullPoint_smul (div_pos hN0 (nullLift_zero_pos q)).ne', nullPoint_nullLift]
  · rintro ⟨s, hs, hf, hsA, rfl⟩
    obtain ⟨n, hn, a, b, hna, hnb, hab, hmem, r, hr, e⟩ := hs.exists_tangent hf
    obtain ⟨hN, hN0, -, hnn, hz⟩ := tangentSum hab
    rw [e, nullPoint_smul hr.ne']
    set N := -((P.wall a).normalVector + (P.wall b).normalVector)
    have hval : ∀ i, (0 ≤ (P.wall i).idealValue (nullPoint N)) ∧
        ((P.wall i).idealValue (nullPoint N) = 0 ↔ i ∈ s) := fun i => by
      obtain ⟨c, hc, e⟩ := idealValue_nullPoint (P := P) hN hN0 i
      rw [e, mul_eq_zero, or_iff_right hc.ne', hz, hmem]
      exact ⟨mul_nonneg hc.le (hnn i), Iff.rfl⟩
    have ha : a ∈ s := (hmem a).2 (by simp)
    have hb : b ∈ s := (hmem b).2 (by simp)
    have hns : n ∈ s := (hmem n).2 (.inr (.inr ⟨hna, hnb⟩))
    rcases h.ideal_cases a (hsA ha) _ (fun i => (hval i).1) ((hval a).2.2 ha) with
      ⟨a₁, b₁, ha₁, hb₁, hab₁, z₁, z₂⟩ | ⟨c, hc, e'⟩
    swap
    · refine absurd ?_ (h.centre_pos a (hsA ha) n hna.symm).ne'
      have := (hval n).2.2 hns
      rw [Wall.idealValue_eq_lorentz, e', map_smul, smul_eq_mul] at this
      exact (mul_eq_zero.1 (mul_eq_zero.1 this |>.resolve_left two_ne_zero)).resolve_left hc.ne'
    have hboth : ∀ i, IsOrth P a i → (P.wall i).idealValue (nullPoint N) = 0 →
        IsOrth P i a ∧ IsOrth P i b := fun i hai hzi => by
      rcases (hmem i).1 ((hval i).2.1 hzi) with e | e | hh
      · exact absurd e hai.ne.symm
      · rw [← e, show (P.wall a).inner (P.wall i) = 0 from hai] at hab
        norm_num at hab
      · exact hh
    obtain ⟨p₁, p₂⟩ := hboth a₁ ha₁ z₁
    obtain ⟨q₁, q₂⟩ := hboth b₁ hb₁ z₂
    obtain ⟨c, hca, hcb, hcn⟩ : ∃ c, IsOrth P c a ∧ IsOrth P c b ∧ c ≠ n := by
      by_cases e₁ : a₁ = n
      · refine ⟨b₁, q₁, q₂, fun e₂ => ?_⟩
        rw [e₁, e₂, Wall.inner_self] at hab₁
        norm_num at hab₁
      · exact ⟨a₁, p₁, p₂, e₁⟩
    have hcs : c ∈ s := (hmem c).2 (.inr (.inr ⟨hca, hcb⟩))
    have hnc := (orth_tangent_pair hab hna hnb hca hcb hcn.symm).1
    exact ⟨n, hsA hns, a, hsA ha, c, hsA hcs, b, hsA hb,
      ⟨hna, hca.symm, hcb, hnb.symm, hnc.le, hab.le⟩,
      (hval n).2.2 hns, (hval a).2.2 ha, (hval c).2.2 hcs, (hval b).2.2 hb⟩

omit h in
/-- Near the vertex of a square every other plane is positive on future causal vectors. -/
private theorem eventually_pos_of_square {a b c d : ι} (hab : IsOrth P a b)
    (hbc : IsOrth P b c) (hcd : IsOrth P c d) (hda : IsOrth P d a)
    (hac : (P.wall a).inner (P.wall c) = -1) (hbd : (P.wall b).inner (P.wall d) = -1)
    {r : ℝ} (hr : 0 < r) :
    ∀ᶠ w in 𝓝 (r • -((P.wall a).normalVector + (P.wall c).normalVector)),
      lorentz w w ≤ 0 → 0 ≤ w 0 → ∀ i, i ≠ a → i ≠ b → i ≠ c → i ≠ d →
        0 < lorentz (P.wall i).normalVector w := by
  obtain ⟨hN, hN0, hNv, hNnn, hNz⟩ := tangentSum hac
  obtain ⟨hM, hM0, hMv, -, -⟩ := tangentSum hbd
  set N := -((P.wall a).normalVector + (P.wall c).normalVector) with hNdef
  set M := -((P.wall b).normalVector + (P.wall d).normalVector) with hMdef
  have hMN : lorentz M N = 0 := by
    rw [hMdef, hNdef]
    simp [lorentz_normal, show (P.wall b).inner (P.wall a) = 0 from hab.symm,
      show (P.wall b).inner (P.wall c) = 0 from hbc,
      show (P.wall d).inner (P.wall a) = 0 from hda,
      show (P.wall d).inner (P.wall c) = 0 from hcd.symm]
  set t := M 0 / N 0
  have ht : 0 < t := by positivity
  have hMt : M = t • N := eq_smul_of_null hM hN hN0 hMN
  set o := toHyperboloid P.base
  have hoN : lorentz o N < 0 := by
    have hsum := P.value_add_pos hac.le P.base
    rw [Wall.value_eq_lorentz, Wall.value_eq_lorentz] at hsum
    simp [hNdef, lorentz_comm o]
    linarith
  have hNa : lorentz N (P.wall a).normalVector = 0 := by
    rw [lorentz_comm, hNv, Wall.inner_self, hac]; norm_num
  have hNb : lorentz N (P.wall b).normalVector = 0 := by
    rw [lorentz_comm, hNv, show (P.wall b).inner (P.wall a) = 0 from hab.symm,
      show (P.wall b).inner (P.wall c) = 0 from hbc]
    norm_num
  have ha1 := Wall.lorentz_normalVector_self (P.wall a)
  have hb1 := Wall.lorentz_normalVector_self (P.wall b)
  have hab0 : lorentz (P.wall a).normalVector (P.wall b).normalVector = 0 :=
    (lorentz_normal a b).trans hab
  have hba0 : lorentz (P.wall b).normalVector (P.wall a).normalVector = 0 := by
    rw [lorentz_comm, hab0]
  set β : (Fin 4 → ℝ) → ℝ := fun w => lorentz w N / lorentz o N
  set x : (Fin 4 → ℝ) → (Fin 4 → ℝ) := fun w => w - β w • o with hxdef
  set γ : (Fin 4 → ℝ) → ℝ := fun w => lorentz (x w) (P.wall a).normalVector
  set δ : (Fin 4 → ℝ) → ℝ := fun w => lorentz (x w) (P.wall b).normalVector
  set y : (Fin 4 → ℝ) → (Fin 4 → ℝ) := fun w =>
    x w - γ w • (P.wall a).normalVector - δ w • (P.wall b).normalVector with hydef
  set α : (Fin 4 → ℝ) → ℝ := fun w => y w 0 / N 0
  have hrep : ∀ w, w = α w • N + β w • o + γ w • (P.wall a).normalVector +
      δ w • (P.wall b).normalVector := by
    intro w
    have hxN : lorentz (x w) N = 0 := by simp [hxdef, β, hoN.ne]
    have e : y w = α w • N := eq_smul_of_orth ha1 hb1 hab0 hN hN0 hNa hNb
      (by simp [hydef, γ, ha1, hba0]) (by simp [hydef, δ, hb1, hab0])
      (by simp [hydef, hxN, lorentz_comm _ N, hNa, hNb])
    rw [← e, hydef, hxdef]
    module
  have hlin : ∀ z : Fin 4 → ℝ, Continuous fun w => lorentz w z := fun z => by
    simp only [lorentz_apply]; fun_prop
  have hxc : Continuous x := continuous_id.sub (((hlin N).div_const _).smul continuous_const)
  have hyc : Continuous y := (hxc.sub (((hlin _).comp hxc).smul continuous_const)).sub
    (((hlin _).comp hxc).smul continuous_const)
  have hc : Continuous fun w => α w - |γ w| - t * |δ w| :=
    ((((continuous_apply 0).comp hyc).div_const _).sub ((hlin _).comp hxc).abs).sub
      (continuous_const.mul ((hlin _).comp hxc).abs)
  have hat : 0 < α (r • N) - |γ (r • N)| - t * |δ (r • N)| := by
    simp [α, y, γ, δ, x, β, hN, hNa, hNb, hN0.ne', hr]
  filter_upwards [hc.continuousAt.eventually_const_lt hat] with w hw hww hw0 i hia hib hic hid
  have hβ : 0 ≤ β w := div_nonneg_of_nonpos
    (lorentz_nonpos_of_future hww hw0 hN.le hN0.le) hoN.le
  set f := lorentz (P.wall i).normalVector
  have hfo : 0 < f o := by
    have := P.value_base_pos i
    rw [Wall.value_eq_lorentz] at this
    linarith
  have hfN : 0 < f N := by
    refine lt_of_le_of_ne (hNnn i) fun e => ?_
    rcases (hNz i).1 e.symm with e | e | ⟨e₁, e₂⟩
    · exact hia e
    · exact hic e
    · rcases (orth_tangent_pair hac (i := b) (j := d) hab.symm hbc hda hcd.symm (fun e => by
        rw [e, Wall.inner_self] at hbd; norm_num at hbd)).2 i e₁ e₂ with e | e
      · exact hib e
      · exact hid e
  have hfa : |f (P.wall a).normalVector| ≤ f N := by
    simp only [f, hNv, lorentz_normal]
    rw [abs_of_nonpos (inner_nonpos hia)]
    linarith [inner_nonpos (P := P) hic]
  have hfb : |f (P.wall b).normalVector| ≤ t * f N := by
    have e : f M = t * f N := by simp [f, hMt]
    rw [← e]
    simp only [f, hMv, lorentz_normal]
    rw [abs_of_nonpos (inner_nonpos hib)]
    linarith [inner_nonpos (P := P) hid]
  have hfw : f w = α w * f N + β w * f o + γ w * f (P.wall a).normalVector +
      δ w * f (P.wall b).normalVector := by
    conv_lhs => rw [hrep w]
    simp
  have h₁ : -(|γ w| * f N) ≤ γ w * f (P.wall a).normalVector := by
    have := mul_le_mul_of_nonneg_left hfa (abs_nonneg (γ w))
    rw [← abs_mul] at this
    linarith [(abs_le.1 this).1]
  have h₂ : -(|δ w| * (t * f N)) ≤ δ w * f (P.wall b).normalVector := by
    have := mul_le_mul_of_nonneg_left hfb (abs_nonneg (δ w))
    rw [← abs_mul] at this
    linarith [(abs_le.1 this).1]
  have h₃ := mul_pos hw hfN
  rw [hfw]
  nlinarith [mul_nonneg hβ hfo.le]

/-- **Near a corner of the domain only the planes of that corner are not positive.** -/
theorem exists_eventually_pos {v : Fin 4 → ℝ} (hv : lorentz v v = 0) (hv0 : 0 < v 0)
    (hq : nullPoint v ∈ P.corners A) :
    ∃ s, IsCorner P A s ∧ ¬ IsFinite P s ∧ (s : Set ι) ⊆ A ∧
      nullPoint (cornerVector P s) = nullPoint v ∧
      ∀ᶠ w in 𝓝 v, lorentz w w ≤ 0 → 0 ≤ w 0 →
        ∀ i ∉ s, 0 < lorentz (P.wall i).normalVector w := by
  obtain ⟨s, hs, hf, hsA, e⟩ := h.mem_corners_iff.1 hq
  refine ⟨s, hs, hf, hsA, e, ?_⟩
  obtain ⟨a, -, b, -, c, -, d, -, ⟨hab, hbc, hcd, hda, hac, hbd⟩, z₁, z₂, z₃, z₄⟩ := hq
  obtain ⟨hac', hbd', -⟩ := Wall.exists_idealValue_eq_zero_of_square hab hbc hcd hda hac hbd
    (P.value_base_pos a) (P.value_base_pos b) (P.value_base_pos c) (P.value_base_pos d)
  obtain ⟨hN, hN0, -, -, -⟩ := tangentSum hac'
  set N := -((P.wall a).normalVector + (P.wall c).normalVector) with hNdef
  obtain ⟨k, hk, ev⟩ := exists_smul_nullLift hv hv0
  have hzero : ∀ i, (P.wall i).idealValue (nullPoint v) = 0 →
      lorentz (P.wall i).normalVector v = 0 := fun i hi => by
    obtain ⟨k', hk', e'⟩ := idealValue_nullPoint (P := P) hv hv0 i
    exact (mul_eq_zero.1 (e'.symm.trans hi)).resolve_left hk'.ne'
  have hvN : v = (v 0 / N 0) • N := eq_smul_of_null hv hN hN0 (by
    simp [hNdef, lorentz_comm v, hzero a z₁, hzero c z₃])
  have hmem : ∀ i, (P.wall i).idealValue (nullPoint v) = 0 → i ∈ s := fun i hi => by
    obtain ⟨k', hk', e'⟩ := idealValue_nullPoint (P := P)
      (hs.lorentz_cornerVector_self_eq_zero_iff.2 hf) hs.cornerVector_zero_pos i
    rw [e] at e'
    exact hs.lorentz_cornerVector_eq_zero_iff.1
      ((mul_eq_zero.1 (e'.symm.trans hi)).resolve_left hk'.ne')
  rw [hvN]
  filter_upwards [eventually_pos_of_square hab hbc hcd hda hac' hbd' (div_pos hv0 hN0)]
    with w hw hww hw0 i hi
  exact hw hww hw0 i (fun e' => hi (e' ▸ hmem a z₁)) (fun e' => hi (e' ▸ hmem b z₂))
    (fun e' => hi (e' ▸ hmem c z₃)) fun e' => hi (e' ▸ hmem d z₄)

/-- **Finitely many planes of `A` come near a corner.** -/
theorem finite_near_corner : ∀ v ∈ feetDomain P A, lorentz v v = 0 → ∃ U ∈ 𝓝 v,
    {i | i ∈ A ∧ ∃ w ∈ U ∩ capLifts P A, lorentz (P.wall i).normalVector w < 0}.Finite := by
  rintro v ⟨hv0, -, hor⟩ hv
  have hq := (hor.resolve_left fun hh => hh.1.ne hv).2
  obtain ⟨s, -, -, -, -, hev⟩ := h.exists_eventually_pos hv hv0 hq
  refine ⟨_, hev, s.finite_toSet.subset ?_⟩
  rintro i ⟨-, w, ⟨hwU, ⟨hww, hw0⟩, -⟩, hwi⟩
  exact by_contra fun hi => absurd (hwU hww.le hw0.le i hi) (not_lt.2 hwi.le)

/-- **The corners of a side.** A plane of `A` and a plane orthogonal to it lie in exactly two
corners, and the vectors of the chamber on both planes are spanned by the vectors of the two. -/
theorem exists_two_corners {n m : ι} (hn : n ∈ A) (hnm : IsOrth P n m) :
    ∃ s t, IsFlag P A n s t ∧ m ∈ s ∧ m ∈ t ∧
      (∀ u, IsCorner P A u → n ∈ u → m ∈ u → u = s ∨ u = t) ∧
      ∀ v, lorentz v v ≤ 0 → 0 ≤ v 0 → (∀ i, 0 ≤ lorentz (P.wall i).normalVector v) →
        lorentz (P.wall n).normalVector v = 0 → lorentz (P.wall m).normalVector v = 0 →
        ∃ x y : ℝ, 0 ≤ x ∧ 0 ≤ y ∧ v = x • cornerVector P s + y • cornerVector P t := by
  classical
  obtain ⟨E, u, hEE, hE0, huu, hEu, hEn, hEm, hun, hum, hex⟩ :=
    exists_frame (Wall.lorentz_normalVector_self (P.wall n))
      (Wall.lorentz_normalVector_self (P.wall m)) ((lorentz_normal n m).trans hnm)
  obtain ⟨Z, hZdef⟩ : ∃ Z : Bool → Fin 4 → ℝ,
      Z = fun β => E + (bif β then (1 : ℝ) else -1) • u := ⟨_, rfl⟩
  have huE : lorentz u E = 0 := by rw [lorentz_comm, hEu]
  have hZ : ∀ β, lorentz (Z β) (Z β) = 0 ∧ lorentz (Z β) (Z !β) = -2 ∧ 0 < Z β 0 ∧
      lorentz (P.wall n).normalVector (Z β) = 0 ∧ lorentz (P.wall m).normalVector (Z β) = 0 := by
    intro β
    have h1 : lorentz (Z β) (Z β) = 0 := by cases β <;> simp [hZdef, hEE, hEu, huE, huu]
    refine ⟨h1, by cases β <;> norm_num [hZdef, hEE, hEu, huE, huu],
      zero_lt_of_lorentz_neg h1.le (by linarith : lorentz E E ≤ 0) hE0.le ?_, ?_, ?_⟩
    · cases β <;> simp [hZdef, hEE, huE]
    · simp [hZdef, lorentz_comm _ E, hEn, lorentz_comm _ u, hun]
    · simp [hZdef, lorentz_comm _ E, hEm, lorentz_comm _ u, hum]
  -- the coordinates of a vector of the line
  have hline : ∀ x, lorentz (P.wall n).normalVector x = 0 → lorentz (P.wall m).normalVector x = 0 →
      ∀ β, x = (-lorentz x (Z !β) / 2) • Z β + (-lorentz x (Z β) / 2) • Z (!β) := by
    intro x hxn hxm β
    conv_lhs => rw [hex x, (lorentz_comm x _).trans hxn, (lorentz_comm x _).trans hxm, zero_smul,
      zero_smul, add_zero, add_zero]
    cases β <;> simp [hZdef] <;> module
  -- a plane orthogonal to both separates the two null vectors
  have hcross : ∀ i, IsOrth P i n → IsOrth P i m → ∀ β,
      lorentz (P.wall i).normalVector (Z β) * lorentz (P.wall i).normalVector (Z !β) = -1 := by
    intro i hin him β
    have e := hline (P.wall i).normalVector (by rw [lorentz_normal, Wall.inner_comm]; exact hin)
      (by rw [lorentz_normal, Wall.inner_comm]; exact him) β
    have e' := congrArg (lorentz (P.wall i).normalVector) e
    simp only [Wall.lorentz_normalVector_self, map_add, map_smul, smul_eq_mul] at e'
    linarith
  have hend : ∀ β, ∃ s p q, IsCorner P A s ∧ n ∈ s ∧ m ∈ s ∧ 0 < p ∧ 0 ≤ q ∧
      cornerVector P s = p • Z β + q • Z (!β) ∧
      (q = 0 ∨ ∃ i ∈ s, IsOrth P i n ∧ IsOrth P i m ∧
        lorentz (P.wall i).normalVector (Z β) < 0 ∧ ∀ k ∈ s, k = n ∨ k = m ∨ k = i) ∧
      ∀ v, lorentz v v ≤ 0 → 0 ≤ v 0 → (∀ i, 0 ≤ lorentz (P.wall i).normalVector v) →
        ∀ x y : ℝ, v = x • Z β + y • Z (!β) → 0 ≤ p * y - q * x := by
    intro β
    obtain ⟨hZ1, hZ2, hZ3, hZn, hZm⟩ := hZ β
    obtain ⟨hY1, hY2, hY3, hYn, hYm⟩ := hZ !β
    rw [Bool.not_not] at hY2
    by_cases hi : ∃ i, IsOrth P i n ∧ IsOrth P i m ∧ lorentz (P.wall i).normalVector (Z β) < 0
    · obtain ⟨i, hin, him, hneg⟩ := hi
      have hs : IsCorner P A {n, m, i} := ⟨n, hn, m, i, him.ne.symm, hnm, hin.symm,
        .inl him.symm, fun k => by simp [show IsOrth P m i from him.symm]⟩
      have hpos : 0 < lorentz (P.wall i).normalVector (Z !β) := by
        have := hcross i hin him β
        nlinarith
      set p := -lorentz (cornerVector P {n, m, i}) (Z !β) / 2
      set q := -lorentz (cornerVector P {n, m, i}) (Z β) / 2
      have e : cornerVector P {n, m, i} = p • Z β + q • Z (!β) :=
        hline _ (hs.lorentz_cornerVector_eq_zero_iff.2 (by simp))
          (hs.lorentz_cornerVector_eq_zero_iff.2 (by simp)) β
      have hq : 0 ≤ q := by
        have := lorentz_nonpos_of_future hs.lorentz_cornerVector_self_nonpos
          hs.cornerVector_zero_pos.le hZ1.le hZ3.le
        simp only [q]
        linarith
      have hzero : p * lorentz (P.wall i).normalVector (Z β) +
          q * lorentz (P.wall i).normalVector (Z !β) = 0 := by
        have := hs.lorentz_cornerVector_eq_zero_iff.2 (by simp : i ∈ ({n, m, i} : Finset ι))
        rw [e] at this
        simpa using this
      have hp : 0 < p := by
        have hp0 : 0 ≤ p := by
          have := lorentz_nonpos_of_future hs.lorentz_cornerVector_self_nonpos
            hs.cornerVector_zero_pos.le hY1.le hY3.le
          simp only [p]
          linarith
        refine lt_of_le_of_ne hp0 fun e0 => hs.cornerVector_zero_pos.ne' ?_
        rw [← e0, zero_mul, zero_add, mul_eq_zero, or_iff_left hpos.ne'] at hzero
        simp [e, ← e0, hzero]
      refine ⟨_, p, q, hs, by simp, by simp, hp, hq, e,
        .inr ⟨i, by simp, hin, him, hneg, by simp⟩, fun v _ _ hvi x y ev => ?_⟩
      have := hvi i
      rw [ev] at this
      simp only [map_add, map_smul, smul_eq_mul] at this
      refine nonneg_of_mul_nonneg_left ?_ hpos
      linear_combination mul_nonneg hp.le this + x * hzero
    push Not at hi
    have hnn : ∀ i, 0 ≤ lorentz (P.wall i).normalVector (Z β) := by
      intro i
      by_cases hin : i = n
      · exact hin ▸ hZn.ge
      by_cases him : i = m
      · exact him ▸ hZm.ge
      rcases P.inner_eq_zero_or_le i n hin with ho | ho
      · rcases P.inner_eq_zero_or_le i m him with ho' | ho'
        · exact hi i ho ho'
        · linarith [P.lorentz_add_nonneg ho' hZ1 hZ3]
      · linarith [P.lorentz_add_nonneg ho hZ1 hZ3]
    obtain ⟨c, hc, hcZ⟩ := exists_smul_nullLift hZ1 hZ3
    have hval : ∀ i, 0 ≤ (P.wall i).idealValue (nullPoint (Z β)) ∧
        ((P.wall i).idealValue (nullPoint (Z β)) = 0 ↔
          lorentz (P.wall i).normalVector (Z β) = 0) := fun i => by
      obtain ⟨k, hk, e⟩ := idealValue_nullPoint (P := P) hZ1 hZ3 i
      rw [e, mul_eq_zero, or_iff_right hk.ne']
      exact ⟨mul_nonneg hk.le (hnn i), Iff.rfl⟩
    rcases h.ideal_cases n hn _ (fun i => (hval i).1) ((hval n).2.2 hZn) with
      ⟨a, b, hna, hnb, hab, za, zb⟩ | ⟨k, hk, e⟩
    swap
    · refine absurd ?_ (h.centre_pos n hn m hnm).ne'
      rw [hcZ, e, smul_smul, map_smul, smul_eq_mul] at hZm
      exact (mul_eq_zero.1 hZm).resolve_left (mul_pos hc hk).ne'
    rw [(hval a).2] at za
    rw [(hval b).2] at zb
    obtain ⟨hN, hN0, -, -, hNz⟩ := tangentSum hab
    set N := -((P.wall a).normalVector + (P.wall b).normalVector) with hNdef
    have hNZ : N = (N 0 / Z β 0) • Z β := eq_smul_of_null hN hZ1 hZ3 (by
      simp [hNdef, za, zb])
    have habne : a ≠ b := fun e => by
      rw [e, Wall.inner_self] at hab
      norm_num at hab
    have hmab : m = a ∨ m = b := by
      rcases (hNz m).1 (by rw [hNZ, map_smul, hZm, smul_zero]) with e | e | ⟨e₁, e₂⟩
      · exact .inl e
      · exact .inr e
      · have := (orth_tangent_pair hab hna hnb e₁ e₂ hnm.ne).1
        rw [show (P.wall n).inner (P.wall m) = 0 from hnm] at this
        norm_num at this
    have habo : ¬ IsOrth P a b := fun e => by
      rw [show (P.wall a).inner (P.wall b) = 0 from e] at hab
      norm_num at hab
    obtain ⟨s, hsmem⟩ : ∃ s : Finset ι,
        ∀ i, i ∈ s ↔ i = a ∨ i = b ∨ (IsOrth P i a ∧ IsOrth P i b) := by
      by_cases hcc : ∃ i, IsOrth P i a ∧ IsOrth P i b ∧ i ≠ n
      · obtain ⟨i, hia, hib, hin⟩ := hcc
        refine ⟨{a, b, n, i}, fun k => ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (e | e | rfl | rfl)
          exacts [.inl e, .inr (.inl e), .inr (.inr ⟨hna, hnb⟩), .inr (.inr ⟨hia, hib⟩)]
        · rintro (e | e | ⟨e₁, e₂⟩)
          exacts [.inl e, .inr (.inl e),
            .inr (.inr ((orth_tangent_pair hab hna hnb hia hib hin.symm).2 k e₁ e₂))]
      · push Not at hcc
        refine ⟨{a, b, n}, fun k => ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (e | e | rfl)
          exacts [.inl e, .inr (.inl e), .inr (.inr ⟨hna, hnb⟩)]
        · rintro (e | e | ⟨e₁, e₂⟩)
          exacts [.inl e, .inr (.inl e), .inr (.inr (hcc k e₁ e₂))]
    have hs : IsCorner P A s := ⟨n, hn, a, b, habne, hna, hnb, .inr hab, fun k => by
      rw [hsmem k]
      constructor
      · rintro (e | e | e)
        exacts [.inr (.inl e), .inr (.inr (.inl e)), .inr (.inr (.inr ⟨habo, e⟩))]
      · rintro (rfl | e | e | e)
        exacts [.inr (.inr ⟨hna, hnb⟩), .inl e, .inr (.inl e), .inr (.inr e.2)]⟩
    have hnf : ¬ IsFinite P s := fun hf =>
      habo (hf a ((hsmem a).2 (by simp)) b ((hsmem b).2 (by simp)) habne)
    have hns : n ∈ s := (hsmem n).2 (.inr (.inr ⟨hna, hnb⟩))
    have hms : m ∈ s := (hsmem m).2 (hmab.imp_right .inl)
    obtain ⟨n', -, a', b', -, -, hab', hs', r, hr, e⟩ := hs.exists_tangent hnf
    obtain ⟨hN', hN'0, -, -, hN'z⟩ := tangentSum hab'
    set N' := -((P.wall a').normalVector + (P.wall b').normalVector)
    have hN'N : N' = (N' 0 / N 0) • N := eq_smul_of_null hN' hN hN0 (by
      have h₁ := (hN'z a).2 ((hs' a).1 ((hsmem a).2 (by simp)))
      have h₂ := (hN'z b).2 ((hs' b).1 ((hsmem b).2 (by simp)))
      simp [hNdef, lorentz_comm N', h₁, h₂])
    refine ⟨s, r * (N' 0 / N 0) * (N 0 / Z β 0), 0, hs, hns, hms, by positivity, le_rfl, ?_,
      .inl rfl, fun v hv hv0 _ x y ev => ?_⟩
    · have eZ : N' = ((N' 0 / N 0) * (N 0 / Z β 0)) • Z β := by
        conv_lhs => rw [hN'N]
        conv_lhs => enter [2]; rw [hNZ]
        rw [smul_smul]
      rw [zero_smul, add_zero, e]
      conv_lhs => rw [eZ, smul_smul, ← mul_assoc]
    · rw [zero_mul, sub_zero]
      have := lorentz_nonpos_of_future hv hv0 hZ1.le hZ3.le
      rw [ev] at this
      simp [hZ1, hY2] at this
      exact mul_nonneg (by positivity) (by linarith)
  obtain ⟨s, p₁, q₁, hs, hns, hms, hp₁, hq₁, es, hs', hsv⟩ := hend true
  obtain ⟨t, p₂, q₂, ht, hnt, hmt, hp₂, hq₂, et, ht', htv⟩ := hend false
  rw [Bool.not_true] at es hsv
  rw [Bool.not_false] at et htv
  rw [add_comm] at et
  obtain ⟨hT1, hT2, -, -, -⟩ := hZ true
  obtain ⟨hF1, hF2, -, -, -⟩ := hZ false
  rw [Bool.not_true] at hT2
  rw [Bool.not_false] at hF2
  -- the two ends differ
  have hne : s ≠ t := by
    rintro rfl
    have e := es.symm.trans et
    have e₁ : q₁ = p₂ := by
      have := congrArg (fun z => lorentz z (Z true)) e
      simp [hT1, hF2] at this
      linarith
    have e₂ : p₁ = q₂ := by
      have := congrArg (fun z => lorentz z (Z false)) e
      simp [hF1, hT2] at this
      linarith
    obtain ⟨k, hks, hkn, hkm, hk, -⟩ := hs'.resolve_left (e₁ ▸ hp₂.ne')
    obtain ⟨j, -, -, -, hj, hjs⟩ := ht'.resolve_left (e₂ ▸ hp₁.ne')
    rcases hjs k hks with h' | h' | h'
    · exact hkn.ne h'
    · exact hkm.ne h'
    · have := hcross k hkn hkm true
      rw [Bool.not_true] at this
      linarith [mul_pos_of_neg_of_neg hk (h' ▸ hj)]
  have hco : ∀ v, lorentz v v ≤ 0 → 0 ≤ v 0 → (∀ i, 0 ≤ lorentz (P.wall i).normalVector v) →
      lorentz (P.wall n).normalVector v = 0 → lorentz (P.wall m).normalVector v = 0 →
      ∃ x y : ℝ, v = x • Z true + y • Z false ∧ 0 ≤ p₁ * y - q₁ * x ∧ 0 ≤ p₂ * x - q₂ * y :=
    fun v hv hv0 hvi hvn hvm => by
      have e := hline v hvn hvm true
      rw [Bool.not_true] at e
      exact ⟨_, _, e, hsv v hv hv0 hvi _ _ e, htv v hv hv0 hvi _ _ (e.trans (add_comm _ _))⟩
  set D := p₁ * p₂ - q₁ * q₂ with hD
  have hDpos : 0 < D := by
    have hle := htv _ hs.lorentz_cornerVector_self_nonpos hs.cornerVector_zero_pos.le
      hs.cornerVector_nonneg q₁ p₁ (es.trans (add_comm _ _))
    refine lt_of_le_of_ne (by rw [hD]; linarith) fun e => hne ?_
    have hD0 : p₁ * p₂ = q₁ * q₂ := by linarith
    have hq₁' : 0 < q₁ := lt_of_le_of_ne hq₁ fun e0 => by
      rw [← e0, zero_mul] at hD0
      exact (mul_pos hp₁ hp₂).ne' hD0
    refine hs.eq_of_smul ht (div_pos hp₂ hq₁').ne' ?_
    rw [es, et, smul_add, smul_smul, smul_smul, div_mul_cancel₀ _ hq₁'.ne',
      show p₂ / q₁ * p₁ = q₂ by field_simp; linarith]
  have hspan : ∀ v x y, v = x • Z true + y • Z false →
      v = ((p₂ * x - q₂ * y) / D) • cornerVector P s +
        ((p₁ * y - q₁ * x) / D) • cornerVector P t := by
    rintro v x y rfl
    rw [es, et, smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
    match_scalars <;> field_simp <;> ring
  refine ⟨s, t, ⟨hn, hs, ht, hne, hns, hnt, m, hms, hmt, hnm⟩, hms, hmt, ?_,
    fun v hv hv0 hvi hvn hvm => ?_⟩
  · intro w hw hnw hmw
    obtain ⟨x, y, e, h₁, h₂⟩ := hco _ hw.lorentz_cornerVector_self_nonpos
      hw.cornerVector_zero_pos.le hw.cornerVector_nonneg
      (hw.lorentz_cornerVector_eq_zero_iff.2 hnw) (hw.lorentz_cornerVector_eq_zero_iff.2 hmw)
    have e' := hspan _ x y e
    set a := (p₂ * x - q₂ * y) / D
    set b := (p₁ * y - q₁ * x) / D
    have ha : 0 ≤ a := div_nonneg h₂ hDpos.le
    have hb : 0 ≤ b := div_nonneg h₁ hDpos.le
    rcases ha.eq_or_lt with ha0 | ha0
    · rw [← ha0, zero_smul, zero_add] at e'
      refine .inr (ht.eq_of_smul hw (c := b) (fun hb0 => ?_) e').symm
      rw [hb0, zero_smul] at e'
      exact hw.cornerVector_zero_pos.ne' (congrFun e' 0)
    rcases hb.eq_or_lt with hb0 | hb0
    · rw [← hb0, zero_smul, add_zero] at e'
      exact .inl (hs.eq_of_smul hw (c := a) ha0.ne' e').symm
    exfalso
    obtain ⟨k, hk, hkn, hkm⟩ : ∃ k ∈ w, k ≠ n ∧ k ≠ m := by
      obtain ⟨n', hn', a', b', hab', hna', hnb', -, hmem⟩ := hw
      by_contra! hc
      have hsub : ({n', a', b'} : Finset ι) ⊆ {n, m} := fun i hi => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi ⊢
        exact or_iff_not_imp_left.2 (hc i ((hmem i).2 (by tauto)))
      have hcard := (Finset.card_le_card hsub).trans Finset.card_le_two
      rw [Finset.card_insert_of_notMem (by simp [hna'.ne, hnb'.ne]), Finset.card_pair hab'] at hcard
      norm_num at hcard
    have hz := hw.lorentz_cornerVector_eq_zero_iff.2 hk
    rw [e', map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hz
    have hks : lorentz (P.wall k).normalVector (cornerVector P s) = 0 := by
      nlinarith [hs.cornerVector_nonneg k, ht.cornerVector_nonneg k]
    have hkt : lorentz (P.wall k).normalVector (cornerVector P t) = 0 := by
      nlinarith [hs.cornerVector_nonneg k, ht.cornerVector_nonneg k]
    rw [es] at hks
    rw [et] at hkt
    simp only [map_add, map_smul, smul_eq_mul] at hks hkt
    have hkT : lorentz (P.wall k).normalVector (Z true) = 0 := by
      refine (mul_eq_zero.1 (?_ : D * _ = 0)).resolve_left hDpos.ne'
      rw [hD]; linear_combination p₂ * hks - q₁ * hkt
    have hkF : lorentz (P.wall k).normalVector (Z false) = 0 := by
      refine (mul_eq_zero.1 (?_ : D * _ = 0)).resolve_left hDpos.ne'
      rw [hD]; linear_combination p₁ * hkt - q₂ * hks
    have horth : ∀ j, k ≠ j → lorentz (P.wall j).normalVector (Z true) = 0 →
        lorentz (P.wall j).normalVector (Z false) = 0 → IsOrth P k j := fun j hkj e₁ e₂ => by
      refine (P.inner_eq_zero_or_le k j hkj).resolve_right fun hle => ?_
      obtain ⟨-, -, hT0, -, -⟩ := hZ true
      obtain ⟨-, -, hF0, -, -⟩ := hZ false
      have := lorentz_add_pos (v := Z true + Z false) hle
        (by simp [hT1, hT2, hF1, hF2]) (by simp; linarith)
      simp [hkT, hkF, e₁, e₂] at this
    have := hcross k (horth n hkn (hZ true).2.2.2.1 (hZ false).2.2.2.1)
      (horth m hkm (hZ true).2.2.2.2 (hZ false).2.2.2.2) true
    rw [hkT, zero_mul] at this
    norm_num at this
  · obtain ⟨x, y, e, h₁, h₂⟩ := hco v hv hv0 hvi hvn hvm
    exact ⟨_, _, div_nonneg h₂ hDpos.le, div_nonneg h₁ hDpos.le, hspan v x y e⟩

end IsFrame

end Kleinian.Gluing.Pairing
