/-
Reflections in the faces of a truncated tetrahedron.
-/
import Canon.Lemmas.Hyperbolic.TruncatedTetrahedron.TriangleMatching
import Canon.Lemmas.Hyperbolic.Turnover.FoldedNormal

/-!
# Reflections in the faces

The reflection in the plane with a unit normal `e` is the only isometry besides `1` that changes
every vector of the sheet by a multiple of `e`, and besides `1` the only one that fixes the points
of the plane near one of them.  The product of two face reflections at an edge with angle an
irrational multiple of `π` has infinite order, and no power of it is a power of the product at
another edge of one of the two faces.

## Main results

* `UpperHalfSpace.TruncatedTetrahedron.faceReflection`, `moebius_edgeRotation`,
  `exists_reflection_truncation`.
* `Hyperbolic.UpperHalfSpace.eq_one_or_eq_reflection_of_eventually_fixed`.
* `UpperHalfSpace.TruncatedTetrahedron.zpow_faceReflection_mul_ne_one`,
  `eq_zero_of_zpow_eq_zpow`.
-/

open Real Filter Topology Matrix

noncomputable section

namespace Hyperbolic.UpperHalfSpace

open _root_.UpperHalfSpace _root_.UpperHalfSpace.TruncatedTetrahedron Hyperbolic.Turnover

variable {e : Fin 4 → ℝ}

/-- A reflection preserves the pairing. -/
theorem minkowskiPairing_reflect (he : minkowskiPairing e e = -1) (x y : Fin 4 → ℝ) :
    minkowskiPairing (reflect e x) (reflect e y) = minkowskiPairing x y := by
  simp only [reflect, minkowskiPairing_add_left, minkowskiPairing_add_right,
    minkowskiPairing_smul_left, minkowskiPairing_smul_right, minkowskiPairing_comm x e, he]
  ring

/-- **The reflection in the plane of a unit normal.** -/
theorem exists_planeReflection (he : minkowskiPairing e e = -1) :
    ∃ R : UpperHalfSpace ≃ᵢ UpperHalfSpace,
      ∀ X, sheetVector (R X) = reflect e (sheetVector X) := by
  have h0 : ∀ X : UpperHalfSpace, 0 < reflect e (sheetVector X) 0 := fun X => by
    refine (minkowskiPairing_pos_iff (by rw [sheetVector_self]; exact one_pos)
      (by rw [minkowskiPairing_reflect he, sheetVector_self]; exact one_pos)
      (sheetVector_zero_pos X)).1 ?_
    rw [reflect, minkowskiPairing_add_right, minkowskiPairing_smul_right, sheetVector_self,
      minkowskiPairing_comm (sheetVector X) e]
    nlinarith [mul_self_nonneg (minkowskiPairing e (sheetVector X))]
  obtain ⟨G, hG, hGv⟩ := exists_isometry_sheetVector_eq _ (minkowskiPairing_reflect he) h0
  have hinv : ∀ X, G (G X) = X := fun X => sheetVector_injective (by
    rw [hGv, hGv]
    simp only [reflect, minkowskiPairing_add_right, minkowskiPairing_smul_right, he]
    module)
  exact ⟨⟨⟨G, G, hinv, hinv⟩, hG.edist_eq⟩, hGv⟩

variable {K R : UpperHalfSpace ≃ᵢ UpperHalfSpace}

/-- **An isometry moving every vector of the sheet along `e`** is `1` or the reflection. -/
theorem eq_one_or_eq_reflection_of_sub_mem_span (he : minkowskiPairing e e = -1)
    (hR : ∀ X, sheetVector (R X) = reflect e (sheetVector X))
    (h : ∀ X, ∃ t : ℝ, sheetVector (K X) = sheetVector X + t • e) : K = 1 ∨ K = R := by
  have key : ∀ X, K X = X ∨ K X = R X := fun X => by
    obtain ⟨t, ht⟩ := h X
    have hn := sheetVector_self (K X)
    rw [ht] at hn
    simp only [minkowskiPairing_add_left, minkowskiPairing_add_right, minkowskiPairing_smul_left,
      minkowskiPairing_smul_right, minkowskiPairing_comm (sheetVector X) e, sheetVector_self,
      he] at hn
    rcases mul_eq_zero.1 (show t * (2 * minkowskiPairing e (sheetVector X) - t) = 0 by
      linear_combination hn) with rfl | hs
    · exact Or.inl (sheetVector_injective (by rw [ht, zero_smul, add_zero]))
    · exact Or.inr (sheetVector_injective (by rw [ht, hR, reflect, ← sub_eq_zero.1 hs]))
  have hRfix : ∀ X, minkowskiPairing e (sheetVector X) = 0 → R X = X := fun X hX =>
    sheetVector_injective (by simp [hR, reflect, hX])
  by_cases hne : ∃ X, minkowskiPairing e (sheetVector X) ≠ 0 ∧ K X = X
  · obtain ⟨X, hX, hKX⟩ := hne
    refine Or.inl (IsometryEquiv.ext fun Z => ?_)
    rcases key Z with hZ | hZ
    · exact hZ
    · have hd : dist (R Z) X = dist Z X := by rw [← hZ]; conv_lhs => rw [← hKX]; rw [K.dist_eq]
      have hc := congrArg Real.cosh hd
      rw [cosh_dist_eq_pairing, cosh_dist_eq_pairing, hR, reflect, minkowskiPairing_add_left,
        minkowskiPairing_smul_left, add_eq_left, mul_eq_zero, or_iff_left hX, mul_eq_zero,
        or_iff_right two_ne_zero] at hc
      rw [hZ, hRfix Z hc]
      rfl
  · refine Or.inr (IsometryEquiv.ext fun Z => ?_)
    rcases key Z with hZ | hZ
    · rw [hZ, hRfix Z (by_contra fun h0 => hne ⟨Z, h0, hZ⟩)]
    · exact hZ

/-- **An isometry fixing the points of a plane near one of them** is `1` or the reflection. -/
theorem eq_one_or_eq_reflection_of_eventually_fixed (he : minkowskiPairing e e = -1)
    (hR : ∀ X, sheetVector (R X) = reflect e (sheetVector X)) {P : UpperHalfSpace}
    (hP : minkowskiPairing (sheetVector P) e = 0)
    (hK : ∀ᶠ Q in 𝓝 P, minkowskiPairing (sheetVector Q) e = 0 → K Q = Q) : K = 1 ∨ K = R := by
  refine eq_one_or_eq_reflection_of_sub_mem_span he hR fun X => ?_
  set d := sheetVector (K X) - sheetVector X with hd
  have hfix : ∀ Q, K Q = Q → minkowskiPairing d (sheetVector Q) = 0 := fun Q hQ => by
    rw [hd, minkowskiPairing_sub_left, sub_eq_zero, ← cosh_dist_eq_pairing,
      ← cosh_dist_eq_pairing]
    conv_lhs => rw [← hQ, K.dist_eq]
  have hP0 : minkowskiPairing d (sheetVector P) = 0 := hfix P (hK.self_of_nhds hP)
  have hperp : ∀ v, minkowskiPairing v e = 0 → minkowskiPairing d v = 0 := fun v hv => by
    let x := fun s : ℝ => sheetVector P + s • v
    have hxc : Continuous x := by fun_prop
    have hqc : Continuous fun s => minkowskiPairing (x s) (x s) := by
      simp only [minkowskiPairing]
      fun_prop
    let Z := {s : ℝ | 0 < minkowskiPairing (x s) (x s) ∧ 0 < x s 0}
    have hZo : IsOpen Z := (isOpen_lt continuous_const hqc).inter
      (isOpen_lt continuous_const ((continuous_apply 0).comp hxc))
    have h0Z : (0 : ℝ) ∈ Z := by simp [Z, x, sheetVector_self, sheetVector_zero_pos]
    choose f hf using fun s : Z => exists_sheetVector_eq
      (x := (√(minkowskiPairing (x s) (x s)))⁻¹ • x s) (by
        rw [minkowskiPairing_smul_left, minkowskiPairing_smul_right, ← mul_assoc, ← sq, inv_pow,
          sq_sqrt s.2.1.le, inv_mul_cancel₀ s.2.1.ne'])
      (by simpa using mul_pos (inv_pos.2 (sqrt_pos.2 s.2.1)) s.2.2)
    have hfc : Continuous f := by
      refine continuous_of_continuous_sheetVector ?_
      simp only [hf]
      exact ((hqc.comp continuous_subtype_val).sqrt.inv₀ fun s => (sqrt_pos.2 s.2.1).ne').smul
        (hxc.comp continuous_subtype_val)
    have hf0 : f ⟨0, h0Z⟩ = P := sheetVector_injective (by simp [hf, x, sheetVector_self])
    have hev := (hfc.continuousAt (x := ⟨0, h0Z⟩)).eventually (hf0.symm ▸ hK)
    rw [nhds_subtype_eq_comap, eventually_comap] at hev
    obtain ⟨s, hs, hs0⟩ := (((hev.and (hZo.mem_nhds h0Z)).filter_mono nhdsWithin_le_nhds).and
      self_mem_nhdsWithin : ∀ᶠ s in 𝓝[≠] (0 : ℝ), _).exists
    have hQe : minkowskiPairing (sheetVector (f ⟨s, hs.2⟩)) e = 0 := by
      simp [hf, x, minkowskiPairing_smul_left, minkowskiPairing_add_left, hP, hv]
    have h := hfix _ (hs.1 ⟨s, hs.2⟩ rfl hQe)
    rw [hf, minkowskiPairing_smul_right, mul_eq_zero, inv_eq_zero,
      or_iff_right (sqrt_pos.2 hs.2.1).ne'] at h
    simp only [x, minkowskiPairing_add_right, minkowskiPairing_smul_right, hP0, zero_add,
      mul_eq_zero] at h
    exact h.resolve_left hs0
  refine ⟨-minkowskiPairing d e, ?_⟩
  have hdd : ∀ w, minkowskiPairing d w = minkowskiPairing (-minkowskiPairing d e • e) w :=
    fun w => by
      have h := hperp (w + minkowskiPairing w e • e) (by
        rw [minkowskiPairing_add_left, minkowskiPairing_smul_left, he]; ring)
      rw [minkowskiPairing_add_right, minkowskiPairing_smul_right] at h
      rw [minkowskiPairing_smul_left, minkowskiPairing_comm e w]
      linear_combination h
  rw [add_comm, ← sub_eq_iff_eq_add, ← hd]
  funext k
  have h := hdd (Pi.single k 1)
  fin_cases k <;> simpa [minkowskiPairing] using h

end Hyperbolic.UpperHalfSpace

namespace UpperHalfSpace.TruncatedTetrahedron

open Hyperbolic Hyperbolic.UpperHalfSpace Hyperbolic.Turnover

variable (T : TruncatedTetrahedron)

/-- The reflection in a face. -/
def faceReflection (k : Fin 4) : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace :=
  (exists_planeReflection (T.minkowskiPairing_unitNormal_self k)).choose

/-- The vector of a reflected point. -/
theorem sheetVector_faceReflection (k : Fin 4) (X : Hyperbolic.UpperHalfSpace) :
    sheetVector (T.faceReflection k X) = reflect (T.unitNormal k) (sheetVector X) :=
  (exists_planeReflection (T.minkowskiPairing_unitNormal_self k)).choose_spec X

/-- A reflection is an involution. -/
@[simp] theorem faceReflection_faceReflection (k : Fin 4) (X : Hyperbolic.UpperHalfSpace) :
    T.faceReflection k (T.faceReflection k X) = X := sheetVector_injective (by
  simp only [sheetVector_faceReflection, reflect, minkowskiPairing_add_right,
    minkowskiPairing_smul_right, T.minkowskiPairing_unitNormal_self]
  module)

/-- A reflection is its own inverse. -/
theorem faceReflection_mul_self (k : Fin 4) : T.faceReflection k * T.faceReflection k = 1 :=
  IsometryEquiv.ext (T.faceReflection_faceReflection k)

/-- The rotation about an edge is the product of the reflections in its faces. -/
theorem moebius_edgeRotation (a b : Fin 4) :
    moebius (normalRotation T.unitNormal T.minkowskiPairing_unitNormal_self a b) =
      T.faceReflection (faceThird a b) * T.faceReflection (faceFourth a b) :=
  IsometryEquiv.ext fun X => sheetVector_injective (by
    rw [IsometryEquiv.mul_apply, sheetVector_faceReflection, sheetVector_faceReflection,
      moebius_apply, sheetVector_normalRotation_smul])

/-- A reflection keeps the pairings with the vertices of the other faces. -/
theorem mulVec_faceCoord_faceReflection {k t : Fin 4} (h : t ≠ k)
    (X : Hyperbolic.UpperHalfSpace) :
    (T.vertexGram *ᵥ T.faceCoord (T.faceReflection k X)) t =
      (T.vertexGram *ᵥ T.faceCoord X) t := by
  rw [T.vertexGram_mulVec_faceCoord, T.vertexGram_mulVec_faceCoord, sheetVector_faceReflection,
    reflect, minkowskiPairing_add_left, minkowskiPairing_smul_left,
    minkowskiPairing_comm (T.unitNormal k) (T.dualVertex t),
    T.minkowskiPairing_dualVertex_unitNormal, if_neg h, mul_zero, add_zero]

/-- **The reflection in a truncation plane**, with the unit normal of the plane. -/
theorem exists_reflection_truncation (i : Fin 4) :
    ∃ (e : Fin 4 → ℝ) (ρ : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace),
      minkowskiPairing e e = -1 ∧
      (∀ X, minkowskiPairing (sheetVector X) e = 0 ↔
        (T.vertexGram *ᵥ T.faceCoord X) i = 0) ∧
      (∀ X, sheetVector (ρ X) = reflect e (sheetVector X)) ∧
      ∀ X, (∀ j, j ≠ i → T.faceCoord (ρ X) j = T.faceCoord X j) ∧
        (T.vertexGram *ᵥ T.faceCoord (ρ X)) i = -(T.vertexGram *ᵥ T.faceCoord X) i := by
  have hii : minkowskiPairing (T.dualVertex i) (T.dualVertex i) < 0 :=
    T.minkowskiPairing_dualVertex_self_neg i
  set c := (√(-minkowskiPairing (T.dualVertex i) (T.dualVertex i)))⁻¹ with hc
  have hcc : c * c * minkowskiPairing (T.dualVertex i) (T.dualVertex i) = -1 := by
    rw [hc, ← sq, inv_pow, Real.sq_sqrt (neg_nonneg.2 hii.le), inv_mul_eq_div, div_neg,
      div_self hii.ne]
  have he : minkowskiPairing (c • T.dualVertex i) (c • T.dualVertex i) = -1 := by
    rw [minkowskiPairing_smul_left, minkowskiPairing_smul_right, ← mul_assoc, hcc]
  obtain ⟨ρ, hρ⟩ := exists_planeReflection he
  refine ⟨_, ρ, he, fun X => ?_, hρ, fun X => ⟨fun j hj => ?_, ?_⟩⟩
  · rw [minkowskiPairing_smul_right, T.vertexGram_mulVec_faceCoord, mul_eq_zero,
      or_iff_right (inv_ne_zero (Real.sqrt_pos.2 (neg_pos.2 hii)).ne')]
  · rw [faceCoord, faceCoord, hρ, reflect, minkowskiPairing_add_left, minkowskiPairing_smul_left,
      minkowskiPairing_smul_left (x := T.dualVertex i) (y := T.unitNormal j),
      T.minkowskiPairing_dualVertex_unitNormal, if_neg hj.symm]
    ring
  · rw [T.vertexGram_mulVec_faceCoord, T.vertexGram_mulVec_faceCoord, hρ, reflect,
      minkowskiPairing_add_left, minkowskiPairing_smul_left,
      minkowskiPairing_comm _ (sheetVector X), minkowskiPairing_smul_right,
      minkowskiPairing_smul_left]
    linear_combination (2 * minkowskiPairing (sheetVector X) (T.dualVertex i)) * hcc

/-- The coordinates of a reflected point. -/
theorem faceCoord_faceReflection (k l : Fin 4) (X : Hyperbolic.UpperHalfSpace) :
    T.faceCoord (T.faceReflection k X) l =
      T.faceCoord X l - 2 * T.faceCoord X k * gramMatrix T.angles k l := by
  simp only [faceCoord, sheetVector_faceReflection, reflect, minkowskiPairing_add_left,
    minkowskiPairing_smul_left, T.minkowskiPairing_unitNormal,
    minkowskiPairing_comm (T.unitNormal k) (sheetVector X)]
  ring

/-- **Powers of the rotation at an edge with irrational angle.** -/
theorem zpow_faceReflection_mul_ne_one {k l : Fin 4} (hkl : k ≠ l)
    (hirr : Irrational (T.angles (edgeIndex k l) / π)) {X₀ : Hyperbolic.UpperHalfSpace}
    (hk : T.faceCoord X₀ k = 0) (hl : T.faceCoord X₀ l ≠ 0) {n : ℤ} (hn : n ≠ 0) :
    (T.faceReflection k * T.faceReflection l) ^ n ≠ 1 := by
  suffices H : ∀ n : ℕ, n ≠ 0 → (T.faceReflection k * T.faceReflection l) ^ n ≠ 1 by
    rcases Int.natAbs_eq n with e | e <;> rw [e] <;>
      simpa using H n.natAbs (by simpa using hn)
  intro n hn e
  set φ := T.angles (edgeIndex k l) with hφ
  have hsin : ∀ m : ℕ, m ≠ 0 → sin (m * φ) ≠ 0 := fun m hm h => by
    obtain ⟨j, hj⟩ := sin_eq_zero_iff.1 h
    refine hirr ⟨j / m, ?_⟩
    push_cast
    rw [div_eq_div_iff (by exact_mod_cast hm) pi_ne_zero, hj]
    ring
  have hedge : edgeIndex l k = edgeIndex k l :=
    (by decide : ∀ i j : Fin 4, edgeIndex i j = edgeIndex j i) l k
  have hc : gramMatrix T.angles k l = -cos φ ∧ gramMatrix T.angles l k = -cos φ ∧
      gramMatrix T.angles k k = 1 ∧ gramMatrix T.angles l l = 1 := by
    simp [gramMatrix, hkl, hkl.symm, hedge, hφ]
  set q := T.faceCoord X₀ l
  have key : ∀ m : ℕ,
      T.faceCoord (((T.faceReflection k * T.faceReflection l) ^ m) X₀) k * sin φ =
        -(sin ((2 * m : ℕ) * φ) * q) ∧
      T.faceCoord (((T.faceReflection k * T.faceReflection l) ^ m) X₀) l * sin φ =
        sin ((2 * m + 1 : ℕ) * φ) * q := by
    intro m
    induction m with
    | zero => simp [hk, q, mul_comm]
    | succ m ih =>
      obtain ⟨ihk, ihl⟩ := ih
      have two : ∀ j : ℕ, sin ((j + 2 : ℕ) * φ) =
          2 * cos φ * sin ((j + 1 : ℕ) * φ) - sin (j * φ) := fun j => by
        rw [show ((j + 2 : ℕ) : ℝ) * φ = (j + 1 : ℕ) * φ + φ by push_cast; ring,
          show (j : ℝ) * φ = (j + 1 : ℕ) * φ - φ by push_cast; ring, sin_add, sin_sub]
        ring
      have t2 : sin ((2 * (m + 1) : ℕ) * φ) = _ := two (2 * m)
      have t3 : sin ((2 * (m + 1) + 1 : ℕ) * φ) = _ := two (2 * m + 1)
      simp only [pow_succ', IsometryEquiv.mul_apply, faceCoord_faceReflection, hc.1, hc.2.1,
        hc.2.2.1, hc.2.2.2, t2, t3]
      constructor
      · linear_combination (-1) * ihk - 2 * cos φ * ihl
      · linear_combination 2 * cos φ * ihk + (4 * cos φ ^ 2 - 1) * ihl - 2 * cos φ * q * t2
  have h := (key n).1
  rw [e] at h
  simp only [IsometryEquiv.coe_one, id_eq, hk, zero_mul, eq_comm (a := (0 : ℝ)), neg_eq_zero,
    mul_eq_zero, hl, or_false, q] at h
  exact hsin _ (by positivity) h

/-- **Rotations about two edges of a face share no nontrivial power.** -/
theorem eq_zero_of_zpow_eq_zpow {k l m : Fin 4} (hkl : k ≠ l) (hlm : l ≠ m)
    (hinf : ∀ n : ℤ, n ≠ 0 → (T.faceReflection k * T.faceReflection l) ^ n ≠ 1) {n r : ℤ}
    (h : (T.faceReflection k * T.faceReflection l) ^ n =
      (T.faceReflection k * T.faceReflection m) ^ r) : n = 0 := by
  by_contra hn
  have hkeep : ∀ (p : Fin 4) (j : ℤ) (t : Fin 4), t ≠ k → t ≠ p → ∀ X,
      (T.vertexGram *ᵥ T.faceCoord (((T.faceReflection k * T.faceReflection p) ^ j) X)) t =
        (T.vertexGram *ᵥ T.faceCoord X) t := by
    intro p j t htk htp
    induction j using Int.induction_on with
    | zero => simp
    | succ j ih =>
      intro X
      rw [_root_.zpow_add_one, IsometryEquiv.mul_apply, ih, IsometryEquiv.mul_apply,
        T.mulVec_faceCoord_faceReflection htk, T.mulVec_faceCoord_faceReflection htp]
    | pred j ih =>
      intro X
      rw [_root_.zpow_sub_one, IsometryEquiv.mul_apply, ih]
      have := fun Z => (T.mulVec_faceCoord_faceReflection htk (T.faceReflection p Z)).trans
        (T.mulVec_faceCoord_faceReflection htp Z)
      rw [← this, ← IsometryEquiv.mul_apply, IsometryEquiv.apply_inv_self]
  set C := (T.faceReflection k * T.faceReflection l) ^ n with hC
  have hCk : C = 1 ∨ C = T.faceReflection k := by
    refine eq_one_or_eq_reflection_of_sub_mem_span (T.minkowskiPairing_unitNormal_self k)
      (T.sheetVector_faceReflection k) fun X => ?_
    refine ⟨(T.vertexGram *ᵥ T.faceCoord (C X)) k - (T.vertexGram *ᵥ T.faceCoord X) k, ?_⟩
    rw [← sum_mulVec_smul_unitNormal (T := T) (C X), ← sum_mulVec_smul_unitNormal (T := T) X,
      ← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib, Finset.sum_eq_single k
        (fun t _ htk => ?_) (by simp), ← sub_smul]
    rw [← sub_smul, sub_eq_zero.2, zero_smul]
    rcases eq_or_ne t l with rfl | htl
    · rw [h, hkeep m r t htk hlm]
    · rw [hC, hkeep l n t htk htl]
  rcases hCk with hC1 | hC1
  · exact hinf n hn hC1
  · refine hinf 2 two_ne_zero ?_
    have hcomm := ((Commute.refl (T.faceReflection k * T.faceReflection l)).zpow_left n).eq
    rw [← hC, hC1, ← mul_assoc, T.faceReflection_mul_self, one_mul] at hcomm
    have hinv : (T.faceReflection k * T.faceReflection l) * (T.faceReflection k *
        T.faceReflection l) = 1 := by
      calc (T.faceReflection k * T.faceReflection l) * (T.faceReflection k * T.faceReflection l)
          = ((T.faceReflection k * T.faceReflection l) * T.faceReflection k) *
            T.faceReflection l := (mul_assoc _ _ _).symm
        _ = 1 := by rw [← hcomm, T.faceReflection_mul_self]
    rw [zpow_two, hinv]

end UpperHalfSpace.TruncatedTetrahedron
