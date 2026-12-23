/-
The von Neumann algebras of the levels of boxes are factors; their relative commutants.
-/
import Canon.Lemmas.GJS.CentralDouble
import Canon.Lemmas.GJS.TowerWords
import Canon.Lemmas.PlanarAlgebra.TraceBasics
import Canon.Subfactor.Factor

/-!
# Factors and relative commutants of the levels of boxes

For a loop parameter greater than `1`, the von Neumann algebra of every level of boxes is a
factor, and the relative commutant of level `0` in level `k` is the image of the tangles on `k`
strings: the central vectors are vectors of tangles, the tangles on `k` strings commute with
the boxes of level `0`, and a tangle that commutes with the box `capsN k k` of level `k` is a
scalar.

## Main results

* `PlanarAlgebraB.GJS.IsRep.isFactor_lev`: the levels are factors.
* `PlanarAlgebraB.GJS.IsRep.mem_relativeCommutant_iff`: the relative commutants.
-/

open scoped ComplexConjugate ComplexOrder InnerProductSpace

namespace PlanarAlgebraB.GJS

universe u v

variable {L : ℕ → Type u} {P : ℕ → Type v} [∀ k, Ring (P k)] [∀ k, Algebra ℂ (P k)]
  {incl : ∀ k, P k →ₐ[ℂ] P (k + 1)} {Φ : Presentation ℂ L P incl}
  [∀ k, InvolutiveStar (L k)] [∀ k, StarRing (P k)] [∀ k, StarModule ℂ (P k)] {δ : ℝ}
  {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {vec : V L →ₗ[ℂ] K} {π : List (Slice L) → K →L[ℂ] K}

/-! ### Lists of slices -/

omit [∀ k, InvolutiveStar (L k)] in
/-- The box `capsN k k` leads from `k` points to `2 k + k` points. -/
private theorem valid_capsN_self (k : ℕ) : Valid (L := L) false k (capsN k k) (2 * k + k) := by
  have h := valid_capsN (L := L) false k k 0
  rw [Nat.add_zero, Nat.add_comm k (2 * k)] at h
  exact h

omit [∀ k, InvolutiveStar (L k)] in
/-- The cups that join the middle `k` of `2 k + k` points to the last `k` points. -/
private theorem valid_cupsDown_self (k : ℕ) :
    Valid (L := L) false (2 * k + k) (cupsDown (k + k) k) k := by
  have h := valid_cupsDown (L := L) false (d := k + k) (i := k) (c := 2 * k + k) (by omega)
    (by omega)
  rw [Nat.add_sub_cancel_left] at h
  exact h

omit [∀ k, InvolutiveStar (L k)] in
/-- The cups that join `k` points on either side of the place `k`, moved `k` strings to the
right. -/
private theorem map_shift_cupsDown_self (k : ℕ) :
    (cupsDown k k : List (Slice L)).map (Slice.shift k) = cupsDown (k + k) k := by
  rw [cupsDown, cupsDown, List.map_map]
  refine List.map_congr_left fun j hj => ?_
  rw [List.mem_range] at hj
  show (k + (k - 1 - j), (Sum.inl false : Bool ⊕ Sigma L)) = (k + k - 1 - j, Sum.inl false)
  rw [show k + (k - 1 - j) = k + k - 1 - j by omega]

omit [∀ k, InvolutiveStar (L k)] in
/-- A tangle on `k` strings inside `k` nested loops on the right of `k` straight strings is a
closed network moved `k` strings to the right. -/
private theorem capsN_append_map_shift_append_cupsDown {k : ℕ} (w : List (Slice L)) :
    capsN k k ++ w.map (Slice.shift (2 * k)) ++ cupsDown (k + k) k =
      (capsN 0 k ++ w.map (Slice.shift k) ++ cupsDown k k).map (Slice.shift k) := by
  rw [List.map_append, List.map_append, map_shift_capsN, Nat.add_zero, map_shift_cupsDown_self,
    List.map_map]
  congr 2
  refine List.map_congr_left fun g _ => ?_
  rcases g with ⟨i, t⟩
  show (2 * k + i, t) = (k + (k + i), t)
  rw [show 2 * k + i = k + (k + i) by omega]

omit [∀ k, InvolutiveStar (L k)] in
/-- The closed network of a tangle on `k` strings inside `k` nested loops. -/
private theorem valid_closed_network {k : ℕ} {w : List (Slice L)} (hw : Valid false k w k) :
    Valid (shade false k) 0 (capsN 0 k ++ w.map (Slice.shift k) ++ cupsDown k k) 0 := by
  have h1 := valid_capsN (L := L) (shade false k) 0 k 0
  rw [Nat.add_zero, Nat.zero_add] at h1
  have h2 : Valid (shade false k) (2 * k) (w.map (Slice.shift k)) (2 * k) := by
    have := hw.shift_left k
    rw [show k + k = 2 * k by omega] at this
    exact this
  have h3 := valid_cupsDown (L := L) (shade false k) (d := k) (i := k) (c := 2 * k) le_rfl
    (by omega)
  rw [Nat.sub_self] at h3
  exact (h1.append h2).append h3

/-- A combination of tangles on `k` strings inside `k` nested loops on the right of `k` straight
strings is a scalar in the planar algebra. -/
theorem exists_evL_capsN_mul_shiftL_mul_cupsDown (h : Std Φ δ) {k : ℕ} {c : V L}
    (hc : c ∈ Hom k k) :
    ∃ κ : ℂ, evL Φ k (WordCalc.wd (capsN k k) * shiftL (2 * k) c *
      WordCalc.wd (cupsDown (k + k) k)) = κ • 1 := by
  refine hom_induction (C := fun a => ∃ κ : ℂ, evL Φ k (WordCalc.wd (capsN k k) *
    shiftL (2 * k) a * WordCalc.wd (cupsDown (k + k) k)) = κ • 1) hc (fun w hw => ?_) ⟨0, ?_⟩ ?_ ?_
  · rw [shiftL_wd, ← WordCalc.wd_append, ← WordCalc.wd_append, evL_wd,
      capsN_append_map_shift_append_cupsDown]
    exact exists_ev_map_shift_eq_smul_one h (valid_closed_network hw)
  · rw [map_zero, mul_zero, zero_mul, map_zero, zero_smul]
  · rintro x y ⟨κ, hκ⟩ ⟨κ', hκ'⟩
    exact ⟨κ + κ', by rw [map_add, mul_add, add_mul, map_add, hκ, hκ', add_smul]⟩
  · rintro r x ⟨κ, hκ⟩
    exact ⟨r * κ, by rw [map_smul, mul_smul_comm, smul_mul_assoc, map_smul, hκ, mul_smul]⟩

namespace IsRep

/-- The operator of a tangle on `k` strings commutes with the operator of a box of level `0`. -/
theorem pi_comm_zero (R : IsRep Φ vec π) (h : Std Φ δ) {k : ℕ} {w x : List (Slice L)}
    (hw : Valid false k w k) (hx : IsAt 0 x) : π w * π x = π x * π w := by
  have hxk : IsAt k x := hx.mono (Nat.zero_le k)
  have hwk : IsAt k w := isAt_of_valid hw (Nat.le_refl k)
  have hdw : deg w = 0 := by rw [deg_of_valid hw, Nat.sub_self]
  have hv : Valid false k (w ++ x) (deg x + k) := hw.append hxk
  have hd : deg (w ++ x) = deg x := by rw [deg_of_valid hv, Nat.add_sub_cancel]
  have hat : IsAt k (w ++ x) := isAt_of_valid hv (Nat.le_add_left k (deg x))
  rw [R.pi_append h hw hxk, R.pi_mul h hxk hwk, hdw, Nat.min_zero, Finset.sum_range_one,
    mulW_zero]
  refine R.pi_isotopic h hat ?_
  rw [hd]
  exact isotopic_zero_comm hw hx

/-- The tangles on `k` strings commute with the boxes of level `0`. -/
theorem zeroAlg_comm (R : IsRep Φ vec π) (h : Std Φ δ) (k : ℕ) :
    ∀ c ∈ zeroAlg π k, ∀ a ∈ levelAlg π 0, c * a = a * c := by
  intro c hc a ha
  obtain ⟨u, hu, rfl⟩ := (R.mem_zeroAlg_iff h).1 hc
  obtain ⟨v, hv, rfl⟩ := (R.mem_levelAlg_iff h).1 ha
  clear hc ha
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨x, hx, rfl⟩ := hv
    induction hu using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨w, hw, rfl⟩ := hu
      rw [piL_wd, piL_wd]
      exact R.pi_comm_zero h hw hx
    | zero => rw [map_zero, zero_mul, mul_zero]
    | add y z _ _ hy hz => rw [map_add, add_mul, mul_add, hy, hz]
    | smul r y _ hy => rw [map_smul, smul_mul_assoc, mul_smul_comm, hy]
  | zero => rw [map_zero, zero_mul, mul_zero]
  | add y z _ _ hy hz => rw [map_add, add_mul, mul_add, hy, hz]
  | smul r y _ hy => rw [map_smul, smul_mul_assoc, mul_smul_comm, hy]

/-- A combination of tangles on `k` strings whose operator commutes with the operator of the
box `capsN k k` of level `k` on the vacuum vector is a scalar in the planar algebra. -/
theorem exists_evL_eq_smul_one (R : IsRep Φ vec π) (h : Std Φ δ) {k : ℕ} {c : V L}
    (hc : c ∈ Hom k k)
    (hcomm : (π (capsN k k) * piL π c) (vec 1) = (piL π c * π (capsN k k)) (vec 1)) :
    ∃ κ : ℂ, evL Φ k c = κ • 1 := by
  have hcapsH : (WordCalc.wd (capsN k k) : V L) ∈ Hom k (2 * k + k) :=
    wd_mem_hom (valid_capsN_self k)
  have hcupsH : (WordCalc.wd (cupsDown (k + k) k) : V L) ∈ Hom (2 * k + k) k :=
    wd_mem_hom (valid_cupsDown_self k)
  have hsh : shiftL (2 * k) c ∈ Hom (2 * k + k) (2 * k + k) :=
    shiftL_mem_hom (even_two_mul k) hc
  have hm1 : WordCalc.wd (capsN k k) * shiftL (2 * k) c ∈ Hom k (2 * k + k) :=
    mul_mem_hom hcapsH hsh
  have hm2 : c * WordCalc.wd (capsN k k) ∈ Hom k (2 * k + k) := mul_mem_hom hc hcapsH
  have hle : k ≤ 2 * k + k := Nat.le_add_left k (2 * k)
  -- the hypothesis in terms of vectors
  have h1 : π (capsN k k) * piL π c = piL π (WordCalc.wd (capsN k k) * shiftL (2 * k) c) := by
    rw [← piL_wd π (capsN k k)]
    exact R.piL_mul_right h hcapsH hc
  have h2 : piL π c * π (capsN k k) = piL π (c * WordCalc.wd (capsN k k)) := by
    rw [← piL_wd π (capsN k k)]
    exact R.piL_mul_left h hc (hom_le_boxes hle hcapsH)
  have hvec : vec (WordCalc.wd (capsN k k) * shiftL (2 * k) c - c * WordCalc.wd (capsN k k)) =
      0 := by
    rw [map_sub, sub_eq_zero, ← R.piL_vec_one (hom_le_boxes hle hm1),
      ← R.piL_vec_one (hom_le_boxes hle hm2), ← h1, ← h2]
    exact hcomm
  -- the difference is negligible; close it with the cups
  have hnull := Null.mul_right h
    (R.null_of_vec_eq_zero h hle (Submodule.sub_mem _ hm1 hm2) hvec) hcupsH
  have hev := evL_eq_zero_of_null h hnull
  -- the loops
  have hloopv : Valid (L := L) false k
      ([] ++ (capsN k k ++ cupsDown (k + k) k) ++ []) k := by
    rw [List.nil_append, List.append_nil]
    exact (valid_capsN_self k).append (valid_cupsDown_self k)
  have hloop := evL_eq_zero_of_null h (Null.mul_left h hc (null_loops h hloopv))
  rw [List.nil_append, List.append_nil, List.append_nil, WordCalc.wd_append, WordCalc.wd_nil,
    mul_sub, mul_smul_comm, mul_one, map_sub, map_smul, sub_eq_zero, ← mul_assoc] at hloop
  obtain ⟨κ, hκ⟩ := exists_evL_capsN_mul_shiftL_mul_cupsDown (Φ := Φ) h hc
  rw [sub_mul, map_sub, hκ, hloop, sub_eq_zero] at hev
  refine ⟨((δ : ℂ) ^ k)⁻¹ * κ, ?_⟩
  rw [mul_smul, hev, inv_smul_smul₀ (pow_ne_zero k h.delta_ne_zero)]

/-- **The levels are factors.** For a loop parameter greater than `1` the von Neumann algebra
of the boxes of level `k` is a factor. -/
theorem isFactor_lev (R : IsRep Φ vec π) (h : Std Φ δ) (hδ : 1 < δ) (k : ℕ) :
    ((R.data h).subAlg (R.lev h k)).IsFactorB := by
  refine TracialData.isFactor_subAlg_ofVector (allAlg π) (vec 1) (R.norm_vec_one h)
    (R.inner_one_mul_comm h) (levelAlg_le_allAlg π k) fun ζ hζ hcen => ?_
  obtain ⟨c, hc, rfl⟩ := R.exists_eq_vec_of_central h hδ k ζ hζ fun a ha b hb =>
    hcen a (levelAlg_le_of_le π (Nat.zero_le k) ha) b hb
  have hcb : c ∈ boxes k := hom_le_boxes (Nat.le_refl k) hc
  have hC : piL π c ∈ levelAlg π k := (R.mem_levelAlg_iff h).2 ⟨c, hcb, rfl⟩
  have hvc : piL π c (vec 1) = vec c := R.piL_vec_one hcb
  have hall := levelAlg_le_allAlg π k
  -- the operator of `c` commutes with the boxes of level `k` on the vacuum vector
  have key : ∀ a ∈ levelAlg π k, (a * piL π c) (vec 1) = (piL π c * a) (vec 1) := by
    intro a ha
    have hXmem : star (piL π c) * star a - star a * star (piL π c) ∈ levelAlg π k :=
      sub_mem (mul_mem (star_mem hC) (star_mem ha)) (mul_mem (star_mem ha) (star_mem hC))
    have h0 : ∀ b ∈ levelAlg π k, ⟪vec (1 : V L),
        ((star (piL π c) * star a - star a * star (piL π c)) * b) (vec 1)⟫_ℂ = 0 := by
      intro b hb
      have e1 : ∀ y : K →L[ℂ] K, ⟪vec (1 : V L), (star (piL π c) * y) (vec 1)⟫_ℂ =
          ⟪vec c, y (vec 1)⟫_ℂ := by
        intro y
        rw [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
          ContinuousLinearMap.adjoint_inner_right, hvc]
      have e3 : ⟪vec (1 : V L), ((star (piL π c) * b) * star a) (vec 1)⟫_ℂ =
          ⟪vec (1 : V L), (star a * (star (piL π c) * b)) (vec 1)⟫_ℂ :=
        R.inner_one_mul_comm h _ (hall (mul_mem (star_mem hC) hb)) _ (hall (star_mem ha))
      rw [sub_mul, mul_assoc, mul_assoc, sub_apply, inner_sub_right, e1,
        hcen (star a) (star_mem ha) b hb, ← e1, ← mul_assoc, e3, sub_self]
    have h1 := h0 _ (star_mem hXmem)
    rw [mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_left,
      ← ContinuousLinearMap.star_eq_adjoint] at h1
    have h2 := inner_self_eq_zero.mp h1
    rw [star_sub, star_mul, star_mul, star_star, star_star, sub_apply,
      sub_eq_zero] at h2
    exact h2
  have hcapsAt : IsAt (L := L) k (capsN k k) :=
    isAt_of_valid (valid_capsN_self k) (Nat.le_add_left k (2 * k))
  obtain ⟨κ, hκ⟩ := R.exists_evL_eq_smul_one h hc
    (key (π (capsN k k)) (StarAlgebra.subset_adjoin ℂ _ ⟨capsN k k, hcapsAt, rfl⟩))
  refine ⟨κ, ?_⟩
  have hnull : c - κ • 1 ∈ Null Φ k k := by
    refine null_of_evL_eq_zero h (Submodule.sub_mem _ hc (Submodule.smul_mem _ _ (one_mem_hom k)))
      ?_
    rw [map_sub, map_smul, hκ, ← WordCalc.wd_nil, evL_wd, ev_nil, sub_self]
  have h3 := R.vec_null h (Nat.le_refl k) hnull
  rw [map_sub, map_smul, sub_eq_zero] at h3
  exact h3

/-- **The relative commutants.** For a loop parameter greater than `1` the relative commutant
of the von Neumann algebra of level `0` in that of level `k` is the image of the combinations
of tangles on `k` strings. -/
theorem mem_relativeCommutant_iff (R : IsRep Φ vec π) (h : Std Φ δ) (hδ : 1 < δ) (k : ℕ)
    (z : (R.data h).Space →L[ℂ] (R.data h).Space) :
    z ∈ Subfactor.relativeCommutant ((R.data h).subAlg (R.lev h 0)).toStarSubalgebra
        ((R.data h).subAlg (R.lev h k)).toStarSubalgebra ↔
      ∃ a ∈ Hom (L := L) k k, z = (R.data h).rep (R.elt h a) := by
  have hk := hom_le_boxes (L := L) (Nat.le_refl k)
  have hcrit : ∀ ζ : K, ζ ∈ closure {η : K | ∃ b ∈ levelAlg π k, η = b (vec 1)} →
      (∀ a ∈ levelAlg π 0, ∀ b ∈ levelAlg π k,
        ⟪ζ, (a * b) (vec 1)⟫_ℂ = ⟪ζ, (b * a) (vec 1)⟫_ℂ) →
      ∃ c ∈ zeroAlg π k, ζ = c (vec 1) := by
    intro ζ hζ hcen
    obtain ⟨c, hc, rfl⟩ := R.exists_eq_vec_of_central h hδ k ζ hζ hcen
    exact ⟨piL π c, (R.mem_zeroAlg_iff h).2 ⟨c, hc, rfl⟩, (R.piL_vec_one (hk hc)).symm⟩
  have key := TracialData.mem_relativeCommutant_subAlg_ofVector_iff (allAlg π) (vec 1)
    (R.norm_vec_one h) (R.inner_one_mul_comm h) (levelAlg_le_allAlg π 0)
    (levelAlg_le_allAlg π k) (zeroAlg_le_levelAlg π k) (R.zeroAlg_comm h k) hcrit z
  refine Iff.trans key ⟨?_, ?_⟩
  · rintro ⟨c, hcC, rfl⟩
    obtain ⟨a, ha, e⟩ := (R.mem_zeroAlg_iff h).1 hcC
    exact ⟨a, ha, congrArg _ (Subtype.ext (e.trans (R.coe_elt h (hk ha)).symm))⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨R.elt h a, (R.mem_zeroAlg_iff h).2 ⟨a, ha, R.coe_elt h (hk ha)⟩, rfl⟩

end IsRep

end PlanarAlgebraB.GJS
