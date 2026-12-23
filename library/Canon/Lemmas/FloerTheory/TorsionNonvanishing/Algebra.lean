/-
Complexes over iterated power series modulo two whose homology has two elements.
-/
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# The algebra of winding one more circle

A finite complex is a square matrix of square zero, in characteristic two, over a ring with a
local homomorphism `ε` to `ZMod 2`: at `ε` the units of the twisting become one.  A complex exact
at `ε` is exact.  If two complexes have two classes each and `v`, `h` are chain maps between them
that are quasi-isomorphisms at `ε`, then over the power series the cone of `v + (1 + X) h` has two
classes: on homology that map is multiplication by `X`.

## Main definitions

* `FloerTheory.TorsionNonvanishing.IsExact`: every cycle is a boundary.
* `FloerTheory.TorsionNonvanishing.HasTwoClasses`: the homology has exactly two elements.
* `FloerTheory.TorsionNonvanishing.cone`: the cone of a chain map.
* `FloerTheory.TorsionNonvanishing.Tower`, `atOne`, `towerUnit`: iterated power series, the
  reduction at `u = 1`, and the units `u = 1 + X`.

## Main results

* `FloerTheory.TorsionNonvanishing.isExact_of_map`: exact at `ε` is exact.
* `FloerTheory.TorsionNonvanishing.HasTwoClasses.of_cone`: quasi-isomorphisms keep two classes.
* `FloerTheory.TorsionNonvanishing.HasTwoClasses.cone_powerSeries`: the step.
* `FloerTheory.TorsionNonvanishing.HasTwoClasses.not_isExact_map`: at `ε` there is homology.
-/

open Matrix Module

noncomputable section

namespace FloerTheory.TorsionNonvanishing

variable {A : Type*} [CommRing A] {G G' : Type*} [Fintype G] [Fintype G']

/-- A finite complex is exact: every cycle is a boundary. -/
def IsExact (D : Matrix G G A) : Prop :=
  ∀ z, D *ᵥ z = 0 → ∃ w, D *ᵥ w = z

/-- The homology of a finite complex in characteristic two has exactly two elements. -/
def HasTwoClasses (D : Matrix G G A) : Prop :=
  ∃ c, D *ᵥ c = 0 ∧ (∀ w, D *ᵥ w ≠ c) ∧
    ∀ z, D *ᵥ z = 0 → (∃ w, D *ᵥ w = z) ∨ ∃ w, D *ᵥ w = z + c

/-- The cone of a chain map. -/
def cone (D : Matrix G G A) (D' : Matrix G' G' A) (v : Matrix G' G A) :
    Matrix (G ⊕ G') (G ⊕ G') A :=
  fromBlocks D 0 v D'

theorem cone_mulVec (D : Matrix G G A) (D' : Matrix G' G' A) (v : Matrix G' G A) (x : G → A)
    (y : G' → A) : cone D D' v *ᵥ Sum.elim x y = Sum.elim (D *ᵥ x) (v *ᵥ x + D' *ᵥ y) := by
  rw [cone, fromBlocks_mulVec]
  simp

omit [Fintype G] [Fintype G'] in
theorem cone_map {B : Type*} [CommRing B] (f : A →+* B) (D : Matrix G G A) (D' : Matrix G' G' A)
    (v : Matrix G' G A) : (cone D D' v).map f = cone (D.map f) (D'.map f) (v.map f) := by
  simp [cone, fromBlocks_map]

/-- The cone of a chain map squares to zero. -/
theorem cone_mul_self [CharP A 2] {D : Matrix G G A} {D' : Matrix G' G' A} {v : Matrix G' G A}
    (hD : D * D = 0) (hD' : D' * D' = 0) (hv : D' * v = v * D) :
    cone D D' v * cone D D' v = 0 := by
  rw [cone, fromBlocks_multiply, ← fromBlocks_zero]
  have e : v * D + D' * v = 0 := by
    rw [hv]
    ext i j
    exact CharTwo.add_self_eq_zero _
  simp [hD, hD', e]

section LocalHom

variable [CharP A 2] [DecidableEq G]

/-- An exact complex over the field of two elements contracts. -/
theorem exists_contraction_of_isExact {D : Matrix G G (ZMod 2)} (hD : D * D = 0)
    (h : IsExact D) : ∃ s, D * s + s * D = 1 := by
  set d := Matrix.toLin' D
  obtain ⟨s, hs⟩ := d.rangeRestrict.exists_rightInverse_of_surjective d.range_rangeRestrict
  have hs' : ∀ y, d (s y) = (y : G → ZMod 2) := fun y =>
    congrArg Subtype.val (LinearMap.congr_fun hs y)
  let z := LinearMap.id - s ∘ₗ d.rangeRestrict
  have hz : ∀ x, z x ∈ LinearMap.range d := fun x => by
    obtain ⟨w, hw⟩ := h (z x) (by simp [z, ← toLin'_apply, d, hs'])
    exact ⟨w, by simpa [d] using hw⟩
  let t := s ∘ₗ z.codRestrict _ hz
  refine ⟨LinearMap.toMatrix' t, Matrix.toLin'.injective (LinearMap.ext fun x => ?_)⟩
  have e : z.codRestrict _ hz (d x) = d.rangeRestrict x := Subtype.ext (by
    have e' : d.rangeRestrict (d x) = 0 := Subtype.ext (by
      simp [d, hD])
    simp [z, e'])
  simp only [map_add, toLin'_mul, toLin'_toMatrix', toLin'_one, LinearMap.add_apply,
    LinearMap.comp_apply, LinearMap.id_coe, id_eq, t]
  rw [show Matrix.toLin' D = d from rfl, hs', e]
  simp [z]

/-- **A complex that is exact at a local homomorphism to the field of two elements is exact.** -/
theorem isExact_of_map (ε : A →+* ZMod 2) [IsLocalHom ε] {D : Matrix G G A} (hD : D * D = 0)
    (h : IsExact (D.map ε)) : IsExact D := by
  obtain ⟨s, hs⟩ := exists_contraction_of_isExact
    (show D.map ε * D.map ε = 0 by rw [← Matrix.map_mul, hD, Matrix.map_zero _ (map_zero ε)]) h
  let ι := ZMod.castHom (dvd_refl 2) A
  set N := D * s.map ι + s.map ι * D with hN
  have hεN : N.map ε = 1 := by
    have e : (s.map ι).map ε = s := by
      ext i j
      exact RingHom.congr_fun (RingHom.ext_zmod (ε.comp ι) (RingHom.id _)) (s i j)
    rw [hN, Matrix.map_add _ (map_add ε), Matrix.map_mul, Matrix.map_mul, e, hs]
  have hu : IsUnit N.det := by
    refine isUnit_of_map_unit ε _ ?_
    rw [ε.map_det, RingHom.mapMatrix_apply, hεN, det_one]
    exact isUnit_one
  have hc : D * N = N * D := by
    simp [hN, Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_assoc, hD]
    simp [Matrix.mul_assoc, hD]
  have hc' : N⁻¹ * D = D * N⁻¹ := by
    calc N⁻¹ * D = N⁻¹ * (D * N) * N⁻¹ := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc D, mul_nonsing_inv N hu, Matrix.mul_one]
      _ = D * N⁻¹ := by rw [hc, ← Matrix.mul_assoc, nonsing_inv_mul N hu, Matrix.one_mul]
  intro z hz
  refine ⟨(N⁻¹ * s.map ι) *ᵥ z, ?_⟩
  calc D *ᵥ ((N⁻¹ * s.map ι) *ᵥ z) = (N⁻¹ * (D * s.map ι)) *ᵥ z := by
        rw [mulVec_mulVec, ← Matrix.mul_assoc, ← hc', Matrix.mul_assoc]
    _ = (N⁻¹ * N) *ᵥ z := by
        rw [hN]
        simp [Matrix.mul_add, Matrix.add_mulVec, ← Matrix.mul_assoc, ← mulVec_mulVec, hz]
    _ = z := by rw [nonsing_inv_mul N hu, one_mulVec]

/-- A chain map that is a quasi-isomorphism at `ε` has an exact cone. -/
theorem isExact_cone_of_map [DecidableEq G'] (ε : A →+* ZMod 2) [IsLocalHom ε] {D : Matrix G G A}
    {D' : Matrix G' G' A} {v : Matrix G' G A} (hD : D * D = 0) (hD' : D' * D' = 0)
    (hv : D' * v = v * D) (h : IsExact (cone (D.map ε) (D'.map ε) (v.map ε))) :
    IsExact (cone D D' v) :=
  isExact_of_map ε (cone_mul_self hD hD' hv) (by rwa [cone_map])

/-- **A complex with two classes is not exact at `ε`.** -/
theorem HasTwoClasses.not_isExact_map (ε : A →+* ZMod 2) [IsLocalHom ε] {D : Matrix G G A}
    (hD : D * D = 0) (h : HasTwoClasses D) : ¬ IsExact (D.map ε) := fun he => by
  obtain ⟨c, hc, hc', -⟩ := h
  obtain ⟨w, hw⟩ := isExact_of_map ε hD he c hc
  exact hc' w hw

end LocalHom

/-- A chain map with exact cone sends a class to a class. -/
theorem mulVec_ne_of_cone [CharP A 2] {D : Matrix G G A} {D' : Matrix G' G' A}
    {v : Matrix G' G A} (he : IsExact (cone D D' v)) {c : G → A} (hc : D *ᵥ c = 0)
    (hc' : ∀ w, D *ᵥ w ≠ c) (w : G' → A) : D' *ᵥ w ≠ v *ᵥ c := fun hw => by
  obtain ⟨p, hp⟩ := he (Sum.elim c w) (by
    rw [cone_mulVec, hc, hw]
    funext i
    rcases i with i | i <;> simp [CharTwo.add_self_eq_zero])
  rw [← Sum.elim_comp_inl_inr p, cone_mulVec] at hp
  exact hc' _ (funext fun i => congrFun hp (.inl i))

/-- **A chain map with exact cone carries two classes to two classes.** -/
theorem HasTwoClasses.of_cone [CharP A 2] {D : Matrix G G A} {D' : Matrix G' G' A}
    {v : Matrix G' G A} (hv : D' * v = v * D) (he : IsExact (cone D D' v))
    (h : HasTwoClasses D) : HasTwoClasses D' := by
  obtain ⟨c, hc, hc', hcyc⟩ := h
  have hv' : ∀ x, D' *ᵥ (v *ᵥ x) = v *ᵥ (D *ᵥ x) := fun x => by
    rw [mulVec_mulVec, hv, ← mulVec_mulVec]
  refine ⟨v *ᵥ c, by rw [hv', hc, mulVec_zero], mulVec_ne_of_cone he hc hc', fun z hz => ?_⟩
  obtain ⟨p, hp⟩ := he (Sum.elim 0 z) (by
    rw [cone_mulVec, hz]
    funext i
    rcases i with i | i <;> simp)
  rw [← Sum.elim_comp_inl_inr p, cone_mulVec] at hp
  have h₁ : D *ᵥ (p ∘ Sum.inl) = 0 := funext fun i => congrFun hp (.inl i)
  have h₂ : v *ᵥ (p ∘ Sum.inl) + D' *ᵥ (p ∘ Sum.inr) = z := funext fun i => congrFun hp (.inr i)
  rcases hcyc _ h₁ with ⟨w, hw⟩ | ⟨w, hw⟩
  · exact .inl ⟨v *ᵥ w + p ∘ Sum.inr, by rw [mulVec_add, hv', hw, h₂]⟩
  · refine .inr ⟨v *ᵥ w + p ∘ Sum.inr, ?_⟩
    rw [mulVec_add, hv', hw, mulVec_add, ← h₂]
    abel

/-- An isomorphism of complexes carries two classes back. -/
theorem HasTwoClasses.of_inverse [DecidableEq G] [DecidableEq G'] {D : Matrix G G A}
    {D' : Matrix G' G' A} {P : Matrix G' G A} {Q : Matrix G G' A} (hP : D' * P = P * D)
    (hQP : Q * P = 1) (hPQ : P * Q = 1) (h : HasTwoClasses D') : HasTwoClasses D := by
  have hQ : D * Q = Q * D' := by
    calc D * Q = Q * P * D * Q := by rw [hQP, Matrix.one_mul]
      _ = Q * (P * D) * Q := by rw [Matrix.mul_assoc Q P]
      _ = Q * D' := by rw [← hP, Matrix.mul_assoc, Matrix.mul_assoc D', hPQ, Matrix.mul_one]
  have hQ' : ∀ y, D *ᵥ (Q *ᵥ y) = Q *ᵥ (D' *ᵥ y) := fun y => by
    rw [mulVec_mulVec, hQ, ← mulVec_mulVec]
  have hP' : ∀ x, D' *ᵥ (P *ᵥ x) = P *ᵥ (D *ᵥ x) := fun x => by
    rw [mulVec_mulVec, hP, ← mulVec_mulVec]
  have hQP' : ∀ x, Q *ᵥ (P *ᵥ x) = x := fun x => by rw [mulVec_mulVec, hQP, one_mulVec]
  obtain ⟨c, hc, hc', hcyc⟩ := h
  refine ⟨Q *ᵥ c, by rw [hQ', hc, mulVec_zero], fun w hw => hc' (P *ᵥ w) ?_, fun z hz => ?_⟩
  · rw [hP', hw, mulVec_mulVec, hPQ, one_mulVec]
  · rcases hcyc (P *ᵥ z) (by rw [hP', hz, mulVec_zero]) with ⟨w, hw⟩ | ⟨w, hw⟩
    · exact .inl ⟨Q *ᵥ w, by rw [hQ', hw, hQP']⟩
    · exact .inr ⟨Q *ᵥ w, by rw [hQ', hw, mulVec_add, hQP']⟩

/-- Renaming the generators keeps two classes. -/
theorem HasTwoClasses.submatrix {D : Matrix G G A} (h : HasTwoClasses D) (e : G' ≃ G) :
    HasTwoClasses (D.submatrix e e) := by
  obtain ⟨c, hc, hc', hcyc⟩ := h
  have he : ∀ x : G → A, D.submatrix e e *ᵥ (x ∘ e) = (D *ᵥ x) ∘ e := fun x => by
    rw [submatrix_mulVec_equiv, Function.comp_assoc, e.self_comp_symm, Function.comp_id]
  have he' : ∀ x : G' → A, (x ∘ e.symm) ∘ e = x := fun x => by
    rw [Function.comp_assoc, e.symm_comp_self, Function.comp_id]
  refine ⟨c ∘ e, by rw [he, hc]; rfl, fun w hw => hc' (w ∘ e.symm) ?_, fun z hz => ?_⟩
  · rw [← he' w, he] at hw
    exact e.surjective.injective_comp_right hw
  · rw [← he' z, he] at hz
    rcases hcyc _ (e.surjective.injective_comp_right hz) with ⟨w, hw⟩ | ⟨w, hw⟩
    · exact .inl ⟨w ∘ e, by rw [he, hw, he']⟩
    · exact .inr ⟨w ∘ e, by rw [he, hw]; funext i; simp⟩

section Rank

variable {D : Matrix G G (ZMod 2)}

/-- Over the field of two elements a complex of half rank is exact. -/
theorem isExact_of_rank (hD : D * D = 0) (h : 2 * D.rank = Fintype.card G) : IsExact D := by
  have hle : LinearMap.range D.mulVecLin ≤ LinearMap.ker D.mulVecLin := by
    rintro _ ⟨w, rfl⟩
    simp [mulVec_mulVec, hD]
  have hk := D.mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_pi] at hk
  have he := Submodule.eq_of_le_of_finrank_le hle (by
    rw [show D.rank = finrank (ZMod 2) (LinearMap.range D.mulVecLin) from rfl] at h
    omega)
  intro z hz
  obtain ⟨w, hw⟩ : z ∈ LinearMap.range D.mulVecLin := by
    rw [he]
    simpa using hz
  exact ⟨w, hw⟩

/-- Over the field of two elements a complex with homology of dimension one has two classes. -/
theorem hasTwoClasses_of_rank (hD : D * D = 0) (h : 2 * D.rank + 1 = Fintype.card G) :
    HasTwoClasses D := by
  have hle : LinearMap.range D.mulVecLin ≤ LinearMap.ker D.mulVecLin := by
    rintro _ ⟨w, rfl⟩
    simp [mulVec_mulVec, hD]
  have hk := D.mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_pi] at hk
  rw [show D.rank = finrank (ZMod 2) (LinearMap.range D.mulVecLin) from rfl] at h
  obtain ⟨c, hc, hc'⟩ := SetLike.exists_of_lt (lt_of_le_of_ne hle fun e => by
    rw [← e] at hk
    omega)
  have hlt : LinearMap.range D.mulVecLin < LinearMap.range D.mulVecLin ⊔ Submodule.span _ {c} :=
    lt_of_le_of_ne le_sup_left fun e => hc' (by
      rw [e]
      exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self c))
  have he := Submodule.eq_of_le_of_finrank_le
    (sup_le hle ((Submodule.span_singleton_le_iff_mem c _).2 hc))
    (by have := Submodule.finrank_lt_finrank_of_lt hlt; omega)
  refine ⟨c, by simpa using hc, fun w hw => hc' ⟨w, hw⟩, fun z hz => ?_⟩
  obtain ⟨x, ⟨w, hw⟩, y, hy, hxy⟩ := Submodule.mem_sup.1 (he.symm ▸ (show
    z ∈ LinearMap.ker D.mulVecLin by simpa using hz))
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hy
  rw [mulVecLin_apply] at hw
  rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) a with rfl | rfl
  · exact .inl ⟨w, by simp [← hxy, hw]⟩
  · refine .inr ⟨w, ?_⟩
    rw [hw, ← hxy]
    funext i
    simp [add_assoc, CharTwo.add_self_eq_zero]

end Rank

section Step

open PowerSeries

variable {H : Type*}

/-- The coefficients of a vector of series. -/
def coeffs (n : ℕ) (p : H → PowerSeries A) : H → A := fun i => coeff n (p i)

omit [Fintype G] [Fintype G'] in
theorem eq_of_coeffs {p q : H → PowerSeries A} (h : ∀ n, coeffs n p = coeffs n q) : p = q :=
  funext fun i => PowerSeries.ext fun n => congrFun (h n) i

omit [Fintype G] [Fintype G'] in
theorem coeffs_add (n : ℕ) (p q : H → PowerSeries A) :
    coeffs n (p + q) = coeffs n p + coeffs n q :=
  funext fun _ => map_add (coeff n) _ _

omit [Fintype G] [Fintype G'] in
theorem coeffs_zero (n : ℕ) : coeffs n (0 : H → PowerSeries A) = 0 :=
  funext fun _ => map_zero (coeff n)

omit [Fintype G'] in
theorem coeffs_map_C_mulVec (M : Matrix G' G A) (x : G → PowerSeries A) (n : ℕ) :
    coeffs n (M.map (C (R := A)) *ᵥ x) = M *ᵥ coeffs n x := by
  funext i
  simp [coeffs, mulVec, dotProduct, map_sum, coeff_C_mul]

omit [Fintype G'] in
theorem coeffs_zero_step (v h : Matrix G' G A) (x : G → PowerSeries A) :
    coeffs 0
        ((v.map (C (R := A)) + (1 + (PowerSeries.X : PowerSeries A)) • h.map (C (R := A))) *ᵥ x)
      = (v + h) *ᵥ coeffs 0 x := by
  funext i
  have e := fun M : Matrix G' G A => congrFun (coeffs_map_C_mulVec M x 0) i
  simp only [coeffs] at e
  simp [coeffs, add_mulVec, smul_mulVec, add_mul, coeff_zero_X_mul, -coeff_zero_eq_constantCoeff, e]

omit [Fintype G'] in
theorem coeffs_succ_step (v h : Matrix G' G A) (x : G → PowerSeries A) (n : ℕ) :
    coeffs (n + 1)
        ((v.map (C (R := A)) + (1 + (PowerSeries.X : PowerSeries A)) • h.map (C (R := A))) *ᵥ x)
      = (v + h) *ᵥ coeffs (n + 1) x + h *ᵥ coeffs n x := by
  funext i
  have e := fun (M : Matrix G' G A) m => congrFun (coeffs_map_C_mulVec M x m) i
  simp only [coeffs] at e
  simp [coeffs, add_mulVec, smul_mulVec, add_mul, e, add_assoc]

variable [CharP A 2]

private theorem add_self (f : H → A) : f + f = 0 :=
  funext fun _ => CharTwo.add_self_eq_zero _

private theorem add_cancel (f g : H → A) : f + (f + g) = g :=
  funext fun _ => CharTwo.add_cancel_left _ _

/-- **The step: over the power series the cone of `v + (1 + X) h` has two classes**, if the two
complexes have and the cones of `v` and `h` are exact. -/
theorem HasTwoClasses.cone_powerSeries {D : Matrix G G A} {D' : Matrix G' G' A}
    {v h : Matrix G' G A} (hD : HasTwoClasses D) (hD' : HasTwoClasses D')
    (hv : D' * v = v * D) (hh : D' * h = h * D) (hev : IsExact (cone D D' v))
    (heh : IsExact (cone D D' h)) :
    HasTwoClasses (cone (D.map (C (R := A))) (D'.map (C (R := A)))
      (v.map (C (R := A)) + (1 + PowerSeries.X : PowerSeries A) • h.map (C (R := A)))) := by
  obtain ⟨c, hc, hcb, hcyc⟩ := hD
  obtain ⟨c', hc', hcb', hcyc'⟩ := hD'
  -- both maps send the class to the class
  have hclass : ∀ f : Matrix G' G A, D' * f = f * D → IsExact (cone D D' f) →
      ∃ k, D' *ᵥ k = f *ᵥ c + c' := fun f hf hef => by
    refine (hcyc' (f *ᵥ c)
      (by rw [mulVec_mulVec, hf, ← mulVec_mulVec, hc, mulVec_zero])).resolve_left ?_
    rintro ⟨y, hy⟩
    exact mulVec_ne_of_cone hef hc hcb y hy
  obtain ⟨kh, hkh⟩ := hclass h hh heh
  obtain ⟨kv, hkv⟩ := hclass v hv hev
  set w := v + h with hwdef
  set kw := kv + kh
  have hkw : D' *ᵥ kw = w *ᵥ c := by
    simp [kw, hwdef, mulVec_add, hkv, hkh, add_mulVec, add_left_comm, add_cancel, add_comm]
  have hwd : ∀ x, D' *ᵥ (w *ᵥ x) = w *ᵥ (D *ᵥ x) := fun x => by
    rw [mulVec_mulVec, hwdef, Matrix.mul_add, hv, hh, ← Matrix.add_mul, ← mulVec_mulVec]
  have hhd : ∀ x, D' *ᵥ (h *ᵥ x) = h *ᵥ (D *ᵥ x) := fun x => by
    rw [mulVec_mulVec, hh, ← mulVec_mulVec]
  -- `w` sends cycles to boundaries
  have hwb : ∀ x, D *ᵥ x = 0 → ∃ y, D' *ᵥ y = w *ᵥ x := fun x hx => by
    rcases hcyc x hx with ⟨α, hα⟩ | ⟨α, hα⟩
    · exact ⟨w *ᵥ α, by rw [hwd, hα]⟩
    · refine ⟨w *ᵥ α + kw, ?_⟩
      rw [mulVec_add, hwd, hα, hkw, mulVec_add, add_assoc, add_self, add_zero]
  refine ⟨Sum.elim 0 fun i => C (c' i), ?_, fun p hp => ?_, fun z hz => ?_⟩
  · rw [cone_mulVec, mulVec_zero, mulVec_zero, zero_add]
    have e : D'.map (C (R := A)) *ᵥ (fun i => C (c' i)) = 0 := by
      funext i
      simpa [Function.comp_def, hc'] using ((C (R := A)).map_mulVec D' c' i).symm
    rw [e, Sum.elim_zero_zero]
  · rw [← Sum.elim_comp_inl_inr p, cone_mulVec, Sum.elim_eq_iff] at hp
    have h₁ := congrArg (coeffs 0) hp.1
    have h₂ := congrArg (coeffs 0) hp.2
    rw [coeffs_map_C_mulVec] at h₁
    rw [coeffs_add, coeffs_zero_step, coeffs_map_C_mulVec] at h₂
    have h₁' : D *ᵥ coeffs 0 (p ∘ Sum.inl) = 0 := h₁.trans (funext fun i => by simp [coeffs])
    obtain ⟨y, hy⟩ := hwb _ h₁'
    refine hcb' (y + coeffs 0 (p ∘ Sum.inr)) ?_
    rw [mulVec_add, hy, h₂]
    funext i
    simp [coeffs]
  · rw [← Sum.elim_comp_inl_inr z] at hz ⊢
    set a := fun n => coeffs n (z ∘ Sum.inl) with ha
    set b := fun n => coeffs n (z ∘ Sum.inr) with hb
    rw [cone_mulVec, ← Sum.elim_zero_zero, Sum.elim_eq_iff] at hz
    have h₁ : ∀ n, D *ᵥ a n = 0 := fun n => by
      rw [ha, ← coeffs_map_C_mulVec, hz.1, coeffs_zero]
    have h₂ : w *ᵥ a 0 + D' *ᵥ b 0 = 0 := by
      rw [ha, hb, ← coeffs_zero_step, ← coeffs_map_C_mulVec, ← coeffs_add, hz.2, coeffs_zero]
    have h₃ : ∀ n, w *ᵥ a (n + 1) + h *ᵥ a n + D' *ᵥ b (n + 1) = 0 := fun n => by
      rw [ha, hb, ← coeffs_succ_step, ← coeffs_map_C_mulVec, ← coeffs_add, hz.2, coeffs_zero]
    -- the first part is a boundary
    have hα : ∀ n, ∃ α, D *ᵥ α = a n := fun n =>
      (hcyc _ (h₁ n)).resolve_right fun ⟨α, hα⟩ => by
        obtain ⟨y, hy⟩ := hwb _ (h₁ (n + 1))
        refine hcb' (y + b (n + 1) + h *ᵥ α + kh) ?_
        calc D' *ᵥ (y + b (n + 1) + h *ᵥ α + kh)
            = w *ᵥ a (n + 1) + h *ᵥ a n + D' *ᵥ b (n + 1) + c' := by
              simp only [mulVec_add, hy, hkh, hhd, hα]
              simp [add_assoc, add_left_comm, add_cancel]
          _ = c' := by rw [h₃, zero_add]
    choose α hα using hα
    let b' : ℕ → G' → A := fun n =>
      n.casesOn (w *ᵥ α 0 + b 0) fun m => w *ᵥ α (m + 1) + h *ᵥ α m + b (m + 1)
    have hb' : ∀ n, D' *ᵥ b' n = 0 := fun n => by
      cases n with
      | zero =>
        show D' *ᵥ (w *ᵥ α 0 + b 0) = 0
        rw [mulVec_add, hwd, hα, h₂]
      | succ m =>
        show D' *ᵥ (w *ᵥ α (m + 1) + h *ᵥ α m + b (m + 1)) = 0
        rw [mulVec_add, mulVec_add, hwd, hhd, hα, hα, h₃]
    have ht : ∀ n, ∃ t : A, (t = 0 ∨ t = 1) ∧ ∃ y, D' *ᵥ y = b' n + t • c' := fun n => by
      rcases hcyc' _ (hb' n) with ⟨y, hy⟩ | ⟨y, hy⟩
      · exact ⟨0, .inl rfl, y, by simpa using hy⟩
      · exact ⟨1, .inr rfl, y, by simpa using hy⟩
    choose t ht y hy using ht
    -- the class cancels the second part from degree one on
    let x : G → PowerSeries A := fun i => mk fun n => (α n + t (n + 1) • c) i
    let Y : G' → PowerSeries A := fun i => mk fun n =>
      (y n + t (n + 1) • kw + n.casesOn (0 : G' → A) fun m => t (m + 1) • kh) i
    have ex : ∀ n, coeffs n x = α n + t (n + 1) • c := fun n => by funext i; simp [coeffs, x]
    have eY : ∀ n, coeffs n Y =
        y n + t (n + 1) • kw + n.casesOn (0 : G' → A) fun m => t (m + 1) • kh :=
      fun n => by funext i; simp [coeffs, Y]
    have e : cone (D.map (C (R := A))) (D'.map (C (R := A)))
        (v.map (C (R := A)) + (1 + PowerSeries.X : PowerSeries A) • h.map (C (R := A))) *ᵥ
          Sum.elim x Y = Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr + fun i => C (t 0 * c' i)) := by
      rw [cone_mulVec, Sum.elim_eq_iff]
      refine ⟨eq_of_coeffs fun n => ?_, eq_of_coeffs fun n => ?_⟩
      · rw [coeffs_map_C_mulVec, ex, mulVec_add, mulVec_smul, hc, smul_zero, add_zero, hα]
      · rw [coeffs_add, coeffs_add, coeffs_map_C_mulVec, eY]
        cases n with
        | zero =>
          rw [coeffs_zero_step, ex, show coeffs 0 (fun i => C (t 0 * c' i)) = t 0 • c' by
            funext i; simp [coeffs]]
          simp only [← hwdef, mulVec_add, mulVec_smul, hy, hkw, b']
          simp [add_assoc, add_left_comm, add_comm, add_cancel, add_self, hb]
        | succ m =>
          rw [coeffs_succ_step, ex, ex, show coeffs (m + 1) (fun i => C (t 0 * c' i)) = 0 by
            funext i; simp [coeffs]]
          simp only [← hwdef, mulVec_add, mulVec_smul, hy, hkw, hkh, b', smul_add, add_zero]
          simp [add_assoc, add_left_comm, add_comm, add_cancel, add_self, hb]
    rcases ht 0 with h0 | h0
    · refine .inl ⟨Sum.elim x Y, e.trans ?_⟩
      rw [h0]
      funext i
      rcases i with i | i <;> simp
    · refine .inr ⟨Sum.elim x Y, e.trans ?_⟩
      rw [h0]
      funext i
      rcases i with i | i <;> simp

end Step

section Tower

/-- Iterated power series over the field of two elements. -/
def Tower : ℕ → Type
  | 0 => ZMod 2
  | n + 1 => PowerSeries (Tower n)

instance instCommRingTower : ∀ n, CommRing (Tower n)
  | 0 => inferInstanceAs (CommRing (ZMod 2))
  | n + 1 => haveI := instCommRingTower n; inferInstanceAs (CommRing (PowerSeries (Tower n)))

/-- All variables set to zero, so all units to one. -/
def atOne : ∀ n, Tower n →+* ZMod 2
  | 0 => RingHom.id (ZMod 2)
  | n + 1 => (atOne n).comp (PowerSeries.constantCoeff (R := Tower n))

instance instIsLocalHomAtOne : ∀ n, IsLocalHom (atOne n)
  | 0 => ⟨fun _ h => h⟩
  | n + 1 => ⟨fun _ h => PowerSeries.isUnit_iff_constantCoeff.2
      ((instIsLocalHomAtOne n).map_nonunit _ h)⟩

/-- The constants of one more variable. -/
def towerC (n : ℕ) : Tower n →+* Tower (n + 1) :=
  PowerSeries.C (R := Tower n)

instance instCharPTower : ∀ n, CharP (Tower n) 2
  | 0 => inferInstanceAs (CharP (ZMod 2) 2)
  | n + 1 =>
    haveI := instCharPTower n
    charP_of_injective_ringHom (f := towerC n) PowerSeries.C_injective 2

/-- The new variable. -/
def towerVar (n : ℕ) : Tower (n + 1) :=
  PowerSeries.X (R := Tower n)

theorem isUnit_one_add_towerVar (n : ℕ) : IsUnit (1 + towerVar n) :=
  have h : IsUnit (1 + PowerSeries.X : PowerSeries (Tower n)) :=
    PowerSeries.isUnit_iff_constantCoeff.2 (by simp)
  h

/-- The units `u = 1 + X`, one for each variable. -/
def towerUnit : ∀ n, Fin n → (Tower n)ˣ
  | 0 => Fin.elim0
  | n + 1 => Fin.lastCases (isUnit_one_add_towerVar n).unit
      fun i => Units.map (towerC n : Tower n →* Tower (n + 1)) (towerUnit n i)

theorem atOne_towerC (n : ℕ) (a : Tower n) : atOne (n + 1) (towerC n a) = atOne n a :=
  congrArg (atOne n) (PowerSeries.constantCoeff_C a)

theorem atOne_towerVar (n : ℕ) : atOne (n + 1) (towerVar n) = 0 :=
  (congrArg (atOne n) (PowerSeries.constantCoeff_X (R := Tower n))).trans (map_zero _)

theorem towerUnit_last (n : ℕ) :
    (towerUnit (n + 1) (Fin.last n) : Tower (n + 1)) = 1 + towerVar n := by
  simp only [towerUnit, Fin.lastCases_last, IsUnit.unit_spec]

theorem towerUnit_castSucc (n : ℕ) (i : Fin n) :
    (towerUnit (n + 1) i.castSucc : Tower (n + 1)) = towerC n (towerUnit n i) := by
  simp only [towerUnit, Fin.lastCases_castSucc]
  rfl

theorem atOne_towerUnit : ∀ (n : ℕ) (i : Fin n), atOne n (towerUnit n i) = 1
  | n + 1, i => by
    induction i using Fin.lastCases with
    | last => rw [towerUnit_last, map_add, map_one, atOne_towerVar, add_zero]
    | cast i => rw [towerUnit_castSucc, atOne_towerC, atOne_towerUnit n i]

/-- **The step over the tower**: winding one more circle keeps two classes, when both edges are
quasi-isomorphisms with all units one. -/
theorem HasTwoClasses.cone_tower [DecidableEq G] [DecidableEq G'] {n : ℕ}
    {D : Matrix G G (Tower n)} {D' : Matrix G' G' (Tower n)} {v h : Matrix G' G (Tower n)}
    (hD : HasTwoClasses D) (hsq : D * D = 0) (hsq' : D' * D' = 0) (hv : D' * v = v * D)
    (hh : D' * h = h * D)
    (hev : IsExact (cone (D.map (atOne n)) (D'.map (atOne n)) (v.map (atOne n))))
    (heh : IsExact (cone (D.map (atOne n)) (D'.map (atOne n)) (h.map (atOne n)))) :
    HasTwoClasses (cone (D.map (towerC n)) (D'.map (towerC n))
      (v.map (towerC n) + (towerUnit (n + 1) (Fin.last n) : Tower (n + 1)) •
        h.map (towerC n))) := by
  have hv' := isExact_cone_of_map (atOne n) hsq hsq' hv hev
  rw [towerUnit_last]
  exact hD.cone_powerSeries (hD.of_cone hv hv') hv hh hv'
    (isExact_cone_of_map (atOne n) hsq hsq' hh heh)

end Tower

end FloerTheory.TorsionNonvanishing
