/-
Ideal tetrahedra that meet in a face, and the edge invariants of ideal tetrahedra.
-/
import Canon.Published2.IdealTetrahedron.DihedralAngle
import Canon.Hyperbolic.CuspCompactification
import Canon.Lemmas.Hyperbolic.MoebiusAction
import Canon.Lemmas.Hyperbolic.ShapeParameter
import Canon.Lemmas.Checks.BonahonLiu.IdealTriangle

/-!
# Ideal tetrahedra that meet in a face

Two ideal tetrahedra with a common face lie on different sides of it exactly when their shape
parameters, read with the vertices of the face in the same order, have imaginary parts of opposite
signs. The edge invariants are the shape parameters read in the positive order.

## Main statements

* `Published2.IdealTetrahedron.image_inter_iff`: when a tetrahedron that is laid on a face of
  another one meets it in this face only.
* `Published2.IdealTetrahedron.edgeInvariant_eq`: the edge invariants as shape parameters. -/

namespace Published2.IdealTetrahedron

open Hyperbolic
open scoped MatrixGroups OnePoint

/-! ### Faces -/

/-- A face of an ideal tetrahedron is a part of it. -/
theorem face_subset (v : Fin 4 → OnePoint ℂ) (a : Fin 4) : face v a ⊆ idealSimplex v :=
  fun _ ⟨c, hc, _, h⟩ => ⟨c, hc, h⟩

/-- The faces do not depend on the order in which the vertices are listed. -/
theorem face_comp_equiv (v : Fin 4 → OnePoint ℂ) (σ : Equiv.Perm (Fin 4)) (a : Fin 4) :
    face (v ∘ σ) a = face v (σ a) := by
  ext p
  constructor
  · rintro ⟨c, hc, ha, h⟩
    refine ⟨c ∘ σ.symm, fun i => hc _, by simpa using ha, ?_⟩
    rw [h]
    exact Fintype.sum_equiv σ _ _ (fun i => by simp)
  · rintro ⟨c, hc, ha, h⟩
    refine ⟨c ∘ σ, fun i => hc _, ha, ?_⟩
    rw [h]
    exact (Fintype.sum_equiv σ _ _ (fun i => by simp)).symm

/-- The face opposite `a` does not depend on the vertex `a`. -/
theorem face_congr {v w : Fin 4 → OnePoint ℂ} {a : Fin 4} (h : ∀ i, i ≠ a → v i = w i) :
    face v a = face w a := by
  ext p
  have key : ∀ c : Fin 4 → ℝ, c a = 0 →
      ∑ i, c i • idealPointMatrix (v i) = ∑ i, c i • idealPointMatrix (w i) := by
    refine fun c hc => Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i = a
    · rw [hi, hc, zero_smul, zero_smul]
    · rw [h i hi]
  constructor
  · rintro ⟨c, hc, ha, hp⟩
    exact ⟨c, hc, ha, hp.trans (key c ha)⟩
  · rintro ⟨c, hc, ha, hp⟩
    exact ⟨c, hc, ha, hp.trans (key c ha).symm⟩

/-- The isometry of a matrix of `SL(2, ℂ)` carries an ideal tetrahedron onto the one with the
images of its vertices. -/
theorem moebius_image_idealSimplex (g : SL(2, ℂ)) (v : Fin 4 → OnePoint ℂ) :
    moebius g '' idealSimplex v = idealSimplex fun i => moebiusAtInfinity g (v i) :=
  smul_idealSimplex g v

/-- The isometry of a matrix of `SL(2, ℂ)` carries each face of an ideal tetrahedron into the face
of the image that is opposite the image of the same vertex. -/
theorem smul_mem_face (g : SL(2, ℂ)) (v : Fin 4 → OnePoint ℂ) (a : Fin 4)
    {p : Hyperbolic.UpperHalfSpace} (hp : p ∈ face v a) :
    g • p ∈ face (fun i => moebiusAtInfinity g (v i)) a := by
  obtain ⟨c, hc, ha, h⟩ := hp
  choose κ hκ hM using fun i => exists_smul_idealPointMatrix g (v i)
  refine ⟨fun i => c i * κ i, fun i => mul_nonneg (hc i) (hκ i).le, by simp [ha], ?_⟩
  rw [herm_smul_point, h, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, hM, smul_smul]
  rfl

/-- The isometry of a matrix of `SL(2, ℂ)` carries each face of an ideal tetrahedron onto the face
of the image that is opposite the image of the same vertex. -/
theorem moebius_image_face (g : SL(2, ℂ)) (v : Fin 4 → OnePoint ℂ) (a : Fin 4) :
    moebius g '' face v a = face (fun i => moebiusAtInfinity g (v i)) a := by
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact smul_mem_face g v a hp
  · intro hq
    refine ⟨g⁻¹ • q, ?_, smul_inv_smul g q⟩
    have := smul_mem_face g⁻¹ _ a hq
    simpa only [moebiusAtInfinity, map_inv, inv_smul_smul] using this

/-! ### Two tetrahedra with a common face -/

/-- In the tetrahedron with the vertices `∞`, `0`, `1`, `z` the coefficient of `z` is seen in the
imaginary part of a point. -/
theorem im_herm_eq {z : ℂ} {p : Hyperbolic.UpperHalfSpace} {c : Fin 4 → ℝ}
    (h : HalfSpaceAux.herm p.z p.t = ∑ i, c i • idealPointMatrix
      (![∞, ((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ), (z : OnePoint ℂ)] i)) :
    (HalfSpaceAux.herm p.z p.t 0 1).im = c 3 * z.im := by
  rw [h, sum_smul_idealPointMatrix_infty]
  simp

/-- Two ideal tetrahedra with the common face `∞`, `0`, `1` and fourth vertices on different sides
of the real line meet in this face only. -/
theorem idealSimplex_inter_of_im_mul_im_neg {z z' : ℂ} (h : z'.im * z.im < 0) :
    idealSimplex ![∞, ((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ), (z' : OnePoint ℂ)] ∩
      idealSimplex ![∞, ((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ), (z : OnePoint ℂ)] =
      face ![∞, ((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ), (z : OnePoint ℂ)] 3 := by
  refine Set.Subset.antisymm ?_ fun p hp => ⟨?_, face_subset _ _ hp⟩
  · rintro p ⟨⟨c, hc, hp⟩, ⟨d, hd, hp'⟩⟩
    refine ⟨d, hd, ?_, hp'⟩
    have e : c 3 * z'.im = d 3 * z.im := (im_herm_eq hp).symm.trans (im_herm_eq hp')
    have hc3 := hc 3
    have hd3 := hd 3
    by_contra hne
    have hpos : 0 < d 3 := lt_of_le_of_ne hd3 (Ne.symm hne)
    have h1 : 0 < d 3 * (z.im * z.im) := by
      refine mul_pos hpos (mul_self_pos.2 ?_)
      rintro h0
      simp [h0] at h
    have e' : c 3 * (z'.im * z.im) = d 3 * (z.im * z.im) := by rw [← mul_assoc, e, mul_assoc]
    exact absurd (e' ▸ mul_nonpos_of_nonneg_of_nonpos hc3 h.le) h1.not_ge
  · refine face_subset _ 3 ((face_congr fun i hi => ?_) ▸ hp)
    fin_cases i <;> first | rfl | exact absurd rfl hi

/-- A point of the tetrahedron with the vertices `∞`, `0`, `1`, `z`, given by its weights at `1`
and `z`. -/
theorem mem_idealSimplex_of_weights {z : ℂ} {p : Hyperbolic.UpperHalfSpace} {x y : ℝ} (hx : 0 ≤ x)
    (hy : 0 ≤ y) (hxy : x + y ≤ 1) (hre : p.z.re = x + y * z.re) (him : p.z.im = y * z.im)
    (ht : 1 + Complex.normSq z ≤ p.t) :
    p ∈ idealSimplex ![∞, ((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ), (z : OnePoint ℂ)] := by
  have hz := Complex.normSq_nonneg z
  have hp := Complex.normSq_nonneg p.z
  rw [mem_idealSimplex_infty_iff]
  refine ⟨![1 - x - y, x, y], fun i => ?_, ?_, ?_, ?_⟩
  · fin_cases i
    exacts [by simpa [sub_nonneg, le_sub_iff_add_le, add_comm] using hxy, hx, hy]
  · simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  · apply Complex.ext <;> simp [hre, him]
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, map_zero, mul_zero,
      zero_add, map_one, mul_one]
    nlinarith [mul_nonneg hx hz]

/-- If two ideal tetrahedra with the common face `∞`, `0`, `1` meet in this face only, then their
fourth vertices are on different sides of the real line. -/
theorem im_mul_im_neg_of_idealSimplex_inter {z z' : ℂ} (hz : z.im ≠ 0) (hz' : z'.im ≠ 0)
    (h : idealSimplex ![∞, ((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ), (z' : OnePoint ℂ)] ∩
      idealSimplex ![∞, ((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ), (z : OnePoint ℂ)] =
      face ![∞, ((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ), (z : OnePoint ℂ)] 3) :
    z'.im * z.im < 0 := by
  refine lt_of_le_of_ne (not_lt.1 fun hpos => ?_) (mul_ne_zero hz' hz)
  -- a point close to the common face is in both tetrahedra
  obtain ⟨r, hr, hrz⟩ : ∃ r : ℝ, 0 < r ∧ r * z'.im = z.im := by
    refine ⟨z.im / z'.im, ?_, div_mul_cancel₀ _ hz'⟩
    rw [← mul_div_mul_left _ _ hz']
    exact div_pos hpos (mul_self_pos.2 hz')
  obtain ⟨e, he, h1, h2⟩ : ∃ e : ℝ, 0 < e ∧ e * (1 + |z.re|) ≤ 1 / 2 ∧
      e * (r * (1 + |z'.re|)) ≤ 1 / 2 := by
    have hA : 0 < 1 + |z.re| := by positivity
    have hB : 0 < r * (1 + |z'.re|) := by positivity
    refine ⟨1 / (2 * (1 + |z.re| + r * (1 + |z'.re|))), by positivity, ?_, ?_⟩ <;>
    · rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) two_pos]
      linarith
  have ht : 0 < 1 + Complex.normSq z + Complex.normSq z' := by
    have := Complex.normSq_nonneg z
    have := Complex.normSq_nonneg z'
    linarith
  set p := UpperHalfSpace.mk ⟨1 / 2, e * z.im⟩ _ ht with hp
  have hpre : p.z.re = 1 / 2 := rfl
  have hpim : p.z.im = e * z.im := rfl
  have hpt : p.t = 1 + Complex.normSq z + Complex.normSq z' := rfl
  have hz1 := Complex.normSq_nonneg z
  have hz2 := Complex.normSq_nonneg z'
  have hp1 : p ∈ idealSimplex
      ![∞, ((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ), (z : OnePoint ℂ)] := by
    refine mem_idealSimplex_of_weights (x := 1 / 2 - e * z.re) (y := e) ?_ he.le ?_ ?_ hpim ?_
    · nlinarith [le_abs_self z.re]
    · nlinarith [neg_abs_le z.re]
    · rw [hpre]; ring
    · rw [hpt]; linarith
  have hp2 : p ∈ idealSimplex
      ![∞, ((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ), (z' : OnePoint ℂ)] := by
    refine mem_idealSimplex_of_weights (x := 1 / 2 - e * r * z'.re) (y := e * r) ?_
      (mul_pos he hr).le ?_ ?_ ?_ ?_
    · nlinarith [mul_le_mul_of_nonneg_left (le_abs_self z'.re) (mul_pos he hr).le, mul_pos he hr]
    · nlinarith [mul_le_mul_of_nonneg_left (neg_abs_le z'.re) (mul_pos he hr).le, mul_pos he hr]
    · rw [hpre]; ring
    · rw [hpim, mul_assoc, hrz]
    · rw [hpt]; linarith
  have hp3 : p ∈ face
      ![∞, ((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ), (z : OnePoint ℂ)] 3 := h ▸ ⟨hp2, hp1⟩
  obtain ⟨c, -, hc, hpc⟩ := hp3
  have e0 := im_herm_eq hpc
  have e1 : HalfSpaceAux.herm p.z p.t 0 1 = p.z / (p.t : ℂ) := by simp [HalfSpaceAux.herm]
  rw [hc, zero_mul, e1, Complex.div_ofReal_im, hpim] at e0
  exact div_ne_zero (mul_ne_zero he.ne' hz) p.t_pos.ne' e0

/-! ### Orientations -/

/-- An ideal tetrahedron with reordered vertices has a shape parameter whose imaginary part has the
same sign for an even permutation, and the opposite sign for an odd one. -/
theorem exists_im_shapeParameter_comp_perm (σ : Equiv.Perm (Fin 4)) :
    ∀ v : Fin 4 → OnePoint ℂ, Function.Injective v → ∃ c : ℝ, 0 < c ∧
      (Hyperbolic.shapeParameter (v ∘ σ)).im =
        (Equiv.Perm.sign σ : ℤ) * c * (Hyperbolic.shapeParameter v).im := by
  have hσ : σ ∈ Submonoid.closure (Set.range fun i : Fin 3 => Equiv.swap i.castSucc i.succ) := by
    rw [Equiv.Perm.mclosure_swap_castSucc_succ]
    exact Submonoid.mem_top _
  induction hσ using Submonoid.closure_induction with
  | mem σ hσ =>
    obtain ⟨i, rfl⟩ := hσ
    intro v hv
    have hne : ∀ i j : Fin 4, i ≠ j → idealBracket (v i) (v j) ≠ 0 := fun i j hij h =>
      hij (hv (idealBracket_eq_zero_iff.1 h))
    have h0 : Hyperbolic.shapeParameter v ≠ 0 := by
      rw [Hyperbolic.shapeParameter]
      exact div_ne_zero (mul_ne_zero (hne 0 2 (by decide)) (hne 1 3 (by decide)))
        (mul_ne_zero (hne 0 3 (by decide)) (hne 1 2 (by decide)))
    have hinv : ∀ w : Fin 4 → OnePoint ℂ,
        Hyperbolic.shapeParameter w = (Hyperbolic.shapeParameter v)⁻¹ →
        ∃ c : ℝ, 0 < c ∧ (Hyperbolic.shapeParameter w).im =
          (-1 : ℤ) * c * (Hyperbolic.shapeParameter v).im := by
      intro w hw
      refine ⟨(Complex.normSq (Hyperbolic.shapeParameter v))⁻¹,
        inv_pos.2 (Complex.normSq_pos.2 h0), ?_⟩
      rw [hw, Complex.inv_im]
      push_cast
      ring
    rw [Equiv.Perm.sign_swap (by simp [Fin.ext_iff])]
    fin_cases i
    · refine hinv _ ?_
      change Hyperbolic.shapeParameter (v ∘ Equiv.swap (0 : Fin 4) 1) = _
      rw [show v ∘ Equiv.swap (0 : Fin 4) 1 = ![v 1, v 0, v 2, v 3] by
        funext i; fin_cases i <;> rfl]
      simp only [Hyperbolic.shapeParameter, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, inv_div]
      ring
    · refine ⟨1, one_pos, ?_⟩
      change (Hyperbolic.shapeParameter (v ∘ Equiv.swap (1 : Fin 4) 2)).im = _
      rw [show v ∘ Equiv.swap (1 : Fin 4) 2 = ![v 0, v 2, v 1, v 3] by
        funext i; fin_cases i <;> rfl]
      have e : Hyperbolic.shapeParameter ![v 0, v 2, v 1, v 3] =
          1 - Hyperbolic.shapeParameter v := by
        have h03 := hne 0 3 (by decide)
        have h12 := hne 1 2 (by decide)
        simp only [Hyperbolic.shapeParameter, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]
        rw [idealBracket_comm (v 1) (v 2)]
        field_simp
        linear_combination -idealBracket_plucker (v 0) (v 1) (v 2) (v 3)
      rw [e]
      simp
    · refine hinv _ ?_
      change Hyperbolic.shapeParameter (v ∘ Equiv.swap (2 : Fin 4) 3) = _
      rw [show v ∘ Equiv.swap (2 : Fin 4) 3 = ![v 0, v 1, v 3, v 2] by
        funext i; fin_cases i <;> rfl]
      simp only [Hyperbolic.shapeParameter, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, inv_div]
  | one => exact fun v _ => ⟨1, one_pos, by simp⟩
  | mul σ τ _ _ hσ hτ =>
    intro v hv
    obtain ⟨c, hc, h⟩ := hσ v hv
    obtain ⟨d, hd, h'⟩ := hτ (v ∘ σ) (hv.comp σ.injective)
    refine ⟨c * d, mul_pos hc hd, ?_⟩
    rw [Equiv.Perm.coe_mul, ← Function.comp_assoc, h', h, map_mul]
    push_cast
    ring

/-! ### The isometries that lay a tetrahedron on a face of another one -/

/-- A Möbius transformation that fixes `∞`, `0` and `1` gives the identity of hyperbolic space. -/
theorem moebius_eq_one_of_fixes {g : SL(2, ℂ)} (h : moebiusAtInfinity g ∞ = ∞)
    (h0 : moebiusAtInfinity g ((0 : ℂ) : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ))
    (h1 : moebiusAtInfinity g ((1 : ℂ) : OnePoint ℂ) = ((1 : ℂ) : OnePoint ℂ)) :
    moebius g = 1 := by
  have hdet := HalfSpaceAux.det_entries g
  have hc : g 1 0 = 0 := by
    by_contra hc
    rw [moebiusAtInfinity, OnePoint.smul_infty_eq_ite, if_neg (by exact hc)] at h
    exact OnePoint.coe_ne_infty _ h
  have hd : g 1 1 ≠ 0 := by
    rintro hd
    simp [hc, hd] at hdet
  have hd' : ∀ x : ℂ, g 1 0 * x + g 1 1 ≠ 0 := fun x => by rwa [hc, zero_mul, zero_add]
  rw [moebiusAtInfinity, OnePoint.smul_some_eq_ite, if_neg (by exact hd' _)] at h0 h1
  replace h0 : (g 0 0 * 0 + g 0 1) / (g 1 0 * 0 + g 1 1) = 0 := OnePoint.coe_injective h0
  replace h1 : (g 0 0 * 1 + g 0 1) / (g 1 0 * 1 + g 1 1) = 1 := OnePoint.coe_injective h1
  rw [mul_zero, mul_zero, zero_add, zero_add, div_eq_zero_iff, or_iff_left hd] at h0
  rw [hc, h0, mul_one, zero_mul, add_zero, zero_add, div_eq_one_iff_eq hd] at h1
  rw [hc, h0, h1] at hdet
  rw [moebius_eq_one_iff]
  refine (mul_self_eq_one_iff.1 (by simpa using hdet : g 1 1 * g 1 1 = 1)).imp ?_ ?_ <;>
  · intro h
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hc, h0, h1, h]

/-- A matrix of `SL(2, ℂ)` that gives the identity of hyperbolic space fixes all points at
infinity. -/
theorem moebiusAtInfinity_eq_of_moebius_eq_one {g : SL(2, ℂ)} (h : moebius g = 1)
    (x : OnePoint ℂ) : moebiusAtInfinity g x = x := by
  rcases (moebius_eq_one_iff _).1 h with rfl | rfl
  · simp [moebiusAtInfinity]
  · induction x using OnePoint.rec with
    | infty => simp [moebiusAtInfinity, OnePoint.smul_infty_eq_ite]
    | coe z => simp [moebiusAtInfinity, OnePoint.smul_some_eq_ite]

/-- Two matrices of `SL(2, ℂ)` whose Möbius transformations agree at three vertices of an ideal
tetrahedron give the same isometry. -/
theorem moebius_eq_of_eq {g h : SL(2, ℂ)} {v : Fin 4 → OnePoint ℂ} (hv : Function.Injective v)
    (a : Fin 4) (e : ∀ i, i ≠ a → moebiusAtInfinity g (v i) = moebiusAtInfinity h (v i)) :
    moebius g = moebius h := by
  have hρ : ∀ i : Fin 4, i ≠ 3 → Equiv.swap 3 a i ≠ a := fun i hi hia =>
    hi ((Equiv.swap 3 a).injective (hia.trans (Equiv.swap_apply_left 3 a).symm))
  have hv' := hv.comp (Equiv.swap 3 a).injective
  obtain ⟨k, k0, k1, k2⟩ := Checks.BonahonLiu.exists_smul_eq
    (hv'.ne (show (0 : Fin 4) ≠ 1 by decide)) (hv'.ne (show (1 : Fin 4) ≠ 2 by decide))
    (hv'.ne (show (0 : Fin 4) ≠ 2 by decide))
  have key : moebius (k⁻¹ * h⁻¹ * g * k) = 1 := by
    refine moebius_eq_one_of_fixes ?_ ?_ ?_ <;>
    · simp only [moebiusAtInfinity, map_mul, mul_smul, map_inv, k0, k1, k2]
      rw [inv_smul_eq_iff, inv_smul_eq_iff]
      simp only [k0, k1, k2]
      exact e _ (hρ _ (by decide))
  simp only [map_mul, map_inv] at key
  rw [mul_assoc, mul_assoc, inv_mul_eq_one, ← mul_assoc] at key
  exact (inv_mul_eq_one.1 (mul_eq_right.1 key.symm)).symm

/-- Any three vertices of an ideal tetrahedron are carried to any three of another one by a Möbius
transformation. -/
theorem exists_moebiusAtInfinity_eq_of_ne {v w : Fin 4 → OnePoint ℂ} (hv : Function.Injective v)
    (hw : Function.Injective w) (m : Equiv.Perm (Fin 4)) (a : Fin 4) :
    ∃ g : SL(2, ℂ), ∀ i, i ≠ a → moebiusAtInfinity g (v i) = w (m i) := by
  have hv' := hv.comp (Equiv.swap 3 a).injective
  have hw' := (hw.comp m.injective).comp (Equiv.swap 3 a).injective
  obtain ⟨k, k0, k1, k2⟩ := Checks.BonahonLiu.exists_smul_eq
    (hv'.ne (show (0 : Fin 4) ≠ 1 by decide)) (hv'.ne (show (1 : Fin 4) ≠ 2 by decide))
    (hv'.ne (show (0 : Fin 4) ≠ 2 by decide))
  obtain ⟨l, l0, l1, l2⟩ := Checks.BonahonLiu.exists_smul_eq
    (hw'.ne (show (0 : Fin 4) ≠ 1 by decide)) (hw'.ne (show (1 : Fin 4) ≠ 2 by decide))
    (hw'.ne (show (0 : Fin 4) ≠ 2 by decide))
  have key : ∀ j, j ≠ 3 → moebiusAtInfinity (l * k⁻¹) (v (Equiv.swap 3 a j)) =
      w (m (Equiv.swap 3 a j)) := by
    intro j hj
    rw [moebiusAtInfinity, map_mul, mul_smul, map_inv]
    fin_cases j
    · exact (congrArg _ (inv_smul_eq_iff.2 k0.symm)).trans l0
    · exact (congrArg _ (inv_smul_eq_iff.2 k1.symm)).trans l1
    · exact (congrArg _ (inv_smul_eq_iff.2 k2.symm)).trans l2
    · exact absurd rfl hj
  refine ⟨l * k⁻¹, fun i hi => ?_⟩
  have := key (Equiv.swap 3 a i) fun h => hi ?_
  · rwa [Equiv.swap_apply_self] at this
  · rw [← Equiv.swap_apply_self 3 a i, h, Equiv.swap_apply_left]

/-- Laid with one of its faces on the face `3` of another one, an ideal tetrahedron meets it in this
face only exactly when the shape parameters have imaginary parts of opposite signs. -/
theorem image_inter_three_iff {v w : Fin 4 → OnePoint ℂ} (hv : Function.Injective v)
    (hw : Function.Injective w) (hv' : (Hyperbolic.shapeParameter v).im ≠ 0)
    (hw' : (Hyperbolic.shapeParameter w).im ≠ 0) {g : SL(2, ℂ)}
    (hg : ∀ i, i ≠ 3 → moebiusAtInfinity g (v i) = w i) :
    moebius g '' idealSimplex v ∩ idealSimplex w = face w 3 ↔
      (Hyperbolic.shapeParameter v).im * (Hyperbolic.shapeParameter w).im < 0 := by
  obtain ⟨k, hk⟩ := exists_moebius_eq_infty_zero_one w (hw.ne (by decide)) (hw.ne (by decide))
    (hw.ne (by decide)) (hw.ne (by decide))
  have hkg : (fun i => moebiusAtInfinity k (moebiusAtInfinity g (v i))) =
      ![∞, ((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ),
        (Hyperbolic.shapeParameter v : OnePoint ℂ)] := by
    set u := fun i => moebiusAtInfinity k (moebiusAtInfinity g (v i)) with hu
    have hui : Function.Injective u :=
      (MulAction.injective _).comp ((MulAction.injective _).comp hv)
    have hne : ∀ i, i ≠ 3 → u i = ![∞, ((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ),
        (Hyperbolic.shapeParameter w : OnePoint ℂ)] i := fun i hi =>
      (congrArg (moebiusAtInfinity k) (hg i hi)).trans (congrFun hk i)
    obtain ⟨x, hx⟩ := OnePoint.ne_infty_iff_exists.1
      (fun h => absurd (hui (h.trans (hne 0 (by decide)).symm)) (by decide) : u 3 ≠ ∞)
    have e : u = ![∞, ((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ), (x : OnePoint ℂ)] := by
      funext i
      fin_cases i
      exacts [hne 0 (by decide), hne 1 (by decide), hne 2 (by decide), hx.symm]
    have hs : Hyperbolic.shapeParameter u = Hyperbolic.shapeParameter v :=
      (shapeParameter_smul k _).trans (shapeParameter_smul g v)
    rw [e, shapeParameter_infty_zero_one] at hs
    rw [e, hs]
  have hinj := (moebius k).injective
  rw [← hinj.image_injective.eq_iff, Set.image_inter hinj, moebius_image_idealSimplex g,
    moebius_image_idealSimplex k, moebius_image_idealSimplex k, moebius_image_face k, hkg]
  change _ ∩ idealSimplex (fun i => Matrix.SpecialLinearGroup.toGL k • w i) =
    face (fun i => Matrix.SpecialLinearGroup.toGL k • w i) 3 ↔ _
  rw [hk]
  exact ⟨im_mul_im_neg_of_idealSimplex_inter hw' hv', idealSimplex_inter_of_im_mul_im_neg⟩

/-- Laid with its face `a` on a face of another one, an ideal tetrahedron meets it in this face only
exactly when the bijection of the vertices, together with the orientations, reverses the sign. -/
theorem image_inter_iff {v w : Fin 4 → OnePoint ℂ} (hv : Function.Injective v)
    (hw : Function.Injective w) (hv' : (Hyperbolic.shapeParameter v).im ≠ 0)
    (hw' : (Hyperbolic.shapeParameter w).im ≠ 0) {g : SL(2, ℂ)} (m : Equiv.Perm (Fin 4)) (a : Fin 4)
    (hg : ∀ i, i ≠ a → moebiusAtInfinity g (v i) = w (m i)) :
    moebius g '' idealSimplex v ∩ idealSimplex w = face w (m a) ↔
      (Equiv.Perm.sign m : ℤ) *
        ((Hyperbolic.shapeParameter v).im * (Hyperbolic.shapeParameter w).im) < 0 := by
  set ρ := Equiv.swap 3 a with hρ
  have hρ3 : ρ 3 = a := Equiv.swap_apply_left 3 a
  obtain ⟨c, hc, e⟩ := exists_im_shapeParameter_comp_perm ρ v hv
  obtain ⟨d, hd, e'⟩ := exists_im_shapeParameter_comp_perm (m * ρ) w hw
  have hsign : ((Equiv.Perm.sign ρ : ℤ) : ℝ) * ((Equiv.Perm.sign ρ : ℤ) : ℝ) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign ρ) with h | h <;> simp [h]
  have hsign' : ((Equiv.Perm.sign m : ℤ) : ℝ) ≠ 0 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign m) with h | h <;> simp [h]
  have hprod : (Hyperbolic.shapeParameter (v ∘ ρ)).im *
      (Hyperbolic.shapeParameter (w ∘ ⇑(m * ρ))).im = c * d * ((Equiv.Perm.sign m : ℤ) *
        ((Hyperbolic.shapeParameter v).im * (Hyperbolic.shapeParameter w).im)) := by
    rw [e, e', map_mul]
    push_cast
    linear_combination c * d * (Equiv.Perm.sign m : ℤ) *
        ((Hyperbolic.shapeParameter v).im * (Hyperbolic.shapeParameter w).im) * hsign
  have hne : (Hyperbolic.shapeParameter (v ∘ ρ)).im *
      (Hyperbolic.shapeParameter (w ∘ ⇑(m * ρ))).im ≠ 0 := by
    rw [hprod]
    exact mul_ne_zero (mul_pos hc hd).ne' (mul_ne_zero hsign' (mul_ne_zero hv' hw'))
  have key := image_inter_three_iff (hv.comp ρ.injective) (hw.comp (m * ρ).injective)
    (left_ne_zero_of_mul hne) (right_ne_zero_of_mul hne) (g := g)
    fun i hi => hg (ρ i) fun h => hi (ρ.injective (h.trans hρ3.symm))
  rw [idealSimplex_comp_equiv, idealSimplex_comp_equiv, face_comp_equiv, hprod,
    Equiv.Perm.mul_apply, hρ3] at key
  rw [key]
  exact ⟨fun h => (mul_neg_iff.1 h).elim And.right fun h => absurd h.1 (mul_pos hc hd).not_gt,
    mul_neg_of_pos_of_neg (mul_pos hc hd)⟩

/-! ### Edge invariants -/

/-- Four points at infinity are the vertices of an ideal tetrahedron exactly when they are different
and their shape parameter is not real. -/
theorem isIdealTetrahedron_iff_im_ne_zero (v : Fin 4 → OnePoint ℂ) :
    IsIdealTetrahedron (idealSimplex v) ↔
      Function.Injective v ∧ (Hyperbolic.shapeParameter v).im ≠ 0 := by
  have key : ∀ hv : Function.Injective v, (LinearIndependent ℝ fun i => idealPointMatrix (v i)) ↔
      (Hyperbolic.shapeParameter v).im ≠ 0 := by
    intro hv
    obtain ⟨k, hk⟩ := exists_moebius_eq_infty_zero_one v (hv.ne (by decide)) (hv.ne (by decide))
      (hv.ne (by decide)) (hv.ne (by decide))
    have e : (LinearIndependent ℝ fun i => idealPointMatrix
        (![∞, ((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ),
          ((Hyperbolic.shapeParameter v : ℂ) : OnePoint ℂ)] i)) ↔
        (Hyperbolic.shapeParameter v).im ≠ 0 := by
      rw [linearIndependent_idealPointMatrix_infty_iff]
      simp
    rw [← e, ← hk]
    refine ⟨linearIndependent_idealPointMatrix_smul k, fun h => ?_⟩
    simpa only [map_inv, inv_smul_smul] using linearIndependent_idealPointMatrix_smul k⁻¹ h
  constructor
  · rintro ⟨w, hw, h⟩
    have hv := linearIndependent_idealPointMatrix_of_idealSimplex_eq hw h
    have hinj : Function.Injective v := fun i j e => hv.injective (by simp only [e])
    exact ⟨hinj, (key hinj).1 hv⟩
  · rintro ⟨hinj, h⟩
    exact ⟨v, (key hinj).2 h, rfl⟩

/-- The two versions of the shape parameter agree. -/
theorem shapeParameter_eq {a b c d : OnePoint ℂ} (hab : a ≠ b) (hcd : c ≠ d) :
    _root_.UpperHalfSpace.shapeParameter a b c d = Hyperbolic.shapeParameter ![a, b, c, d] := by
  induction a using OnePoint.rec <;> induction b using OnePoint.rec <;>
    induction c using OnePoint.rec <;> induction d using OnePoint.rec <;>
    simp [Hyperbolic.shapeParameter, idealBracket, homogeneousCoord,
      _root_.UpperHalfSpace.shapeParameter] at hab hcd ⊢
  all_goals first | rw [← neg_div_neg_eq, neg_sub, neg_sub] | (congr 1 <;> ring)

/-- The ends of the common edge of the faces opposite `ρ 3` and `ρ 2`. -/
theorem edge_ends (ρ : Equiv.Perm (Fin 4)) :
    ((if ρ 3 ≠ 0 ∧ ρ 2 ≠ 0 then 0 else if ρ 3 ≠ 1 ∧ ρ 2 ≠ 1 then 1 else 2 : Fin 4) = ρ 0 ∧
      (if ρ 3 ≠ 3 ∧ ρ 2 ≠ 3 then 3 else if ρ 3 ≠ 2 ∧ ρ 2 ≠ 2 then 2 else 1 : Fin 4) = ρ 1) ∨
    ((if ρ 3 ≠ 0 ∧ ρ 2 ≠ 0 then 0 else if ρ 3 ≠ 1 ∧ ρ 2 ≠ 1 then 1 else 2 : Fin 4) = ρ 1 ∧
      (if ρ 3 ≠ 3 ∧ ρ 2 ≠ 3 then 3 else if ρ 3 ≠ 2 ∧ ρ 2 ≠ 2 then 2 else 1 : Fin 4) = ρ 0) := by
  decide +revert

/-- The label of an edge is the shape parameter read with the vertices in the positive order. -/
theorem edgeInvariant_eq {v : Fin 4 → OnePoint ℂ} (hv : Function.Injective v)
    (ρ : Equiv.Perm (Fin 4)) (h : 0 < (Hyperbolic.shapeParameter (v ∘ ρ)).im) :
    edgeInvariant v (ρ 3) (ρ 2) = Hyperbolic.shapeParameter (v ∘ ρ) := by
  have hv' := hv.comp ρ.injective
  have h01 : v (ρ 0) ≠ v (ρ 1) := hv'.ne (show (0 : Fin 4) ≠ 1 by decide)
  have h32 : v (ρ 3) ≠ v (ρ 2) := hv'.ne (show (3 : Fin 4) ≠ 2 by decide)
  rw [edgeInvariant]
  rcases edge_ends ρ with ⟨hc, hd⟩ | ⟨hc, hd⟩ <;> simp only [hc, hd]
  · have e : _root_.UpperHalfSpace.shapeParameter (v (ρ 0)) (v (ρ 1)) (v (ρ 3)) (v (ρ 2)) =
        (Hyperbolic.shapeParameter (v ∘ ρ))⁻¹ := by
      rw [shapeParameter_eq h01 h32]
      simp [Hyperbolic.shapeParameter]
    rw [e, if_neg, inv_inv]
    rw [Complex.inv_im]
    exact (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 h.le) (Complex.normSq_nonneg _)).not_gt
  · have e : _root_.UpperHalfSpace.shapeParameter (v (ρ 1)) (v (ρ 0)) (v (ρ 3)) (v (ρ 2)) =
        Hyperbolic.shapeParameter (v ∘ ρ) := by
      rw [shapeParameter_eq h01.symm h32]
      simp only [Hyperbolic.shapeParameter, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Function.comp_apply]
      ring
    rw [e, if_pos h]

/-- For two faces of an ideal tetrahedron, an order of its vertices in which it is positive and
these faces come last. -/
theorem exists_perm {v : Fin 4 → OnePoint ℂ} (hv : Function.Injective v)
    (h : (Hyperbolic.shapeParameter v).im ≠ 0) {a b : Fin 4} (hab : a ≠ b) :
    ∃ ρ : Equiv.Perm (Fin 4), ρ 3 = a ∧ ρ 2 = b ∧ 0 < (Hyperbolic.shapeParameter (v ∘ ρ)).im := by
  obtain ⟨ρ, h3, h2⟩ : ∃ ρ : Equiv.Perm (Fin 4), ρ 3 = a ∧ ρ 2 = b := by
    revert a b
    decide
  obtain ⟨c, hc, e⟩ := exists_im_shapeParameter_comp_perm ρ v hv
  obtain ⟨d, hd, e'⟩ := exists_im_shapeParameter_comp_perm (Equiv.swap 0 1) _ (hv.comp ρ.injective)
  rw [Equiv.Perm.sign_swap (by decide)] at e'
  have hsign : ((Equiv.Perm.sign ρ : ℤ) : ℝ) ≠ 0 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign ρ) with h | h <;> simp [h]
  have hne : (Hyperbolic.shapeParameter (v ∘ ρ)).im ≠ 0 := by
    rw [e]
    exact mul_ne_zero (mul_ne_zero hsign hc.ne') h
  rcases hne.lt_or_gt with hlt | hgt
  · refine ⟨ρ * Equiv.swap 0 1, h3, h2, ?_⟩
    rw [Equiv.Perm.coe_mul, ← Function.comp_assoc, e']
    push_cast
    nlinarith
  · exact ⟨ρ, h3, h2, hgt⟩

/-- The label of an edge of an ideal tetrahedron has positive imaginary part. -/
theorem im_edgeInvariant_pos {v : Fin 4 → OnePoint ℂ} (hv : Function.Injective v)
    (h : (Hyperbolic.shapeParameter v).im ≠ 0) {a b : Fin 4} (hab : a ≠ b) :
    0 < (edgeInvariant v a b).im := by
  obtain ⟨ρ, rfl, rfl, hρ⟩ := exists_perm hv h hab
  rwa [edgeInvariant_eq hv ρ hρ]

/-- The dihedral angle at an edge is the argument of the shape parameter there, up to sign. -/
theorem dihedralAngle_eq_abs_arg {v : Fin 4 → OnePoint ℂ} (hv : Function.Injective v)
    (h : (Hyperbolic.shapeParameter v).im ≠ 0) (ρ : Equiv.Perm (Fin 4)) :
    dihedralAngle v (ρ 3) (ρ 2) = |(Hyperbolic.shapeParameter (v ∘ ρ)).arg| := by
  obtain ⟨c, hc, e⟩ := exists_im_shapeParameter_comp_perm ρ v hv
  have hsign : ((Equiv.Perm.sign ρ : ℤ) : ℝ) ≠ 0 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign ρ) with h | h <;> simp [h]
  have hne : (Hyperbolic.shapeParameter (v ∘ ρ)).im ≠ 0 := by
    rw [e]
    exact mul_ne_zero (mul_ne_zero hsign hc.ne') h
  rw [dihedralAngle]
  rcases hne.lt_or_gt with hlt | hgt
  · obtain ⟨σ, h0, h1, h2, h3⟩ : ∃ σ : Equiv.Perm (Fin 4),
        σ 0 = ρ 1 ∧ σ 1 = ρ 0 ∧ σ 2 = ρ 2 ∧ σ 3 = ρ 3 := ⟨ρ * Equiv.swap 0 1, rfl, rfl, rfl, rfl⟩
    have hinv : Hyperbolic.shapeParameter (v ∘ σ) = (Hyperbolic.shapeParameter (v ∘ ρ))⁻¹ := by
      simp only [Hyperbolic.shapeParameter, Function.comp_apply, h0, h1, h2, h3, inv_div]
      ring
    have hpos : 0 < (Hyperbolic.shapeParameter (v ∘ σ)).im := by
      rw [hinv, Complex.inv_im]
      exact div_pos (neg_pos.2 hlt)
        (Complex.normSq_pos.2 fun h0 => hne (by rw [h0, Complex.zero_im]))
    have harg := Complex.arg_neg_iff.2 hlt
    rw [← h2, ← h3, edgeInvariant_eq hv σ hpos, hinv, abs_of_neg harg, Complex.arg_inv,
      if_neg (harg.trans Real.pi_pos).ne]
  · rw [edgeInvariant_eq hv ρ hgt, abs_of_nonneg (Complex.arg_nonneg_iff.2 hgt.le)]

/-- The vertices `∞`, `0`, `1`, `z` are different if `z` is not real. -/
theorem injective_vertices {z : ℂ} (hz : z.im ≠ 0) :
    Function.Injective ![∞, ((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ), (z : OnePoint ℂ)] := by
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz
  have hz1 : z ≠ 1 := by rintro rfl; simp at hz
  intro i j h
  fin_cases i <;> fin_cases j <;> simp [hz0, hz1, hz0.symm, hz1.symm] at h ⊢

/-- The edge invariants of a positive tetrahedron have positive imaginary part. -/
theorem im_edgeParameters_pos {z : ℂ} (hz : 0 < z.im) (k : Fin 3) :
    0 < (_root_.UpperHalfSpace.edgeParameters z k).im := by
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz
  have hz1 : 1 - z ≠ 0 := fun h => by simp [← sub_eq_zero.1 h] at hz
  fin_cases k
  · exact hz
  · simpa [_root_.UpperHalfSpace.edgeParameters, Complex.inv_im] using
      div_pos hz (Complex.normSq_pos.2 hz1)
  · simpa [_root_.UpperHalfSpace.edgeParameters, Complex.inv_im] using
      div_neg_of_neg_of_pos (neg_lt_zero.2 hz) (Complex.normSq_pos.2 hz0)

/-- The edge invariants do not depend on the order of the vertices. -/
theorem edgeInvariant_comp_perm {v : Fin 4 → OnePoint ℂ} (h : IsIdealTetrahedron (idealSimplex v))
    (σ : Equiv.Perm (Fin 4)) {a b : Fin 4} (hab : a ≠ b) :
    edgeInvariant (v ∘ σ) a b = edgeInvariant v (σ a) (σ b) := by
  rw [← idealSimplex_comp_equiv v σ, isIdealTetrahedron_iff_im_ne_zero] at h
  obtain ⟨ρ, rfl, rfl, hρ⟩ := exists_perm h.1 h.2 hab
  rw [edgeInvariant_eq h.1 ρ hρ]
  exact (edgeInvariant_eq ((σ.injective_comp v).1 h.1) (σ * ρ) hρ).symm

/-- A number in the upper half-plane is found from itself or its inverse. -/
theorem ite_im_pos_eq {w e : ℂ} (he : 0 < e.im) (h : w = e ∨ w = e⁻¹) :
    (if 0 < w.im then w else w⁻¹) = e := by
  rcases h with rfl | rfl
  · exact if_pos he
  · rw [if_neg, inv_inv]
    rw [Complex.inv_im]
    exact (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 he.le) (Complex.normSq_nonneg _)).not_gt

/-- In the tetrahedron with the vertices `∞`, `0`, `1`, `z` the edge invariants are
the three numbers `z`, `1 / (1 - z)`, `1 - 1 / z`, and opposite edges have the same one. -/
theorem edgeInvariant_infty_zero_one {z : ℂ} (hz : 0 < z.im) {a b : Fin 4} (hab : a ≠ b) :
    edgeInvariant ![∞, (0 : ℂ), (1 : ℂ), z] a b = _root_.UpperHalfSpace.edgeParameters z
      (![![0, 0, 1, 2], ![0, 0, 2, 1], ![1, 2, 0, 0], ![2, 1, 0, 0]] a b) := by
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz
  have hz1 : 1 - z ≠ 0 := fun h => by simp [← sub_eq_zero.1 h] at hz
  have hz2 : z - 1 ≠ 0 := fun h => hz1 (by linear_combination -h)
  have hinv : 1 - z⁻¹ = (z - 1) / z := by field_simp
  refine ite_im_pos_eq (im_edgeParameters_pos hz _) ?_
  revert hab
  fin_cases a <;> fin_cases b <;> intro hab <;>
    simp [_root_.UpperHalfSpace.shapeParameter, _root_.UpperHalfSpace.edgeParameters] at hab ⊢
  all_goals
    try rw [hinv, inv_div]
    first
      | (left; field_simp; done)
      | (right; field_simp; done)
      | (left; field_simp; ring1)
      | (right; field_simp; ring1)

/-- The third vertex `ω` of the regular ideal tetrahedron is a zero of `ω ^ 2 - ω + 1`. -/
theorem omega_mul : (⟨1 / 2, √3 / 2⟩ : ℂ) * (⟨1 / 2, √3 / 2⟩ - 1) = -1 := by
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  apply Complex.ext
  · simp
    linarith
  · simp
    ring

/-- The edge invariants of the regular ideal tetrahedron are `ω`. -/
theorem edgeParameters_omega (k : Fin 3) :
    _root_.UpperHalfSpace.edgeParameters (⟨1 / 2, √3 / 2⟩ : ℂ) k = ⟨1 / 2, √3 / 2⟩ := by
  have h2 := omega_mul
  generalize (⟨1 / 2, √3 / 2⟩ : ℂ) = ω at h2 ⊢
  have h1 : 1 - ω ≠ 0 := fun h => by
    rw [← sub_eq_zero.1 h] at h2
    simp at h2
  fin_cases k
  · rfl
  · change 1 / (1 - ω) = ω
    exact (div_eq_iff h1).2 (by linear_combination h2)
  · simp [_root_.UpperHalfSpace.edgeParameters,
      inv_eq_of_mul_eq_one_right (b := 1 - ω) (by linear_combination -h2)]

/-- The argument of `ω` is `π / 3`. -/
theorem arg_omega : (⟨1 / 2, √3 / 2⟩ : ℂ).arg = Real.pi / 3 := by
  have e : (⟨1 / 2, √3 / 2⟩ : ℂ) =
      Complex.cos (Real.pi / 3 : ℝ) + Complex.sin (Real.pi / 3 : ℝ) * Complex.I := by
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_three, Real.sin_pi_div_three]
    apply Complex.ext <;> simp
  rw [e, Complex.arg_cos_add_sin_mul_I]
  constructor <;> linarith [Real.pi_pos]

end Published2.IdealTetrahedron
