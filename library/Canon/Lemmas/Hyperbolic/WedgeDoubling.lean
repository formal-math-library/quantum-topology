/-
Doubles of half-spaces and wedges of hyperbolic space along their boundary.
-/
import Canon.Lemmas.Hyperbolic.InfiniteCone.Comparison
import Canon.Lemmas.Hyperbolic.TruncatedTetrahedron.Coordinates

/-!
# Doubles of wedges

The double of hyperbolic space's half-space along its plane is hyperbolic space, and the double of a
wedge of angle `θ` along its two planes is the model cone of cone angle `2 θ`.

## Main results

* `Hyperbolic.IsDoubling`: a space as the double of a set along a part of it.
* `Hyperbolic.exists_isDoubling_halfSpace`, `Hyperbolic.exists_isDoubling_wedge`.
-/

open Real Set Metric ComplexConjugate
open UpperHalfSpace (minkowskiPairing toMinkowski toCoord)

noncomputable section

namespace Hyperbolic

open Hyperbolic.UpperHalfSpace

/-- `F` presents `C` as the layers `L` of `side`, glued along `face`. -/
structure IsDoubling {C : Type*} [MetricSpace C] (side face : Set UpperHalfSpace) (L : Set Bool)
    (F : UpperHalfSpace → Bool → C) : Prop where
  dist_eq : ∀ b ∈ L, ∀ Y ∈ side, ∀ Y' ∈ side, dist (F Y b) (F Y' b) = dist Y Y'
  eq_iff : ∀ Y ∈ side, ∀ Y' ∈ side, ∀ b ∈ L, ∀ b' ∈ L,
    (F Y b = F Y' b' ↔ Y = Y' ∧ (b = b' ∨ Y ∈ face))
  surj : ∀ c, ∃ Y ∈ side, ∃ b ∈ L, F Y b = c
  segment : ∀ p q : C, ∃ γ : ℝ → C, γ 0 = p ∧ γ (dist p q) = q ∧
    ∀ s ∈ Icc 0 (dist p q), ∀ t ∈ Icc 0 (dist p q), dist (γ s) (γ t) = |s - t|

/-- A segment parametrised by arc length from one on the unit interval. -/
theorem exists_segment_of_isSegment {C : Type*} [MetricSpace C] {p q : C} {c : ℝ → C}
    (hc : HypConvex.IsSegment c p q) : ∃ γ : ℝ → C, γ 0 = p ∧ γ (dist p q) = q ∧
      ∀ s ∈ Icc 0 (dist p q), ∀ t ∈ Icc 0 (dist p q), dist (γ s) (γ t) = |s - t| := by
  rcases (dist_nonneg (x := p) (y := q)).eq_or_lt with h | h
  · refine ⟨fun _ => p, rfl, dist_eq_zero.1 h.symm, fun s hs t ht => ?_⟩
    rw [← h] at hs ht
    simp [le_antisymm hs.2 hs.1, le_antisymm ht.2 ht.1]
  · refine ⟨fun s => c (s / dist p q), by simp [hc.zero], by simp [h.ne', hc.one],
      fun s hs t ht => ?_⟩
    rw [hc.dist_eq _ ⟨div_nonneg hs.1 h.le, (div_le_one h).2 hs.2⟩ _
      ⟨div_nonneg ht.1 h.le, (div_le_one h).2 ht.2⟩, ← sub_div, abs_div, abs_of_pos h,
      div_mul_cancel₀ _ h.ne']

/-- Hyperbolic space has segments. -/
theorem exists_segment_upperHalfSpace (p q : UpperHalfSpace) :
    ∃ γ : ℝ → UpperHalfSpace, γ 0 = p ∧ γ (dist p q) = q ∧
      ∀ s ∈ Icc 0 (dist p q), ∀ t ∈ Icc 0 (dist p q), dist (γ s) (γ t) = |s - t| :=
  exists_segment_of_isSegment (exists_below_segment p q).choose_spec.1

/-- One layer of the whole space. -/
theorem isDoubling_univ (b₀ : Bool) : IsDoubling univ ∅ {b₀} fun Y (_ : Bool) => Y where
  dist_eq _ _ _ _ _ _ := rfl
  eq_iff _ _ _ _ b hb b' hb' := by simp [mem_singleton_iff.1 hb, mem_singleton_iff.1 hb']
  surj c := ⟨c, trivial, b₀, rfl, rfl⟩
  segment := exists_segment_upperHalfSpace

/-- **The double of a half-space** is hyperbolic space. -/
theorem exists_isDoubling_halfSpace {n : Fin 4 → ℝ} (hn : minkowskiPairing n n = -1) :
    ∃ F : UpperHalfSpace → Bool → UpperHalfSpace,
      IsDoubling {Y | 0 ≤ minkowskiPairing (sheetVector Y) n}
        {Y | minkowskiPairing (sheetVector Y) n = 0} univ F := by
  set L : (Fin 4 → ℝ) → Fin 4 → ℝ := fun y => y + (2 * minkowskiPairing y n) • n with hL
  have hLp : ∀ x y, minkowskiPairing (L x) (L y) = minkowskiPairing x y := fun x y => by
    simp only [hL, _root_.UpperHalfSpace.minkowskiPairing_add_left,
      _root_.UpperHalfSpace.minkowskiPairing_add_right,
      _root_.UpperHalfSpace.minkowskiPairing_smul_left,
      _root_.UpperHalfSpace.minkowskiPairing_smul_right, hn,
      _root_.UpperHalfSpace.minkowskiPairing_comm n y]
    ring
  have h0 : ∀ X : UpperHalfSpace, 0 < L (sheetVector X) 0 := fun X => by
    have hx := sheetVector_self X
    refine (_root_.UpperHalfSpace.TruncatedTetrahedron.minkowskiPairing_pos_iff
      (hx.symm ▸ one_pos) (by rw [hLp, hx]; exact one_pos) (sheetVector_zero_pos X)).1 ?_
    simp only [hL, _root_.UpperHalfSpace.minkowskiPairing_add_right,
      _root_.UpperHalfSpace.minkowskiPairing_smul_right, hx]
    nlinarith [sq_nonneg (minkowskiPairing (sheetVector X) n)]
  obtain ⟨R, hR, hRv⟩ := exists_isometry_sheetVector_eq L hLp h0
  have hRn : ∀ Y, minkowskiPairing (sheetVector (R Y)) n = -minkowskiPairing (sheetVector Y) n :=
    fun Y => by
      rw [hRv]
      simp only [hL, _root_.UpperHalfSpace.minkowskiPairing_add_left,
        _root_.UpperHalfSpace.minkowskiPairing_smul_left, hn]
      ring
  have hRR : ∀ Y, R (R Y) = Y := fun Y => sheetVector_injective <| by
    rw [hRv (R Y)]
    show sheetVector (R Y) + _ = _
    rw [hRn, hRv]
    show sheetVector Y + _ + _ = _
    module
  refine ⟨fun Y b => if b then Y else R Y, fun b _ Y _ Y' _ => ?_, ?_, fun c => ?_,
    exists_segment_upperHalfSpace⟩
  · cases b <;> simp [hR.dist_eq]
  · intro Y hY Y' hY' b _ b' _
    have hfix : ∀ Z, minkowskiPairing (sheetVector Z) n = 0 → R Z = Z := fun Z hZ =>
      sheetVector_injective (by rw [hRv]; simp [hL, hZ])
    have hmixed : ∀ Z ∈ {Y | 0 ≤ minkowskiPairing (sheetVector Y) n},
        ∀ Z' ∈ {Y | 0 ≤ minkowskiPairing (sheetVector Y) n}, Z = R Z' ↔
          Z = Z' ∧ minkowskiPairing (sheetVector Z) n = 0 := by
      intro Z hZ Z' hZ'
      rw [mem_ofPred_eq] at hZ hZ'
      refine ⟨fun h => ?_, fun h => ?_⟩
      · subst h
        rw [hRn] at hZ ⊢
        have h0 : minkowskiPairing (sheetVector Z') n = 0 := by linarith
        exact ⟨hfix _ h0, by rw [h0, neg_zero]⟩
      · obtain ⟨rfl, h0⟩ := h
        exact (hfix _ h0).symm
    cases b <;> cases b' <;> simp only [Bool.false_eq_true, ↓reduceIte, reduceCtorEq, false_or,
      true_or, and_true, mem_ofPred_eq]
    · exact hR.injective.eq_iff
    · rw [eq_comm, hmixed Y' hY' Y hY]
      exact ⟨fun h => ⟨h.1.symm, h.1 ▸ h.2⟩, fun h => ⟨h.1.symm, h.1 ▸ h.2⟩⟩
    · exact hmixed Y hY Y' hY'
  · rcases le_total 0 (minkowskiPairing (sheetVector c) n) with h | h
    · exact ⟨c, h, true, trivial, rfl⟩
    · refine ⟨R c, ?_, false, trivial, by simpa using hRR c⟩
      rw [mem_ofPred_eq, hRn]
      linarith

/-- The hyperboloid coordinates as a vector. -/
theorem sheetVector_eq_coord (Y : UpperHalfSpace) :
    sheetVector Y = ![coordA Y, (coordU Y).re, (coordU Y).im, coordB Y] := by
  obtain ⟨p, rfl⟩ := toCoord.surjective Y
  rw [sheetVector, MeasurableEquiv.symm_apply_apply]
  funext i
  fin_cases i <;>
    simp [toMinkowski, coordA, coordB, coordU, Complex.normSq_apply,
      _root_.UpperHalfSpace.toCoord_z, _root_.UpperHalfSpace.toCoord_t] <;> ring_nf

/-- **Coordinates adapted to a wedge**: a motion that takes the two planes through a line to two
planes through the vertical line. -/
theorem exists_isometry_wedge {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < π) {X : UpperHalfSpace}
    {n m : Fin 4 → ℝ} (hn : minkowskiPairing n n = -1) (hm : minkowskiPairing m m = -1)
    (hnm : minkowskiPairing n m = cos θ) (hXn : minkowskiPairing (sheetVector X) n = 0)
    (hXm : minkowskiPairing (sheetVector X) m = 0) :
    ∃ G : UpperHalfSpace ≃ᵢ UpperHalfSpace,
      ∀ Y, (coordU (G Y)).im = minkowskiPairing (sheetVector Y) n ∧
        sin θ * (coordU (G Y)).re - cos θ * (coordU (G Y)).im =
          minkowskiPairing (sheetVector Y) m := by
  have hs : sin θ ≠ 0 := (sin_pos_of_pos_of_lt_pi hθ hθ').ne'
  set e₀ := sheetVector X
  have he₀ : minkowskiPairing e₀ e₀ = 1 := sheetVector_self X
  set e₁ : Fin 4 → ℝ := (-(sin θ)⁻¹) • (m + cos θ • n) with he₁
  set e₂ : Fin 4 → ℝ := (-1 : ℝ) • n with he₂
  let Φ : (Fin 4 → ℝ) →ₗ[ℝ] Fin 3 → ℝ :=
    { toFun := fun y => ![minkowskiPairing y e₀, minkowskiPairing y n, minkowskiPairing y m]
      map_add' := fun x y => by
        funext i
        fin_cases i <;> simp [_root_.UpperHalfSpace.minkowskiPairing_add_left]
      map_smul' := fun c y => by
        funext i
        fin_cases i <;> simp [_root_.UpperHalfSpace.minkowskiPairing_smul_left] }
  obtain ⟨f, hf, hf0⟩ := (Submodule.ne_bot_iff _).1
    (LinearMap.ker_ne_bot_of_finrank_lt (f := Φ) (by simp))
  have hfΦ := LinearMap.mem_ker.1 hf
  have hf1 : minkowskiPairing f e₀ = 0 := by simpa [Φ] using congrFun hfΦ 0
  have hf2 : minkowskiPairing f n = 0 := by simpa [Φ] using congrFun hfΦ 1
  have hf3 : minkowskiPairing f m = 0 := by simpa [Φ] using congrFun hfΦ 2
  have hff := _root_.UpperHalfSpace.minkowskiPairing_self_neg hf0 (he₀.symm ▸ one_pos) hf1
  set c := √(-minkowskiPairing f f)
  have hc : 0 < c := sqrt_pos.2 (by linarith)
  have hc2 : c * c = -minkowskiPairing f f := mul_self_sqrt (by linarith)
  set e : Fin 4 → Fin 4 → ℝ := ![e₀, e₁, e₂, c⁻¹ • f] with he
  have hframe : ∀ i j, minkowskiPairing (e i) (e j) =
      if i = j then (if i = 0 then 1 else -1) else 0 := by
    intro i j
    have hnm' : minkowskiPairing m n = cos θ := by
      rw [_root_.UpperHalfSpace.minkowskiPairing_comm, hnm]
    have hnX : minkowskiPairing n e₀ = 0 := by
      rw [_root_.UpperHalfSpace.minkowskiPairing_comm, hXn]
    have hmX : minkowskiPairing m e₀ = 0 := by
      rw [_root_.UpperHalfSpace.minkowskiPairing_comm, hXm]
    have hfn : minkowskiPairing n f = 0 := by
      rw [_root_.UpperHalfSpace.minkowskiPairing_comm, hf2]
    have hfm : minkowskiPairing m f = 0 := by
      rw [_root_.UpperHalfSpace.minkowskiPairing_comm, hf3]
    have hfX : minkowskiPairing e₀ f = 0 := by
      rw [_root_.UpperHalfSpace.minkowskiPairing_comm, hf1]
    have hsc := sin_sq_add_cos_sq θ
    fin_cases i <;> fin_cases j <;>
      simp only [he, he₁, he₂, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val,
        Fin.reduceEq, ↓reduceIte, _root_.UpperHalfSpace.minkowskiPairing_add_left,
        _root_.UpperHalfSpace.minkowskiPairing_add_right,
        _root_.UpperHalfSpace.minkowskiPairing_smul_left,
        _root_.UpperHalfSpace.minkowskiPairing_smul_right, he₀, hn, hm, hnm, hnm', hXn, hXm, hnX,
        hmX, hfn, hfm, hfX, hf1, hf2, hf3] <;>
      (try field_simp) <;> linarith
  obtain ⟨ψ, hψp, hψ⟩ := _root_.UpperHalfSpace.exists_equiv_of_frame e hframe
    (by simpa [he] using sheetVector_zero_pos X)
  set E : UpperHalfSpace ≃ UpperHalfSpace :=
    toCoord.toEquiv.symm.trans (ψ.trans toCoord.toEquiv) with hE
  have hEv : ∀ Y, sheetVector (E Y) = ![minkowskiPairing (sheetVector Y) e₀,
      -minkowskiPairing (sheetVector Y) e₁, -minkowskiPairing (sheetVector Y) e₂,
      -minkowskiPairing (sheetVector Y) (c⁻¹ • f)] := fun Y => by
    have := hψ (toCoord.symm Y)
    simpa [sheetVector, hE, he] using this
  have hiso : Isometry E := Isometry.of_dist_eq fun Y Y' => by
    have h : cosh (dist (E Y) (E Y')) = cosh (dist Y Y') := by
      rw [cosh_dist_eq_pairing, cosh_dist_eq_pairing]
      simpa [sheetVector, hE] using hψp (toCoord.symm Y) (toCoord.symm Y')
    rw [← arcosh_cosh (dist_nonneg (x := E Y)), h, arcosh_cosh dist_nonneg]
  refine ⟨IsometryEquiv.mk E hiso, fun Y => ?_⟩
  have hv := hEv Y
  rw [sheetVector_eq_coord] at hv
  have h1 : (coordU (E Y)).re = _ := congrFun hv 1
  have h2 : (coordU (E Y)).im = _ := congrFun hv 2
  simp only [Matrix.cons_val, he₁, he₂, _root_.UpperHalfSpace.minkowskiPairing_smul_right,
    _root_.UpperHalfSpace.minkowskiPairing_add_right] at h1 h2
  show (coordU (E Y)).im = _ ∧ sin θ * (coordU (E Y)).re - cos θ * (coordU (E Y)).im = _
  rw [h1, h2]
  constructor
  · ring
  · field_simp
    ring

namespace ConeModel

/-- The argument of the ratio of two points in polar coordinates. -/
theorem abs_arg_mul_conj_polar {r r' s s' : ℝ} (hr : 0 < r) (hr' : 0 < r') (h : |s - s'| ≤ π) :
    |Complex.arg ((r : ℂ) * Complex.exp (s * Complex.I) *
      conj ((r' : ℂ) * Complex.exp (s' * Complex.I)))| = |s - s'| := by
  wlog hle : s' ≤ s generalizing r r' s s'
  · rw [abs_arg_mul_conj_comm, this hr' hr (abs_sub_comm s s' ▸ h) (le_of_not_ge hle),
      abs_sub_comm]
  have he : (r : ℂ) * Complex.exp (s * Complex.I) *
      conj ((r' : ℂ) * Complex.exp (s' * Complex.I)) = ((r * r' : ℝ) : ℂ) *
        (Complex.cos ((s - s' : ℝ) : ℂ) + Complex.sin ((s - s' : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_mul_I, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul,
      Complex.conj_ofReal, Complex.conj_I]
    push_cast
    rw [sub_mul, Complex.exp_sub, mul_neg, Complex.exp_neg]
    field_simp
  rw [abs_of_nonneg (sub_nonneg.2 hle)] at h ⊢
  rw [he, Complex.arg_mul_cos_add_sin_mul_I (mul_pos hr hr') ⟨by linarith [pi_pos], h⟩,
    abs_of_nonneg (sub_nonneg.2 hle)]

/-- The linear conditions of a sector. -/
theorem sector_iff {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < π) (z : ℂ) :
    (0 ≤ z.im ∧ 0 ≤ sin θ * z.re - cos θ * z.im) ↔
      0 ≤ Complex.arg z ∧ Complex.arg z ≤ θ := by
  have e : sin θ * z.re - cos θ * z.im = ‖z‖ * sin (θ - Complex.arg z) := by
    rw [← Complex.norm_mul_cos_arg z, ← Complex.norm_mul_sin_arg z, sin_sub]
    ring
  rw [e, Complex.arg_nonneg_iff]
  refine and_congr_right fun him => ?_
  rcases eq_or_ne z 0 with rfl | hz
  · simp [hθ.le]
  rw [mul_nonneg_iff_of_pos_left (norm_pos_iff.2 hz)]
  have h1 := Complex.arg_le_pi z
  have h2 : 0 ≤ Complex.arg z := Complex.arg_nonneg_iff.2 him
  refine ⟨fun h => ?_, fun h => sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)⟩
  by_contra hlt
  have := sin_neg_of_neg_of_neg_pi_lt (x := θ - Complex.arg z) (by linarith) (by linarith)
  linarith

/-- A point of a sector is on its boundary when one of the two linear conditions is an equality. -/
theorem sector_boundary_iff {θ : ℝ} (hθ' : θ < π) {z : ℂ}
    (h : 0 ≤ Complex.arg z ∧ Complex.arg z ≤ θ) :
    (z.im = 0 ∨ sin θ * z.re - cos θ * z.im = 0) ↔
      z = 0 ∨ Complex.arg z = 0 ∨ Complex.arg z = θ := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  have e : sin θ * z.re - cos θ * z.im = ‖z‖ * sin (θ - Complex.arg z) := by
    rw [← Complex.norm_mul_cos_arg z, ← Complex.norm_mul_sin_arg z, sin_sub]
    ring
  have hn := (norm_pos_iff.2 hz).ne'
  rw [e, ← Complex.norm_mul_sin_arg z, mul_eq_zero, mul_eq_zero]
  simp only [hn, hz, false_or]
  rw [sin_eq_zero_iff_of_lt_of_lt (by linarith [pi_pos]) (by linarith [h.2]),
    sin_eq_zero_iff_of_lt_of_lt (by linarith [pi_pos]) (by linarith), sub_eq_zero, eq_comm (a := θ)]

end ConeModel

namespace ConeSpace

open ConeModel

/-- The point of the cone of angle `2 θ` of the point with coordinates `(B, z)` in a layer of the
sector. -/
def bend (θ : ℝ) (b : Bool) (B : ℝ) (z : ℂ) : ConeSpace (2 * θ) :=
  ofCoords _ ((arsinh ‖z‖ : ℂ) *
    Complex.exp (((if b then π / θ * Complex.arg z else -(π / θ * Complex.arg z) : ℝ) : ℂ) *
      Complex.I), arsinh (B / √(1 + ‖z‖ ^ 2)))

variable {θ : ℝ}

/-- The distance from the axis of a bent point. -/
theorem norm_bend (b : Bool) (B : ℝ) (z : ℂ) : ‖(bend θ b B z).coords.1‖ = arsinh ‖z‖ := by
  rw [bend, coords_ofCoords, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    norm_eq_abs, abs_of_nonneg (arsinh_nonneg_iff.2 (norm_nonneg z))]

/-- The layers are isometric to the sector. -/
theorem cosh_dist_bend [Fact (0 < 2 * θ)] (hθ : 0 < θ) (hθ' : θ < π) (b : Bool) {A B A' B' : ℝ}
    {z z' : ℂ} (hA : 0 < A) (h : A ^ 2 - B ^ 2 - ‖z‖ ^ 2 = 1) (hA' : 0 < A')
    (h' : A' ^ 2 - B' ^ 2 - ‖z'‖ ^ 2 = 1) (hz : 0 ≤ Complex.arg z ∧ Complex.arg z ≤ θ)
    (hz' : 0 ≤ Complex.arg z' ∧ Complex.arg z' ≤ θ) :
    cosh (dist (bend θ b B z) (bend θ b B' z')) = A * A' - B * B' - (z * conj z').re := by
  obtain ⟨eA, eB, eS⟩ := InfiniteCone.coord_ofCoord (0 : ℝ) hA (w := ‖z‖) h
  obtain ⟨eA', eB', eS'⟩ := InfiniteCone.coord_ofCoord (0 : ℝ) hA' (w := ‖z'‖) h'
  simp only [InfiniteCone.coordA, InfiniteCone.coordB, InfiniteCone.coordS, InfiniteCone.ofCoord,
    InfiniteCone.ofPolar, abs_norm] at eA eB eS eA' eB' eS'
  rw [dist_eq, cosh_rawDist, coshDist, cylCosh, norm_bend, norm_bend]
  have hre : (z * conj z').re = ‖z‖ * ‖z'‖ * cos (Complex.arg z - Complex.arg z') := by
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, cos_sub]
    linear_combination (-z'.re) * Complex.norm_mul_cos_arg z -
      (‖z‖ * cos (Complex.arg z)) * Complex.norm_mul_cos_arg z' -
      z'.im * Complex.norm_mul_sin_arg z -
      (‖z‖ * sin (Complex.arg z)) * Complex.norm_mul_sin_arg z'
  have hcos : sinh (arsinh ‖z‖) * sinh (arsinh ‖z'‖) *
      cos (angle (2 * θ) (bend θ b B z).coords.1 (bend θ b B' z').coords.1) =
        ‖z‖ * ‖z'‖ * cos (Complex.arg z - Complex.arg z') := by
    rw [sinh_arsinh, sinh_arsinh]
    rcases eq_or_ne z 0 with rfl | hz0
    · simp
    rcases eq_or_ne z' 0 with rfl | hz0'
    · simp
    congr 1
    have hd : |Complex.arg z - Complex.arg z'| ≤ θ := abs_le.2 ⟨by linarith, by linarith⟩
    have hk : 0 < π / θ := div_pos pi_pos hθ
    have hsd : ∀ x : ℝ, |(if b then π / θ * Complex.arg z else -(π / θ * Complex.arg z)) -
        (if b then π / θ * x else -(π / θ * x))| = π / θ * |Complex.arg z - x| := fun x => by
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [← neg_sub', abs_neg, ← mul_sub, abs_mul, abs_of_pos hk]
      · simp only [↓reduceIte]
        rw [← mul_sub, abs_mul, abs_of_pos hk]
    have hle : |(if b then π / θ * Complex.arg z else -(π / θ * Complex.arg z)) -
        (if b then π / θ * Complex.arg z' else -(π / θ * Complex.arg z'))| ≤ π := by
      rw [hsd, div_mul_eq_mul_div, div_le_iff₀ hθ]
      exact mul_le_mul_of_nonneg_left hd pi_pos.le
    rw [angle, bend, bend, coords_ofCoords, coords_ofCoords, abs_arg_mul_conj_polar
      (arsinh_pos_iff.2 (norm_pos_iff.2 hz0)) (arsinh_pos_iff.2 (norm_pos_iff.2 hz0')) hle, hsd,
      show 2 * θ / (2 * π) * (π / θ * |Complex.arg z - Complex.arg z'|) =
        |Complex.arg z - Complex.arg z'| by field_simp,
      min_eq_left (hd.trans hθ'.le), cos_abs]
  rw [hcos, hre]
  simp only [bend, coords_ofCoords]
  generalize arsinh ‖z‖ = R, arsinh ‖z'‖ = R', arsinh (B / √(1 + ‖z‖ ^ 2)) = Z,
    arsinh (B' / √(1 + ‖z'‖ ^ 2)) = Z' at *
  rw [← eA, ← eA', ← eB, ← eB', cosh_sub]
  ring

/-- Every point of the cone is a bent point of the sector. -/
theorem exists_bend_eq (hθ : 0 < θ) (hθ' : θ < π) (c : ConeSpace (2 * θ)) :
    ∃ b A B z, (0 ≤ c.coords.1.im → b = true) ∧ 0 < A ∧ A ^ 2 - B ^ 2 - ‖z‖ ^ 2 = 1 ∧
      (0 ≤ Complex.arg z ∧ Complex.arg z ≤ θ) ∧ bend θ b B z = c := by
  obtain ⟨w, hw⟩ : ∃ w, w = c.coords.1 := ⟨_, rfl⟩
  obtain ⟨ζ, hζ⟩ : ∃ ζ, ζ = c.coords.2 := ⟨_, rfl⟩
  set s := Complex.arg w
  set φ := θ / π * |s| with hφ
  set z : ℂ := (sinh ‖w‖ : ℂ) * Complex.exp (φ * Complex.I) with hz
  have hφ0 : 0 ≤ φ := by positivity
  have hφ1 : φ ≤ θ := by
    rw [hφ, div_mul_eq_mul_div, div_le_iff₀ pi_pos]
    exact mul_le_mul_of_nonneg_left (Complex.abs_arg_le_pi w) hθ.le
  have hzn : ‖z‖ = sinh ‖w‖ := by
    rw [hz, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, norm_eq_abs,
      abs_of_nonneg (sinh_nonneg_iff.2 (norm_nonneg _))]
  have hzarg : Complex.arg z = if w = 0 then 0 else φ := by
    split_ifs with h0
    · simp [hz, h0]
    · rw [hz, Complex.exp_mul_I]
      exact Complex.arg_mul_cos_add_sin_mul_I (sinh_pos_iff.2 (norm_pos_iff.2 h0))
        ⟨by linarith [pi_pos], by linarith⟩
  refine ⟨decide (0 ≤ w.im), cosh ‖w‖ * cosh ζ, cosh ‖w‖ * sinh ζ, z,
    fun h => by simpa [hw] using h, mul_pos (cosh_pos _) (cosh_pos _), ?_, ?_, ?_⟩
  · rw [hzn, mul_pow, mul_pow, sinh_sq, sinh_sq]
    ring
  · rw [hzarg]
    split_ifs
    exacts [⟨le_rfl, hθ.le⟩, ⟨hφ0, hφ1⟩]
  · have hζ' : arsinh (cosh ‖w‖ * sinh ζ / √(1 + sinh ‖w‖ ^ 2)) = ζ := by
      rw [← cosh_arsinh, arsinh_sinh, mul_div_cancel_left₀ _ (cosh_pos _).ne', arsinh_sinh]
    rw [bend, hzn, arsinh_sinh, hζ', hzarg]
    refine congrArg (ofCoords (2 * θ)) (Prod.ext ?_ hζ)
    show _ = c.coords.1
    rw [← hw]
    conv_rhs => rw [← Complex.norm_mul_exp_arg_mul_I w]
    rcases eq_or_ne w 0 with h0 | h0
    · simp [h0]
    rw [if_neg h0, hφ]
    by_cases hs : 0 ≤ w.im
    · rw [if_pos (by simpa using hs), abs_of_nonneg (Complex.arg_nonneg_iff.2 hs)]
      field_simp
    · rw [if_neg (by simpa using hs), abs_of_neg (Complex.arg_neg_iff.2 (not_le.1 hs))]
      field_simp

/-- When two bent points agree. -/
theorem bend_eq_bend_iff [Fact (0 < 2 * θ)] (hθ : 0 < θ) (hθ' : θ < π) {b b' : Bool}
    {A B A' B' : ℝ}
    {z z' : ℂ} (hA : 0 < A) (h : A ^ 2 - B ^ 2 - ‖z‖ ^ 2 = 1) (hA' : 0 < A')
    (h' : A' ^ 2 - B' ^ 2 - ‖z'‖ ^ 2 = 1) (hz : 0 ≤ Complex.arg z ∧ Complex.arg z ≤ θ)
    (hz' : 0 ≤ Complex.arg z' ∧ Complex.arg z' ≤ θ) :
    bend θ b B z = bend θ b' B' z' ↔
      B = B' ∧ z = z' ∧ (b = b' ∨ z = 0 ∨ Complex.arg z = 0 ∨ Complex.arg z = θ) := by
  constructor
  · intro he
    have hn : ‖z‖ = ‖z'‖ := by
      have := congrArg (fun p => ‖(coords p).1‖) he
      simp only [norm_bend] at this
      exact arsinh_injective this
    have hB : B = B' := by
      have := congrArg (fun p => (coords p).2) he
      simp only [bend, coords_ofCoords, hn, arsinh_inj] at this
      have hpos : 0 < √(1 + ‖z'‖ ^ 2) := sqrt_pos.2 (by positivity)
      rwa [div_left_inj' hpos.ne'] at this
    rcases eq_or_ne z 0 with rfl | hz0
    · rw [norm_zero, eq_comm, norm_eq_zero] at hn
      exact ⟨hB, hn.symm, Or.inr (Or.inl rfl)⟩
    have hz0' : z' ≠ 0 := fun e => hz0 (norm_eq_zero.1 (by rw [hn, e, norm_zero]))
    by_cases hb : b = b'
    · subst hb
      have hc := cosh_dist_bend hθ hθ' b hA h hA' h' hz hz'
      rw [he, dist_self, cosh_zero] at hc
      have hAA : A = A' := by
        subst hB
        rw [hn] at h
        exact (pow_left_inj₀ hA.le hA'.le two_ne_zero).1 (by linarith)
      refine ⟨hB, ?_, Or.inl rfl⟩
      subst hB hAA
      have hre : (z * conj z').re = ‖z‖ ^ 2 := by linarith [sq A, sq B]
      rw [← sub_eq_zero, ← Complex.normSq_eq_zero]
      simp only [Complex.normSq_apply, Complex.mul_re, Complex.conj_re, Complex.conj_im,
        Complex.sub_re, Complex.sub_im, Complex.sq_norm] at hre ⊢
      have hn2 : Complex.normSq z = Complex.normSq z' := by
        rw [← Complex.sq_norm, ← Complex.sq_norm, hn]
      simp only [Complex.normSq_apply] at hn2
      linarith
    · set p := π / θ * Complex.arg z
      set p' := π / θ * Complex.arg z'
      have hk : 0 < π / θ := div_pos pi_pos hθ
      have hp : 0 ≤ p ∧ p ≤ π := ⟨mul_nonneg hk.le hz.1, by
        show π / θ * Complex.arg z ≤ π
        rw [div_mul_eq_mul_div, div_le_iff₀ hθ]
        exact mul_le_mul_of_nonneg_left hz.2 pi_pos.le⟩
      have hp' : 0 ≤ p' ∧ p' ≤ π := ⟨mul_nonneg hk.le hz'.1, by
        show π / θ * Complex.arg z' ≤ π
        rw [div_mul_eq_mul_div, div_le_iff₀ hθ]
        exact mul_le_mul_of_nonneg_left hz'.2 pi_pos.le⟩
      have hw := congrArg (fun q => (coords q).1) he
      simp only [bend, coords_ofCoords, hn] at hw
      have hexp := mul_left_cancel₀
        (Complex.ofReal_ne_zero.2 (arsinh_pos_iff.2 (norm_pos_iff.2 hz0')).ne') hw
      have hcos := congrArg Complex.re hexp
      have hsin := congrArg Complex.im hexp
      simp only [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] at hcos hsin
      have hpp : p = p' := by
        refine injOn_cos hp hp' ?_
        cases b <;> cases b' <;> simp [p, p'] at hb hcos ⊢ <;> assumption
      have hs0 : sin p = 0 := by
        cases b <;> cases b' <;> simp [← hpp, p'] at hb hsin <;> linarith
      have harg : Complex.arg z = Complex.arg z' := mul_left_cancel₀ hk.ne' hpp
      refine ⟨hB, ?_, Or.inr (Or.inr ?_)⟩
      · rw [← Complex.norm_mul_exp_arg_mul_I z, ← Complex.norm_mul_exp_arg_mul_I z', hn, harg]
      · rcases hp.2.eq_or_lt with hpi | hpi
        · right
          exact mul_left_cancel₀ hk.ne' (hpi.trans (by field_simp))
        · left
          have := (sin_eq_zero_iff_of_lt_of_lt (by linarith [pi_pos]) hpi).1 hs0
          exact (mul_eq_zero.1 this).resolve_left hk.ne'
  · rintro ⟨rfl, rfl, hc⟩
    cases b <;> cases b' <;> try rfl
    all_goals
      rcases hc with hc | rfl | hc | hc
      · cases hc
      · simp [bend]
      · simp [bend, hc]
      · simp only [bend, hc, ↓reduceIte, Bool.false_eq_true,
          show π / θ * θ = π by field_simp]
        push_cast
        rw [neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I]
        norm_num

/-- The cone of angle at most `2π` has segments. -/
theorem exists_segment [Fact (0 < 2 * θ)] (hθ : 0 < θ) (hθ' : θ < π) (p q : ConeSpace (2 * θ)) :
    ∃ γ : ℝ → ConeSpace (2 * θ), γ 0 = p ∧ γ (dist p q) = q ∧
      ∀ s ∈ Icc 0 (dist p q), ∀ t ∈ Icc 0 (dist p q), dist (γ s) (γ t) = |s - t| := by
  set rot : ℂ → ConeSpace (2 * θ) → ConeSpace (2 * θ) :=
    fun u c => ofCoords _ (u * c.coords.1, c.coords.2) with hrot
  have hiso : ∀ u : ℂ, ‖u‖ = 1 → ∀ c c', dist (rot u c) (rot u c') = dist c c' := by
    intro u hu c c'
    have huu : u * conj u = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]; simp
    simp only [hrot, dist_eq, rawDist, coshDist, angle, coords_ofCoords, norm_mul, hu, one_mul,
      map_mul]
    rw [show u * c.coords.1 * (conj u * conj c'.coords.1) =
      u * conj u * (c.coords.1 * conj c'.coords.1) by ring, huu, one_mul]
  obtain ⟨u, hu, hp, hq⟩ : ∃ u : ℂ, ‖u‖ = 1 ∧ 0 ≤ (u * p.coords.1).im ∧
      0 ≤ (u * q.coords.1).im := by
    have key : ∀ w w' : ℂ, w' ≠ 0 → 0 ≤ (w * conj w').im →
        ∃ u : ℂ, ‖u‖ = 1 ∧ 0 ≤ (u * w).im ∧ 0 ≤ (u * w').im := fun w w' hw' him => by
      have hn : 0 < ‖w'‖ := norm_pos_iff.2 hw'
      refine ⟨((‖w'‖⁻¹ : ℝ) : ℂ) * conj w', ?_, ?_, ?_⟩
      · rw [norm_mul, Complex.norm_real, Complex.norm_conj, norm_eq_abs,
          abs_of_pos (inv_pos.2 hn), inv_mul_cancel₀ hn.ne']
      · rw [mul_assoc, Complex.im_ofReal_mul, mul_comm (conj w')]
        positivity
      · rw [mul_assoc, Complex.im_ofReal_mul, mul_comm (conj w'), Complex.mul_conj,
          Complex.ofReal_im, mul_zero]
    rcases le_total 0 (p.coords.1 * conj q.coords.1).im with h | h
    · by_cases hq0 : q.coords.1 = 0
      · by_cases hp0 : p.coords.1 = 0
        · exact ⟨1, norm_one, by simp [hp0], by simp [hq0]⟩
        · obtain ⟨u, hu, h1, h2⟩ := key _ p.coords.1 hp0 (by simp [hq0] : 0 ≤ (q.coords.1 * _).im)
          exact ⟨u, hu, h2, h1⟩
      · exact key _ _ hq0 h
    · by_cases hp0 : p.coords.1 = 0
      · by_cases hq0 : q.coords.1 = 0
        · exact ⟨1, norm_one, by simp [hp0], by simp [hq0]⟩
        · exact key _ q.coords.1 hq0 (by simp [hp0])
      · obtain ⟨u, hu, h1, h2⟩ := key q.coords.1 p.coords.1 hp0 (by
          simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im] at h ⊢
          linarith)
        exact ⟨u, hu, h2, h1⟩
  obtain ⟨b₁, A, B, z, hb₁, hA, h, hz, ep⟩ := exists_bend_eq hθ hθ' (rot u p)
  obtain ⟨b₂, A', B', z', hb₂, hA', h', hz', eq'⟩ := exists_bend_eq hθ hθ' (rot u q)
  obtain rfl := hb₁ hp
  obtain rfl := hb₂ hq
  have hd : cosh (dist p q) = A * A' - B * B' - (z * conj z').re := by
    rw [← hiso u hu, ← ep, ← eq', cosh_dist_bend hθ hθ' true hA h hA' h' hz hz']
  rcases (dist_nonneg (x := p) (y := q)).eq_or_lt with h0 | hT
  · refine exists_segment_of_isSegment (c := fun _ => p)
      ⟨rfl, dist_eq_zero.1 h0.symm, fun s _ t _ => by rw [dist_self, ← h0, mul_zero]⟩
  set T := dist p q with hTdef
  have hu0 : u ≠ 0 := fun e => by simp [e] at hu
  set P : ℝ → ConeSpace (2 * θ) := fun t => bend θ true (HypConvex.interp T B B' t)
    (HypConvex.interp T z z' t) with hP
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, 0 < HypConvex.interp T A A' t ∧
      (HypConvex.interp T A A' t) ^ 2 - (HypConvex.interp T B B' t) ^ 2 -
        ‖HypConvex.interp T z z' t‖ ^ 2 = 1 ∧
      0 ≤ Complex.arg (HypConvex.interp T z z' t) ∧
        Complex.arg (HypConvex.interp T z z' t) ≤ θ := fun t ht => by
    have h1 := HypConvex.weight_nonneg hT.le ht
    have h2 := HypConvex.weight_nonneg hT.le (t := 1 - t)
      ⟨sub_nonneg.2 ht.2, sub_le_self _ ht.1⟩
    have hw := HypConvex.weight_inner hT t t
    rw [sub_self, zero_mul, cosh_zero] at hw
    refine ⟨?_, ?_, (sector_iff hθ hθ' _).1 ?_⟩
    · simp only [HypConvex.interp, smul_eq_mul]
      rcases h1.eq_or_lt with e | e
      · rcases h2.eq_or_lt with e' | e'
        · rw [← e, ← e'] at hw; norm_num at hw
        · nlinarith
      · nlinarith
    · simp only [HypConvex.interp, smul_eq_mul, Complex.sq_norm, Complex.normSq_apply,
        Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, Complex.mul_re,
        Complex.conj_re, Complex.conj_im] at h h' hd ⊢
      linear_combination (HypConvex.weight T t ^ 2) * h + (HypConvex.weight T (1 - t) ^ 2) * h' -
        (2 * HypConvex.weight T t * HypConvex.weight T (1 - t)) * hd + hw
    · obtain ⟨s1, s2⟩ := (sector_iff hθ hθ' z).2 hz
      obtain ⟨s1', s2'⟩ := (sector_iff hθ hθ' z').2 hz'
      simp only [HypConvex.interp, Complex.add_re, Complex.add_im, Complex.smul_re,
        Complex.smul_im, smul_eq_mul]
      constructor <;> nlinarith
  refine exists_segment_of_isSegment (c := fun t => rot u⁻¹ (P t))
    (HypConvex.isSegment_of_interp hT ?_ ?_ fun s hs t ht => ?_)
  · simp only [hP, HypConvex.interp_zero hT, ep]
    simp [hrot, ← mul_assoc, inv_mul_cancel₀ hu0]
  · simp only [hP, HypConvex.interp_one hT, eq']
    simp [hrot, ← mul_assoc, inv_mul_cancel₀ hu0]
  · obtain ⟨a1, a2, a3⟩ := hmem s hs
    obtain ⟨c1, c2, c3⟩ := hmem t ht
    rw [hiso _ (by rw [norm_inv, hu, inv_one]), cosh_dist_bend hθ hθ' true a1 a2 c1 c2 a3 c3,
      ← HypConvex.weight_inner hT s t]
    simp only [HypConvex.interp, smul_eq_mul, Complex.sq_norm, Complex.normSq_apply,
      Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, Complex.mul_re,
      Complex.conj_re, Complex.conj_im] at h h' hd ⊢
    linear_combination (HypConvex.weight T s * HypConvex.weight T t) * h +
      (HypConvex.weight T (1 - s) * HypConvex.weight T (1 - t)) * h' -
      (HypConvex.weight T s * HypConvex.weight T (1 - t) +
        HypConvex.weight T (1 - s) * HypConvex.weight T t) * hd

end ConeSpace

open ConeSpace in
/-- **The double of a wedge** is a cone; its axis is the line of the wedge. -/
theorem exists_isDoubling_wedge {θ : ℝ} [Fact (0 < 2 * θ)] (hθ : 0 < θ) (hθ' : θ < π)
    {X : UpperHalfSpace} {n m : Fin 4 → ℝ} (hn : minkowskiPairing n n = -1)
    (hm : minkowskiPairing m m = -1) (hnm : minkowskiPairing n m = cos θ)
    (hXn : minkowskiPairing (sheetVector X) n = 0)
    (hXm : minkowskiPairing (sheetVector X) m = 0) :
    ∃ F : UpperHalfSpace → Bool → ConeSpace (2 * θ),
      IsDoubling {Y | 0 ≤ minkowskiPairing (sheetVector Y) n ∧
          0 ≤ minkowskiPairing (sheetVector Y) m}
        {Y | minkowskiPairing (sheetVector Y) n = 0 ∨ minkowskiPairing (sheetVector Y) m = 0}
        univ F ∧
      ∀ Y b, (F Y b).coords.1 = 0 ↔
        minkowskiPairing (sheetVector Y) n = 0 ∧ minkowskiPairing (sheetVector Y) m = 0 := by
  obtain ⟨G, hG⟩ := exists_isometry_wedge hθ hθ' hn hm hnm hXn hXm
  have hA : ∀ Y, 0 < coordA (G Y) := fun Y => by
    have := congrFun (sheetVector_eq_coord (G Y)) 0
    simp only [Matrix.cons_val_zero] at this
    exact this ▸ sheetVector_zero_pos _
  have hq : ∀ Y, coordA (G Y) ^ 2 - coordB (G Y) ^ 2 - ‖coordU (G Y)‖ ^ 2 = 1 := fun Y => by
    rw [Complex.sq_norm]; exact coord_sq _
  have hside : ∀ Y ∈ {Y | 0 ≤ minkowskiPairing (sheetVector Y) n ∧
      0 ≤ minkowskiPairing (sheetVector Y) m},
      0 ≤ Complex.arg (coordU (G Y)) ∧ Complex.arg (coordU (G Y)) ≤ θ := fun Y hY =>
    (ConeModel.sector_iff hθ hθ' _).1 ⟨(hG Y).1.symm ▸ hY.1, (hG Y).2.symm ▸ hY.2⟩
  refine ⟨fun Y b => bend θ b (coordB (G Y)) (coordU (G Y)), ⟨fun b _ Y hY Y' hY' => ?_, ?_, ?_,
    exists_segment hθ hθ'⟩, fun Y b => ?_⟩
  · have h := cosh_dist_bend hθ hθ' b (hA Y) (hq Y) (hA Y') (hq Y') (hside Y hY) (hside Y' hY')
    rw [← cosh_dist_coord, G.dist_eq] at h
    rw [← arcosh_cosh dist_nonneg, h, arcosh_cosh dist_nonneg]
  · intro Y hY Y' hY' b _ b' _
    rw [bend_eq_bend_iff hθ hθ' (hA Y) (hq Y) (hA Y') (hq Y') (hside Y hY) (hside Y' hY'),
      ← ConeModel.sector_boundary_iff hθ' (hside Y hY), (hG Y).2, (hG Y).1, mem_ofPred_eq,
      ← and_assoc]
    refine and_congr_left' ⟨fun ⟨e1, e2⟩ => ?_, fun e => by rw [e]; exact ⟨rfl, rfl⟩⟩
    have eA : coordA (G Y) = coordA (G Y') := by
      have h1 := hq Y
      rw [e1, e2] at h1
      exact (pow_left_inj₀ (hA Y).le (hA Y').le two_ne_zero).1 (by linarith [hq Y'])
    exact G.injective (by rw [← ofCoord_coord (G Y), ← ofCoord_coord (G Y'), eA, e1, e2])
  · intro c
    obtain ⟨b, A, B, z, -, hA', h, hz, hc⟩ := exists_bend_eq hθ hθ' c
    have hlt : 0 < A - B := by nlinarith [sq_nonneg ‖z‖]
    obtain ⟨eA, eB, eU⟩ := coord_ofCoord (u := z) hlt (by rw [← Complex.sq_norm]; exact h)
    refine ⟨G.symm (UpperHalfSpace.ofCoord A B z), ?_, b, trivial, by
      rw [G.apply_symm_apply, eB, eU, hc]⟩
    have h2 := (ConeModel.sector_iff hθ hθ' z).2 hz
    have h3 := hG (G.symm (UpperHalfSpace.ofCoord A B z))
    rw [G.apply_symm_apply, eU] at h3
    rw [mem_ofPred_eq, ← h3.1, ← h3.2]
    exact h2
  · rw [← norm_eq_zero, norm_bend, arsinh_eq_zero_iff, norm_eq_zero, ← (hG Y).2, ← (hG Y).1,
      Complex.ext_iff]
    have hs : sin θ ≠ 0 := (sin_pos_of_pos_of_lt_pi hθ hθ').ne'
    constructor
    · rintro ⟨h1, h2⟩
      simp [h1, h2] at *
    · rintro ⟨h1, h2⟩
      rw [h1, mul_zero, sub_zero, mul_eq_zero] at h2
      exact ⟨by simpa using h2.resolve_left hs, by simpa using h1⟩

end Hyperbolic
