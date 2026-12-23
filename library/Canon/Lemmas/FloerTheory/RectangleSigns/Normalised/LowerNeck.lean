/-
The unit of the lower neck depends on the first end alone.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.NormalForm.GlueSystem
import Canon.Lemmas.FloerTheory.RectangleSigns.Normalised.DoubleNeck
import Canon.Lemmas.FloerTheory.RectangleSigns.Normalised.TurnVariation
import Canon.Lemmas.FloerTheory.RectangleSigns.Rotation.TriangleSign
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.DoubleModelSign

/-!
# The unit of the lower neck

The lower neck of a rectangle is read after one turn, where the second triangle is rotated twice,
so its unit is minus the sign of the turn times that of the two rotations.  Two turns carry a
rectangle to a rectangle whose sign is read at the neck from two rotated triangles, and the sign
of the turn varies with the first end by the half turn of a strip, as that of the rotations does
with either outer end.  So for a normalised system the unit does not change with the middle end of
the neck or with the last end of one parity: it depends on the first end alone (Ozsváth and Szabó,
*Holomorphic disks and topological invariants for closed three-manifolds*, §8.4.3, with signs).

## Main results

* `FloerTheory.RectangleSigns.turnSigns_mul_eq_rotatedSigns`: two turns and the rotated triangles.
* `FloerTheory.RectangleSigns.lowerNeckSign_eq`: the product at ends of the same parities.
* `FloerTheory.RectangleSigns.exists_lowerNeckUnit`: **one unit for the first end**.
-/

open Set Filter SingularInstanton FloerAnalysis FloerAnalysis.Orientation
open FarFloer.Signs (SignFunction IsTriangleSignSystem IsTrianglePotential IsTriangleFraming
  IsNormalised endParity flipField flipOut flipBack isGeneric_neg rotateSign)
open scoped Real

noncomputable section

namespace FloerTheory.RectangleSigns

variable {d : ℕ} {s : (Fin d → ℝ) → (Fin d → ℝ) → SignFunction d}
  {t : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ) → SignFunction d}
  {sgn : (Fin 4 → Fin d → ℝ) → ∀ H : ℝ, ∀ hH : 1 / 5 ≤ H,
    (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → RectangleBorder d hH → ℤ}
  (hsys : ∀ φ, IsGenericEnds φ → IsRectangleSignSystem φ (sgn φ))
  (hneck : ∀ (a b m c e : Fin d → ℝ), IsGeneric a → IsGeneric b → IsGeneric m → IsGeneric c →
    IsGeneric e → IsNeckSign a b m c e (t a b m) (t m c e)
      (fun T => sgn ![a, b, c, e] (2 * (T : ℝ)) (neckHeight_le T)) fun _ => 1)
  (ht : IsTriangleSignSystem s t)
include hsys

/-- **Some potential of the ends** at every height of at least a fifth. -/
theorem exists_rectanglePotential_framing {φ : Fin 4 → Fin d → ℝ} (hφ : IsGenericEnds φ) {H : ℝ}
    (hH : 1 / 5 ≤ H) :
    ∃ B, ∃ f : RectangleBorder d hH, IsRectanglePotential H φ B ∧
      IsRectangleFraming f (rectangleModelMap hH B) ∧
      (sgn φ H hH B f = 1 ∨ sgn φ H hH B f = -1) := by
  have e : (![φ 0, φ 1, φ 2, φ 3] : Fin 4 → Fin d → ℝ) = φ := by
    funext j
    fin_cases j <;> rfl
  obtain ⟨B, hB⟩ := exists_rectanglePotential (φ 0) (φ 1) (φ 2) (φ 3) hH
  rw [e] at hB
  obtain ⟨f, hf⟩ := exists_rectangleFraming hφ hH hB
  exact ⟨B, f, hB, hf, ((hsys φ hφ).model H hH).eq_one_or B f hB hf⟩

include hneck ht

/-- **Two turns and the rotated triangles**: the signs of the turns at the ends `a, b, c, e` and
at those turned three times, times those of the rotations at the ends of the turned neck, are
minus one to the product of the parities of the two triangles. -/
theorem turnSigns_mul_eq_rotatedSigns {a b c e m : Fin d → ℝ} (ha : IsGeneric a)
    (hb : IsGeneric b) (hc : IsGeneric c) (he : IsGeneric e) (hm : IsGeneric m)
    {I : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ) → ZMod 2}
    (hI : ∀ x y z, IsGeneric x → IsGeneric y → IsGeneric z → ∀ S f,
      IsTrianglePotential x y z S → IsTriangleFraming f S →
        ((f.m + f.n : ℕ) : ZMod 2) = I x y z) {η η₃ ρ₁ ρ₂ : ℤ}
    (hη : IsPotentialTurnSign ![a, b, c, e] (sgn ![a, b, c, e]) (sgn ![b, c, -e, -a]) η)
    (hη₃ : IsPotentialTurnSign ![-e, a, b, -c] (sgn ![-e, a, b, -c]) (sgn ![a, b, c, e]) η₃)
    (h₁ : IsRotatedTriangleSign t m (-e) (-a) ρ₁)
    (h₂ : IsRotatedTriangleSign t (-m) b (-c) ρ₂) :
    η * η₃ * (ρ₁ * ρ₂) = (-1) ^ ((I b c m).val * (I m (-e) (-a)).val) := by
  have hna := isGeneric_neg ha
  have hnc := isGeneric_neg hc
  have hne := isGeneric_neg he
  have hnm := isGeneric_neg hm
  have hφ₀ := isGenericEnds_vec ha hb hc he
  have hφ₁ := isGenericEnds_vec hb hc hne hna
  have hφ₃ := isGenericEnds_vec hne ha hb hnc
  have t₀ : turnedEnds ![-e, a, b, -c] = ![a, b, c, e] := by
    funext j
    fin_cases j <;> simp [turnedEnds]
  have t₁ : turnedEnds ![a, b, c, e] = ![b, c, -e, -a] := by
    funext j
    fin_cases j <;> simp [turnedEnds]
  obtain ⟨ξ, -, hξ⟩ := exists_doubleTurn_sign_eq_mul hφ₃ (hsys _ hφ₃)
    (sgn' := sgn ![b, c, -e, -a]) (by rw [t₀, t₁]; exact hsys _ hφ₁)
  have hξ' : ξ = η * η₃ := by
    obtain ⟨B, f, hB, hf, hu⟩ := exists_rectanglePotential_framing hsys hφ₃ (H := 1 / 5) le_rfl
    have e₁ := (hξ _ le_rfl B f hB hf).symm.trans
      (doubleTurn_sign_eq hη₃ (by rw [t₀]; exact hη) le_rfl
        (SignedRectangles.fifth_lt_dualHeight (by norm_num) le_rfl).le hB hf)
    rcases hu with u | u <;> rw [u] at e₁ <;> linarith
  subst hξ'
  obtain ⟨R₁, S₁, hS₁, k₁⟩ := FarFloer.Signs.exists_static_trianglePotential (-e) a m
  obtain ⟨R₂, S₂, hS₂, k₂⟩ := FarFloer.Signs.exists_static_trianglePotential m b (-c)
  have hD := isNeckSign_doubleTurned hb hc hm hne hna (ht.isModelSign b c m hb hc hm)
    (ht.isModelSign m (-e) (-a) hm hne hna) (hI b c m hb hc hm) (hI m (-e) (-a) hm hne hna)
    (fun T => (hsys _ hφ₁).model _ (neckHeight_le T)) (hneck b c m (-e) (-a) hb hc hm hne hna)
  simp only [neg_neg] at hD
  have hN := hneck (-e) a (-m) b (-c) hne ha hnm hb hnc
  obtain ⟨R₁', U, hU, j₁⟩ := FarFloer.Signs.exists_static_trianglePotential (-e) a (-m)
  obtain ⟨R₂', V, hV, j₂⟩ := FarFloer.Signs.exists_static_trianglePotential (-m) b (-c)
  have hB := isGluedPotential_gluedPotential hU hV (j₁.mono (le_max_left R₁' R₂'))
    (j₂.mono (le_max_right R₁' R₂'))
  obtain ⟨g, hg⟩ := FarFloer.Signs.exists_isTriangleFraming hne ha hnm hU
  obtain ⟨g', hg'⟩ := FarFloer.Signs.exists_isTriangleFraming hnm hb hnc hV
  obtain ⟨w, ℓ, hw, hℓ⟩ := hasWindows_triangleSpaces.exists_isSeenWithin hg.2.1
  obtain ⟨w', ℓ', hw', hℓ'⟩ := hasWindows_triangleSpaces.exists_isSeenWithin hg'.2.1
  replace hw := fun i => (hw i).mono (le_max_left w w')
  replace hw' := fun i => (hw' i).mono (le_max_right w w')
  obtain ⟨T, hd, hn, hP, hf⟩ := ((hD U V _ hU hV hB g g' hg hg' ℓ ℓ' _ hℓ hℓ' hw hw').and
    ((hN U V _ hU hV hB g g' hg hg' ℓ ℓ' _ hℓ hℓ' hw hw').and
      (eventually_isRectangleFraming_neck hne ha hnm hb hnc hU hV hB hg hg' hℓ hℓ' hw hw'))).exists
  have eU : rotateSign (t m (-e) (-a)) U g = ρ₁ * t (-e) a (-m) U g := by
    have h₁' : IsRotatedTriangleSign t (-(-m)) (-e) (-a) ρ₁ := by rwa [neg_neg]
    simpa using h₁'.rotateSign_eq ht.isModelSign hne ha hnm hU hg
  have eV : rotateSign (rotateSign (t b c m)) V g' = ρ₂ * t (-m) b (-c) V g' := by
    simpa using h₂ V g' hV hg'
  simp only [rotateSign] at eU eV
  simp only [neckValue, pieceValue] at hd hn
  rw [hξ _ (neckHeight_le T) _ _ hP hf, eU, eV] at hd
  linear_combination hd - η * η₃ * (ρ₁ * ρ₂) * hn

variable (hs : IsSignSystem s)
  (hfirst : ∀ (a' a b c e : Fin d → ℝ), IsGeneric a' → IsGeneric a → IsGeneric b → IsGeneric c →
    IsGeneric e → ∀ H (hH : 1 / 5 ≤ H), IsVertexSign (-1) hH ![a, b, c, e] ![a', b, c, e] a' a
      (s a' a) (sgn ![a, b, c, e] H hH) (sgn ![a', b, c, e] H hH)
      ((-1) ^ ((endParity a + endParity b + endParity c + endParity e) *
        (endParity a' + endParity a)).val))
  (hlast : ∀ (a b c e e' : Fin d → ℝ), IsGeneric a → IsGeneric b → IsGeneric c → IsGeneric e →
    IsGeneric e' → ∀ H (hH : 1 / 5 ≤ H), IsVertexSign 1 hH ![a, b, c, e] ![a, b, c, e'] e e'
      (s e e') (sgn ![a, b, c, e] H hH) (sgn ![a, b, c, e'] H hH) 1)
include hs hfirst hlast

omit hsys hneck ht hfirst hlast in
/-- The sign of the half turn between two ends. -/
theorem exists_flipSign_neg {a a' : Fin d → ℝ} (ha : IsGeneric a) (ha' : IsGeneric a') :
    ∃ c₀ : ℤ, (c₀ = 1 ∨ c₀ = -1) ∧ ∀ S g, IsPotential a' a S → IsModelFraming g S →
      s (-a) (-a') (flipField S) (g.transport (flipOut d) (flipBack d)) = c₀ * s a' a S g :=
  exists_flipSign ha' ha (hs.isModelSign a' a ha' ha)
    (hs.isModelSign _ _ (isGeneric_neg ha) (isGeneric_neg ha'))

omit hneck in
/-- The product of the signs of the turn and of the rotations keeps with the first end. -/
theorem lowerNeckSign_first {a a' b c e q : Fin d → ℝ} (ha : IsGeneric a) (ha' : IsGeneric a')
    (hb : IsGeneric b) (hc : IsGeneric c) (he : IsGeneric e) (hq : IsGeneric q)
    (hp : endParity a' = endParity a) {η η' ρ ρ' : ℤ}
    (hη : IsPotentialTurnSign ![a, b, c, e] (sgn ![a, b, c, e]) (sgn (turnedEnds ![a, b, c, e])) η)
    (hη' : IsPotentialTurnSign ![a', b, c, e] (sgn ![a', b, c, e])
      (sgn (turnedEnds ![a', b, c, e])) η')
    (hρ : IsRotatedTriangleSign t a q e ρ) (hρ' : IsRotatedTriangleSign t a' q e ρ') :
    η' * ρ' = η * ρ := by
  obtain ⟨c₀, -, hflip⟩ := exists_flipSign_neg hs ha ha'
  have e₁ := turnSign_mul_eq_pow hsys hfirst hlast ha' ha hb hc he hη hη' hflip
  rw [hp, CharTwo.add_self_eq_zero, mul_zero, ZMod.val_zero, pow_zero,
    ← hρ.first_mul_eq hρ' hs ht ha ha' hq he hp hflip] at e₁
  have key : η' * ρ' * (η * ρ) = 1 := by linear_combination e₁
  rcases Int.eq_one_or_neg_one_of_mul_eq_one' key with ⟨x, y⟩ | ⟨x, y⟩ <;> rw [x, y]

/-- The product of the signs of the turn and of the rotations keeps with the last end. -/
theorem lowerNeckSign_last {a b c e e' q : Fin d → ℝ} (ha : IsGeneric a) (hb : IsGeneric b)
    (hc : IsGeneric c) (he : IsGeneric e) (he' : IsGeneric e') (hq : IsGeneric q)
    (hp : endParity e' = endParity e) {η η' ρ ρ' : ℤ}
    (hη : IsPotentialTurnSign ![a, b, c, e] (sgn ![a, b, c, e]) (sgn (turnedEnds ![a, b, c, e])) η)
    (hη' : IsPotentialTurnSign ![a, b, c, e'] (sgn ![a, b, c, e'])
      (sgn (turnedEnds ![a, b, c, e'])) η')
    (hρ : IsRotatedTriangleSign t a q e ρ) (hρ' : IsRotatedTriangleSign t a q e' ρ') :
    η' * ρ' = η * ρ := by
  obtain ⟨I, hI⟩ := FarFloer.Signs.exists_triangleParity (d := d)
  have hM := ht.isModelSign
  have hne := isGeneric_neg he
  have hne' := isGeneric_neg he'
  have hna := isGeneric_neg ha
  have hnc := isGeneric_neg hc
  have g₀ := isGeneric_halfPi (d := d)
  have hpn : endParity (-e') = endParity (-e) := by
    have h := FarFloer.Signs.endParity_neg_add he he'
    rw [hp, CharTwo.add_self_eq_zero] at h
    exact (CharTwo.add_eq_zero.1 h).symm
  have t₀ : ∀ x : Fin d → ℝ, turnedEnds ![a, b, c, x] = ![b, c, -x, -a] := fun x => by
    funext j
    fin_cases j <;> simp [turnedEnds]
  have t₃ : ∀ x : Fin d → ℝ, turnedEnds ![-x, a, b, -c] = ![a, b, c, x] := fun x => by
    funext j
    fin_cases j <;> simp [turnedEnds]
  rw [t₀] at hη hη'
  have h₃ : ∀ x, IsGeneric x → ∃ η₃, (η₃ = 1 ∨ η₃ = -1) ∧
      IsPotentialTurnSign ![-x, a, b, -c] (sgn ![-x, a, b, -c]) (sgn ![a, b, c, x]) η₃ :=
    fun x hx => exists_turn_sign_eq_mul (isGenericEnds_vec (isGeneric_neg hx) ha hb hnc)
      (hsys _ (isGenericEnds_vec (isGeneric_neg hx) ha hb hnc))
      (by rw [t₃]; exact hsys _ (isGenericEnds_vec ha hb hc hx))
  obtain ⟨η₃, v₃, k₃⟩ := h₃ e he
  obtain ⟨η₃', v₃', k₃'⟩ := h₃ e' he'
  obtain ⟨r₁, v₁, k₁⟩ := exists_isRotatedTriangleSign hM g₀ hne hna
  obtain ⟨r₁', -, k₁'⟩ := exists_isRotatedTriangleSign hM g₀ hne' hna
  obtain ⟨r₂, v₂, k₂⟩ := exists_isRotatedTriangleSign hM (isGeneric_neg g₀) hb hnc
  obtain rfl : r₁' = r₁ := k₁.middle_eq k₁' hs ht g₀ hne hne' hna hpn
  have eI : I (fun _ => π / 2) (-e') (-a) = I (fun _ => π / 2) (-e) (-a) := by
    rw [FarFloer.Signs.IsCornerSign.parity hI (ht.corner (-e') (-e) _ (-a) hne' hne g₀ hna)
      hne' hne g₀ hna, hpn, CharTwo.add_self_eq_zero, add_zero]
  have A := turnSigns_mul_eq_rotatedSigns hsys hneck ht ha hb hc he g₀ hI hη k₃ k₁ k₂
  have A' := turnSigns_mul_eq_rotatedSigns hsys hneck ht ha hb hc he' g₀ hI hη' k₃' k₁' k₂
  rw [eI, ← A] at A'
  obtain ⟨c₀, hc₀, hflip⟩ := exists_flipSign_neg hs hne hne'
  have e₃ : η₃' * η₃ * c₀ = 1 := by
    rw [turnSign_mul_eq_pow hsys hfirst hlast hne' hne ha hb hnc (t₃ e ▸ k₃) (t₃ e' ▸ k₃') hflip,
      hpn, CharTwo.add_self_eq_zero, mul_zero, ZMod.val_zero, pow_zero]
  have eρ : ρ' * ρ = c₀ :=
    hρ.last_mul_eq hρ' hs ht ha hq he he' hp (by simpa using hflip)
  subst eρ
  rcases v₁ with rfl | rfl <;> rcases v₂ with rfl | rfl <;> rcases v₃ with rfl | rfl <;>
    rcases v₃' with rfl | rfl <;>
    rcases hρ.eq_one_or hM ha hq he with rfl | rfl <;>
    rcases hρ'.eq_one_or hM ha hq he' with rfl | rfl <;> linarith

/-- **The product at ends of the same parities.** -/
theorem lowerNeckSign_eq {a a' b c e e' q q' : Fin d → ℝ} (ha : IsGeneric a) (ha' : IsGeneric a')
    (hb : IsGeneric b) (hc : IsGeneric c) (he : IsGeneric e) (he' : IsGeneric e')
    (hq : IsGeneric q) (hq' : IsGeneric q') (hpa : endParity a' = endParity a)
    (hpe : endParity e' = endParity e) (hpq : endParity q' = endParity q) {η η' ρ ρ' : ℤ}
    (hη : IsPotentialTurnSign ![a, b, c, e] (sgn ![a, b, c, e]) (sgn (turnedEnds ![a, b, c, e])) η)
    (hη' : IsPotentialTurnSign ![a', b, c, e'] (sgn ![a', b, c, e'])
      (sgn (turnedEnds ![a', b, c, e'])) η')
    (hρ : IsRotatedTriangleSign t a q e ρ) (hρ' : IsRotatedTriangleSign t a' q' e' ρ') :
    η' * ρ' = η * ρ := by
  have hφ := isGenericEnds_vec ha hb hc he'
  obtain ⟨η₁, -, k₁⟩ := exists_turn_sign_eq_mul hφ (hsys _ hφ)
    (hsys _ (isGenericEnds_turnedEnds hφ))
  obtain ⟨r, -, k⟩ := exists_isRotatedTriangleSign ht.isModelSign ha hq he'
  obtain ⟨r', -, k'⟩ := exists_isRotatedTriangleSign ht.isModelSign ha' hq he'
  rw [k'.middle_eq hρ' hs ht ha' hq hq' he' hpq,
    lowerNeckSign_first hsys ht hs hfirst hlast ha ha' hb hc he' hq hpa k₁ hη' k k',
    lowerNeckSign_last hsys hneck ht hs hfirst hlast ha hb hc he he' hq hpe hη k₁ hρ k]

/-- **One unit for the first end.**  When whole turns across the strip keep the systems, minus the
sign of the turn at any shift of a rectangle times that of the rotations at any shifts of the ends
of the second triangle of its lower neck depends, for given parities of the middle and of the last
end, on the first three ends alone. -/
theorem exists_lowerNeckUnit (hins : IsNormalised s)
    (hrot : ∀ (φ : Fin 4 → Fin d → ℝ) (n : ℤ), IsGenericEnds φ → ∀ (H : ℝ) (hH : 1 / 5 ≤ H)
      (B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (b : RectangleBorder d hH),
      IsRectanglePotential H φ B → IsRectangleFraming b (rectangleModelMap hH B) →
        sgn (rotatedEnds n φ) H hH (rotatedTerm n B)
            (gaugeBorder hH (isInvertibleGauge_rotationField H d n) b) = sgn φ H hH B b)
    {a b c : Fin d → ℝ} (ha : IsGeneric a) (hb : IsGeneric b) (hc : IsGeneric c) (P Q : ZMod 2) :
    ∃ μ : ℤ, (μ = 1 ∨ μ = -1) ∧ ∀ (n i k : ℤ) (q e : Fin d → ℝ), IsGeneric q → IsGeneric e →
      endParity q = Q → endParity e = P → ∀ σ ρ : ℤ,
        IsTurnModelSign n ![a, b, c, shiftEnd n e] (sgn ![a, b, c, shiftEnd n e])
          (sgn (turnedEnds (rotatedEnds n ![a, b, c, shiftEnd n e]))) σ →
        IsRotatedTriangleSign t a (shiftEnd i q) (shiftEnd k e) ρ → -σ * ρ = μ := by
  classical
  by_cases h : ∃ q e : Fin d → ℝ, IsGeneric q ∧ IsGeneric e ∧ endParity q = Q ∧ endParity e = P
  swap
  · exact ⟨1, Or.inl rfl, fun n i k q e hq he hQ hP => absurd ⟨q, e, hq, he, hQ, hP⟩ h⟩
  obtain ⟨q₀, e₀, hq₀, he₀, hQ₀, hP₀⟩ := h
  have hφ₀ := isGenericEnds_vec ha hb hc he₀
  obtain ⟨η₀, v₀, k₀⟩ := exists_turn_sign_eq_mul hφ₀ (hsys _ hφ₀)
    (hsys _ (isGenericEnds_turnedEnds hφ₀))
  obtain ⟨r₀, w₀, j₀⟩ := exists_isRotatedTriangleSign ht.isModelSign ha hq₀ he₀
  refine ⟨-η₀ * r₀, by rcases v₀ with rfl | rfl <;> rcases w₀ with rfl | rfl <;> simp,
    fun n i k q e hq he hQ hP σ ρ hσ hρ => ?_⟩
  have ha' := ha.shiftEnd (-n)
  have hk := hσ.potentialTurnSign hsys hrot (isGenericEnds_vec ha hb hc (he.shiftEnd n))
  have er : rotatedEnds n ![a, b, c, shiftEnd n e] = ![shiftEnd (-n) a, b, c, e] := by
    funext j
    fin_cases j <;> simp [rotatedEnds, shiftEnd_add, shiftEnd_zero]
  rw [er] at hk
  obtain ⟨r₁, -, j₁⟩ := exists_isRotatedTriangleSign ht.isModelSign ha hq he
  obtain ⟨r₂, -, j₂⟩ := exists_isRotatedTriangleSign ht.isModelSign ha' hq he
  have e₁ : r₁ = ρ := (IsRotatedTriangleSign.shift j₁ 0 i k
    (by rwa [shiftEnd_zero]) hs hins ht ha hq he).symm
  have e₂ : r₂ = r₁ := IsRotatedTriangleSign.shift j₁ (-n) 0 0
    (by rwa [shiftEnd_zero, shiftEnd_zero]) hs hins ht ha hq he
  have key := lowerNeckSign_eq hsys hneck ht hs hfirst hlast ha ha' hb hc he₀ he hq₀ hq
    (FarFloer.Signs.endParity_shiftEnd _ _) (hP.trans hP₀.symm) (hQ.trans hQ₀.symm) k₀ hk j₀ j₂
  subst e₁ e₂
  linarith

end FloerTheory.RectangleSigns

end
