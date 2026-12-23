/-
The frame of a square after a quarter turn.
-/
import Canon.Lemmas.FurtherTheorems.SLnNaturality.FrameForm
import Canon.Lemmas.FurtherTheorems.SLnNaturality.FrameValues

/-!
# The frame of a square after a quarter turn

The minors of the frame of a square in the rotated arc matrices are homogeneous with rotated degree,
and they commute up to the same powers of the parameter as the monomials of the frame.

## Main results

* `FurtherTheorems.SLnNaturality.exists_frameValue_one_mem`: their degrees.
* `FurtherTheorems.SLnNaturality.frameValue_one_mul`: their commutation.
-/

noncomputable section

namespace FurtherTheorems.SLnNaturality

open Skein SLnTriangle Surface SLnSkein Matrix QuantumGroup

variable {n : ℕ} {F : Type*}

/-- The values on the boundary of a square after a quarter turn. -/
def rotateValue : (Fin 4 → Set.Ioo 0 n → ℤ) × (F × SmallVertex n → ℤ) →+
    (Fin 4 → Set.Ioo 0 n → ℤ) × (F × SmallVertex n → ℤ) :=
  AddMonoidHom.mk' (fun d => (fun i => d.1 (i + 1), d.2)) fun _ _ => rfl

/-- A quarter turn of the side where an arc starts. -/
theorem rotateValue_tailValue (i : Fin 4) (s : Fin n) :
    rotateValue (tailValue (F := F) (i + 1) s) = tailValue i s := by
  refine Prod.ext (funext fun m => ?_) rfl
  show (Pi.single (i + 1) _ : Fin 4 → Set.Ioo 0 n → ℤ) (m + 1) =
    (Pi.single i _ : Fin 4 → Set.Ioo 0 n → ℤ) m
  simp only [Pi.single_apply, add_left_inj]

/-- A quarter turn of the side where an arc ends. -/
theorem rotateValue_headValue (j : Fin 4) (t : Fin n) :
    rotateValue (headValue (F := F) (j + 1) t) = headValue j t := by
  refine Prod.ext (funext fun m => ?_) rfl
  show (Pi.single (j + 1) _ : Fin 4 → Set.Ioo 0 n → ℤ) (m + 1) =
    (Pi.single j _ : Fin 4 → Set.Ioo 0 n → ℤ) m
  simp only [Pi.single_apply, add_left_inj]

/-- The exponents of another face are invariant. -/
theorem rotateValue_boundaryValue {f₁ f₂ f : F} (h₁ : f ≠ f₁) (h₂ : f ≠ f₂) (k₁ k₂ : Fin 3)
    (x : SmallVertex n → ℤ) : rotateValue (boundaryValue f₁ f₂ k₁ k₂ (singleFace f x)) =
      boundaryValue f₁ f₂ k₁ k₂ (singleFace f x) := by
  have h : ∀ i p, (boundaryValue f₁ f₂ k₁ k₂ (singleFace f x)).1 i p = 0 := fun i p => by
    refine singleFace_of_ne ?_ _ _
    fin_cases i
    exacts [h₁.symm, h₁.symm, h₂.symm, h₂.symm]
  exact Prod.ext (funext fun i => funext fun p => (h _ p).trans (h i p).symm) rfl

variable {R : Type*} [CommRing R] [Fintype F] (w : Rˣ) {f₁ f₂ : F} (k₁ k₂ : Fin 3)

/-- The degrees of the minors of rotated arc matrices. -/
theorem exists_flagMinor_mem (hf : f₁ ≠ f₂) {i j : Fin 4} (hij : i ≠ j) {a m : ℕ} (h : a + m ≤ n) :
    ∃ d, flagMinor (qParam n (w ^ n))⁻¹ (squareArc n R w f₁ f₂ k₁ k₂ (i + 1) (j + 1)) h ∈
        homogeneous w f₁ f₂ k₁ k₂ d ∧
      flagMinor (qParam n (w ^ n))⁻¹ (squareArc n R w f₁ f₂ k₁ k₂ i j) h ∈
        homogeneous w f₁ f₂ k₁ k₂ (rotateValue d) := by
  refine ⟨_, qdet_mem_graded fun r c => squareArc_mem w k₁ k₂ hf (by simpa) _ _, ?_⟩
  rw [map_add, map_sum, map_sum]
  simp only [rotateValue_tailValue, rotateValue_headValue]
  exact qdet_mem_graded fun r c => squareArc_mem w k₁ k₂ hf hij _ _

/-- The degree of a monomial. -/
theorem eq_of_e_mem_homogeneous [Nontrivial R] {x : squareLattice n f₁ f₂ k₁ k₂}
    {d : (Fin 4 → Set.Ioo 0 n → ℤ) × (F × SmallVertex n → ℤ)}
    (h : QuantumTorus.e w (squareForm n f₁ f₂ k₁ k₂) x ∈
      homogeneous (R := R) w f₁ f₂ k₁ k₂ d) : boundaryValue f₁ f₂ k₁ k₂ x.1 = d := by
  by_contra hne
  have hx : x ∉ {y : squareLattice n f₁ f₂ k₁ k₂ | boundaryValue f₁ f₂ k₁ k₂ y.1 = d} := hne
  exact (QuantumTorus.linearIndependent_e (R := R) (q := w)
    (ω := squareForm n f₁ f₂ k₁ k₂)).notMem_span_image hx h

/-- **The degrees of the frame** after a quarter turn. -/
theorem exists_frameValue_one_mem [Nontrivial R] (hn : 0 < n) (hf : f₁ ≠ f₂)
    (a : FrameIndex n f₁ f₂) :
    ∃ d, boundaryValue f₁ f₂ k₁ k₂ (frameExponent k₁ k₂ a) = rotateValue d ∧
      frameValue R w f₁ f₂ k₁ k₂ 1 a ∈ homogeneous w f₁ f₂ k₁ k₂ d := by
  suffices h : ∃ d, frameValue R w f₁ f₂ k₁ k₂ 1 a ∈ homogeneous w f₁ f₂ k₁ k₂ d ∧
      frameValue R w f₁ f₂ k₁ k₂ 0 a ∈ homogeneous w f₁ f₂ k₁ k₂ (rotateValue d) by
    obtain ⟨d, h1, h2⟩ := h
    rw [frameValue_zero w k₁ k₂ hn hf] at h2
    exact ⟨d, eq_of_e_mem_homogeneous w k₁ k₂ h2, h1⟩
  obtain ⟨i, m, -, -, h⟩ | ⟨i, m, -, -, h⟩ | ⟨l, -, hl⟩ | ⟨f, b, h₁, h₂⟩ := a
  · exact exists_flagMinor_mem w k₁ k₂ hf (show (0 : Fin 4) ≠ 1 by decide) h
  · exact exists_flagMinor_mem w k₁ k₂ hf (show (2 : Fin 4) ≠ 3 by decide) h
  · exact exists_flagMinor_mem w k₁ k₂ hf (show (3 : Fin 4) ≠ 0 by decide)
      (show n - l + l ≤ n by omega)
  · have h := e_mem_homogeneous (R := R) w f₁ f₂ k₁ k₂
      ⟨singleFace f (Pi.single b 1), singleFace_mem_squareLattice h₁ h₂ k₁ k₂ _⟩
    refine ⟨_, h, ?_⟩
    rw [rotateValue_boundaryValue h₁ h₂]
    exact h

/-- Two monomials commute up to a power of the parameter. -/
theorem e_mul_e_square (x y : squareLattice n f₁ f₂ k₁ k₂) :
    (QuantumTorus.e w _ x * QuantumTorus.e w _ y : QuantumTorus R w (squareForm n f₁ f₂ k₁ k₂)) =
      ((w ^ (2 * faceForm n F x.1 y.1) : Rˣ) : R) •
        (QuantumTorus.e w _ y * QuantumTorus.e w _ x) := by
  rw [QuantumTorus.e_mul_e_comm]
  have h1 : squareForm n f₁ f₂ k₁ k₂ x y = faceForm n F x.1 y.1 := rfl
  have h2 : squareForm n f₁ f₂ k₁ k₂ y x = -faceForm n F x.1 y.1 := faceForm_swap _ _
  rw [h1, h2, sub_neg_eq_add, two_mul]

/-- A monomial commutes with a homogeneous element up to a power of the parameter. -/
theorem e_mul_of_mem_homogeneous {x : squareLattice n f₁ f₂ k₁ k₂}
    {d : (Fin 4 → Set.Ioo 0 n → ℤ) × (F × SmallVertex n → ℤ)} {c : ℤ}
    (h : ∀ y : squareLattice n f₁ f₂ k₁ k₂, boundaryValue f₁ f₂ k₁ k₂ y.1 = d →
      faceForm n F x.1 y.1 = c) {z : QuantumTorus R w (squareForm n f₁ f₂ k₁ k₂)}
    (hz : z ∈ homogeneous w f₁ f₂ k₁ k₂ d) :
    QuantumTorus.e w _ x * z = ((w ^ (2 * c) : Rˣ) : R) • (z * QuantumTorus.e w _ x) := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨y, hy, rfl⟩ := hz
    rw [e_mul_e_square, h y hy]
  | zero => simp
  | add z z' _ _ h h' => rw [mul_add, add_mul, smul_add, h, h']
  | smul r z _ h => rw [mul_smul_comm, h, smul_mul_assoc, smul_comm]

/-- Minors of matrices with commuting entries commute. -/
theorem commute_flagMinor {B : Type*} [Ring B] [Algebra R B] {q : Rˣ}
    {X Y : Matrix (Fin n) (Fin n) B}
    (h : ∀ i j k l, Commute (X i j) (Y k l)) {a m a' m' : ℕ} (hX : a + m ≤ n) (hY : a' + m' ≤ n) :
    Commute (flagMinor q X hX) (flagMinor q Y hY) := by
  have key : ∀ {m : ℕ} {Z : Fin m → Fin m → B} {y : B}, (∀ i j, Commute y (Z i j)) →
      Commute y (qdet q Z) := fun {m Z y} hy => by
    have := mul_qdet_of_forall (q := q) (Z := Z) (y := y) (c := fun _ => (1 : Rˣ)) fun i j => by
      rw [Units.val_one, one_smul, (hy i j).eq]
    rwa [Finset.prod_const_one, Units.val_one, one_smul] at this
  exact key fun i j => (key fun k l => (h _ _ _ _).symm).symm

/-- The minors that are monomials also after a quarter turn commute with all others up to a power of
the parameter. -/
theorem frameValue_one_mul_of_monomial [Nontrivial R] (hn : 0 < n) (hf : f₁ ≠ f₂)
    {a : FrameIndex n f₁ f₂} {x : squareLattice n f₁ f₂ k₁ k₂}
    (hx : frameValue R w f₁ f₂ k₁ k₂ 1 a = QuantumTorus.e w _ x)
    (h : ∀ y ∈ squareLattice n f₁ f₂ k₁ k₂, ∀ z ∈ squareLattice n f₁ f₂ k₁ k₂,
      boundaryValue f₁ f₂ k₁ k₂ y = rotateValue (boundaryValue f₁ f₂ k₁ k₂ z) →
        faceForm n F (frameExponent k₁ k₂ a) y = faceForm n F x.1 z) (b : FrameIndex n f₁ f₂) :
    frameValue R w f₁ f₂ k₁ k₂ 1 a * frameValue R w f₁ f₂ k₁ k₂ 1 b =
      ((w ^ (2 * faceForm n F (frameExponent k₁ k₂ a) (frameExponent k₁ k₂ b)) : Rˣ) : R) •
        (frameValue R w f₁ f₂ k₁ k₂ 1 b * frameValue R w f₁ f₂ k₁ k₂ 1 a) := by
  obtain ⟨d, hd, hb⟩ := exists_frameValue_one_mem (R := R) w k₁ k₂ hn hf b
  rw [hx]
  refine e_mul_of_mem_homogeneous w k₁ k₂ (fun z hz => ?_) hb
  exact (h _ (frameExponent_mem hf k₁ k₂ b) _ z.2 (by rw [hd, hz])).symm

/-- Minors that commute before and after the quarter turn up to the same scalar. -/
theorem frameValue_one_mul_of_exists (hn : 0 < n) (hf : f₁ ≠ f₂) {a b : FrameIndex n f₁ f₂}
    (h : ∃ c : R, ∀ d, frameValue R w f₁ f₂ k₁ k₂ d a * frameValue R w f₁ f₂ k₁ k₂ d b =
      c • (frameValue R w f₁ f₂ k₁ k₂ d b * frameValue R w f₁ f₂ k₁ k₂ d a)) :
    frameValue R w f₁ f₂ k₁ k₂ 1 a * frameValue R w f₁ f₂ k₁ k₂ 1 b =
      ((w ^ (2 * faceForm n F (frameExponent k₁ k₂ a) (frameExponent k₁ k₂ b)) : Rˣ) : R) •
        (frameValue R w f₁ f₂ k₁ k₂ 1 b * frameValue R w f₁ f₂ k₁ k₂ 1 a) := by
  obtain ⟨c, hc⟩ := h
  have h0 := hc 0
  rw [hc 1]
  congr 1
  rw [frameValue_zero w k₁ k₂ hn hf, frameValue_zero w k₁ k₂ hn hf, e_mul_e_square,
    Algebra.smul_def, Algebra.smul_def] at h0
  exact QuantumTorus.algebraMap_injective
    (((QuantumTorus.isUnit_e _).mul (QuantumTorus.isUnit_e _)).mul_right_cancel h0).symm

/-- **The frame after a quarter turn** commutes up to the same powers of the parameter. -/
theorem frameValue_one_mul [Nontrivial R] (hn : 0 < n) (hf : f₁ ≠ f₂) (a b : FrameIndex n f₁ f₂) :
    frameValue R w f₁ f₂ k₁ k₂ 1 a * frameValue R w f₁ f₂ k₁ k₂ 1 b =
      ((w ^ (2 * faceForm n F (frameExponent k₁ k₂ a) (frameExponent k₁ k₂ b)) : Rˣ) : R) •
        (frameValue R w f₁ f₂ k₁ k₂ 1 b * frameValue R w f₁ f₂ k₁ k₂ 1 a) := by
  have hsys := isSquareSystem_squareArc (R := R) w k₁ k₂ hn hf
  have hdiag : ∀ (l : ℕ) (h0 : 0 < l) (hl : l < n) (b : FrameIndex n f₁ f₂), _ := fun l h0 hl b =>
    frameValue_one_mul_of_monomial (R := R) w k₁ k₂ hn hf (a := .diagonal l h0 hl)
      (x := ⟨frameExponent k₁ k₂ (.left (n - l) l h0 hl (by omega)), frameExponent_mem hf k₁ k₂ _⟩)
      (frameValue_zero w k₁ k₂ hn hf (.left (n - l) l h0 hl (by omega))) (fun y hy z _ hyz => by
        have e1 := faceForm_diagonalExponent ⟨h0, hl⟩ ⟨by omega, by omega⟩ hy
        have e2 := faceForm_cornerExponent (f₁ := f₁) (f₂ := f₂) (k₁ := k₁) (k₂ := k₂) ⟨h0, hl⟩
          ⟨by omega, by omega⟩ z
        rw [hyz] at e1
        exact e1.trans e2.symm) b
  have hother : ∀ (f : F) (v : SmallVertex n) (h₁ : f ≠ f₁) (h₂ : f ≠ f₂)
      (b : FrameIndex n f₁ f₂), _ := fun f v h₁ h₂ b =>
    frameValue_one_mul_of_monomial (R := R) w k₁ k₂ hn hf (a := .other f v h₁ h₂) rfl
      (fun y _ z _ hyz => by
        have e1 := faceForm_other h₁ h₂ (k₁ := k₁) (k₂ := k₂) (Pi.single v 1) y
        have e2 := faceForm_other h₁ h₂ (k₁ := k₁) (k₂ := k₂) (Pi.single v 1) z
        rw [hyz] at e1
        exact e1.trans e2.symm) b
  have hswap : frameValue R w f₁ f₂ k₁ k₂ 1 b * frameValue R w f₁ f₂ k₁ k₂ 1 a =
      ((w ^ (2 * faceForm n F (frameExponent k₁ k₂ b) (frameExponent k₁ k₂ a)) : Rˣ) : R) •
        (frameValue R w f₁ f₂ k₁ k₂ 1 a * frameValue R w f₁ f₂ k₁ k₂ 1 b) →
      frameValue R w f₁ f₂ k₁ k₂ 1 a * frameValue R w f₁ f₂ k₁ k₂ 1 b =
      ((w ^ (2 * faceForm n F (frameExponent k₁ k₂ a) (frameExponent k₁ k₂ b)) : Rˣ) : R) •
        (frameValue R w f₁ f₂ k₁ k₂ 1 b * frameValue R w f₁ f₂ k₁ k₂ 1 a) := fun h => by
    rw [h, smul_smul, ← Units.val_mul, ← _root_.zpow_add,
      faceForm_swap (frameExponent k₁ k₂ a)]
    simp
  have hcomm := fun (d : Fin 4) {i m i' m' : ℕ} (h : i + m ≤ n) (h' : i' + m' ≤ n) =>
    commute_flagMinor (q := (qParam n (w ^ n))⁻¹) (hsys.commute_opposite d) h h'
  have hflag := fun {i m i' m' : ℕ} (h : i + m ≤ n) (h' : i' + m' ≤ n) =>
    exists_flagMinor_mul_flagMinor (B := QuantumTorus R w (squareForm n f₁ f₂ k₁ k₂))
      (qParam n (w ^ n))⁻¹ h h'
  obtain ⟨i, m, _, _, h⟩ | ⟨i, m, _, _, h⟩ | ⟨l, h0, hl⟩ | ⟨f, v, h₁, h₂⟩ := a
  · obtain ⟨i', m', _, _, h'⟩ | ⟨i', m', _, _, h'⟩ | ⟨l, h0, hl⟩ | ⟨f, v, h₁, h₂⟩ := b
    · obtain ⟨c, hc⟩ := hflag h h'
      exact frameValue_one_mul_of_exists w k₁ k₂ hn hf ⟨c, fun d => hc _ (hsys.isQMatrix d)⟩
    · exact frameValue_one_mul_of_exists w k₁ k₂ hn hf ⟨1, fun d => by
        rw [one_smul]
        exact (hcomm d h h').eq⟩
    · exact hswap (hdiag l h0 hl _)
    · exact hswap (hother f v h₁ h₂ _)
  · obtain ⟨i', m', _, _, h'⟩ | ⟨i', m', _, _, h'⟩ | ⟨l, h0, hl⟩ | ⟨f, v, h₁, h₂⟩ := b
    · exact frameValue_one_mul_of_exists w k₁ k₂ hn hf ⟨1, fun d => by
        rw [one_smul]
        exact (hcomm d h' h).eq.symm⟩
    · obtain ⟨c, hc⟩ := hflag h h'
      exact frameValue_one_mul_of_exists w k₁ k₂ hn hf ⟨c, fun d => hc _ <| by
        rw [show d + 3 = d + 2 + 1 from (add_assoc d 2 1).symm]
        exact hsys.isQMatrix (d + 2)⟩
    · exact hswap (hdiag l h0 hl _)
    · exact hswap (hother f v h₁ h₂ _)
  · exact hdiag l h0 hl b
  · exact hother f v h₁ h₂ b

end FurtherTheorems.SLnNaturality
