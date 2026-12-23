/-
The signs of the turn before and after a disc is glued at the first vertex.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.ClassSums.EndSigns.OuterParity
import Canon.Lemmas.FloerTheory.RectangleSigns.Normalised.Ends
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.EndSign
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.FlipShift
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.OrientationTurn
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.TurnTwice
import Canon.Lemmas.FloerTheory.SignedRectangles.TurnedVertices

/-!
# The variation of the sign of the turn

For a normalised system gluing a strip at the last vertex has the sign one and gluing a disc of
odd index at the first vertex of a rectangle with ends of odd parity minus one.  The turn carries
the first gluing to the second, so its signs on the two rectangles and that of the half turn on
the strip multiply to minus one (Ozsváth and Szabó, *Holomorphic disks and topological invariants
for closed three-manifolds*, §8.4.3, with signs).

## Main results

* `FloerTheory.RectangleSigns.exists_rectanglePotential`: potentials exist at every height.
* `FloerTheory.RectangleSigns.turnSign_mul_eq`: the variation.
* `FloerTheory.RectangleSigns.turnModelSign_mul_eq`: **the variation at shifted gauges**.
-/

open Set Filter SingularInstanton FloerAnalysis FloerAnalysis.Orientation
open FarFloer.Signs (SignFunction endParity isGeneric_neg flipField flipOut flipBack)
open HeegaardFloer (StripBorder)
open scoped Real

noncomputable section

namespace FloerTheory.RectangleSigns

variable {d : ℕ}

/-- **Potentials exist** at every height of at least a fifth for any four ends. -/
theorem exists_rectanglePotential (a b c e : Fin d → ℝ) {H : ℝ} (hH : 1 / 5 ≤ H) :
    ∃ B, IsRectanglePotential H ![a, b, c, e] B := by
  obtain ⟨R₁, S₁, hS₁, k₁⟩ :=
    FarFloer.Signs.exists_static_trianglePotential a b (fun _ : Fin d => π / 2)
  obtain ⟨R₂, S₂, hS₂, k₂⟩ :=
    FarFloer.Signs.exists_static_trianglePotential (fun _ : Fin d => π / 2) c e
  set R := max R₁ R₂
  set T := max (2 * R + 2) 5
  have hT : (1 / 5 : ℝ) ≤ 2 * T := by linarith [le_max_right (2 * R + 2) (5 : ℝ)]
  obtain ⟨hs, -⟩ := isHeightMove_stretch_unstretch hT
  obtain ⟨-, hu⟩ := isHeightMove_stretch_unstretch hH
  exact ⟨_, isRectanglePotential_moveTerm hu hH le_rfl
    (isRectanglePotential_moveTerm hs le_rfl hT
      (isRectanglePotential_gluedPotential (k₁.mono (le_max_left _ _)) (k₂.mono (le_max_right _ _))
        (le_max_left _ _) hS₁ hS₂))⟩

variable {s : (Fin d → ℝ) → (Fin d → ℝ) → SignFunction d}
  {sgn : (Fin 4 → Fin d → ℝ) → ∀ H : ℝ, ∀ hH : 1 / 5 ≤ H,
    (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → RectangleBorder d hH → ℤ}
  (hsys : ∀ φ, IsGenericEnds φ → IsRectangleSignSystem φ (sgn φ))
  (hfirst : ∀ (a' a b c e : Fin d → ℝ), IsGeneric a' → IsGeneric a → IsGeneric b → IsGeneric c →
    IsGeneric e → ∀ H (hH : 1 / 5 ≤ H), IsVertexSign (-1) hH ![a, b, c, e] ![a', b, c, e] a' a
      (s a' a) (sgn ![a, b, c, e] H hH) (sgn ![a', b, c, e] H hH)
      ((-1) ^ ((endParity a + endParity b + endParity c + endParity e) *
        (endParity a' + endParity a)).val))
  (hlast : ∀ (a b c e e' : Fin d → ℝ), IsGeneric a → IsGeneric b → IsGeneric c → IsGeneric e →
    IsGeneric e' → ∀ H (hH : 1 / 5 ≤ H), IsVertexSign 1 hH ![a, b, c, e] ![a, b, c, e'] e e'
      (s e e') (sgn ![a, b, c, e] H hH) (sgn ![a, b, c, e'] H hH) 1)
include hsys hfirst hlast

/-- The signs of the turn on a rectangle and on the rectangle with a disc glued at the first
vertex, times that of the half turn on the disc, make minus one to the product of the parities. -/
theorem turnSign_mul_eq_pow {a' a b c e : Fin d → ℝ} (ha' : IsGeneric a') (ha : IsGeneric a)
    (hb : IsGeneric b) (hc : IsGeneric c) (he : IsGeneric e) {η η' c₀ : ℤ}
    (hη : IsPotentialTurnSign ![a, b, c, e] (sgn ![a, b, c, e])
      (sgn (turnedEnds ![a, b, c, e])) η)
    (hη' : IsPotentialTurnSign ![a', b, c, e] (sgn ![a', b, c, e])
      (sgn (turnedEnds ![a', b, c, e])) η')
    (hflip : ∀ S g, IsPotential a' a S → IsModelFraming g S →
      s (-a) (-a') (flipField S) (g.transport (flipOut d) (flipBack d)) = c₀ * s a' a S g) :
    η' * η * c₀ = (-1) ^ ((endParity a + endParity b + endParity c + endParity e) *
      (endParity a' + endParity a)).val := by
  have hk : (1 / 5 : ℝ) ≤ 1 / 5 := le_rfl
  have hk' : (1 / 5 : ℝ) ≤ dualHeight (1 / 5) :=
    (SignedRectangles.fifth_lt_dualHeight (by norm_num) hk).le
  have hφ := isGenericEnds_vec ha hb hc he
  have hφ' := isGenericEnds_vec ha' hb hc he
  have hglue : IsGluedEnds (-1) ![a, b, c, e] ![a', b, c, e] a' a :=
    ⟨fun k hk => by fin_cases k <;> simp [endIndex] at hk ⊢, by simp [endIndex],
      by simp [endIndex]⟩
  have hturned : ∀ p : Fin d → ℝ, turnedEnds ![p, b, c, e] = ![b, c, -e, -p] := fun p => by
    funext j
    fin_cases j <;> simp [turnedEnds]
  have h := hfirst a' a b c e ha' ha hb hc he _ hk'
  have h' : IsVertexSign 1 hk (turnedEnds ![a, b, c, e]) (turnedEnds ![a', b, c, e]) (-a) (-a')
      (s (-a) (-a')) (sgn (turnedEnds ![a, b, c, e]) _ hk) (sgn (turnedEnds ![a', b, c, e]) _ hk)
      1 := by
    simpa only [hturned] using hlast b c (-e) (-a) (-a') hb hc (isGeneric_neg he) (isGeneric_neg ha)
      (isGeneric_neg ha') _ hk
  have key := vertexSign_eq_of_turn (hk := hk) (hk' := hk') hφ hφ' hglue
    (exists_rectanglePotential a b c e hk')
    (exists_rectanglePotential a' b c e hk')
    ((hsys _ (isGenericEnds_turnedEnds hφ')).model _ hk) (hη _ hk hk') (hη' _ hk hk') hflip h h'
  generalize ((endParity a + endParity b + endParity c + endParity e) *
    (endParity a' + endParity a)).val = N at key ⊢
  rcases neg_one_pow_eq_or ℤ N with u | u <;> rw [u] at key ⊢ <;> linarith

/-- **The variation of the sign of the turn**: the signs of the turn on a rectangle of odd parity
and on the rectangle with a disc of odd index glued at the first vertex, times that of the half
turn on the disc, make minus one. -/
theorem turnSign_mul_eq {a' a b c e : Fin d → ℝ} (ha' : IsGeneric a') (ha : IsGeneric a)
    (hb : IsGeneric b) (hc : IsGeneric c) (he : IsGeneric e)
    (hrigid : endParity a + endParity b + endParity c + endParity e = 1)
    (hdisc : endParity a' + endParity a = 1) {η η' c₀ : ℤ}
    (hη : IsPotentialTurnSign ![a, b, c, e] (sgn ![a, b, c, e])
      (sgn (turnedEnds ![a, b, c, e])) η)
    (hη' : IsPotentialTurnSign ![a', b, c, e] (sgn ![a', b, c, e])
      (sgn (turnedEnds ![a', b, c, e])) η')
    (hflip : ∀ S g, IsPotential a' a S → IsModelFraming g S →
      s (-a) (-a') (flipField S) (g.transport (flipOut d) (flipBack d)) = c₀ * s a' a S g) :
    η' * η * c₀ = -1 := by
  rw [turnSign_mul_eq_pow hsys hfirst hlast ha' ha hb hc he hη hη' hflip, hrigid, hdisc]
  rfl

omit hsys hfirst hlast in
/-- Two turns of shifted gauges with one potential have one sign. -/
theorem IsTurnModelSign.unique {φ : Fin 4 → Fin d → ℝ} {n : ℤ}
    {σ₁ σ₂ : ℤ} (hφ : IsGenericEnds φ) (hs : IsRectangleSignSystem φ (sgn φ))
    {sgn' : ∀ H : ℝ, ∀ hH : 1 / 5 ≤ H,
      (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → RectangleBorder d hH → ℤ}
    (h₁ : IsTurnModelSign n φ (sgn φ) sgn' σ₁) (h₂ : IsTurnModelSign n φ (sgn φ) sgn' σ₂) :
    σ₁ = σ₂ := by
  have hk : (1 / 5 : ℝ) ≤ 1 / 5 := le_rfl
  have hk' : (1 / 5 : ℝ) ≤ dualHeight (1 / 5) :=
    (SignedRectangles.fifth_lt_dualHeight (by norm_num) hk).le
  obtain ⟨B, hB⟩ : ∃ B, IsRectanglePotential (dualHeight (1 / 5)) φ B := by
    have e : (![φ 0, φ 1, φ 2, φ 3] : Fin 4 → Fin d → ℝ) = φ := by
      funext j
      fin_cases j <;> rfl
    exact e ▸ exists_rectanglePotential (φ 0) (φ 1) (φ 2) (φ 3) hk'
  obtain ⟨f, hf⟩ := (banachRealisation (RectangleW d hk')
    (RectangleE d (dualHeight (1 / 5)))).exists_framing
      (banachRealisation_realises (rectangleModelMap hk' B)) (hB.isFredholm_index hφ hk').1
  have e := (h₁ _ hk hk' B f hB hf).symm.trans (h₂ _ hk hk' B f hB hf)
  rcases (hs.model _ hk').eq_one_or B f hB hf with h | h <;> rw [h] at e <;> linarith

omit hfirst hlast in
/-- When whole turns across the strip keep the systems, the sign of the turn after them is that
of the turn at the rotated ends. -/
theorem IsTurnModelSign.potentialTurnSign
    (hrot : ∀ (φ : Fin 4 → Fin d → ℝ) (n : ℤ), IsGenericEnds φ → ∀ (H : ℝ) (hH : 1 / 5 ≤ H)
      (B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (b : RectangleBorder d hH),
      IsRectanglePotential H φ B → IsRectangleFraming b (rectangleModelMap hH B) →
        sgn (rotatedEnds n φ) H hH (rotatedTerm n B)
            (gaugeBorder hH (isInvertibleGauge_rotationField H d n) b) = sgn φ H hH B b)
    {φ : Fin 4 → Fin d → ℝ} {m σ₀ : ℤ} (hφ : IsGenericEnds φ)
    (hσ : IsTurnModelSign m φ (sgn φ) (sgn (turnedEnds (rotatedEnds m φ))) σ₀) :
    IsPotentialTurnSign (rotatedEnds m φ) (sgn (rotatedEnds m φ))
      (sgn (turnedEnds (rotatedEnds m φ))) σ₀ := by
  have hm := isGenericEnds_rotatedEnds m hφ
  obtain ⟨η, -, hη⟩ := exists_turn_sign_eq_mul hm (hsys _ hm)
    (hsys _ (isGenericEnds_turnedEnds hm))
  obtain rfl : η = σ₀ := IsTurnModelSign.unique hφ (hsys _ hφ) (fun k hk hk' B f hB hf => by
    rw [hη k hk hk' _ _ (isRectanglePotential_rotated (pos_of_fifth_le hk').ne' m hB) (by
      rw [← gaugeOperator_rotation_model hk' m hB]
      exact (isRectangleFraming_gaugeBorder _ _).2 hf), hrot φ m hφ _ hk' B f hB hf]) hσ
  exact hη

/-- **The variation at shifted gauges**: when whole turns across the strip keep the systems, the
signs of the turn at the shift `n` of a rectangle of odd parity and at the shift `n'` of the
rectangle with a disc of odd index glued at the first vertex, times that of the half turn on the
disc, make minus one. -/
theorem turnModelSign_mul_eq [NeZero d] (hs : IsSignSystem s)
    (hrot : ∀ (φ : Fin 4 → Fin d → ℝ) (n : ℤ), IsGenericEnds φ → ∀ (H : ℝ) (hH : 1 / 5 ≤ H)
      (B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (b : RectangleBorder d hH),
      IsRectanglePotential H φ B → IsRectangleFraming b (rectangleModelMap hH B) →
        sgn (rotatedEnds n φ) H hH (rotatedTerm n B)
            (gaugeBorder hH (isInvertibleGauge_rotationField H d n) b) = sgn φ H hH B b)
    {a' a b c p p' : Fin d → ℝ} {n n' : ℤ} (ha' : IsGeneric a') (ha : IsGeneric a)
    (hb : IsGeneric b) (hc : IsGeneric c) (hp : IsGeneric p)
    (hshift : p' = shiftEnd (n' - n) p)
    (hrigid : endParity a + endParity b + endParity c + endParity p = 1)
    (hdisc : endParity a' + endParity a = 1) {σ σ' c₀ : ℤ}
    (hσ : IsTurnModelSign n ![a, b, c, p] (sgn ![a, b, c, p])
      (sgn (turnedEnds (rotatedEnds n ![a, b, c, p]))) σ)
    (hσ' : IsTurnModelSign n' ![a', b, c, p'] (sgn ![a', b, c, p'])
      (sgn (turnedEnds (rotatedEnds n' ![a', b, c, p']))) σ')
    (hflip : ∀ S g, IsPotential a' (shiftEnd (n' - n) a) S → IsModelFraming g S →
      s (-shiftEnd (n' - n) a) (-a') (flipField S) (g.transport (flipOut d) (flipBack d)) =
        c₀ * s a' (shiftEnd (n' - n) a) S g) :
    σ' * σ * c₀ = -1 := by
  subst hshift
  have hrot' : ∀ {q : Fin d → ℝ} {m : ℤ} (r : Fin d → ℝ),
      rotatedEnds m ![q, b, c, r] = ![shiftEnd (-m) q, b, c, shiftEnd (-m) r] := fun r => by
    funext j
    fin_cases j <;> simp [rotatedEnds]
  have hshifts : shiftEnd (-n') (shiftEnd (n' - n) p) = shiftEnd (-n) p := by
    rw [shiftEnd_add]
    congr 1
    ring
  have hA := isGenericEnds_vec ha hb hc hp
  have hA' := isGenericEnds_vec ha' hb hc (isGeneric_shiftEnd (n' - n) hp)
  have g₀ := isGeneric_shiftEnd (-n') ha'
  have g₁ := isGeneric_shiftEnd (-n) ha
  have g₃ := isGeneric_shiftEnd (-n) hp
  have e := hσ.potentialTurnSign hsys hrot hA
  have e' := hσ'.potentialTurnSign hsys hrot hA'
  rw [hrot'] at e e'
  rw [hshifts] at e'
  refine turnSign_mul_eq hsys hfirst hlast g₀ g₁ hb hc g₃ ?_ ?_ e e' ?_
  · rwa [endParity_shiftEnd, endParity_shiftEnd]
  · rwa [endParity_shiftEnd, endParity_shiftEnd]
  · have h := flipSign_shiftEnd hs ha' (isGeneric_shiftEnd (n' - n) ha) (-n') hflip
    rwa [shiftEnd_add, show -n' + (n' - n) = -n by ring] at h

end FloerTheory.RectangleSigns

end
