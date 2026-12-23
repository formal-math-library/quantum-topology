/-
The units of the ends of a class of rectangles at the four corners.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.ClassSums.EndSigns.OuterValues
import Canon.Lemmas.FloerTheory.RectangleSigns.Normalised.RotatedOne
import Canon.Lemmas.FurtherProofs.IntegralNaturality.Associativity.TurnExponents

/-!
# The units of the corners

The isolated rectangles of a plumbed family have one sign at all corners, read in the frame itself
above the height a fifth and in the turned one below it.  At the ends of a class of index zero these
signs are those of the ends up to units.  A disc at the second corner contributes the parity of the
first corner, one at the third corner those of the first two and the dimension, and the lower neck a
unit of the parity of the third corner (Ozsváth and Szabó, *Holomorphic disks and topological
invariants for closed three-manifolds*, Theorem 8.16, with signs).

## Main results

* `FurtherProofs.IntegralNaturality.turnSign_second`: discs at the second corner of low
  rectangles.
* `FurtherProofs.IntegralNaturality.diskSign_halfTurn_second`: those of high rectangles.
* `FurtherProofs.IntegralNaturality.doubleTurnSign_third`: discs at the third corner of high
  rectangles.
* `FurtherProofs.IntegralNaturality.diskSign_halfTurn_third`: those of low rectangles.
-/

open Set HeegaardFloer SingularInstanton FloerAnalysis FloerAnalysis.Orientation
open FarFloer.Signs FloerTheory.RectangleSigns
open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherProofs.IntegralNaturality

variable {d : ℕ} {s : (Fin d → ℝ) → (Fin d → ℝ) → SignFunction d}
  {t : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ) → SignFunction d}
  {sgn : (Fin 4 → Fin d → ℝ) → ∀ H : ℝ, ∀ hH : 1 / 5 ≤ H,
    (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → RectangleBorder d hH → ℤ}
  (hsys : ∀ φ, IsGenericEnds φ → IsRectangleSignSystem φ (sgn φ))

include hsys in
/-- **The sign of the turn is unique.** -/
theorem potentialTurnSign_unique {φ : Fin 4 → Fin d → ℝ} (hφ : IsGenericEnds φ)
    {s' : ∀ H : ℝ, ∀ hH : 1 / 5 ≤ H,
      (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → RectangleBorder d hH → ℤ} {η η' : ℤ}
    (h : IsPotentialTurnSign φ (sgn φ) s' η) (h' : IsPotentialTurnSign φ (sgn φ) s' η') :
    η = η' := by
  have hk : (1 / 5 : ℝ) ≤ 1 / 5 := le_rfl
  have hk' : (1 / 5 : ℝ) ≤ dualHeight (1 / 5) :=
    (FloerTheory.SignedRectangles.fifth_lt_dualHeight (by norm_num) hk).le
  obtain ⟨B, f, hB, hf, hu⟩ := exists_rectanglePotential_framing hsys hφ hk'
  have e := (h _ hk hk' B f hB hf).symm.trans (h' _ hk hk' B f hB hf)
  rcases hu with u | u <;> rw [u] at e <;> linarith

/-- The exponent of the sign of the turn at the ends `a`, `b`, `c`, `e`. -/
def turnExponent (e₀ : ZMod 2) (k : (Fin d → ℝ) → ZMod 2) (a b c e : Fin d → ℝ) : ZMod 2 :=
  e₀ + k a + k e + endParity e + (endParity b + endParity c + endParity e) * endParity a +
    (d : ZMod 2) * (endParity e + endParity c)

include hsys in
/-- The sign of two turns is that of the next two, at the ends. -/
theorem doubleTurnSign_eq_ends {e₀ : ZMod 2} {k : (Fin d → ℝ) → ZMod 2}
    (hturn : ∀ a b c e, IsGeneric a → IsGeneric b → IsGeneric c → IsGeneric e → ∀ n σ,
      IsTurnModelSign n ![a, b, c, shiftEnd n e] (sgn ![a, b, c, shiftEnd n e])
        (sgn (turnedEnds (rotatedEnds n ![a, b, c, shiftEnd n e]))) σ →
      σ = (-1) ^ (turnExponent e₀ k a b c e).val) {a b c e : Fin d → ℝ}
    (ha : IsGeneric a) (hb : IsGeneric b) (hc : IsGeneric c) (he : IsGeneric e) {n τ : ℤ}
    (hτ : IsDoubleTurnModelSign n ![b, c, -e, shiftEnd n (-a)] (sgn ![b, c, -e, shiftEnd n (-a)])
      (sgn ![-e, a, b, shiftEnd n (-c)]) τ) :
    τ = (-1) ^ (turnExponent e₀ k a b c e + turnExponent e₀ k (-e) a b (-c)).val := by
  have hφ : IsGenericEnds ![a, b, c, shiftEnd n e] := isGenericEnds_vec ha hb hc (he.shiftEnd n)
  have hφ' : IsGenericEnds ![-e, a, b, shiftEnd n (-c)] :=
    isGenericEnds_vec (isGeneric_neg he) ha hb ((isGeneric_neg hc).shiftEnd n)
  have e₁ : turnedEnds (rotatedEnds n ![a, b, c, shiftEnd n e]) =
      ![b, c, -e, shiftEnd n (-a)] := by
    funext j i
    fin_cases j <;> simp [turnedEnds, rotatedEnds, shiftEnd]
    all_goals split <;> simp
    all_goals ring
  have e₂ : turnedEnds (turnedEnds (cornerRotatedEnds n ![b, c, -e, shiftEnd n (-a)])) =
      ![-e, a, b, shiftEnd n (-c)] := by
    funext j i
    fin_cases j <;> simp [turnedEnds, cornerRotatedEnds, shiftEnd]
    all_goals split <;> simp
    all_goals ring
  obtain ⟨σ, hu, hσ⟩ := exists_isTurnModelSign (n := n) hφ (hsys _ hφ)
    (hsys _ (isGenericEnds_rotatedEnds n hφ))
    (hsys _ (isGenericEnds_turnedEnds (isGenericEnds_rotatedEnds n hφ)))
  obtain ⟨σ', hu', hσ'⟩ := exists_isTurnModelSign (n := n) hφ' (hsys _ hφ')
    (hsys _ (isGenericEnds_rotatedEnds n hφ'))
    (hsys _ (isGenericEnds_turnedEnds (isGenericEnds_rotatedEnds n hφ')))
  have h₁ := hturn _ _ _ _ ha hb hc he n σ hσ
  have h₂ := hturn _ _ _ _ (isGeneric_neg he) ha hb (isGeneric_neg hc) n σ' hσ'
  have e₃ := turnedEnds_loop n ![a, b, c, shiftEnd n e]
  rw [e₁, e₂] at e₃
  rw [e₃] at hσ'
  have hh : (1 / 5 : ℝ) ≤ 1 / 5 := le_rfl
  have hh' : (1 / 5 : ℝ) ≤ dualHeight (1 / 5) :=
    (FloerTheory.SignedRectangles.fifth_lt_dualHeight (by norm_num) hh).le
  have key := turnLoop_sign_eq_one hh hh' hφ ((hsys _ hφ).model _ hh)
    (exists_rectanglePotential a b c (shiftEnd n e) hh) hσ (by rw [e₁]; exact hτ)
    (by rw [e₁, e₂]; exact hσ')
  rw [← neg_one_pow_val_add, ← h₁, ← h₂]
  rcases hu with rfl | rfl <;> rcases hu' with rfl | rfl <;> linarith

section Frames

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Ta Tb Tc Td : Set X}
  {F : FramedQuadruple (d := d) Ta Tb Tc Td} {e₀ : ZMod 2} {k : (Fin d → ℝ) → ZMod 2}
  (hturn : ∀ a b c e, IsGeneric a → IsGeneric b → IsGeneric c → IsGeneric e → ∀ n σ,
    IsTurnModelSign n ![a, b, c, shiftEnd n e] (sgn ![a, b, c, shiftEnd n e])
      (sgn (turnedEnds (rotatedEnds n ![a, b, c, shiftEnd n e]))) σ →
    σ = (-1) ^ (turnExponent e₀ k a b c e).val)
  {x y z v : X} (hx : x ∈ Ta ∩ Tb) (hy : y ∈ Tb ∩ Tc) (hz : z ∈ Tc ∩ Td) (hv : v ∈ Ta ∩ Td)
include hturn hx hy hz hv

/-- The sign of the turn from a frame to the next. -/
theorem turnSign_eq {n σ : ℤ}
    (hσ : IsTurnModelSign n (F.angles x y z v n) (sgn (F.angles x y z v n))
      (sgn (F.turned.angles y z v x n)) σ) :
    σ = (-1) ^ (turnExponent e₀ k (F.abc.ab.angle x) (F.abc.bc.angle y) (F.acd.bc.angle z)
      (F.acd.ac.angle v)).val := by
  rw [← turnedEnds_rotatedEnds_angles] at hσ
  exact hturn _ _ _ _ (F.abc.ab.isGeneric x hx) (F.abc.bc.isGeneric y hy)
    (F.acd.bc.isGeneric z hz) (F.acd.ac.isGeneric v hv) n σ hσ

include hsys in
/-- The sign of three turns is that of the turn back. -/
theorem roundSign_eq {n σ τ : ℤ}
    (hσ : IsTurnModelSign n (F.angles x y z v n) (sgn (F.angles x y z v n))
      (sgn (F.turned.angles y z v x n)) σ)
    (hτ : IsDoubleTurnModelSign n (F.turned.angles y z v x n) (sgn (F.turned.angles y z v x n))
      (sgn (F.turned.turned.turned.angles v x y z n)) τ) :
    σ * τ = (-1) ^ (turnExponent e₀ k (-F.acd.ac.angle v) (F.abc.ab.angle x) (F.abc.bc.angle y)
      (-F.acd.bc.angle z)).val := by
  have h := isTurnModelSign_round hsys hx hy hz hv hσ hτ
  rw [← turnedEnds_rotatedEnds_turned_thrice F, angles_turned_thrice F] at h
  exact hturn _ _ _ _ (isGeneric_neg (F.acd.ac.isGeneric v hv)) (F.abc.ab.isGeneric x hx)
    (F.abc.bc.isGeneric y hy) (isGeneric_neg (F.acd.bc.isGeneric z hz)) n _ h

include hsys in
/-- The sign of two turns is that of the next two. -/
theorem doubleTurnSign_eq {n τ : ℤ}
    (hτ : IsDoubleTurnModelSign n (F.angles x y z v n) (sgn (F.angles x y z v n))
      (sgn (F.turned.turned.angles z v x y n)) τ) :
    τ = (-1) ^ (turnExponent e₀ k (-F.acd.ac.angle v) (F.abc.ab.angle x) (F.abc.bc.angle y)
      (-F.acd.bc.angle z) + turnExponent e₀ k (F.acd.bc.angle z) (-F.acd.ac.angle v)
        (F.abc.ab.angle x) (-F.abc.bc.angle y)).val := by
  rw [FramedQuadruple.angles_turned_turned] at hτ
  have h := doubleTurnSign_eq_ends hsys hturn (isGeneric_neg (F.acd.ac.isGeneric v hv))
    (F.abc.ab.isGeneric x hx) (F.abc.bc.isGeneric y hy) (isGeneric_neg (F.acd.bc.isGeneric z hz))
    (n := n) (τ := τ)
  rw [neg_neg, neg_neg] at h
  exact h hτ

end Frames

section Discs

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X} {G : FramedTori (d := d) Tα Tβ}

/-- Levels of different parities have different parities of angles. -/
theorem endParity_add_of_levels {y y' : X} (h : Even (1 + levelSum G y + levelSum G y')) :
    endParity (G.angle y) + endParity (G.angle y') = 1 := by
  obtain ⟨m, hm⟩ := h
  have e := congrArg (fun n : ℤ => (n : ZMod 2)) hm
  simp only [levelSum] at e
  push_cast at e
  rw [CharTwo.add_self_eq_zero] at e
  simp only [endParity]
  push_cast
  have key : ∀ p q : ZMod 2, 1 + p + q = 0 → p + q = 1 := by decide
  exact key _ _ e

variable [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] [T2Space X] [NeZero d]
  {P P' : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}

/-- **The disc half turned** has the sign of the disc times that of the half turn of its ends. -/
theorem diskSign_halfTurn_eq_exponent (hs : IsSignSystem s) (hins : IsNormalised s)
    {k : (Fin d → ℝ) → ZMod 2} (hk : ∀ n a, IsGeneric a → k (shiftEnd n a) = k a)
    (hflip : ∀ a' a, IsGeneric a' → IsGeneric a → ∀ S g, IsPotential a' a S →
      IsModelFraming g S →
        s (-a) (-a') (flipField S) (g.transport (flipOut d) (flipBack d)) =
          (-1) ^ (k a' + k a + endParity a * (endParity a' + endParity a)).val * s a' a S g)
    (hG : G.ExtendsLocally) {y y' : ↥(Tα ∩ Tβ)} {ε : ℤ}
    (hε : endParity (G.angle y) + endParity (G.angle y') = 1 →
      ε = (-1) ^ (k (G.angle y) + k (G.angle y') + endParity (G.angle y)).val)
    (hP : ∀ J ∈ P, IsTamedPath Tα Tβ J) (hP' : ∀ J ∈ P', IsTamedPath Tβ Tα J)
    (h' : MapsTo revPath P' P) {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} (hJ : J ∈ P)
    (hJ' : revPath J ∈ P') (φ : WhitneyClass Tα Tβ (y : X) y')
    (O : Set C(Metric.closedBall (0 : ℂ) 1, X)) :
    (orientationOfSigns hs hins (F := reversedTori G) hG.symm hP').diskSign
        (x := swapPoint Tα Tβ y') (y := swapPoint Tα Tβ y) (revPath J) (Duality.classEquiv φ)
        (Duality.halfTurn '' O) =
      ε * (orientationOfSigns hs hins hG hP).diskSign J φ O := by
  by_cases h₀ : (orientationOfSigns hs hins hG hP).diskSign J φ O = 0
  · obtain ⟨c, -, hc⟩ := exists_diskSign_halfTurn hs hins hG hG.symm hP hP' h' y y'
    rw [hc J hJ hJ', h₀, mul_zero, mul_zero]
  have he := even_one_add_levels_of_diskSign_ne_zero _ hG hP h₀
  have hp := endParity_add_of_levels he
  obtain ⟨m, hm⟩ : ∃ m : ℤ, levelSum G (y' : X) - levelSum G (y : X) + 2 * m = 1 := by
    obtain ⟨m, hm⟩ := he
    exact ⟨1 + levelSum G (y : X) - m, by omega⟩
  have gy := G.isGeneric y y.2
  have gy' := G.isGeneric y' y'.2
  have h := diskSign_halfTurn_eq hs hins hG hG.symm hP hP' h' hm (c₀ := _)
    (by exact neg_one_pow_eq_or ℤ _) (hflip _ _ gy (gy'.shiftEnd m)) hJ hJ' φ O
  rw [h, hε hp, hk _ _ gy', endParity_shiftEnd]
  congr 1
  have e₁ : ∀ p q r : ZMod 2, p + q = 1 →
      -((-1 : ℤ) ^ (r + q * (p + q)).val) = (-1) ^ (r + p).val := by decide
  exact e₁ _ _ _ hp

end Discs

variable (hneck : ∀ (a b m c e : Fin d → ℝ), IsGeneric a → IsGeneric b → IsGeneric m →
    IsGeneric c → IsGeneric e → IsNeckSign a b m c e (t a b m) (t m c e)
      (fun T => sgn ![a, b, c, e] (2 * (T : ℝ)) (neckHeight_le T)) fun _ => 1)
    (ht : IsTriangleSignSystem s t) (hs : IsSignSystem s) (hins : IsNormalised s)
    (hfirst : ∀ (a' a b c e : Fin d → ℝ), IsGeneric a' → IsGeneric a → IsGeneric b →
      IsGeneric c → IsGeneric e → ∀ H (hH : 1 / 5 ≤ H),
      IsVertexSign (-1) hH ![a, b, c, e] ![a', b, c, e] a' a
        (s a' a) (sgn ![a, b, c, e] H hH) (sgn ![a', b, c, e] H hH)
        ((-1) ^ ((endParity a + endParity b + endParity c + endParity e) *
          (endParity a' + endParity a)).val))
    (hlast : ∀ (a b c e e' : Fin d → ℝ), IsGeneric a → IsGeneric b → IsGeneric c → IsGeneric e →
      IsGeneric e' → ∀ H (hH : 1 / 5 ≤ H), IsVertexSign 1 hH ![a, b, c, e] ![a, b, c, e'] e e'
        (s e e') (sgn ![a, b, c, e] H hH) (sgn ![a, b, c, e'] H hH) 1)

include hsys hneck ht hs hins hfirst hlast

/-- **The signs of shifted turns in closed form.** -/
theorem exists_turnModelExponents :
    ∃ (e₀ r₀ k₀ : ZMod 2) (k : (Fin d → ℝ) → ZMod 2),
      (∀ n a, IsGeneric a → k (shiftEnd n a) = k a) ∧
      (∀ a, IsGeneric a → k (-a) = k₀ + k a + (1 + (d : ZMod 2)) * endParity a) ∧
      (∀ a' a, IsGeneric a' → IsGeneric a → ∀ S g, IsPotential a' a S → IsModelFraming g S →
        s (-a) (-a') (flipField S) (g.transport (flipOut d) (flipBack d)) =
          (-1) ^ (k a' + k a + endParity a * (endParity a' + endParity a)).val * s a' a S g) ∧
      (∀ a b c e, IsGeneric a → IsGeneric b → IsGeneric c → IsGeneric e → ∀ n σ,
        IsTurnModelSign n ![a, b, c, shiftEnd n e] (sgn ![a, b, c, shiftEnd n e])
          (sgn (turnedEnds (rotatedEnds n ![a, b, c, shiftEnd n e]))) σ →
        σ = (-1) ^ (turnExponent e₀ k a b c e).val) ∧
      ∀ a b c, IsGeneric a → IsGeneric b → IsGeneric c → ∀ ρ, IsRotatedTriangleSign t a b c ρ →
        ρ = (-1) ^ (r₀ + k a + k c + endParity c +
          (endParity b + endParity c + (d : ZMod 2)) * endParity a +
            (d : ZMod 2) * endParity c).val := by
  obtain ⟨e₀, r₀, k₀, k, hk, hk₀, hflip, hturn, hrot⟩ :=
    exists_turnExponents hsys hneck ht hs hfirst hlast hins
  refine ⟨e₀, r₀, k₀, k, hk, hk₀, hflip, fun a b c e ha hb hc he n σ hσ => ?_,
    fun a b c ha hb hc ρ hρ => ?_⟩
  · have er : rotatedEnds n ![a, b, c, shiftEnd n e] = ![shiftEnd (-n) a, b, c, e] := by
      funext j
      fin_cases j <;> simp [rotatedEnds, shiftEnd_add, shiftEnd_zero]
    have et : turnedEnds ![shiftEnd (-n) a, b, c, e] = ![b, c, -e, -shiftEnd (-n) a] := by
      funext j
      fin_cases j <;> simp [turnedEnds]
    have h := hσ.potentialTurnSign hsys (fun φ n hφ H hH B b hB hb =>
      sgn_rotated_eq ht hsys hneck hφ n hH hB hb) (isGenericEnds_vec ha hb hc (he.shiftEnd n))
    have ha' := ha.shiftEnd (-n)
    rw [er, et] at h
    have e := potentialTurnSign_unique hsys (isGenericEnds_vec ha' hb hc he) h
      (hturn _ b c e ha' hb hc he)
    rw [hk _ a ha, endParity_shiftEnd] at e
    exact e
  · obtain ⟨R, S, hS, -⟩ := exists_static_trianglePotential a b c
    obtain ⟨f, hf⟩ := exists_isTriangleFraming ha hb hc hS
    have e := (hρ S f hS hf).symm.trans (hrot a b c ha hb hc S f hS hf)
    rcases (ht.isModelSign a b c ha hb hc).eq_one_or _ _ hS hf with u | u <;> rw [u] at e <;>
      linarith

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Ta Tb Tc Td : Set X}
  {F : FramedQuadruple (d := d) Ta Tb Tc Td}

/-- **Two turns that differ in the second corner** differ by the parity of the first. -/
theorem turnSign_second {x y y' z v : X} (hx : x ∈ Ta ∩ Tb) (hy : y ∈ Tb ∩ Tc)
    (hy' : y' ∈ Tb ∩ Tc) (hz : z ∈ Tc ∩ Td) (hv : v ∈ Ta ∩ Td)
    (hdisc : Even (1 + levelSum F.abc.bc y + levelSum F.abc.bc y')) {n n' σ σ' : ℤ}
    (hσ : IsTurnModelSign n (F.angles x y z v n) (sgn (F.angles x y z v n))
      (sgn (F.turned.angles y z v x n)) σ)
    (hσ' : IsTurnModelSign n' (F.angles x y' z v n') (sgn (F.angles x y' z v n'))
      (sgn (F.turned.angles y' z v x n')) σ') :
    σ * σ' = (-1) ^ (endParity (F.abc.ab.angle x)).val := by
  obtain ⟨e₀, r₀, k₀, k, -, -, -, hturn, -⟩ :=
    exists_turnModelExponents hsys hneck ht hs hins hfirst hlast
  have hp := endParity_add_of_levels hdisc
  rw [turnSign_eq hturn hx hy hz hv hσ, turnSign_eq hturn hx hy' hz hv hσ', neg_one_pow_val_add]
  congr 2
  unfold turnExponent
  linear_combination (norm := (ring_nf; reduce_mod_char)) endParity (F.abc.ab.angle x) * hp

/-- **Two double turns that differ in the third corner** differ by the parities of the first two
corners and the dimension. -/
theorem doubleTurnSign_third {x y z z' v : X} (hx : x ∈ Ta ∩ Tb) (hy : y ∈ Tb ∩ Tc)
    (hz : z ∈ Tc ∩ Td) (hz' : z' ∈ Tc ∩ Td) (hv : v ∈ Ta ∩ Td)
    (hdisc : Even (1 + levelSum F.acd.bc z + levelSum F.acd.bc z')) {n n' τ τ' : ℤ}
    (hτ : IsDoubleTurnModelSign n (F.angles x y z v n) (sgn (F.angles x y z v n))
      (sgn (F.turned.turned.angles z v x y n)) τ)
    (hτ' : IsDoubleTurnModelSign n' (F.angles x y z' v n') (sgn (F.angles x y z' v n'))
      (sgn (F.turned.turned.angles z' v x y n')) τ') :
    τ * τ' = (-1) ^ (endParity (F.abc.ab.angle x) + endParity (F.abc.bc.angle y) +
      (d : ZMod 2)).val := by
  obtain ⟨e₀, r₀, k₀, k, -, hk, -, hturn, -⟩ :=
    exists_turnModelExponents hsys hneck ht hs hins hfirst hlast
  have hp := endParity_add_of_levels hdisc
  have gz := F.acd.bc.isGeneric z hz
  have gz' := F.acd.bc.isGeneric z' hz'
  rw [doubleTurnSign_eq hsys hturn hx hy hz hv hτ, doubleTurnSign_eq hsys hturn hx hy hz' hv hτ',
    neg_one_pow_val_add]
  congr 2
  unfold turnExponent
  rw [hk _ gz, hk _ gz', endParity_neg gz, endParity_neg gz',
    endParity_neg (F.acd.ac.isGeneric v hv), endParity_neg (F.abc.bc.isGeneric y hy)]
  linear_combination (norm := (ring_nf; reduce_mod_char)) (endParity (F.abc.ab.angle x) +
    endParity (F.abc.bc.angle y) + (d : ZMod 2)) * hp

variable [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] [T2Space X] [NeZero d]
  {P P' : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}

/-- **The disc at the second vertex.**  Half turned, a disc from the second vertex `y` of a class of
index zero to that of an isolated rectangle has its sign times the two signs of the double turn and
the parity of the first corner. -/
theorem diskSign_halfTurn_second (hF : F.ExtendsLocally) {y y' : ↥(Tb ∩ Tc)} {x z v : X}
    (hx : x ∈ Ta ∩ Tb) (hz : z ∈ Tc ∩ Td) (hv : v ∈ Ta ∩ Td) {m : ℤ}
    (hm : levelSum F.acd.ac v - levelSum F.abc.ab x - levelSum F.abc.bc y' -
      levelSum F.acd.bc z + 2 * m = -1 + 2 * d) {n n' τ τ' : ℤ}
    (hτ : IsDoubleTurnModelSign n (F.angles x y z v n) (sgn (F.angles x y z v n))
      (sgn (F.turned.turned.angles z v x y n)) τ)
    (hτ' : IsDoubleTurnModelSign n' (F.angles x y' z v n') (sgn (F.angles x y' z v n'))
      (sgn (F.turned.turned.angles z v x y' n')) τ')
    (hP : ∀ J ∈ P, IsTamedPath Tb Tc J) (hP' : ∀ J ∈ P', IsTamedPath Tc Tb J)
    (h' : MapsTo revPath P' P) {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} (hJ : J ∈ P)
    (hJ' : revPath J ∈ P') (φ : WhitneyClass Tb Tc (y : X) y')
    (O : Set C(Metric.closedBall (0 : ℂ) 1, X)) :
    (orientationOfSigns hs hins (F := reversedTori F.abc.bc) hF.1.2.1.symm hP').diskSign
        (x := swapPoint Tb Tc y') (y := swapPoint Tb Tc y) (revPath J) (Duality.classEquiv φ)
        (Duality.halfTurn '' O) =
      τ * τ' * (-1) ^ (endParity (F.abc.ab.angle x)).val *
        (orientationOfSigns hs hins hF.1.2.1 hP).diskSign J φ O := by
  obtain ⟨e₀, r₀, k₀, k, hshift, hk, hflip, hturn, -⟩ :=
    exists_turnModelExponents hsys hneck ht hs hins hfirst hlast
  refine diskSign_halfTurn_eq_exponent hs hins hshift hflip hF.1.2.1 (fun hp => ?_) hP hP' h' hJ hJ'
    φ O
  have gy := F.abc.bc.isGeneric _ y.2
  have gy' := F.abc.bc.isGeneric _ y'.2
  have gz := F.acd.bc.isGeneric z hz
  have gv := F.acd.ac.isGeneric v hv
  have hr := sum_endParity_of_index (a := F.abc.ab.angle x) (b := F.abc.bc.angle y')
    (c := F.acd.bc.angle z) (e := F.acd.ac.angle v) (k := m)
    (by simp only [levelSum] at hm; omega)
  rw [doubleTurnSign_eq hsys hturn hx y.2 hz hv hτ, doubleTurnSign_eq hsys hturn hx y'.2 hz hv hτ',
    neg_one_pow_val_add, neg_one_pow_val_add]
  congr 2
  unfold turnExponent
  rw [hk _ gy, hk _ gy', endParity_neg gy, endParity_neg gy', endParity_neg gz, endParity_neg gv]
  linear_combination (norm := (ring_nf; reduce_mod_char)) (endParity (F.acd.ac.angle v) +
    endParity (F.acd.bc.angle z) + 1) * hp + hr

/-- **The disc at the third vertex.**  Half turned, a disc from the third vertex `z` of a class of
index zero to that of an isolated rectangle has its sign times the four signs of the turns to the
fourth frame and the parities of the first two corners and the dimension. -/
theorem diskSign_halfTurn_third (hF : F.ExtendsLocally) {z z' : ↥(Tc ∩ Td)} {x y v : X}
    (hx : x ∈ Ta ∩ Tb) (hy : y ∈ Tb ∩ Tc) (hv : v ∈ Ta ∩ Td) {m : ℤ}
    (hm : levelSum F.acd.ac v - levelSum F.abc.ab x - levelSum F.abc.bc y -
      levelSum F.acd.bc z' + 2 * m = -1 + 2 * d) {n n' σ σ' τ τ' : ℤ}
    (hσ : IsTurnModelSign n (F.angles x y z v n) (sgn (F.angles x y z v n))
      (sgn (F.turned.angles y z v x n)) σ)
    (hτ : IsDoubleTurnModelSign n (F.turned.angles y z v x n) (sgn (F.turned.angles y z v x n))
      (sgn (F.turned.turned.turned.angles v x y z n)) τ)
    (hσ' : IsTurnModelSign n' (F.angles x y z' v n') (sgn (F.angles x y z' v n'))
      (sgn (F.turned.angles y z' v x n')) σ')
    (hτ' : IsDoubleTurnModelSign n' (F.turned.angles y z' v x n')
      (sgn (F.turned.angles y z' v x n')) (sgn (F.turned.turned.turned.angles v x y z' n')) τ')
    (hP : ∀ J ∈ P, IsTamedPath Tc Td J) (hP' : ∀ J ∈ P', IsTamedPath Td Tc J)
    (h' : MapsTo revPath P' P) {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} (hJ : J ∈ P)
    (hJ' : revPath J ∈ P') (φ : WhitneyClass Tc Td (z : X) z')
    (O : Set C(Metric.closedBall (0 : ℂ) 1, X)) :
    (orientationOfSigns hs hins (F := reversedTori F.acd.bc) hF.2.1.2.1.symm hP').diskSign
        (x := swapPoint Tc Td z') (y := swapPoint Tc Td z) (revPath J) (Duality.classEquiv φ)
        (Duality.halfTurn '' O) =
      σ * τ * (σ' * τ') * (-1) ^ (endParity (F.abc.ab.angle x) + endParity (F.abc.bc.angle y) +
          (d : ZMod 2)).val * (orientationOfSigns hs hins hF.2.1.2.1 hP).diskSign J φ O := by
  obtain ⟨e₀, r₀, k₀, k, hshift, hk, hflip, hturn, -⟩ :=
    exists_turnModelExponents hsys hneck ht hs hins hfirst hlast
  refine diskSign_halfTurn_eq_exponent hs hins hshift hflip hF.2.1.2.1 (fun hp => ?_) hP hP' h' hJ
    hJ' φ O
  have gz := F.acd.bc.isGeneric _ z.2
  have gz' := F.acd.bc.isGeneric _ z'.2
  have gv := F.acd.ac.isGeneric v hv
  have hr := sum_endParity_of_index (a := F.abc.ab.angle x) (b := F.abc.bc.angle y)
    (c := F.acd.bc.angle z') (e := F.acd.ac.angle v) (k := m)
    (by simp only [levelSum] at hm; omega)
  rw [roundSign_eq hsys hturn hx hy z.2 hv hσ hτ, roundSign_eq hsys hturn hx hy z'.2 hv hσ' hτ',
    neg_one_pow_val_add, neg_one_pow_val_add]
  congr 2
  unfold turnExponent
  rw [hk _ gz, hk _ gz', endParity_neg gz, endParity_neg gz', endParity_neg gv]
  linear_combination (norm := (ring_nf; reduce_mod_char)) ((d : ZMod 2) +
    endParity (F.acd.ac.angle v) + 1) * hp + hr

end FurtherProofs.IntegralNaturality
