/-
The signs of half turned discs at the outer vertices from the signs of the turns.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Normalised.TurnVariation
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.DiscSignHalfTurn
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.TurnLoop
import Canon.Lemmas.FloerApplications.Signs.Triangle.NormalForm.GlueSystem

/-!
# Half turned discs at the outer vertices

A disc of index one at the first or last vertex of an isolated rectangle joins it to a class of
index zero.  With the normalised system the signs of the turn at the shifts of the two and the
sign of the half turn between the ends of the disc multiply to minus one, so the disc half turned
has its sign times the two signs of the turn (Ozsváth and Szabó, *Holomorphic disks and
topological invariants for closed three-manifolds*, §8.4.3, with signs).

## Main results

* `FloerTheory.RectangleSigns.flipSign_symm`: the half turn of the reversed ends has the same sign.
* `FloerTheory.RectangleSigns.isTurnModelSign_round`: the turn from the fourth frame to the first has
  the product of the signs of the turn and of the two turns before it.
* `FloerTheory.RectangleSigns.diskSign_halfTurn_first`: **the disc at the first vertex**.
* `FloerTheory.RectangleSigns.diskSign_halfTurn_last`: **the disc at the last vertex**.
-/

open Set HeegaardFloer SingularInstanton FloerAnalysis FloerAnalysis.Orientation
open FarFloer.Signs
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerTheory.RectangleSigns

variable {d : ℕ}

/-- **The half turn back has the same sign.** -/
theorem flipSign_symm {s : (Fin d → ℝ) → (Fin d → ℝ) → SignFunction d} {e e' : Fin d → ℝ}
    (he : IsGeneric e) (he' : IsGeneric e') {c : ℤ} (hc : c = 1 ∨ c = -1)
    (h : ∀ S g, IsPotential e e' S → IsModelFraming g S →
      s (-e') (-e) (flipField S) (g.transport (flipOut d) (flipBack d)) = c * s e e' S g) :
    ∀ S g, IsPotential (-e') (-e) S → IsModelFraming g S →
      s e e' (flipField S) (g.transport (flipOut d) (flipBack d)) = c * s (-e') (-e) S g := by
  intro S g hS hg
  have hS' : IsPotential e e' (flipField S) := by simpa using isPotential_flip hS
  have hm := isGeneric_neg he
  have hm' := isGeneric_neg he'
  have hg' : IsModelFraming (g.transport (flipOut d) (flipBack d)) (flipField S) :=
    (flipChange d).isFraming
      ⟨((stripModel d).realises _ _ _ hm' hm hS).isLinearMap,
        fun u hu => ((stripModel d).realises _ _ _ hm' hm hS).mapsTo ⟨u, hu⟩,
        fun u hu => FarFloer.Signs.modelOperator_flip hu⟩ hg
  have e₁ := h _ _ hS' hg'
  rw [flipField_flipField, transport_flip_flip] at e₁
  rcases hc with rfl | rfl <;> linarith

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Ta Tb Tc Td : Set X}

/-- The angles of the quadruple turned three times. -/
theorem angles_turned_thrice (F : FramedQuadruple (d := d) Ta Tb Tc Td) (x y z v : X) (m : ℤ) :
    F.turned.turned.turned.angles v x y z m = ![-F.acd.ac.angle v, F.abc.ab.angle x,
      F.abc.bc.angle y, shiftEnd m (-F.acd.bc.angle z)] := by
  funext j
  fin_cases j <;> simp [FramedQuadruple.angles, FramedQuadruple.turned, FramedQuadruple.bcd,
    reversedTori]

/-- A further turn gives back the angles. -/
theorem turnedEnds_rotatedEnds_turned_thrice (F : FramedQuadruple (d := d) Ta Tb Tc Td)
    (x y z v : X) (m : ℤ) :
    turnedEnds (rotatedEnds m (F.turned.turned.turned.angles v x y z m)) =
      F.angles x y z v m := by
  rw [turnedEnds_rotatedEnds_angles]
  funext j
  fin_cases j <;> simp [FramedQuadruple.angles, FramedQuadruple.turned, FramedQuadruple.bcd,
    reversedTori]

/-- **The turn from the fourth frame back to the first.**  Its sign is the product of those of the
turn to the second frame and of two turns from there to the fourth. -/
theorem isTurnModelSign_round {F : FramedQuadruple (d := d) Ta Tb Tc Td}
    {sgn : (Fin 4 → Fin d → ℝ) → ∀ H : ℝ, ∀ hH : 1 / 5 ≤ H,
      (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → RectangleBorder d hH → ℤ}
    (hsys : ∀ φ, IsGenericEnds φ → IsRectangleSignSystem φ (sgn φ)) {x y z v : X}
    (hx : x ∈ Ta ∩ Tb) (hy : y ∈ Tb ∩ Tc) (hz : z ∈ Tc ∩ Td) (hv : v ∈ Ta ∩ Td) {n σ₀₁ σ₁₃ : ℤ}
    (h₀₁ : IsTurnModelSign n (F.angles x y z v n) (sgn (F.angles x y z v n))
      (sgn (F.turned.angles y z v x n)) σ₀₁)
    (h₁₃ : IsDoubleTurnModelSign n (F.turned.angles y z v x n) (sgn (F.turned.angles y z v x n))
      (sgn (F.turned.turned.turned.angles v x y z n)) σ₁₃) :
    IsTurnModelSign n (F.turned.turned.turned.angles v x y z n)
      (sgn (F.turned.turned.turned.angles v x y z n)) (sgn (F.angles x y z v n)) (σ₀₁ * σ₁₃) := by
  have hφ := F.isGenericEnds_angles hx hy hz hv n
  have hφ₃ : IsGenericEnds (F.turned.turned.turned.angles v x y z n) :=
    F.turned.turned.turned.isGenericEnds_angles ⟨hv.2, hv.1⟩ hx hy ⟨hz.2, hz.1⟩ n
  have hround := turnedEnds_rotatedEnds_turned_thrice F x y z v n
  obtain ⟨σ₃₀, hu, h₃₀⟩ := exists_isTurnModelSign (n := n) hφ₃ (hsys _ hφ₃)
    (hsys _ (isGenericEnds_rotatedEnds n hφ₃))
    (hsys _ (isGenericEnds_turnedEnds (isGenericEnds_rotatedEnds n hφ₃)))
  rw [hround] at h₃₀
  have e : turnedEnds (turnedEnds (cornerRotatedEnds n (turnedEnds
      (rotatedEnds n (F.angles x y z v n))))) = F.turned.turned.turned.angles v x y z n := by
    rw [angles_turned_thrice, turnedEnds_rotatedEnds_angles, FramedQuadruple.angles_turned]
    funext j i
    fin_cases j <;> simp [turnedEnds, cornerRotatedEnds, shiftEnd]
    all_goals split <;> simp
    all_goals ring
  have hh : (1 / 5 : ℝ) ≤ 1 / 5 := le_rfl
  have hh' : (1 / 5 : ℝ) ≤ dualHeight (1 / 5) :=
    (SignedRectangles.fifth_lt_dualHeight (by norm_num) hh).le
  have key := turnLoop_sign_eq_one hh hh' hφ ((hsys _ hφ).model _ hh)
    (exists_rectanglePotential (F.abc.ab.angle x) (F.abc.bc.angle y) (F.acd.bc.angle z)
      (shiftEnd n (F.acd.ac.angle v)) hh)
    h₀₁ (by rwa [turnedEnds_rotatedEnds_angles]) (by rwa [e])
  rwa [show σ₀₁ * σ₁₃ = σ₃₀ by rcases hu with rfl | rfl <;> linarith]

variable [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] [T2Space X] [NeZero d]
  {F : FramedQuadruple (d := d) Ta Tb Tc Td}
  {s : (Fin d → ℝ) → (Fin d → ℝ) → SignFunction d}
  {sgn : (Fin 4 → Fin d → ℝ) → ∀ H : ℝ, ∀ hH : 1 / 5 ≤ H,
    (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → RectangleBorder d hH → ℤ}
  (hs : IsSignSystem s) (hins : IsNormalised s)
  (hsys : ∀ φ, IsGenericEnds φ → IsRectangleSignSystem φ (sgn φ))
  (hfirst : ∀ (a' a b c e : Fin d → ℝ), IsGeneric a' → IsGeneric a → IsGeneric b → IsGeneric c →
    IsGeneric e → ∀ H (hH : 1 / 5 ≤ H), IsVertexSign (-1) hH ![a, b, c, e] ![a', b, c, e] a' a
      (s a' a) (sgn ![a, b, c, e] H hH) (sgn ![a', b, c, e] H hH)
      ((-1) ^ ((endParity a + endParity b + endParity c + endParity e) *
        (endParity a' + endParity a)).val))
  (hlast : ∀ (a b c e e' : Fin d → ℝ), IsGeneric a → IsGeneric b → IsGeneric c → IsGeneric e →
    IsGeneric e' → ∀ H (hH : 1 / 5 ≤ H), IsVertexSign 1 hH ![a, b, c, e] ![a, b, c, e'] e e'
      (s e e') (sgn ![a, b, c, e] H hH) (sgn ![a, b, c, e'] H hH) 1)
  (hrot : ∀ (φ : Fin 4 → Fin d → ℝ) (n : ℤ), IsGenericEnds φ → ∀ (H : ℝ) (hH : 1 / 5 ≤ H)
    (B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (b : RectangleBorder d hH),
    IsRectanglePotential H φ B → IsRectangleFraming b (rectangleModelMap hH B) →
      sgn (rotatedEnds n φ) H hH (rotatedTerm n B)
          (gaugeBorder hH (isInvertibleGauge_rotationField H d n) b) = sgn φ H hH B b)
  {P P' : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
include hs hins hsys hfirst hlast hrot

/-- **The disc at the first vertex.**  Half turned, a disc from the first vertex `x` of a class of
index zero to that of an isolated rectangle has its sign times the two signs of the turn. -/
theorem diskSign_halfTurn_first (hF : F.ExtendsLocally) {x x' : ↥(Ta ∩ Tb)} {y z v : X}
    (hy : y ∈ Tb ∩ Tc) (hz : z ∈ Tc ∩ Td) (hv : v ∈ Ta ∩ Td) {n n' : ℤ}
    (hn : levelSum F.acd.ac v - levelSum F.abc.ab x' - levelSum F.abc.bc y -
      levelSum F.acd.bc z + 2 * n = -1 + 2 * d)
    (hn' : levelSum F.acd.ac v - levelSum F.abc.ab x - levelSum F.abc.bc y -
      levelSum F.acd.bc z + 2 * n' = 2 * d)
    {σ σ' : ℤ}
    (hσ : IsTurnModelSign n (F.angles x' y z v n) (sgn (F.angles x' y z v n))
      (sgn (F.turned.angles y z v x' n)) σ)
    (hσ' : IsTurnModelSign n' (F.angles x y z v n') (sgn (F.angles x y z v n'))
      (sgn (F.turned.angles y z v x n')) σ')
    (hP : ∀ J ∈ P, IsTamedPath Ta Tb J) (hP' : ∀ J ∈ P', IsTamedPath Tb Ta J)
    (h' : MapsTo revPath P' P) {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} (hJ : J ∈ P)
    (hJ' : revPath J ∈ P') (φ : WhitneyClass Ta Tb (x : X) x')
    (O : Set C(Metric.closedBall (0 : ℂ) 1, X)) :
    (orientationOfSigns hs hins (F := reversedTori F.abc.ab) hF.1.1.symm hP').diskSign
        (x := swapPoint Ta Tb x') (y := swapPoint Ta Tb x) (revPath J) (Duality.classEquiv φ)
        (Duality.halfTurn '' O) =
      σ' * σ * (orientationOfSigns hs hins hF.1.1 hP).diskSign J φ O := by
  have gx := F.abc.ab.isGeneric x x.2
  have gx' := F.abc.ab.isGeneric x' x'.2
  have gk := isGeneric_shiftEnd (n' - n) gx'
  obtain ⟨c, hc, hflip⟩ := exists_flipSign gx gk (hs.isModelSign _ _ gx gk)
    (hs.isModelSign _ _ (isGeneric_neg gk) (isGeneric_neg gx))
  rw [← turnedEnds_rotatedEnds_angles] at hσ hσ'
  have hrigid : endParity (F.abc.ab.angle x') + endParity (F.abc.bc.angle y) +
      endParity (F.acd.bc.angle z) + endParity (shiftEnd n (F.acd.ac.angle v)) = 1 := by
    rw [endParity_shiftEnd]
    exact sum_endParity_of_index (k := n) (by simp only [levelSum] at hn; omega)
  have hdisc : endParity (F.abc.ab.angle x) + endParity (F.abc.ab.angle x') = 1 := by
    have h : levelSum F.abc.ab (x' : X) + levelSum F.abc.ab (x : X) =
        1 + 2 * (levelSum F.abc.ab (x : X) + n - n') := by omega
    have h₂ : (2 : ZMod 2) = 0 := rfl
    have e := congrArg (fun m : ℤ => (m : ZMod 2)) h
    simp only [levelSum] at e
    push_cast at e
    rw [h₂, zero_mul, add_zero] at e
    simp only [endParity]
    push_cast
    linear_combination e
  have key := turnModelSign_mul_eq hsys hfirst hlast hs hrot gx gx' (F.abc.bc.isGeneric y hy)
    (F.acd.bc.isGeneric z hz) (isGeneric_shiftEnd n (F.acd.ac.isGeneric v hv))
    (p' := shiftEnd n' (F.acd.ac.angle v)) (by rw [shiftEnd_add, sub_add_cancel]) hrigid hdisc
    hσ hσ' hflip
  have hc' : -c = σ' * σ := by rcases hc with rfl | rfl <;> linarith
  have hk : levelSum F.abc.ab (x' : X) - levelSum F.abc.ab (x : X) + 2 * (n' - n) = 1 := by omega
  have h := diskSign_halfTurn_eq hs hins (F := F.abc.ab) hF.1.1 hF.1.1.symm hP hP' h'
    (k := n' - n) hk hc hflip hJ hJ' φ O
  rw [hc'] at h
  exact h

/-- **The disc at the last vertex.**  Half turned, a disc from the last vertex `v'` of an isolated
rectangle to that of a class of index zero has its sign times the two signs of the turn that ends
the round of four. -/
theorem diskSign_halfTurn_last (hF : F.ExtendsLocally) {v' v : ↥(Ta ∩ Td)} {x y z : X}
    (hx : x ∈ Ta ∩ Tb) (hy : y ∈ Tb ∩ Tc) (hz : z ∈ Tc ∩ Td) {n n' : ℤ}
    (hn : levelSum F.acd.ac v' - levelSum F.abc.ab x - levelSum F.abc.bc y -
      levelSum F.acd.bc z + 2 * n = -1 + 2 * d)
    (hn' : levelSum F.acd.ac v - levelSum F.abc.ab x - levelSum F.abc.bc y -
      levelSum F.acd.bc z + 2 * n' = 2 * d)
    {σ σ' : ℤ}
    (hσ : IsTurnModelSign n (F.turned.turned.turned.angles v' x y z n)
      (sgn (F.turned.turned.turned.angles v' x y z n)) (sgn (F.angles x y z v' n)) σ)
    (hσ' : IsTurnModelSign n' (F.turned.turned.turned.angles v x y z n')
      (sgn (F.turned.turned.turned.angles v x y z n')) (sgn (F.angles x y z v n')) σ')
    (hP : ∀ J ∈ P, IsTamedPath Ta Td J) (hP' : ∀ J ∈ P', IsTamedPath Td Ta J)
    (h' : MapsTo revPath P' P) {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} (hJ : J ∈ P)
    (hJ' : revPath J ∈ P') (φ : WhitneyClass Ta Td (v' : X) v)
    (O : Set C(Metric.closedBall (0 : ℂ) 1, X)) :
    (orientationOfSigns hs hins (F := reversedTori F.acd.ac) hF.2.1.2.2.symm hP').diskSign
        (x := swapPoint Ta Td v) (y := swapPoint Ta Td v') (revPath J) (Duality.classEquiv φ)
        (Duality.halfTurn '' O) =
      σ' * σ * (orientationOfSigns hs hins hF.2.1.2.2 hP).diskSign J φ O := by
  have gv := F.acd.ac.isGeneric v v.2
  have gv' := F.acd.ac.isGeneric v' v'.2
  have gx := F.abc.ab.isGeneric x hx
  have gz := F.acd.bc.isGeneric z hz
  have gk := isGeneric_shiftEnd (n' - n) gv
  obtain ⟨c, hc, hflip⟩ := exists_flipSign gv' gk (hs.isModelSign _ _ gv' gk)
    (hs.isModelSign _ _ (isGeneric_neg gk) (isGeneric_neg gv'))
  -- the same half turn between the ends of the turned frame
  have hflip' : ∀ S g, IsPotential (-F.acd.ac.angle v) (shiftEnd (n' - n) (-F.acd.ac.angle v')) S →
      IsModelFraming g S →
        s (-shiftEnd (n' - n) (-F.acd.ac.angle v')) (- -F.acd.ac.angle v) (flipField S)
            (g.transport (flipOut d) (flipBack d)) =
          c * s (-F.acd.ac.angle v) (shiftEnd (n' - n) (-F.acd.ac.angle v')) S g := by
    have e : ∀ a : Fin d → ℝ, shiftEnd (n' - n) (-shiftEnd (n' - n) a) = -a := fun a => by
      rw [← shiftEnd_neg_neg, shiftEnd_add, add_neg_cancel, shiftEnd_zero]
    have h := flipSign_shiftEnd hs (isGeneric_neg gk) (isGeneric_neg gv') (c := c) (n' - n)
      (by simpa only [neg_neg] using flipSign_symm gv' gk hc hflip)
    simpa only [e] using h
  rw [← turnedEnds_rotatedEnds_turned_thrice F, angles_turned_thrice F] at hσ
  rw [← turnedEnds_rotatedEnds_turned_thrice F, angles_turned_thrice F] at hσ'
  have hneg := endParity_neg_add gv' gz
  have hrigid : endParity (-F.acd.ac.angle v') + endParity (F.abc.ab.angle x) +
      endParity (F.abc.bc.angle y) + endParity (shiftEnd n (-F.acd.bc.angle z)) = 1 := by
    rw [endParity_shiftEnd]
    have h := sum_endParity_of_index (a := F.abc.ab.angle x) (b := F.abc.bc.angle y)
      (c := F.acd.bc.angle z) (e := F.acd.ac.angle v') (k := n)
      (by simp only [levelSum] at hn; omega)
    linear_combination h + hneg
  have hdisc : endParity (-F.acd.ac.angle v) + endParity (-F.acd.ac.angle v') = 1 := by
    rw [endParity_neg_add gv gv']
    have h : levelSum F.acd.ac (v' : X) + levelSum F.acd.ac (v : X) =
        1 + 2 * (levelSum F.acd.ac (v' : X) - n' + n) := by omega
    have h₂ : (2 : ZMod 2) = 0 := rfl
    have e := congrArg (fun m : ℤ => (m : ZMod 2)) h
    simp only [levelSum] at e
    push_cast at e
    rw [h₂, zero_mul, add_zero] at e
    simp only [endParity]
    push_cast
    linear_combination e
  have key := turnModelSign_mul_eq hsys hfirst hlast hs hrot (isGeneric_neg gv) (isGeneric_neg gv')
    gx (F.abc.bc.isGeneric y hy) (isGeneric_shiftEnd n (isGeneric_neg gz))
    (p' := shiftEnd n' (-F.acd.bc.angle z)) (by rw [shiftEnd_add, sub_add_cancel]) hrigid hdisc
    hσ hσ' hflip'
  have hc' : -c = σ' * σ := by rcases hc with rfl | rfl <;> linarith
  have hk : levelSum F.acd.ac (v : X) - levelSum F.acd.ac (v' : X) + 2 * (n' - n) = 1 := by omega
  have h := diskSign_halfTurn_eq hs hins (F := F.acd.ac) hF.2.1.2.2 hF.2.1.2.2.symm hP hP' h'
    (k := n' - n) hk hc hflip hJ hJ' φ O
  rw [hc'] at h
  exact h

end FloerTheory.RectangleSigns

end
