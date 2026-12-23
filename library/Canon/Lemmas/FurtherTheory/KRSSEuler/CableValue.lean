/-
Satellite values of rows as traces of cable words with a symmetriser.
-/
import Canon.Lemmas.FurtherTheory.KRSSEuler.Compare
import Canon.Lemmas.FoamCategories.KRSS.CableBraid
import Canon.Lemmas.Homfly.Satellite.SpecialCable
import Canon.Lemmas.Homfly.SymmetricColoured.SatelliteValue
import Canon.Lemmas.QuantumInvariant.TypeACabling.BundleBraid

/-!
# Satellite values of rows and cable words

For a knot of framing zero presented by a word, the image of the satellite value of a row is a
multiple of the trace of the cable word with the symmetriser on its first block, the multiple
depending only on the row.

## Main results

* `FurtherTheory.KRSSEuler.cableBraid_const`: the cable is the braid of the cable word.
* `FurtherTheory.KRSSEuler.map_satelliteValue_eq`: the value.
-/

noncomputable section

namespace FurtherTheory.KRSSEuler

open Braid hiding cableWord
open Homfly QuantumInvariant Soergel QuiverSeries.SkeinModel KnotsQuivers ArtinFamily
  Homfly.ColumnColoured
open scoped Manifold

variable {n r : ℕ}

/-- The cable of a negative letter reads the cable of the positive one backwards. -/
theorem cableWord_cons_false (i : Fin (n - 1)) (w : List (Fin (n - 1) × Bool)) :
    cableWord r ((i, false) :: w) = FreeGroup.invRev (cableLetter r n i) ++ cableWord r w := by
  simp only [cableWord, List.flatMap_cons, Bool.false_eq_true, if_false, FreeGroup.invRev,
    List.map_reverse, List.append_cancel_right_eq, List.reverse_inj]
  refine List.map_congr_left fun y hy => Prod.ext rfl ?_
  simp only [cableLetter, List.mem_flatMap, List.mem_map] at hy
  obtain ⟨a, -, b, -, rfl⟩ := hy
  rfl

/-- The offset of a bundle among bundles of `r` strands. -/
theorem bundleOffset_const {n : ℕ} (j : ℕ) (hj : j ≤ n) :
    bundleOffset (id : ℕ → ℕ) (fun _ : Fin n => r) j = r * j := by
  simp only [bundleOffset, id_eq, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, smul_eq_mul]
  rw [Fin.card_filter_val_lt, min_eq_right hj, mul_comm]

/-- **The cable by `r` strands is the braid of the cable word.** -/
theorem cableBraid_const (hN : ∑ _a : Fin n, r = n * r) :
    ∀ (w : List (Fin (n - 1) × Bool)) (e : Fin n ≃ Fin n),
      cableBraid (fun _ => r) hN w e = BraidGroup.mk (n * r) (FreeGroup.mk (cableWord r w))
  | [], _ => (map_one _).symm
  | (i, b) :: w, e => by
    have h : ∀ e : Fin n ≃ Fin n, cableStep (fun _ => r) hN e (i, true) =
        BraidGroup.mk (n * r) (FreeGroup.mk (cableLetter r n i)) := fun e => by
      rw [FoamCat.mk_cableLetter]
      refine (cableStep_true (id : ℕ → ℕ) (fun _ : Fin n => r) hN e i).trans ?_
      rw [cableGen_def, bundleBraid,
        show ((fun _ : Fin n => r) ∘ e.symm) = fun _ => r from rfl,
        bundleOffset_const i.val (by omega)]
      rfl
    rw [cableBraid, cableBraid_const hN w]
    cases b
    · rw [show cableStep (fun _ => r) hN e (i, false) =
        (cableStep (fun _ => r) hN (e.trans (slotSwap i)) (i, true))⁻¹ by
          rw [cableStep, cableStep, cond_false, cond_true,
            show (e.trans (slotSwap i)).trans (slotSwap i) = e from Equiv.ext fun x => by
              simp [slotSwap]],
        h, ← map_inv, ← map_mul, FreeGroup.inv_mk, FreeGroup.mul_mk, cableWord_cons_false]
    · rw [h, ← map_mul, FreeGroup.mul_mk]
      simp [cableWord]

variable {F : Type*} [Field F] {ι : LaurentSeries (LaurentPolynomial ℤ) →+* F} {A Q : Fˣ}
  {v s : Fˣ}

/-- **The symmetriser moved along a cycle.**  The trace of an element in one cable times the
cable of a word with one cycle does not depend on the cable. -/
theorem skeinTrace_shiftAlg_cable {N : ℕ} (hN : ∑ _a : Fin n, r = N)
    {u : List (Fin (n - 1) × Bool)} (hcyc : ∀ i j : Fin n, (strandPerm u).SameCycle i j)
    (X : skeinAlg s r) (a b : Fin n) :
    skeinTrace 1 v s N (SkeinAlgebra.shiftAlg _ _ (cableOffset (fun _ => r) (Equiv.refl _) a)
          (cableOffset_add_le hN _ _) X *
        SkeinAlgebra.ofBraid _ _ (cableBraid (fun _ => r) hN u (Equiv.refl _))) =
      skeinTrace 1 v s N (SkeinAlgebra.shiftAlg _ _ (cableOffset (fun _ => r) (Equiv.refl _) b)
          (cableOffset_add_le hN _ _) X *
        SkeinAlgebra.ofBraid _ _ (cableBraid (fun _ => r) hN u (Equiv.refl _))) := by
  obtain ⟨k, rfl⟩ := (hcyc a b).exists_nat_pow_eq
  induction k with
  | zero => rfl
  | succ k ih =>
    refine ih.trans ?_
    set c := (strandPerm u ^ k) a
    have hc : (strandPerm u ^ (k + 1)) a = strandPerm u c := by
      rw [pow_succ', Equiv.Perm.mul_apply]
    rw [SkeinAlgebra.shiftAlg_mul_ofBraid _ _ (cableOffset_add_le hN (Equiv.refl _) c)
      (cableOffset_add_le hN (Equiv.refl _) (strandPerm u c)) (fun β => ?_) X,
      skeinTrace_mul_comm]
    · simp only [hc]
    · have h := shiftHom_mul_cableBraid (fun _ => r) hN u (Equiv.refl _) c β
      simp only [cableOffset_trans_strandPerm (fun _ => r) u (fun _ => rfl)] at h
      exact h.eq.symm

/-- The trace of the cable of a word times the symmetriser in one cable. -/
theorem skeinTrace_shiftAlg_rowSym (hn : 0 < n) {u : List (Fin (n - 1) × Bool)}
    (hcyc : ∀ i j : Fin n, (strandPerm u).SameCycle i j) (j : Fin n) :
    skeinTrace 1 v s (∑ _a : Fin n, r)
        (SkeinAlgebra.shiftAlg _ _ (cableOffset (fun _ => r) (Equiv.refl _) j)
            (cableOffset_add_le rfl _ _) (rowSym s r) *
          SkeinAlgebra.ofBraid _ _ (cableBraid (fun _ => r) rfl u (Equiv.refl _))) =
      symTrace v s r (n * r) (BraidGroup.mk (n * r) (FreeGroup.mk (cableWord r u))) := by
  have e : ∀ N (hN : ∑ _a : Fin n, r = N),
      symTrace v s r (∑ _a : Fin n, r) (cableBraid (fun _ => r) rfl u (Equiv.refl _)) =
        symTrace v s r N (cableBraid (fun _ => r) hN u (Equiv.refl _)) := by
    rintro _ rfl
    rfl
  rw [← cableBraid_const (by simp) u (Equiv.refl _), ← e _ (by simp),
    symTrace_of_le (by simpa using Nat.le_mul_of_pos_left r hn),
    skeinTrace_shiftAlg_cable rfl hcyc (rowSym s r) j ⟨0, hn⟩, skeinTrace_mul_comm]
  refine congrArg (fun x => skeinTrace 1 v s _ (_ * x)) ?_
  have h0 : cableOffset (fun _ : Fin n => r) (Equiv.refl _) ⟨0, hn⟩ = 0 :=
    Finset.sum_eq_zero fun k _ => absurd k.isLt (Nat.not_lt_zero _)
  simp only [h0]
  rfl

variable {Θ : AQField →+* F}

/-- The image of `q` is transcendental. -/
theorem transcendental_map_q (hΘq : Θ AQField.q = ((-Q⁻¹ : Fˣ) : F)) :
    Transcendental ℤ ((-Q⁻¹ : Fˣ) : F) := by
  rintro ⟨f, hf, h⟩
  apply SymColour.transcendental_q
  refine ⟨f, hf, Θ.injective ?_⟩
  rw [map_zero, ← h, ← hΘq]
  exact (Polynomial.hom_eval₂ f _ Θ _).trans
    (congrArg (fun g => f.eval₂ g (Θ AQField.q)) (Subsingleton.elim _ _))

/-- The quasi-idempotent of Aiston and Morton at `x = 1` and a transcendental parameter. -/
theorem exists_smul_mul_self_one {E : Type*} [Field E] [CharZero E] {p : Eˣ}
    (hp : Transcendental ℤ (p : E)) (μ : YoungDiagram) :
    braidSkeinClass ((1 : Eˣ) : E)⁻¹ ((p : E) - (p : E)⁻¹) μ.cells.card
        (aistonMortonSum 1 p μ) ≠ 0 ∧
      ∃ α : E, α ≠ 0 ∧
        braidSkeinClass ((1 : Eˣ) : E)⁻¹ ((p : E) - (p : E)⁻¹) μ.cells.card
              (aistonMortonSum 1 p μ) *
            braidSkeinClass ((1 : Eˣ) : E)⁻¹ ((p : E) - (p : E)⁻¹) μ.cells.card
              (aistonMortonSum 1 p μ) =
          α • braidSkeinClass ((1 : Eˣ) : E)⁻¹ ((p : E) - (p : E)⁻¹) μ.cells.card
              (aistonMortonSum 1 p μ) := by
  suffices ∀ x z : E, x = ((1⁻¹ : Eˣ) : E) → z = (p : E) - ((p⁻¹ : Eˣ) : E) →
      braidSkeinClass x z μ.cells.card (aistonMortonSum 1 p μ) ≠ 0 ∧
        ∃ α : E, α ≠ 0 ∧
          braidSkeinClass x z μ.cells.card (aistonMortonSum 1 p μ) *
              braidSkeinClass x z μ.cells.card (aistonMortonSum 1 p μ) =
            α • braidSkeinClass x z μ.cells.card (aistonMortonSum 1 p μ) from
    this _ _ (Units.val_inv_eq_inv_val _).symm (by rw [Units.val_inv_eq_inv_val])
  rintro _ z rfl hz
  exact exists_smul_mul_self 1 p hz hp μ

/-- **The value.**  The image of the satellite value of the row is a multiple of the trace of the
cable word with the symmetriser on its first block. -/
theorem map_satelliteValue_eq [CharZero F] (hι : Function.Injective ι)
    (hQ : (Q : F) = ι (HahnSeries.single 1 1))
    (hΘa : Θ AQField.a = A) (hΘq : Θ AQField.q = ((-Q⁻¹ : Fˣ) : F)) {μ : YoungDiagram}
    (hμ : ∀ p ∈ μ, p.1 = 0) (hr : μ.cells.card = r) :
    ∃ c : F, ∀ {n : ℕ} {u : List (Fin (n - 1) × Bool)}
      {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
      {e : Fin 1 → ReshetikhinTuraev.Component u},
      IsFramedClosure u ⟨K.toSphere, fun _ => 0⟩ e →
      (∀ i j : Fin n, (strandPerm u).SameCycle i j) →
      ∀ {L' : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1} {y : AQField}, L'.toLink = K →
        L'.IsSelfLinkingNumber 0 → IsSatelliteValue 1 AQField.a⁻¹ AQField.q L' μ y →
        Θ y = c * symTrace A⁻¹ (-Q⁻¹) r (n * r)
          (BraidGroup.mk (n * r) (FreeGroup.mk (cableWord r u))) := by
  subst hr
  obtain ⟨hne, α₀, -, hα₀⟩ := exists_smul_mul_self_one SymColour.transcendental_q μ
  obtain ⟨hne', α', hα'0, hα'⟩ := exists_smul_mul_self_one (transcendental_map_q hΘq) μ
  have hrow := smul_aistonMortonSum_row (-Q⁻¹) (neg_inv_sq_pow_ne_one hι hQ) hμ hne' hα'
  refine ⟨(Θ α₀)⁻¹ * α', ?_⟩
  intro n u K e hfc hcyc L' y hL hsl hy
  obtain ⟨j, α, -, hα, rfl⟩ := SymColour.exists_eq_cableValue hL hsl hfc hy
  have hn : 0 < n := j.pos
  obtain rfl : α = α₀ := smul_left_injective AQField hne (hα.symm.trans hα₀)
  have hz : (AQField.q : AQField) - ((AQField.q⁻¹ : AQFieldˣ) : AQField) ≠ 0 :=
    SymColour.sub_inv_ne_zero_of_transcendental SymColour.transcendental_q
  have e1 : Units.map (Θ : AQField →* F) AQField.a⁻¹ = A⁻¹ := by
    rw [map_inv]
    exact congrArg _ (Units.ext hΘa)
  have e2 : Units.map (Θ : AQField →* F) AQField.q = -Q⁻¹ := Units.ext hΘq
  rw [map_mul, map_inv₀, SymColour.map_cableTrace 1 AQField.a⁻¹ AQField.q Θ hz
    SymColour.inv_a_sq_ne_one, Homfly.mapRingHom_aistonMortonSum, map_one, e1, e2,
    SymColour.cableTrace_eq, mul_assoc]
  refine congrArg ((Θ α)⁻¹ * ·) ?_
  rw [← smul_inv_smul₀ hα'0 (braidSkeinClass _ _ μ.cells.card _), hrow, map_smul, smul_mul_assoc,
    map_smul, smul_eq_mul, skeinTrace_shiftAlg_rowSym hn hcyc j]

end FurtherTheory.KRSSEuler
