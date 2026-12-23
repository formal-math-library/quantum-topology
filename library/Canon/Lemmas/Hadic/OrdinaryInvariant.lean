/-
The universal invariant of bottom tangles for an ordinary Hopf algebra, seen over a power series
ring on which the variable acts as zero.
-/
import Canon.Hadic.UniversalInvariant
import Canon.Lemmas.Hadic.Linear
import Canon.Lemmas.Hadic.UniversalInvariant
import Canon.Lemmas.Hopf.BeadBaseChange
import Canon.Lemmas.Hopf.TangleBeads

/-!
# The ordinary case of the `h`-adic universal invariant

An algebra `H` over a commutative ring `k` is an algebra over the power series ring `k⟦X⟧` in
which a power series acts through its constant coefficient
(`Hadic.exists_algebra_powerSeries_X_eq_zero`); the variable `h = X` acts as zero.  A Hopf
algebra over `k` is no Hopf algebra over `k⟦X⟧` in this way, since its counit has values in `k`;
but its antipode is linear over `k⟦X⟧` (`Hadic.exists_linearMap_powerSeries_eq`), and the
`h`-adic universal invariant, which takes the antipode, the two-tensor and the balancing element
as plain data, is defined for it.

For such a structure the tensor square and the tensor powers of positive order of `H` over
`k⟦X⟧` are those over `k`, and they are their own completions
(`Hadic.toCompletion_squareBaseChange_bijective`,
`Hadic.toCompletion_powerBaseChange_bijective`).  Under these identifications the `h`-adic
universal invariant of a diagram of a bottom tangle is the algebraic one,
`Hopf.universalInvariant` (`Hadic.universalInvariant_squareBaseChange`).
-/

open PowerSeries TensorProduct Diagram.Sliced

namespace Hadic

variable (k : Type*) [CommRing k]

section Algebraic

variable {A : Type*} [Ring A] [Algebra k⟦X⟧ A]

/-- The element put at a slot for the images in the completed tensor square of two two-tensors
of the algebraic tensor square is the image of the element put there in the algebraic setting;
`A` is any algebra over `k⟦X⟧`. -/
theorem slotElement_toCompletion_of_algebra (R Rinv : A ⊗[k⟦X⟧] A) (g ginv : A) (N : ℕ)
    (slots : List (ℕ × Bead)) (p : Fin N) :
    slotElement k (toCompletion k (A ⊗[k⟦X⟧] A) R) (toCompletion k (A ⊗[k⟦X⟧] A) Rinv) g ginv N
        slots p =
      toCompletion k _ (Hopf.slotElement k⟦X⟧ R Rinv g ginv N slots p) := by
  rcases h : slots[p.val]? with _ | ⟨i, ⟨c, _ | _, inv, anti⟩ | inv⟩
  · simp only [slotElement, Hopf.slotElement, h, map_one]
  · simp only [slotElement, Hopf.slotElement, h]
    by_cases hc : Hopf.secondLegSlot slots c < N
    · rw [dif_pos hc, dif_pos hc]
      cases inv
      · exact completionLinearMap_toCompletion k _ R
      · exact completionLinearMap_toCompletion k _ Rinv
    · rw [dif_neg hc, dif_neg hc, map_one]
  · simp only [slotElement, Hopf.slotElement, h, map_one]
  · simp only [slotElement, Hopf.slotElement, h]

/-- For an algebra `A` over `k⟦X⟧`, a linear map `S` and an invertible two-tensor `R` of the
algebraic tensor square, the product of beads in the completed tensor power is the image of the
element computed in the tensor power: the product of the elements put at the slots, multiplied
along the strands. -/
theorem beadProduct_toCompletion_of_linearMap (S : A →ₗ[k⟦X⟧] A) {R : A ⊗[k⟦X⟧] A}
    (hR : IsUnit R) (g : A) (n : ℕ) (code : List (List Bead)) :
    beadProduct k S (toCompletion k (A ⊗[k⟦X⟧] A) R) g n code =
      toCompletion k _
        (PiTensorProduct.lift
          (Hopf.beadMul k⟦X⟧ S n (Hopf.beadSlots code).length (Hopf.beadSlots code))
          (List.ofFn (Hopf.slotElement k⟦X⟧ R (Ring.inverse R) g (Ring.inverse g)
            (Hopf.beadSlots code).length (Hopf.beadSlots code))).prod) := by
  rw [beadProduct, ringInverse_toCompletion k hR]
  have h : List.ofFn (slotElement k (toCompletion k (A ⊗[k⟦X⟧] A) R)
        (toCompletion k (A ⊗[k⟦X⟧] A) (Ring.inverse R)) g (Ring.inverse g)
        (Hopf.beadSlots code).length (Hopf.beadSlots code)) =
      (List.ofFn (Hopf.slotElement k⟦X⟧ R (Ring.inverse R) g (Ring.inverse g)
        (Hopf.beadSlots code).length (Hopf.beadSlots code))).map (toCompletion k _) := by
    rw [List.map_ofFn]
    congr 1
    funext p
    exact slotElement_toCompletion_of_algebra k R (Ring.inverse R) g (Ring.inverse g) _ _ p
  rw [h, ← map_list_prod, completionLinearMap_toCompletion]

/-- An algebra on which `X` acts as zero is its own completion: the canonical map is
bijective. -/
theorem toCompletion_bijective_of_algebraMap_X_eq_zero (hX : algebraMap k⟦X⟧ A X = 0) :
    Function.Bijective (toCompletion k A) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro s hs
    obtain ⟨y, hy⟩ := (mem_powIdeal k A).1 ((toCompletion_eq_zero_iff k A s).1 hs 1)
    rw [← hy, pow_one, Algebra.smul_def, hX, zero_mul]
  · intro x
    obtain ⟨s, y, rfl⟩ := exists_eq_toCompletion_add_smul k A x 1
    refine ⟨s, ?_⟩
    rw [pow_one, Algebra.smul_def, ← AlgHom.commutes (toCompletion k A), hX, map_zero, zero_mul,
      add_zero]

/-- If `X` acts as zero on `A`, it acts as zero on the tensor powers of `A` of positive order. -/
theorem algebraMap_X_piTensorProduct_eq_zero (hX : algebraMap k⟦X⟧ A X = 0) {n : ℕ}
    (hn : n ≠ 0) : algebraMap k⟦X⟧ (⨂[k⟦X⟧] _ : Fin n, A) X = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have h := (PiTensorProduct.tprod k⟦X⟧ (s := fun _ : Fin (m + 1) => A)).map_update_smul 1 0
    (X : k⟦X⟧) 1
  have e : Function.update (1 : Fin (m + 1) → A) 0 1 = 1 :=
    Function.update_eq_self 0 (1 : Fin (m + 1) → A)
  rw [e, ← Algebra.algebraMap_eq_smul_one, hX, MultilinearMap.map_update_zero] at h
  rw [Algebra.algebraMap_eq_smul_one, PiTensorProduct.one_def, ← h]

end Algebraic

section Ordinary

variable {H : Type*} [Ring H] [Algebra k H] [Algebra k⟦X⟧ H] [IsScalarTower k k⟦X⟧ H]

/-- On an algebra over `k` which is an algebra over `k⟦X⟧`, compatibly, and on which `X` acts as
zero, a power series acts through its constant coefficient. -/
theorem smul_eq_constantCoeff_smul (hX : algebraMap k⟦X⟧ H X = 0) (c : k⟦X⟧) (x : H) :
    c • x = constantCoeff c • x := by
  have h : algebraMap k⟦X⟧ H c = algebraMap k H (constantCoeff c) := by
    conv_lhs => rw [eq_X_mul_shift_add_const c]
    rw [map_add, map_mul, hX, zero_mul, zero_add, IsScalarTower.algebraMap_apply k k⟦X⟧ H]
    rfl
  rw [Algebra.smul_def, Algebra.smul_def, h]

/-- On such an algebra every `k`-linear map is linear over `k⟦X⟧`. -/
theorem exists_linearMap_powerSeries_eq (hX : algebraMap k⟦X⟧ H X = 0) (f : H →ₗ[k] H) :
    ∃ f' : H →ₗ[k⟦X⟧] H, ∀ x, f' x = f x :=
  ⟨{ f with
      map_smul' := fun c x => by
        change f (c • x) = c • f x
        rw [smul_eq_constantCoeff_smul k hX, smul_eq_constantCoeff_smul k hX, map_smul] },
    fun _ => rfl⟩

/-- The tensor square over `k` of an algebra `H` over `k` on which `X` acts as zero is the
completed tensor square of `H` over `k⟦X⟧`: the canonical map is bijective. -/
theorem toCompletion_squareBaseChange_bijective (hX : algebraMap k⟦X⟧ H X = 0) :
    Function.Bijective fun x : H ⊗[k] H =>
      toCompletion k (H ⊗[k⟦X⟧] H) (Hopf.squareBaseChange k k⟦X⟧ x) :=
  (toCompletion_bijective_of_algebraMap_X_eq_zero k (by
      rw [Algebra.TensorProduct.algebraMap_apply, hX, TensorProduct.zero_tmul])).comp
    (Hopf.squareBaseChange_bijective k k⟦X⟧ (fun c => constantCoeff c)
      fun c a => smul_eq_constantCoeff_smul k hX c a)

/-- The tensor power of positive order over `k` of an algebra `H` over `k` on which `X` acts as
zero is the completed tensor power of `H` over `k⟦X⟧`: the canonical map is bijective. -/
theorem toCompletion_powerBaseChange_bijective (hX : algebraMap k⟦X⟧ H X = 0) {n : ℕ}
    (hn : n ≠ 0) :
    Function.Bijective fun x : ⨂[k] _ : Fin n, H =>
      toCompletion k (⨂[k⟦X⟧] _ : Fin n, H) (Hopf.powerBaseChange k k⟦X⟧ n x) :=
  (toCompletion_bijective_of_algebraMap_X_eq_zero k
      (algebraMap_X_piTensorProduct_eq_zero k hX hn)).comp
    ⟨Hopf.powerBaseChange_injective k k⟦X⟧ constantCoeff (fun r => by
        rw [algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply, constantCoeff_C])
      (fun c a => smul_eq_constantCoeff_smul k hX c a) n,
    Hopf.powerBaseChange_surjective k k⟦X⟧ hn⟩

end Ordinary

/-- Every algebra `H` over `k` is an algebra over `k⟦X⟧`, compatibly, on which `X` acts as zero:
a power series acts through its constant coefficient. -/
theorem exists_algebra_powerSeries_X_eq_zero (H : Type*) [Ring H] [Algebra k H] :
    ∃ _ : Algebra k⟦X⟧ H, IsScalarTower k k⟦X⟧ H ∧ algebraMap k⟦X⟧ H X = 0 := by
  let i : Algebra k⟦X⟧ H :=
    ((algebraMap k H).comp (constantCoeff (R := k))).toAlgebra' fun _ x => Algebra.commutes _ x
  refine ⟨i, IsScalarTower.of_algebraMap_eq fun r => ?_, ?_⟩
  · change algebraMap k H r = algebraMap k H (constantCoeff (algebraMap k k⟦X⟧ r))
    rw [algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply, constantCoeff_C]
  · change algebraMap k H (constantCoeff (X : k⟦X⟧)) = 0
    rw [constantCoeff_X, map_zero]

section Hopf

variable {H : Type*} [Ring H] [HopfAlgebra k H] [Algebra k⟦X⟧ H] [IsScalarTower k k⟦X⟧ H]

/-- Let `H` be a Hopf algebra over `k` which is also an algebra over `k⟦X⟧`, compatibly, `S'` a
`k⟦X⟧`-linear map with the values of the antipode, `R` an invertible two-tensor of `H ⊗ H` over
`k`.  Then the `h`-adic universal invariant of a diagram of a bottom tangle, for `S'`, the image
of `R` and the balancing element of `R` and `v`, is the image of the algebraic universal
invariant `Hopf.universalInvariant` over `k`.  No Hopf algebra structure over `k⟦X⟧` is
assumed: when `X` acts as zero there is none. -/
theorem universalInvariant_squareBaseChange (S' : H →ₗ[k⟦X⟧] H)
    (hS : ∀ x, S' x = HopfAlgebra.antipode k x) {R : H ⊗[k] H} (hR : IsUnit R) (v : H)
    {w : List (List Diagram.Elementary)} {n : ℕ} (hw : IsBottomTangle w n) :
    beadProduct k S' (toCompletion k (H ⊗[k⟦X⟧] H) (Hopf.squareBaseChange k k⟦X⟧ R)) (Hopf.balancingElement k R v) n
      (bottomBeads w n) =
      toCompletion k _ (Hopf.powerBaseChange k k⟦X⟧ n (Hopf.universalInvariant k R v w n)) := by
  rw [Hopf.universalInvariant, if_pos hw, Hopf.tangleBeads_eq_bottomBeads hw,
    beadProduct_toCompletion_of_linearMap k _ (hR.map (Hopf.squareBaseChange k k⟦X⟧)),
    Hopf.lift_beadMul_squareBaseChange k k⟦X⟧ _ hS hR]

end Hopf

end Hadic
