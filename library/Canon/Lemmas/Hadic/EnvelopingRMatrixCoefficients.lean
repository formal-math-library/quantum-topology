/-
The coefficients of a universal R-matrix on the series over an enveloping algebra.
-/
import Canon.Lemmas.Hadic.AbelianEnveloping
import Canon.Lemmas.Hadic.TripleTensor
import Canon.Lemmas.Hadic.QuasiAntipodePlain
import Canon.Lemmas.Lie.QuasiHopfTwist
import Canon.Lemmas.Lie.TensorPower

/-!
# Universal R-matrices of `U(g)⟦h⟧` coefficient by coefficient

* `Hadic.EnvelopingSeries.isUniversalRMatrix_coefficients`: the coefficients in `U(g) ⊗ U(g)` of
  a universal R-matrix for the constant coproduct satisfy the identities of a universal R-matrix
  as Cauchy products.
-/

open PowerSeries
open scoped TensorProduct
open Algebra.TensorProduct (includeLeft includeRight)

noncomputable section

universe u

namespace Hadic.EnvelopingSeries

variable (k : Type u) [CommRing k] (g : Type u) [LieRing g] [LieAlgebra k g]

attribute [local instance] LieRing.ofAssociativeRing

/-- The tensor square is the second tensor power. -/
theorem pairToPower_bijective : Function.Bijective (FormalSeries.pairToPower k
    (UniversalEnvelopingAlgebra k g)) :=
  PiTensorProduct.bijective_lift_single_fin_two k (UniversalEnvelopingAlgebra k g) _

/-- The triple tensor product maps injectively into the third tensor power. -/
theorem tripleToPower_injective : Function.Injective (FormalSeries.tripleToPower k
    (UniversalEnvelopingAlgebra k g)) := by
  let f : Fin 3 → ((UniversalEnvelopingAlgebra k g) →ₐ[k] ((UniversalEnvelopingAlgebra k g) ⊗[k]
      (UniversalEnvelopingAlgebra k g)) ⊗[k] (UniversalEnvelopingAlgebra k g)) :=
    ![(includeLeft (R := k) (S := k) (B := UniversalEnvelopingAlgebra k g)).comp
        (includeLeft (R := k) (S := k) (B := UniversalEnvelopingAlgebra k g)),
      (includeLeft (R := k) (S := k) (B := UniversalEnvelopingAlgebra k g)).comp
          (includeRight (R := k) (A := UniversalEnvelopingAlgebra k g)),
      includeRight (R := k)
          (A := (UniversalEnvelopingAlgebra k g) ⊗[k] (UniversalEnvelopingAlgebra k g))]
  have hf : Pairwise fun i j : Fin 3 => ∀ a b : UniversalEnvelopingAlgebra k g, Commute (f i a)
      (f j b) := fun i j h a b => by
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl h
      | simp [f, Commute, SemiconjBy]
  have e : (PiTensorProduct.liftCommute (ι := Fin 3)
      (A := fun _ => (UniversalEnvelopingAlgebra k g)) f hf).comp
      (FormalSeries.tripleToPower k (UniversalEnvelopingAlgebra k g)) = AlgHom.id k _ := by
    refine Algebra.TensorProduct.ext' fun z c => ?_
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [TensorProduct.add_tmul, map_add, ha, hb]
    | tmul a b =>
      simp only [AlgHom.comp_apply, FormalSeries.tripleToPower, Algebra.TensorProduct.lift_tmul,
        map_mul, PiTensorProduct.liftCommute_single, AlgHom.id_apply]
      simp [f, Algebra.TensorProduct.one_def]
  exact Function.LeftInverse.injective fun x => AlgHom.congr_fun e x

/-- The two coproducts of `U(g)` agree through the identification of the tensor squares. -/
theorem pairToPower_comul (a : UniversalEnvelopingAlgebra k g) :
    FormalSeries.pairToPower k (UniversalEnvelopingAlgebra k g) (Coalgebra.comul (R := k) a) =
      UniversalEnvelopingAlgebra.comul k g a := by
  have e : (FormalSeries.pairToPower k (UniversalEnvelopingAlgebra k g)).comp
      (Bialgebra.comulAlgHom k (UniversalEnvelopingAlgebra k g)) =
      UniversalEnvelopingAlgebra.comul k g := by
    refine UniversalEnvelopingAlgebra.hom_ext k (LieHom.ext fun x => ?_)
    show FormalSeries.pairToPower k (UniversalEnvelopingAlgebra k g) (Coalgebra.comul (R := k)
        (UniversalEnvelopingAlgebra.ι k x)) =
      UniversalEnvelopingAlgebra.comul k g (UniversalEnvelopingAlgebra.ι k x)
    rw [QuasiHopfQUEAlgebra.comul_ι_eq, UniversalEnvelopingAlgebra.comul,
      UniversalEnvelopingAlgebra.lift_ι_apply, UniversalEnvelopingAlgebra.legSum_apply,
      Fin.sum_univ_two, map_add, FormalSeries.pairToPower, Algebra.TensorProduct.lift_tmul,
      Algebra.TensorProduct.lift_tmul, map_one, map_one, mul_one, one_mul]
    rfl
  exact AlgHom.congr_fun e a

/-- The exchange of the factors is the leg map of the transposition. -/
theorem pairToPower_comm
    (t : (UniversalEnvelopingAlgebra k g) ⊗[k] (UniversalEnvelopingAlgebra k g)) :
    FormalSeries.pairToPower k (UniversalEnvelopingAlgebra k g) (TensorProduct.comm k
        (UniversalEnvelopingAlgebra k g) (UniversalEnvelopingAlgebra k g) t) =
      UniversalEnvelopingAlgebra.legs k g (Equiv.swap (0 : Fin 2) 1).toEmbedding
        (FormalSeries.pairToPower k (UniversalEnvelopingAlgebra k g) t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul a b =>
    simp only [TensorProduct.comm_tmul, FormalSeries.pairToPower,
      Algebra.TensorProduct.lift_tmul, map_mul, UniversalEnvelopingAlgebra.legs_singleAlgHom]
    exact (UniversalEnvelopingAlgebra.single_commute k g 2 (i := 0) (j := 1) (by decide) b a).eq

/-- The coproduct applied in the first place of a tensor in the third tensor power. -/
theorem tripleToPower_rTensor_comul (t : (UniversalEnvelopingAlgebra k g) ⊗[k]
    (UniversalEnvelopingAlgebra k g)) :
    FormalSeries.tripleToPower k (UniversalEnvelopingAlgebra k g)
        ((Coalgebra.comul (R := k) (A := UniversalEnvelopingAlgebra k g)).rTensor
            (UniversalEnvelopingAlgebra k g) t) =
      UniversalEnvelopingAlgebra.comulAt k g (0 : Fin 2) (FormalSeries.pairToPower k
          (UniversalEnvelopingAlgebra k g) t) := by
  have e : (FormalSeries.tripleToPower k (UniversalEnvelopingAlgebra k g)).comp
      (Algebra.TensorProduct.map (Bialgebra.comulAlgHom k (UniversalEnvelopingAlgebra k g))
          (AlgHom.id k (UniversalEnvelopingAlgebra k g))) =
        (UniversalEnvelopingAlgebra.comulAt k g (0 : Fin 2)).comp
          (FormalSeries.pairToPower k (UniversalEnvelopingAlgebra k g)) := by
    refine Algebra.TensorProduct.ext ?_ ?_ <;>
      refine UniversalEnvelopingAlgebra.hom_ext k (LieHom.ext fun x => ?_)
    · show FormalSeries.tripleToPower k (UniversalEnvelopingAlgebra k g) (Coalgebra.comul (R := k)
          (UniversalEnvelopingAlgebra.ι k x) ⊗ₜ[k] 1) =
        UniversalEnvelopingAlgebra.comulAt k g 0 (FormalSeries.pairToPower k
            (UniversalEnvelopingAlgebra k g)
          (UniversalEnvelopingAlgebra.ι k x ⊗ₜ[k] 1))
      simp only [QuasiHopfQUEAlgebra.comul_ι_eq, FormalSeries.tripleToPower,
        FormalSeries.pairToPower, Algebra.TensorProduct.lift_tmul, map_add, map_one, one_mul,
        mul_one, UniversalEnvelopingAlgebra.comulAt]
      erw [UniversalEnvelopingAlgebra.tensorPowerMap_apply_legι]
      rw [show Finset.univ.filter (fun i : Fin 3 => some ((0 : Fin 2).predAbove i) = some 0) =
        {0, 1} by decide, Finset.sum_pair (by decide)]
      rfl
    · show FormalSeries.tripleToPower k (UniversalEnvelopingAlgebra k g) (Coalgebra.comul (R := k)
        (1 : UniversalEnvelopingAlgebra k g) ⊗ₜ[k]
          UniversalEnvelopingAlgebra.ι k x) =
        UniversalEnvelopingAlgebra.comulAt k g 0 (FormalSeries.pairToPower k
            (UniversalEnvelopingAlgebra k g)
          (1 ⊗ₜ[k] UniversalEnvelopingAlgebra.ι k x))
      simp only [Bialgebra.comul_one, Algebra.TensorProduct.one_def, FormalSeries.tripleToPower,
        FormalSeries.pairToPower, Algebra.TensorProduct.lift_tmul, map_one, one_mul,
        mul_one, UniversalEnvelopingAlgebra.comulAt]
      erw [UniversalEnvelopingAlgebra.tensorPowerMap_apply_legι]
      rw [show Finset.univ.filter (fun i : Fin 3 => some ((0 : Fin 2).predAbove i) = some 1) =
        {2} by decide, Finset.sum_singleton]
      rfl
  exact AlgHom.congr_fun e t

/-- The coproduct applied in the second place of a tensor in the third tensor power. -/
theorem tripleToPower_lTensor_comul (t : (UniversalEnvelopingAlgebra k g) ⊗[k]
    (UniversalEnvelopingAlgebra k g)) :
    FormalSeries.tripleToPower k (UniversalEnvelopingAlgebra k g) ((Algebra.TensorProduct.assoc k k
        k (UniversalEnvelopingAlgebra k g) (UniversalEnvelopingAlgebra k g)
            (UniversalEnvelopingAlgebra k g)).symm
        ((Coalgebra.comul (R := k) (A := UniversalEnvelopingAlgebra k g)).lTensor
            (UniversalEnvelopingAlgebra k g) t)) =
      UniversalEnvelopingAlgebra.comulAt k g (1 : Fin 2) (FormalSeries.pairToPower k
          (UniversalEnvelopingAlgebra k g) t) := by
  have e : ((FormalSeries.tripleToPower k (UniversalEnvelopingAlgebra k g)).comp
      (Algebra.TensorProduct.assoc k k k (UniversalEnvelopingAlgebra k g)
          (UniversalEnvelopingAlgebra k g) (UniversalEnvelopingAlgebra k g)).symm.toAlgHom).comp
      (Algebra.TensorProduct.map (AlgHom.id k (UniversalEnvelopingAlgebra k g))
          (Bialgebra.comulAlgHom k (UniversalEnvelopingAlgebra k g))) =
        (UniversalEnvelopingAlgebra.comulAt k g (1 : Fin 2)).comp
          (FormalSeries.pairToPower k (UniversalEnvelopingAlgebra k g)) := by
    refine Algebra.TensorProduct.ext ?_ ?_ <;>
      refine UniversalEnvelopingAlgebra.hom_ext k (LieHom.ext fun x => ?_)
    · show FormalSeries.tripleToPower k (UniversalEnvelopingAlgebra k g)
        ((Algebra.TensorProduct.assoc k k k (UniversalEnvelopingAlgebra k g)
            (UniversalEnvelopingAlgebra k g) (UniversalEnvelopingAlgebra k g)).symm
          (UniversalEnvelopingAlgebra.ι k x ⊗ₜ[k] Coalgebra.comul (R := k) (1 :
              (UniversalEnvelopingAlgebra k g)))) =
        UniversalEnvelopingAlgebra.comulAt k g 1 (FormalSeries.pairToPower k
            (UniversalEnvelopingAlgebra k g)
          (UniversalEnvelopingAlgebra.ι k x ⊗ₜ[k] 1))
      simp only [Bialgebra.comul_one, Algebra.TensorProduct.one_def,
        Algebra.TensorProduct.assoc_symm_tmul, FormalSeries.tripleToPower,
        FormalSeries.pairToPower, Algebra.TensorProduct.lift_tmul, map_one,
        mul_one, UniversalEnvelopingAlgebra.comulAt]
      erw [UniversalEnvelopingAlgebra.tensorPowerMap_apply_legι]
      rw [show Finset.univ.filter (fun i : Fin 3 => some ((1 : Fin 2).predAbove i) = some 0) =
        {0} by decide, Finset.sum_singleton]
      rfl
    · show FormalSeries.tripleToPower k (UniversalEnvelopingAlgebra k g)
        ((Algebra.TensorProduct.assoc k k k (UniversalEnvelopingAlgebra k g)
            (UniversalEnvelopingAlgebra k g) (UniversalEnvelopingAlgebra k g)).symm
          ((1 : UniversalEnvelopingAlgebra k g) ⊗ₜ[k] Coalgebra.comul (R := k)
              (UniversalEnvelopingAlgebra.ι k x))) =
        UniversalEnvelopingAlgebra.comulAt k g 1 (FormalSeries.pairToPower k
            (UniversalEnvelopingAlgebra k g)
          (1 ⊗ₜ[k] UniversalEnvelopingAlgebra.ι k x))
      simp only [QuasiHopfQUEAlgebra.comul_ι_eq, TensorProduct.tmul_add,
        Algebra.TensorProduct.assoc_symm_tmul, FormalSeries.tripleToPower,
        FormalSeries.pairToPower, Algebra.TensorProduct.lift_tmul, map_add, map_one, one_mul,
        mul_one, UniversalEnvelopingAlgebra.comulAt]
      erw [UniversalEnvelopingAlgebra.tensorPowerMap_apply_legι]
      rw [show Finset.univ.filter (fun i : Fin 3 => some ((1 : Fin 2).predAbove i) = some 1) =
        {1, 2} by decide, Finset.sum_pair (by decide)]
      rfl
  exact AlgHom.congr_fun e t

/-- A tensor put in the first and third places. -/
theorem tripleToPower_map_inl (t : (UniversalEnvelopingAlgebra k g) ⊗[k]
    (UniversalEnvelopingAlgebra k g)) :
    FormalSeries.tripleToPower k (UniversalEnvelopingAlgebra k g)
        (Algebra.TensorProduct.map
            (includeLeft (R := k) (S := k) (B := UniversalEnvelopingAlgebra k g))
                (AlgHom.id k (UniversalEnvelopingAlgebra k g)) t) =
      UniversalEnvelopingAlgebra.legs k g (Fin.succAboveEmb 1) (FormalSeries.pairToPower k
          (UniversalEnvelopingAlgebra k g) t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul a b =>
    simp only [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.includeLeft_apply,
        AlgHom.id_apply,
      FormalSeries.tripleToPower, FormalSeries.pairToPower, Algebra.TensorProduct.lift_tmul,
      map_mul, map_one, mul_one, UniversalEnvelopingAlgebra.legs_singleAlgHom]
    rfl

/-- A tensor put in the second and third places. -/
theorem tripleToPower_map_inr (t : (UniversalEnvelopingAlgebra k g) ⊗[k]
    (UniversalEnvelopingAlgebra k g)) :
    FormalSeries.tripleToPower k (UniversalEnvelopingAlgebra k g)
        (Algebra.TensorProduct.map (includeRight (R := k) (A := UniversalEnvelopingAlgebra k g))
            (AlgHom.id k (UniversalEnvelopingAlgebra k g)) t) =
      UniversalEnvelopingAlgebra.legs k g (Fin.succEmb 2) (FormalSeries.pairToPower k
          (UniversalEnvelopingAlgebra k g) t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul a b =>
    simp only [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.includeRight_apply,
        AlgHom.id_apply,
      FormalSeries.tripleToPower, FormalSeries.pairToPower, Algebra.TensorProduct.lift_tmul,
      map_mul, map_one, one_mul, UniversalEnvelopingAlgebra.legs_singleAlgHom]
    rfl

/-- A tensor put in the first and third places, bracketed to the right. -/
theorem tripleToPower_assoc_map_inr (t : (UniversalEnvelopingAlgebra k g) ⊗[k]
    (UniversalEnvelopingAlgebra k g)) :
    FormalSeries.tripleToPower k (UniversalEnvelopingAlgebra k g) ((Algebra.TensorProduct.assoc k k
        k (UniversalEnvelopingAlgebra k g) (UniversalEnvelopingAlgebra k g)
            (UniversalEnvelopingAlgebra k g)).symm
        (Algebra.TensorProduct.map (AlgHom.id k (UniversalEnvelopingAlgebra k g))
            (includeRight (R := k) (A := UniversalEnvelopingAlgebra k g)) t)) =
      UniversalEnvelopingAlgebra.legs k g (Fin.succAboveEmb 1) (FormalSeries.pairToPower k
          (UniversalEnvelopingAlgebra k g) t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul a b =>
    simp only [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.includeRight_apply,
        AlgHom.id_apply,
      Algebra.TensorProduct.assoc_symm_tmul,
      FormalSeries.tripleToPower, FormalSeries.pairToPower, Algebra.TensorProduct.lift_tmul,
      map_mul, map_one, mul_one, UniversalEnvelopingAlgebra.legs_singleAlgHom]
    rfl

/-- A tensor put in the first two places, bracketed to the right. -/
theorem tripleToPower_assoc_map_inl (t : (UniversalEnvelopingAlgebra k g) ⊗[k]
    (UniversalEnvelopingAlgebra k g)) :
    FormalSeries.tripleToPower k (UniversalEnvelopingAlgebra k g) ((Algebra.TensorProduct.assoc k k
        k (UniversalEnvelopingAlgebra k g) (UniversalEnvelopingAlgebra k g)
            (UniversalEnvelopingAlgebra k g)).symm
        (Algebra.TensorProduct.map (AlgHom.id k (UniversalEnvelopingAlgebra k g))
            (includeLeft (R := k) (S := k) (B := UniversalEnvelopingAlgebra k g)) t)) =
      UniversalEnvelopingAlgebra.legs k g Fin.castSuccEmb (FormalSeries.pairToPower k
          (UniversalEnvelopingAlgebra k g) t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul a b =>
    simp only [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.includeLeft_apply,
        AlgHom.id_apply,
      Algebra.TensorProduct.assoc_symm_tmul,
      FormalSeries.tripleToPower, FormalSeries.pairToPower, Algebra.TensorProduct.lift_tmul,
      map_mul, map_one, mul_one, UniversalEnvelopingAlgebra.legs_singleAlgHom]
    rfl

variable {k g}

/-- **The coefficients of a universal R-matrix.** If `R` is a universal R-matrix of `U(g)⟦h⟧` with
the constant coproduct and `r n` are its coefficients in `U(g) ⊗ U(g)`, then the series of `r` is
a unit and `r` satisfies the intertwining law and the two hexagons coefficient by coefficient. -/
theorem isUniversalRMatrix_coefficients
    {R : completedTensor k (FormalSeries (UniversalEnvelopingAlgebra k g)) (FormalSeries
        (UniversalEnvelopingAlgebra k g))}
    (hR : IsUniversalRMatrix k (comul k g) R) {r : ℕ → (UniversalEnvelopingAlgebra k g) ⊗[k]
        (UniversalEnvelopingAlgebra k g)}
    (hr : ∀ n, FormalSeries.pairToPower k (UniversalEnvelopingAlgebra k g) (r n) =
      coeff n (FormalSeries.toPowerSeries
          (FormalSeries.tensorSquare k (UniversalEnvelopingAlgebra k g) R))) :
    IsUnit (PowerSeries.mk
        (R := (UniversalEnvelopingAlgebra k g) ⊗[k] (UniversalEnvelopingAlgebra k g)) r) ∧
      (∀ n (x : UniversalEnvelopingAlgebra k g), r n * Coalgebra.comul (R := k) x =
        TensorProduct.comm k (UniversalEnvelopingAlgebra k g) (UniversalEnvelopingAlgebra k g)
            (Coalgebra.comul (R := k) x) * r n) ∧
      (∀ n, (Coalgebra.comul (R := k) (A := UniversalEnvelopingAlgebra k g)).rTensor
          (UniversalEnvelopingAlgebra k g) (r n) =
        ∑ p ∈ Finset.antidiagonal n,
          Algebra.TensorProduct.map
              (includeLeft (R := k) (S := k) (B := UniversalEnvelopingAlgebra k g))
                  (AlgHom.id k (UniversalEnvelopingAlgebra k g))
              (r p.1) *
            Algebra.TensorProduct.map (includeRight (R := k) (A := UniversalEnvelopingAlgebra k g))
                (AlgHom.id k (UniversalEnvelopingAlgebra k g)) (r p.2)) ∧
      ∀ n, (Coalgebra.comul (R := k) (A := UniversalEnvelopingAlgebra k g)).lTensor
          (UniversalEnvelopingAlgebra k g) (r n) =
        ∑ p ∈ Finset.antidiagonal n,
          Algebra.TensorProduct.map (AlgHom.id k (UniversalEnvelopingAlgebra k g))
              (includeRight (R := k) (A := UniversalEnvelopingAlgebra k g)) (r p.1) *
            Algebra.TensorProduct.map (AlgHom.id k (UniversalEnvelopingAlgebra k g)) (includeLeft
                (R := k) (S := k) (B := UniversalEnvelopingAlgebra k g))
              (r p.2) := by
  let p₂ := FormalSeries.pairToPower k (UniversalEnvelopingAlgebra k g)
  let p₃ := FormalSeries.tripleToPower k (UniversalEnvelopingAlgebra k g)
  let S := FormalSeries.toPowerSeries (FormalSeries.tensorSquare k (UniversalEnvelopingAlgebra k g)
      R)
  have hΔ : ∀ x : FormalSeries (UniversalEnvelopingAlgebra k g), FormalSeries.toPowerSeries
      (FormalSeries.tensorSquare k (UniversalEnvelopingAlgebra k g) (comul k g x)) =
      ((1 : (PowerSeries (⨂[k] (_ : Fin 2), (UniversalEnvelopingAlgebra k g)))ˣ) : PowerSeries
          (⨂[k] (_ : Fin 2), (UniversalEnvelopingAlgebra k g))) *
        PowerSeries.map (UniversalEnvelopingAlgebra.comul k g).toRingHom
          (FormalSeries.toPowerSeries x) *
        (((1 : (PowerSeries (⨂[k] (_ : Fin 2), (UniversalEnvelopingAlgebra k g)))ˣ)⁻¹ :
            (PowerSeries (⨂[k] (_ : Fin 2), (UniversalEnvelopingAlgebra k g)))ˣ) :
          PowerSeries (⨂[k] (_ : Fin 2), (UniversalEnvelopingAlgebra k g))) := fun x => by
    rw [inv_one, Units.val_one, one_mul, mul_one, ← FormalSeries.toPowerSeries_map]
    refine congrArg _ ?_
    rw [comul, AlgHom.comp_apply]
    exact (AlgEquiv.ofBijective (FormalSeries.tensorSquare k (UniversalEnvelopingAlgebra k g))
        _).apply_symm_apply _
  have hmap : PowerSeries.map p₂.toRingHom (PowerSeries.mk (R := (UniversalEnvelopingAlgebra k g)
      ⊗[k] (UniversalEnvelopingAlgebra k g)) r) = S := by
    ext n
    rw [coeff_map, coeff_mk]
    exact hr n
  refine ⟨?_, fun n x => (pairToPower_bijective k g).1 ?_, fun n => tripleToPower_injective k g ?_,
    fun n => ?_⟩
  · have hS : IsUnit S :=
      (hR.isUnit.map (FormalSeries.tensorSquare k (UniversalEnvelopingAlgebra k g))).map
      FormalSeries.toPowerSeries
    obtain ⟨v, hv⟩ := hS
    choose s hs using fun n => (pairToPower_bijective k g).2
      (coeff n ((v⁻¹ : (PowerSeries (⨂[k] (_ : Fin 2), (UniversalEnvelopingAlgebra k g)))ˣ) :
          PowerSeries (⨂[k] (_ : Fin 2), (UniversalEnvelopingAlgebra k g))))
    have hs' : PowerSeries.map p₂.toRingHom (PowerSeries.mk (R := (UniversalEnvelopingAlgebra k g)
        ⊗[k] (UniversalEnvelopingAlgebra k g)) s) =
        ((v⁻¹ : (PowerSeries (⨂[k] (_ : Fin 2), (UniversalEnvelopingAlgebra k g)))ˣ) : PowerSeries
            (⨂[k] (_ : Fin 2), (UniversalEnvelopingAlgebra k g))) := by
      ext n
      rw [coeff_map, coeff_mk]
      exact hs n
    have hinj : Function.Injective (PowerSeries.map p₂.toRingHom) := fun a b h => by
      ext n
      exact (pairToPower_bijective k g).1 (by simpa [coeff_map] using congrArg (coeff n) h)
    refine isUnit_iff_exists.mpr ⟨PowerSeries.mk (R := (UniversalEnvelopingAlgebra k g) ⊗[k]
        (UniversalEnvelopingAlgebra k g)) s, hinj ?_, hinj ?_⟩
    · rw [map_mul, map_one, hmap, hs', ← hv, v.mul_inv]
    · rw [map_mul, map_one, hmap, hs', ← hv, v.inv_mul]
  · have h := congrArg (fun z => coeff n (FormalSeries.toPowerSeries
      (FormalSeries.tensorSquare k (UniversalEnvelopingAlgebra k g) z))) (hR.mul_comul
          (FormalSeries.const x))
    simp only [map_mul, UniversalEnvelopingAlgebra.tensorSquare_completedTensorComm,
      FormalSeries.toPowerSeries_map, hΔ, inv_one, Units.val_one, one_mul, mul_one,
      FormalSeries.toPowerSeries_const, map_C, coeff_mul_C, coeff_C_mul] at h
    rw [map_mul, map_mul, pairToPower_comm, pairToPower_comul, hr]
    exact h
  · have h := congrArg (coeff n)
      (UniversalEnvelopingAlgebra.map_comulAt_zero_tensorSquare_of_isUniversalRMatrix
        (comul k g) 1 hΔ hR)
    simp only [inv_one, Units.val_one, map_one, one_mul, mul_one, coeff_map, coeff_mul] at h
    rw [map_sum]
    refine ((tripleToPower_rTensor_comul k g (r n)).trans ?_)
    rw [hr]
    refine h.trans (Finset.sum_congr rfl fun p _ => ?_)
    rw [map_mul, tripleToPower_map_inl, tripleToPower_map_inr, hr, hr]
    rfl
  · apply (tripleToPower_injective k g).comp
      (Algebra.TensorProduct.assoc k k k (UniversalEnvelopingAlgebra k g)
          (UniversalEnvelopingAlgebra k g) (UniversalEnvelopingAlgebra k g)).symm.injective
    have h := congrArg (coeff n)
      (UniversalEnvelopingAlgebra.map_comulAt_one_tensorSquare_of_isUniversalRMatrix
        (comul k g) 1 hΔ hR)
    simp only [inv_one, Units.val_one, map_one, one_mul, mul_one, coeff_map, coeff_mul] at h
    simp only [Function.comp_apply, map_sum, map_mul]
    refine ((tripleToPower_lTensor_comul k g (r n)).trans ?_)
    rw [hr]
    refine h.trans (Finset.sum_congr rfl fun p _ => ?_)
    rw [tripleToPower_assoc_map_inr, tripleToPower_assoc_map_inl, hr, hr]
    rfl

end Hadic.EnvelopingSeries

end
