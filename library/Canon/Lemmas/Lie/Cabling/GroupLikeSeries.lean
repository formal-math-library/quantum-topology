/-
The counit of a group-like series for a twisted coproduct on `U(g)⟦h⟧`.
-/
import Canon.Lemmas.Lie.Cabling.TwistGroupLike

/-!
# Group-like series

For a twist `F` with `(ε ⊗ id) F = 1` an invertible series `y` over `U(g)` with
`F Δ₀(y) F⁻¹ = y₁ y₂` has counit `1`
(`UniversalEnvelopingAlgebra.seriesPullU_eq_one_of_groupLike`).
-/

open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

namespace UniversalEnvelopingAlgebra

universe u v

variable {k : Type u} [CommRing k] {g : Type v} [LieRing g] [LieAlgebra k g]

/-- Spreading one factor over two is the coproduct. -/
theorem pull_two_single (a : UniversalEnvelopingAlgebra k g) :
    pull k g (fun _ : Fin 2 => some (0 : Fin 1)) (PiTensorProduct.singleAlgHom (R := k)
        (A := fun _ : Fin 1 => UniversalEnvelopingAlgebra k g) 0 a) = comul k g a := by
  have h : (pull k g (fun _ : Fin 2 => some (0 : Fin 1))).comp (PiTensorProduct.singleAlgHom
      (R := k) (A := fun _ : Fin 1 => UniversalEnvelopingAlgebra k g) 0) = comul k g := by
    refine hom_ext k (LieHom.ext fun z => ?_)
    show pull k g _ (PiTensorProduct.singleAlgHom 0 (ι k z)) = comul k g (ι k z)
    rw [pull_single, lift_ι_apply, comul, lift_ι_apply,
      Finset.filter_true_of_mem (fun a _ => rfl)]
    rfl
  exact DFunLike.congr_fun h a

/-- **The counit of a group-like series is `1`.** -/
theorem seriesPullU_eq_one_of_groupLike
    (F : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ)
    (hF : PowerSeries.map (counitAt k g 0).toRingHom F.val = 1)
    (y : (PowerSeries (⨂[k] (_ : Fin 1), UniversalEnvelopingAlgebra k g))ˣ)
    (h2 : F * seriesPullU k g (fun _ : Fin 2 => some (0 : Fin 1)) y * F⁻¹ =
      seriesPullU k g (![some 0, none] : Fin 2 → Option (Fin 1)) y *
        seriesPullU k g (![none, some 0] : Fin 2 → Option (Fin 1)) y) :
    seriesPullU k g (fun b : Fin 0 => b.elim0) y = 1 := by
  -- apply the counit in the first factor
  have hF' : seriesPullU k g (fun b : Fin 1 => some ((0 : Fin 2).succAbove b)) F = 1 :=
    Units.ext (by rw [val_seriesPullU, ← counitAt_eq_pull, hF]; rfl)
  have h := congrArg (seriesPullU k g (fun b : Fin 1 => some ((0 : Fin 2).succAbove b))) h2
  rw [map_mul, map_mul, map_mul, map_inv, hF', inv_one, one_mul, mul_one,
    seriesPullU_seriesPullU k g _ _ (c := fun _ : Fin 1 => some (0 : Fin 1)) (by decide),
    seriesPullU_seriesPullU k g _ _ (c := fun _ : Fin 1 => (none : Option (Fin 1))) (by decide),
    seriesPullU_seriesPullU k g _ _ (c := fun _ : Fin 1 => some (0 : Fin 1)) (by decide)] at h
  have h1 : seriesPullU k g (fun _ : Fin 1 => (none : Option (Fin 1))) y = 1 :=
    mul_eq_right.mp h.symm
  have h0 := congrArg (seriesPullU k g (fun b : Fin 0 => (b.elim0 : Option (Fin 1)))) h1
  rwa [map_one, seriesPullU_seriesPullU k g _ _ (c := fun b : Fin 0 => b.elim0)
    (fun b => b.elim0)] at h0

end UniversalEnvelopingAlgebra

end
