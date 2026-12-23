import Canon.Lemmas.ModularExtension.SpinModular
import Canon.Published2.AbelianCocycle

/-!
# The abelian cocycle of fourth roots of unity

The abelian 3-cocycle `TensorCat.VecG.quarterCocycle` on `ℤ/4 × ℤ/4` is the official one of the
bicharacter with the values `i ^ (a b')`.

## Main results

* `Published2.Links.AbelianCocycle.exists_quarterCocycle_eq`
-/

namespace Published2.Links.AbelianCocycle

open TensorCat VecG

/-- The cocycle `TensorCat.VecG.quarterCocycle` is the abelian 3-cocycle of a bicharacter,
`Published2.AbelianCocycle.ofBicharacter`, whose value at `(a, b)` and `(a', b')` is
`i ^ (a b')`. -/
theorem exists_quarterCocycle_eq :
    ∃ b : Multiplicative (ZMod 4 × ZMod 4) →* Multiplicative (ZMod 4 × ZMod 4) →* ℂˣ,
      (∀ p q, (b p q : ℂ) = Complex.I ^ (p.toAdd.1 * q.toAdd.2).val) ∧
        quarterCocycle = Published2.AbelianCocycle.ofBicharacter b :=
  ⟨MonoidHom.mk' (fun p => MonoidHom.mk'
      (fun q => quarterChar (.ofAdd (p.toAdd.1 * q.toAdd.2))) fun q q' => by
        rw [← map_mul, ← ofAdd_add, toAdd_mul, Prod.snd_add, mul_add]) fun p p' =>
      MonoidHom.ext fun q => by
        simp [← map_mul, ← ofAdd_add, add_mul],
    fun _ _ => Units.val_pow_eq_pow_val _ _, rfl⟩

end Published2.Links.AbelianCocycle
