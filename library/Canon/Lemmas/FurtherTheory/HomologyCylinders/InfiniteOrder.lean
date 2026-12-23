/-
Homology cylinders of infinite order modulo surgeries along claspers with several nodes.
-/
import Canon.FiniteTypeFoundations.CylinderLie.YEquivalence
import Canon.Lemmas.FurtherTheory.HomologyCylinders.SurgeryInvariant

/-!
# Homology cylinders of infinite order modulo `Y_k`-equivalence

For `k ≥ 2` a `Y_k`-equivalence keeps the flat bundles over the boundary, with a structure group of
class two, that extend to the cylinder.  The mapping cylinder of a push of the rim in genus two and
more is a homology cylinder, and representations in the integral Heisenberg group tell all its
powers from the product.

## Main results

* `FurtherTheory.HomologyCylinders.extendsTo_iff_of_yEquivalent`: the invariant.
* `FurtherTheory.HomologyCylinders.exists_forall_pow_not_yEquivalent`: the cylinder.
-/

open FiniteTypeFoundations CylinderLie
open scoped commutatorElement

noncomputable section

namespace FurtherTheory.HomologyCylinders

variable {g k : ℕ} {H : Type} [Group H]

/-- **An invariant of `Y_k`-equivalence** for `k ≥ 2`: the flat bundles over the boundary, with a
structure group of class two, that extend to the cylinder. -/
theorem extendsTo_iff_of_yEquivalent (hg : 1 ≤ g) (hk : 2 ≤ k) (hH : ∀ a b c : H, ⁅⁅a, b⁆, c⁆ = 1)
    {x y : Cylinder g} (h : YEquivalent k x y) {M N : Cobordism g g} (hM : Quot.mk _ M = x.1)
    (hN : Quot.mk _ N = y.1) (θ : PathTransport (modelSurface g g) H) :
    ExtendsTo θ M ↔ ExtendsTo θ N := by
  obtain ⟨M₀, hM₀, hcyl⟩ := x.2
  have hM' : YkEquivalent k (Quot.mk _ M₀ : CobordismClass g g) (Quot.mk _ M) :=
    hM₀.trans hM.symm ▸ .refl _
  exact YkEquivalent.extendsTo_iff hg hk hH (hM'.isHomologyCylinder hcyl)
    (hM.symm ▸ hN.symm ▸ h) θ

/-- **A homology cylinder of infinite order** modulo `Y_k`-equivalence, for every `k ≥ 2`, in genus
two and more: none of its powers is equivalent to the product. -/
theorem exists_forall_pow_not_yEquivalent (hg : 2 ≤ g) :
    ∃ c : Cylinder g, ∀ n : ℕ, n ≠ 0 → ∀ k, 2 ≤ k → ¬ YEquivalent k (c ^ n) 1 := by
  obtain ⟨c, θ, h1, hc⟩ := exists_cylinder_commute_of_extendsTo hg
    (⟨1, 0, 0⟩ : HeisenbergInt) ⟨0, 1, 0⟩
  refine ⟨c, fun n hn k hk h => hn ?_⟩
  obtain ⟨M, hM, -⟩ := (c ^ n).2
  have h2 := hc n M hM ((extendsTo_iff_of_yEquivalent (by omega) hk
    commutator_commutator_heisenberg h hM rfl θ).2 h1)
  have hpow : ∀ n : ℕ, (⟨1, 0, 0⟩ : HeisenbergInt) ^ n = ⟨n, 0, 0⟩ := fun n => by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ, ih]
      ext <;> simp [HeisenbergInt.mul_a, HeisenbergInt.mul_b, HeisenbergInt.mul_c]
  rw [hpow] at h2
  have := congrArg HeisenbergInt.c h2.eq
  simpa [HeisenbergInt.mul_c] using this

end FurtherTheory.HomologyCylinders

end
