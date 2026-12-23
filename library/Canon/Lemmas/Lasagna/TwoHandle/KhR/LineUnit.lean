/-
The unit spans when the empty link has one line.
-/
import Canon.Lemmas.Lasagna.TwoHandle.KhR.EmptyUnit
import Canon.Lemmas.Lasagna.TwoHandle.Value

/-!
# The unit of a line

If the classes of the empty link form one line, in the bidegree `(0, 0)`, the value of the empty
diagram spans them.

## Main results

* `Lasagna.Theory.unitSpans_of_line`.
-/

open scoped Manifold ContDiff DirectSum

noncomputable section

namespace Lasagna.Theory

variable {k : Type} [Field k] {N : ℕ} {A : Theory.{0} k N}

/-- On the empty link the identification with a line makes the unit span.  That it is a line may be
seen on isomorphic modules. -/
theorem unitSpans_of_line {M M' : ℤ × ℤ → Type} [∀ p, AddCommGroup (M p)] [∀ p, Module k (M p)]
    [∀ p, AddCommGroup (M' p)] [∀ p, Module k (M' p)] [∀ p, Nonempty (M' p ≃ₗ[k] M p)]
    (eX : ∀ p, A.space emptySphereLink p ≃ₗ[k] M' p) {w : M (0, 0)} (hw : w ≠ 0)
    (hline : ∀ y : M (0, 0), ∃ c : k, c • w = y) (hzero : ∀ p, p ≠ (0, 0) → ∀ y : M p, y = 0) :
    A.UnitSpans := by
  let eY (p : ℤ × ℤ) : A.space emptySphereLink p ≃ₗ[k] M p := eX p ≪≫ₗ Classical.arbitrary _
  have hz : ∀ (p : ℤ × ℤ) (y : A.space emptySphereLink p), p ≠ (0, 0) → y = 0 := fun p y hp =>
    (eY p).map_eq_zero_iff.1 (hzero p hp _)
  have hunit : A.unitClass ≠ 0 := A.unitClass_ne_zero (p := ((0, 0) : ℤ × ℤ))
    (x := (eY (0, 0)).symm w) fun h => hw ((eY (0, 0)).symm.map_eq_zero_iff.1 h)
  intro p y
  by_cases hp : p = (0, 0)
  · subst hp
    have key : ∀ (q : ℤ × ℤ) (u : A.space emptySphereLink q),
        DirectSum.of (fun q => A.space emptySphereLink q) q u = A.unitClass →
          ∃ c : k, DirectSum.of (fun q => A.space emptySphereLink q) (0, 0) y =
            c • A.unitClass := by
      intro q u hu
      have hu0 : u ≠ 0 := fun h => hunit (by rw [← hu, h, map_zero])
      have hq : q = (0, 0) := not_not.1 fun h => hu0 (hz q u h)
      subst hq
      obtain ⟨a, ha⟩ := hline (eY _ y)
      obtain ⟨b, hb⟩ := hline (eY _ u)
      have hb0 : b ≠ 0 := fun h => hu0 ((eY _).map_eq_zero_iff.1 (by rw [← hb, h, zero_smul]))
      refine ⟨a / b, ?_⟩
      rw [← hu]
      simp only [← DirectSum.lof_eq_of k]
      rw [← map_smul]
      refine congrArg _ ((eY _).injective ?_)
      rw [map_smul, ← ha, ← hb, smul_smul, div_mul_cancel₀ _ hb0]
    exact key _ _ rfl
  · exact ⟨0, by rw [zero_smul, hz p y hp, map_zero]⟩

end Lasagna.Theory

end
