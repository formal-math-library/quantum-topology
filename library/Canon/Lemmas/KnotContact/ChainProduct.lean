/-
The product of enhanced knot contact homology on chains.
-/
import Canon.KnotContact.Enhanced

/-!
# The product on words with one mixed chord

The counts of discs with two positive punctures determine the product of combinations of words with
one mixed chord.

## Main results

* `KnotContact.EnhancedKCHData.exists_eq_mu`: `mu` is the only additive map that takes `c₁ a₁` and
  `a₂ c₂` to `c₁ x c₂`, where `x` is the signed count of the discs positive at `a₁` and `a₂`.
-/

namespace KnotContact.EnhancedKCHData

variable {K : SpaceKnot}

/-- **The product of words with one mixed chord**: `mu` is additive in both factors, and it is the
only such map `m` with `m (c₁ a₁, a₂ c₂) = c₁ x c₂`, where `x` is the signed count of the discs with
positive punctures at the mixed chords `a₁` and `a₂`. -/
theorem exists_eq_mu (D : EnhancedKCHData K) :
    ∃ μ : (AnyToKnotChord K D.point →₀ ChordAlgebra (AnyPureChord K D.point)) →+
        (AnyFromKnotChord K D.point →₀ ChordAlgebra (AnyPureChord K D.point)) →+
          ChordAlgebra (AnyPureChord K D.point),
      (∀ x y, μ x y = D.mu x y) ∧ ∀ m, m = μ ↔ ∀ a₁ a₂, ∃ x : ChordAlgebra (AnyPureChord K D.point),
        IsSignedCount D.cap (insertedCocap D.cap D.cocap)
          (fun E : LinkDisc K D.point D.acs => IsProductDisc a₁.1 a₂.1 E)
          (HasProductWord D.normal D.coord) wordElement x ∧
        ∀ c₁ c₂, m (Finsupp.single a₁ c₁) (Finsupp.single a₂ c₂) = c₁ * x * c₂ := by
  have hadd (a : AnyToKnotChord K D.point) (c : ChordAlgebra (AnyPureChord K D.point))
      (b : AnyFromKnotChord K D.point) (d : ChordAlgebra (AnyPureChord K D.point)) :
      D.mu (Finsupp.single a c) (Finsupp.single b d) = c * D.chordProduct a b * d := by
    simp [mu, extendProduct, Finsupp.sum_single_index]
  have h₂ (x y y') : D.mu x (y + y') = D.mu x y + D.mu x y' := by
    simp only [mu, extendProduct]
    rw [← Finsupp.sum_add]
    exact Finsupp.sum_congr fun a _ => Finsupp.sum_add_index' (by simp) fun _ _ _ => mul_add _ _ _
  have h₁ (x x' y) : D.mu (x + x') y = D.mu x y + D.mu x' y := by
    simp only [mu, extendProduct]
    exact Finsupp.sum_add_index' (by simp) fun _ _ _ => by simp [add_mul, Finsupp.sum_add]
  let μ : (AnyToKnotChord K D.point →₀ ChordAlgebra (AnyPureChord K D.point)) →+
      (AnyFromKnotChord K D.point →₀ ChordAlgebra (AnyPureChord K D.point)) →+
        ChordAlgebra (AnyPureChord K D.point) :=
    AddMonoidHom.mk' (fun x => AddMonoidHom.mk' (D.mu x) (h₂ x)) fun x x' =>
      AddMonoidHom.ext fun y => h₁ x x' y
  refine ⟨μ, fun _ _ => rfl, fun m => ⟨?_, fun h => ?_⟩⟩
  · rintro rfl a b
    exact ⟨_, (D.isCount_chordProduct a b _).2 rfl, fun c d => hadd a c b d⟩
  · refine Finsupp.addHom_ext fun a c => Finsupp.addHom_ext fun b d => ?_
    obtain ⟨x, hx, h⟩ := h a b
    rw [h, (D.isCount_chordProduct a b x).1 hx]
    exact (hadd a c b d).symm

end KnotContact.EnhancedKCHData
