/-
Mapping cylinders preserve the pairing of 3-manifolds with banded tangles.
-/
import Canon.Lemmas.FurtherTheorems.IntegralForm.Proofs.Pairing
import Canon.Lemmas.StatementNotions.WRT.GluingPairing

/-!
# Mapping cylinders and the pairing of 3-manifolds

A mapping cylinder glued to two 3-manifolds with tangles does not change their pairing, and every
turnback is the image of a turnback.

## Main results

* `FurtherTheorems.IntegralForm.exists_mapped_eq`: every 3-manifold and every turnback is an image.
* `FurtherTheorems.IntegralForm.pairWith_mapDomain`: the pairing is preserved.
-/

open scoped Manifold ContDiff
open BordismB WRT WRT.PointStateSpace
open WRT.PointFilling (testValue)

noncomputable section

namespace FurtherTheorems.IntegralForm

variable {p : ℕ} {A : ℂˣ} {S : ExtendedSurface} {P : BandedPoints S}

/-- A 3-manifold with a tangle does not change when its outgoing collar is replaced by an equal
one. -/
theorem mk_outCollar_eq {E : {E : ExtendedSurface // IsEmpty E.surface.carrier}}
    (W : BordismB E.1.surface S.surface) {o : EuclideanHalfSpace 1 × S.surface.carrier → W.carrier}
    (ho : o = W.outCollar) {k k' : ℤ} (hk : k = k') (h₁ h₂ h₃ h₄ h₅) {L : Set W.carrier}
    (hL : P.IsTangle o L) (hL' : P.IsTangle W.outCollar L) :
    (⟨E, ⟨{ W with
        outCollar := o
        isLocalDiffeomorph_outCollar := h₁
        injective_outCollar := h₂
        reverses_outCollar := h₃
        disjoint_range := h₄
        boundary_eq := h₅ }, k⟩, L, hL⟩ : PointFilling P) = ⟨E, ⟨W, k'⟩, L, hL'⟩ := by
  subst ho hk
  rfl

/-- Every 3-manifold with a tangle is the image of one under a mapping cylinder, and a turnback is
the image of a turnback. -/
theorem exists_mapped_eq {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier}
    (hf : S.surface.orientation.Preserves S.surface.orientation f) (hfP : P.IsCarried P f) (n : ℤ)
    (G : PointFilling P) :
    ∃ F : PointFilling P, F.mapped hf hfP n = G ∧ (G.HasTurnback → F.HasTurnback) :=
  ⟨G.relabelOut (preserves_symm f hf) hfP.symm (G.2.1.weight - n +
      (G.relabelOut (preserves_symm f hf) hfP.symm 0).mappedCorrection hf),
    mk_outCollar_eq G.2.1.toBordismB
      (funext fun q => congrArg (fun y => G.2.1.toBordismB.outCollar (q.1, y))
        (f.apply_symm_apply q.2))
      ((fun a b c : ℤ => by ring : ∀ a b c : ℤ, a - b + c + b - c = a) _ _ _) _ _ _ _ _ _ _,
    fun h => h.relabelOut _ _ _⟩

section Map

variable {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier}
  (hf : S.surface.orientation.Preserves S.surface.orientation f) (hfP : P.IsCarried P f) (n : ℤ)
include hf hfP

/-- A mapping cylinder glued to two 3-manifolds does not change their pairing. -/
theorem testValue_mapped (hp : 3 ≤ p) (hA : IsPrimitiveRoot (A : ℂ) (2 * p))
    (F G : PointFilling P) : testValue p A (reversedTest (G.mapped hf hfP n)) (F.mapped hf hfP n) =
      testValue p A (reversedTest G) F :=
  PointFilling.testValue_eq hp hA (t := reversedTest (G.mapped hf hfP n))
    ((StatementNotions.isGluedValue_mapped_reverse_iff hf hfP n p A F G _).2
      (isGluedValue_testValue hp hA F G))

/-- A mapping cylinder glued to the 3-manifolds does not change the pairing. -/
theorem pairWith_mapDomain (hp : 3 ≤ p) (hA : IsPrimitiveRoot (A : ℂ) (2 * p))
    (a x : PointFilling P →₀ ℂ) :
    pairWith p A (a.mapDomain fun G => G.mapped hf hfP n)
      (x.mapDomain fun F => F.mapped hf hfP n) = pairWith p A a x := by
  induction x using Finsupp.induction_linear with
  | zero => rw [Finsupp.mapDomain_zero, map_zero, map_zero]
  | add x y hx hy => rw [Finsupp.mapDomain_add, map_add, map_add, hx, hy]
  | single F c =>
    rw [Finsupp.mapDomain_single, pairWith_single, pairWith_single, Finsupp.sum_mapDomain_index
      (fun _ => by rw [map_zero, zero_mul]) fun _ _ _ => by rw [map_add, add_mul]]
    simp only [testValue_mapped hf hfP n hp hA]

end Map

end FurtherTheorems.IntegralForm

end
