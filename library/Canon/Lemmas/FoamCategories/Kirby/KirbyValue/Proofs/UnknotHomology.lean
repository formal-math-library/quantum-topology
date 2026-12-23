/-
The Kirby-coloured Khovanov homology of the unknot of framing zero.
-/
import Canon.Lasagna.KhovanovTheory.Proofs.Existence
import Canon.Lemmas.KhovanovStudies.ColouredUnique.Extension
import Canon.Lemmas.FurtherNotions.Models.Discs.UnknotDots
import Canon.Lemmas.FurtherNotions.UnknotColours
import Canon.Models.FurtherNotions.ColouredUnique.Change

/-!
# The Kirby-coloured unknot of framing zero

The cabling functor of the unknot of framing zero is the polynomial representation, and this takes
each half of the Kirby colour to one line in each of the bidegrees `(0, 0)`, `(0, -2)`, `(0, -4)`
and so on.  So the Kirby-coloured homology of the unknot has two lines in each of them.

## Main results

* `FoamCat.KirbyColour.IsKirbyColouredKhR.finrank_unknot`: the ranks.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped Manifold

attribute [local instance] FoamCat.Indization.preadditive PrTensorLemmas.gradedObjectPreadditive

namespace FoamCat.KirbyColour

variable {k : Type} [Field k] [CharZero k]

/-- The colimit of the symmetrised homologies of the cables of the unknot is finite-dimensional. -/
theorem finite_colimit_unknot (a : ℕ) (p : ℤ × ℤ) :
    Module.Finite k
      ↑(colimit (symmetrizedSystem (unknotFunctor (k := k)) p fun _ : Fin 1 => a)) := by
  by_cases hp : p.1 = 0 ∧ p.2 ≤ 0 ∧ Even p.2
  · refine Module.finite_of_finrank_pos ?_
    rw [FurtherNotions.KirbyColour.finrank_colimit_unknot, if_pos hp]
    exact one_pos
  · have h : ∀ i : ℕ, Subsingleton
        ((symmetrizedSystem (unknotFunctor (k := k)) p fun _ : Fin 1 => a).obj i) := fun i =>
      FurtherNotions.KirbyColour.subsingleton_symmetrizedPart fun r hr h => hp ⟨h.1, by omega, by
        rw [Int.even_iff]
        omega⟩
    have := FurtherNotions.KirbyColour.subsingleton_colimit h
    exact Module.Finite.of_finite

/-- **The Kirby-coloured Khovanov homology of the unknot of framing `0`** has rank two in each of
the bidegrees `(0, 0)`, `(0, -2)`, `(0, -4)` and so on, one for each half of the Kirby colour, and
is zero in all others. -/
theorem IsKirbyColouredKhR.finrank_unknot {A : Lasagna.Theory.{0} k 2} (hA : IsFoamKhRAlgebra A)
    {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {H : GradedObject (ℤ × ℤ) (ModuleCat.{0} k)} (hH : IsKirbyColouredKhR A L H)
    (hL : L.toLink.IsotopicB Knot.unknot.toSphere) (hf : L.framing 0 = 0) (p : ℤ × ℤ) :
    Module.Finite k (H p) ∧
      Module.finrank k (H p) = if p.1 = 0 ∧ p.2 ≤ 0 ∧ Even p.2 then 2 else 0 := by
  have hA' := Lasagna.GlTwo.isKhRTwo_of_isFoamKhRAlgebra hA
  obtain ⟨Φ, hΦ, Ψ, hΨ, hp⟩ := hH.exists_cablingFunctor HandledUnknot.unknotTube hL.symm fun i => by
    rw [FurtherNotions.KirbyColour.linkingNumber_corePair_unknotTube, Subsingleton.elim i 0, hf]
  have hK : IsKhovanovCablingFunctor A HandledUnknot.unknotTube Φ := by
    have key : ∀ D D' : (Fin 1 → ℤ) → (Fin 1 → ℕ) → ℤ × ℤ → ℤ × ℤ, D = D' →
        (∃ η : ∀ t m p, Φ.toFunctor.obj (powers k t m) p ≃ₗ[k]
          A.space (framedCable HandledUnknot.unknotTube m) (D t m p), IsCableIso A _ Φ η) →
        ∃ η : ∀ t m p, Φ.toFunctor.obj (powers k t m) p ≃ₗ[k]
          A.space (framedCable HandledUnknot.unknotTube m) (D' t m p), IsCableIso A _ Φ η := by
      rintro D _ rfl h
      exact h
    exact ⟨hA, key _ _ (funext fun t => funext fun m => funext fun p => by
      simp [cableDegree, shiftedDegree]) hΦ.exists_cableIso⟩
  have hr := FurtherNotions.KirbyColour.hasUnknotRanks_of_isKhovanovCablingFunctor hA' (.refl _)
    (FurtherNotions.KirbyColour.linkingNumber_corePair_unknotTube 0) hK
  obtain ⟨e⟩ := FurtherNotions.KirbyColour.nonempty_iso_unknotFunctor hr
    fun _ _ _ v hd => FurtherNotions.eq_zero_of_dotAt hA' hK hr hd.ne v
  obtain ⟨Ψ', hΨ'⟩ := exists_isColourExtension_multilinear (unknotFunctor (k := k))
  have := GradedModuleObject.hasFiniteBiproducts (k := k) (I := ℤ × ℤ)
  obtain ⟨β⟩ := KhovanovStudies.nonempty_iso_of_isColourExtension hΨ hΨ' e
  have hH' : Nonempty (H p ≅ Ψ.obj (fun _ => kirbyColour k) p) := by simpa using hp p
  have E := (hH'.some ≪≫ (GradedObject.eval p).mapIso (β.app fun _ => kirbyColour k) ≪≫
    (nonempty_kirbyValue_iso hΨ' p).some).toLinearEquiv
  have ha : ∀ a : Fin 1 → Fin 2, (fun l => (a l).val) = fun _ => (a 0).val := fun a =>
    funext fun l => by rw [Subsingleton.elim l 0]
  have hone : ∀ a : Fin 1 → Fin 2, Module.finrank k
      ↑(colimit (symmetrizedSystem (unknotFunctor (k := k)) p fun l => (a l).val)) =
        if p.1 = 0 ∧ p.2 ≤ 0 ∧ Even p.2 then 1 else 0 := fun a => by
    rw [ha]
    exact FurtherNotions.KirbyColour.finrank_colimit_unknot _ p
  have hfin : ∀ a : Fin 1 → Fin 2, Module.Finite k
      ↑(colimit (symmetrizedSystem (unknotFunctor (k := k)) p fun l => (a l).val)) := fun a => by
    rw [ha]
    exact finite_colimit_unknot _ p
  refine ⟨Module.Finite.equiv E.symm, E.finrank_eq.trans ((Module.finrank_pi_fintype k).trans
    ((Finset.sum_congr rfl fun a _ => hone a).trans ?_))⟩
  split_ifs <;> simp

end FoamCat.KirbyColour

end
