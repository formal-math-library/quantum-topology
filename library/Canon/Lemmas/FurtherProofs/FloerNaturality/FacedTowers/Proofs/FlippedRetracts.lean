/-
Retracts by surgeries commute with flips.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.FacedTowers.Proofs.ChainsOffPoint

/-!
# Retracts and flips

Surgeries lead from a pair with necks to the pair without them, and as many surgeries to a pair on
which closed curves act by zero. So the object of the first of these two pairs is a retract of that
of the second one. When all circles are in the open part of the surface that has two faces in a
double, the retract commutes with the flips of the two pairs.

## Main results

* `FurtherProofs.FloerNaturality.HasFaces.exists_retract`: the retract.
-/

noncomputable section

open CategoryTheory Set Canon FloerAnalysis
open scoped Manifold ContDiff

universe u v

namespace FurtherProofs.FloerNaturality

open BasedSurface

variable {F F' D : BasedSurface} {C : Type u} [Category.{v} C] [Preadditive C]
  {M : ModelTheory bodyPairs C} {N : SurgeryModel bodySurgeries M} {σ : F' → F} {O : Set F}
  {u : F → D} {v : F' → D} {p q : FundamentalGroup D D.point →* FundamentalGroup F F.point}
  {p' q' : FundamentalGroup D D.point →* FundamentalGroup F' F'.point} {U : Body D}

/-- **Retracts by surgeries commute with flips.** -/
theorem HasFaces.exists_retract (hF : HasFaces σ O u v p q p' q' U) {s : Diffeo F.reverse F'}
    (hs : ∀ x, σ (s x) = x) (hT : M.toBendTheory.TowersAgree) (hT' : M.toBendTheory.Commutes)
    (hB : M.toBendTheory.BirthsAgree)
    (hU : ∃ (g : ℕ) (c : Fin g → SimpleClosedCurve (𝓡 2) D), U.IsCompleteSystem c)
    (A : LoopAction N.toSurgeryTheory)
    {ϑ : ∀ P : BodyPair F, N.toSurgeryTheory.obj P ≅ N.toSurgeryTheory.obj (P.turn.move s)}
    (hϑ : ∀ {P Q : BodyPair F} (h : P.IsUpperSurgery Q), N.toSurgeryTheory.upperHom h ≫ (ϑ Q).hom =
      (ϑ P).hom ≫ N.toSurgeryTheory.lowerHom (h.turn.move s))
    {k : ℕ} {P Q S : BodyPair F} (h : N.toSurgeryTheory.IsNeckChain (BodyPair.IsSurgeryIn O) k P Q)
    (h' : N.toSurgeryTheory.IsChain (BodyPair.IsSurgeryIn O) k P S) (hQ : Q.IsTorsion)
    (hS : S.IsTorsion) (h2 : ∀ {X Y : C} (χ : X ⟶ Y), χ + χ = 0)
    (hM : ∀ L, ∃ L₁ ∈ S.lower.windings, ∃ L₂ ∈ S.upper.windings, ∃ N, L₁ + L₂ + (N + N) = L) :
    ∃ (G : N.toSurgeryTheory.obj Q ⟶ N.toSurgeryTheory.obj S)
      (G' : N.toSurgeryTheory.obj S ⟶ N.toSurgeryTheory.obj Q)
      (κ : N.toSurgeryTheory.obj Q ⟶ N.toSurgeryTheory.obj Q)
      (κ' : N.toSurgeryTheory.obj S ⟶ N.toSurgeryTheory.obj S), G ≫ G' = 𝟙 _ ∧
        N.toSurgeryTheory.IsQuotient (BodyPair.IsSurgeryIn O) G G' ∧ IsIso κ ∧ IsIso κ' ∧
          IsFlip σ O u v p q p' q' U N (ϑ Q) κ ∧ IsFlip σ O u v p q p' q' U N (ϑ S) κ' ∧
            κ ≫ G = G ≫ κ' ∧ κ' ≫ G' = G' ≫ κ := by
  obtain ⟨τ, hτ⟩ := N.toSurgeryTheory.exists_comparesBirths hB A
  have key : ∀ P : BodyPair F, ∃ κ : End (N.toSurgeryTheory.obj P), IsIso κ ∧
      (P.IsTorsion → IsFlip σ O u v p q p' q' U N (ϑ P) κ) := fun P => by
    by_cases hP : P.IsTorsion
    · obtain ⟨κ, hi, hκ⟩ := hF.exists_isFlip hs hT hP (ϑ P)
      exact ⟨κ, hi, fun _ => hκ⟩
    · exact ⟨𝟙 _, inferInstance, fun h => absurd h hP⟩
  choose κ hi hκ using key
  obtain ⟨G, G', hG, hn⟩ := A.exists_retract h h' h2 hM
  have h₁ : N.toSurgeryTheory.IsNaturalForSteps (BodyPair.IsSurgeryIn O) 1 fun P => τ P :=
    fun {P Q γ} h _ => by
      simp only [Pi.one_apply, End.one_def, Category.comp_id]
      exact ⟨hτ.comp_upperHom h.forth, hτ.comp_upperHom h.back⟩
  have h₂ : N.toSurgeryTheory.IsNaturalForSteps (BodyPair.IsSurgeryIn O) (fun P => τ P) κ :=
    fun {P Q γ} h hr => ⟨hF.isFlip_comp hs hτ hT' hB hU h.forth hr.1 hr.2 (hϑ _)
      (hκ P h.forth.left) (hκ Q h.forth.right), hF.isFlip_comp hs hτ hT' hB hU h.back
        (h.forth.lower_eq.symm ▸ hr.1) hr.2.symm (hϑ _) (hκ Q h.forth.right) (hκ P h.forth.left)⟩
  obtain ⟨h₃, h₄⟩ := hn.natural h₁ h₂ hi
  exact ⟨G, G', κ Q, κ S, hG, hn, hi Q, hi S, hκ Q hQ, hκ S hS, h₃, h₄⟩

end FurtherProofs.FloerNaturality

end
