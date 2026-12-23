import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Surface.MeyerCocycle.Proofs.ChainValue
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Surface.Wajnryb.Proofs.UniversalTwists

/-!
# The class of Meyer's signature cocycle

In genus three or more the second cohomology of the mapping class group is infinite cyclic and the
class of Meyer's cocycle is four times a generator, up to sign.
-/

open scoped Manifold ContDiff

open CategoryTheory AlgebraicTopology

open scoped Matrix

namespace FurtherProofs.DInvariant.Surface

open _root_.Surface

open FurtherProofs.DInvariant

open Wajnryb in
/-- In genus three or more, and in any symplectic basis, Meyer's function is a cocycle whose class
is four times a generator, up to sign, of an infinite cyclic group. -/
theorem ClosedOriented.exists_generator_meyerCocycle {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] [T2Space S] {g : ℕ}
    (Sg : ClosedOriented S g) (hg : 3 ≤ g)
    {b : Module.Basis (Fin g ⊕ Fin g) ℤ
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
        (TopCat.of S))} (hb : IsSymplecticBasis Sg.orientation b) :
    ∃ h : HomeoMod.homologySignature Sg.orientation b ∈
        groupCohomology.cocycles₂ (Rep.trivial ℤ (HomeoMod Sg.orientation (∅ : Set S)) ℤ),
      ∃ u : groupCohomology.H2 (Rep.trivial ℤ (HomeoMod Sg.orientation (∅ : Set S)) ℤ),
        (∀ y, ∃ n : ℤ, y = n • u) ∧ (∀ n : ℤ, n • u = 0 → n = 0) ∧
          (groupCohomology.H2π _ ⟨_, h⟩ = (4 : ℤ) • u ∨
            groupCohomology.H2π _ ⟨_, h⟩ = -((4 : ℤ) • u)) := by
  obtain ⟨c, d, N, T, hc, hN, hT⟩ := Sg.exists_twistConfiguration hg
  have R := (Sg.twists_universal hg hc hN hT).1
  have h := meyerCocycle_mem_cocycles₂ (Sg.toMatrix_homologyAction_mem_symplecticGroup hb)
  refine (chainValue_meyerCocycle Sg hg hc hN hT hb R h).elim fun s hs => ?_
  refine (Sg.exists_generator_H2_of_chainValue hc hN hT R (RingEquiv.refl ℤ) hg ⟨_, h⟩
    (m := 4 * s) (by rcases hs.1 with e | e <;> omega) hs.2).elim fun u hu => ?_
  refine ⟨h, u, hu.1, hu.2.1, ?_⟩
  refine hs.1.imp (fun e => ?_) (fun e => ?_)
  · rw [hu.2.2, e, mul_one]
  · rw [hu.2.2, e, mul_neg, mul_one]
    exact neg_zsmul u 4

end FurtherProofs.DInvariant.Surface
