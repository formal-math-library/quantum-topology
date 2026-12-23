import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Surface.Wajnryb.Proofs

/-!
# Twists of a configuration as a universal family

On a closed oriented surface of genus three or more the twists of a configuration satisfy
Wajnryb's relations, generate the mapping class group and go to every family with the relations.

## Main result

* `FurtherProofs.DInvariant.Surface.ClosedOriented.twists_universal`
-/

open Set

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.DInvariant.Surface

open _root_.Surface

open FurtherProofs.DInvariant

open Wajnryb

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S] {g : ℕ}

/-- **The twists of a configuration are universal for Wajnryb's relations.** They satisfy them,
they generate, and every family with the relations in a group is their image. -/
theorem ClosedOriented.twists_universal (Sg : ClosedOriented S g) (hg : 3 ≤ g) {c : ℕ → Set S}
    {d N : Set S} (hc : IsCurveChain fun i : Fin (2 * g) => c (i + 1))
    (hN : IsWajnrybNeighbourhood g c d N)
    {T : Fin (2 * g + 1) → HomeoMod Sg.orientation (∅ : Set S)}
    (hT : ∀ i : Fin (2 * g + 1), IsLeftDehnTwist Sg.orientation (c i) (T i)) :
    Relations g (fun i => T (Fin.ofNat _ i)) ∧
      Subgroup.closure ((fun i => T (Fin.ofNat _ i)) '' Iic (2 * g)) = ⊤ ∧
      ∀ {Q : Type} [Group Q] (y : ℕ → Q), Relations g y →
        ∃ f : HomeoMod Sg.orientation (∅ : Set S) →* Q, ∀ i ≤ 2 * g, f (T (Fin.ofNat _ i)) = y i :=
    by
  have hval : ∀ i : Fin (2 * g + 1), Fin.ofNat (2 * g + 1) (i : ℕ) = i := fun i => by
    rw [Fin.ofNat_eq_cast, Fin.cast_val_eq_self]
  obtain ⟨D, E, hE⟩ := exists_homeoModEquiv_model Sg hg hc hN hT
  have hcomp : IsComplete g fun i => T (Fin.ofNat _ i) :=
    IsComplete.of_mulEquiv (a := D.twist)
      ((isComplete_model_iff (by omega) D.isLeftDehnTwist).2 (isComplete_outerTwist (by omega)))
      E hE
  have hpres := Sg.isPresentation_configuration hg hc hN hT
  refine ⟨(isRealised_and_relations Sg hg hc hN hT).2, ?_, fun {Q} _ y hy => ?_⟩
  · rw [show (fun i => T (Fin.ofNat _ i)) '' Iic (2 * g) = range T from
      Subset.antisymm (by rintro _ ⟨i, -, rfl⟩; exact mem_range_self _) (by
        rintro _ ⟨i, rfl⟩
        exact ⟨i, mem_Iic.2 (by have := i.isLt; omega), congrArg T (hval i)⟩),
      ← FreeGroup.range_lift_eq_closure]
    exact MonoidHom.range_eq_top.2 hpres.1
  · have hle : (FreeGroup.lift T).ker ≤
        (FreeGroup.lift fun i : Fin (2 * g + 1) => y i).ker := fun u hu => by
      refine MonoidHom.mem_ker.2 (hcomp y ((hasRelations_iff hg).2 hy) u ?_)
      simp only [hval]
      exact hu
    refine ⟨(FreeGroup.lift T).liftOfSurjective hpres.1
      ⟨FreeGroup.lift fun i : Fin (2 * g + 1) => y i, hle⟩, fun i hi => ?_⟩
    have e := (FreeGroup.lift T).liftOfRightInverse_comp_apply (Function.surjInv hpres.1)
      (Function.rightInverse_surjInv hpres.1)
      ⟨FreeGroup.lift fun i : Fin (2 * g + 1) => y i, hle⟩ (FreeGroup.of (Fin.ofNat _ i))
    rw [FreeGroup.lift_apply_of] at e
    refine e.trans ?_
    show (FreeGroup.lift fun i : Fin (2 * g + 1) => y i) (FreeGroup.of (Fin.ofNat _ i)) = y i
    rw [FreeGroup.lift_apply_of, val_ofNat hi]

end FurtherProofs.DInvariant.Surface
