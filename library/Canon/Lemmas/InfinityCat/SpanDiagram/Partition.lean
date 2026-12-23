import Canon.Lemmas.InfinityCat.CommutativeModules.SegalPartition

/-!
# Objects over partitions

In a symmetric monoidal infinity-category every object over a pointed finite set is divided along an
inert partition.
-/

universe w

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet Limits

noncomputable section

namespace InfinityCat

/-- The functors along an inert partition, between named vertices, are jointly an equivalence. -/
theorem IsSymmetricMonoidal.exists_partition {C : SSet.{w}} {p : C ⟶ NFin.{w}}
    (hp : IsSymmetricMonoidal p) {m n : ℕ} {k : Fin n → ℕ}
    {α : ∀ i, FinPtd.of.{w} m ⟶ FinPtd.of (k i)} (hα : ∀ i, FinPtd.IsInert (α i))
    (hpart : ∀ j : Fin m, ∃! i, α i j ≠ none) {v : NFin.{w} _⦋0⦌} {c : Fin n → NFin.{w} _⦋0⦌}
    (e : ∀ i, Edge v (c i)) (hv : v = NFin.pt m) (hc : ∀ i, c i = NFin.pt (k i))
    (he : ∀ i, (e i).edge = ComposableArrows.mk₁ (α i)) :
    ∃ F : ∀ i, (fibre p v : SSet.{w}) ⟶ fibre p (c i),
      (∀ i, IsAssociatedFunctor p (e i) (F i)) ∧ IsEquivalence (Pi.lift F) := by
  subst hv
  obtain rfl : c = fun i => NFin.pt (k i) := funext hc
  obtain rfl : e = fun i => nerve.edgeMk (α i) := funext fun i => Edge.ext (he i)
  have := hp
  choose G hG using fun i : ULift.{w} (Fin n) =>
    IsAssociatedFunctor.exists_of_isCoCartesianFibration hp.isCoCartesianFibration
      (show Edge (NFin.pt.{w} m) (NFin.pt (k i.down)) from nerve.edgeMk (α i.down))
  have hE := isEquivalence_pi_lift_of_partition (p := p) (k := fun i => k i.down)
    (α := fun i : ULift.{w} (Fin n) => α i.down) (fun i => hα i.down) (fun j => by
      obtain ⟨i, hi, hu⟩ := hpart j
      exact ⟨⟨i⟩, hi, fun i' hi' => ULift.ext _ _ (hu i'.down hi')⟩) hG
  refine ⟨fun i => G ⟨i⟩, fun i => hG ⟨i⟩, ?_⟩
  let P : Fin n → SSet.{w} := fun i => fibre p (NFin.pt (k i))
  let r : (∏ᶜ fun i : ULift.{w} (Fin n) => P i.down) ⟶ ∏ᶜ P :=
    Pi.lift fun i => Pi.π (fun i : ULift.{w} (Fin n) => P i.down) ⟨i⟩
  have hr : IsIso r := ⟨Pi.lift fun i => Pi.π P i.down,
    Pi.hom_ext _ _ fun i => by simp [r], Pi.hom_ext _ _ fun i => by simp [r]⟩
  have key : (Pi.lift fun i => G ⟨i⟩ : _ ⟶ ∏ᶜ P) = Pi.lift G ≫ r :=
    Pi.hom_ext _ _ fun i => (Pi.lift_π (fun i => G ⟨i⟩) i).trans (Eq.symm
      ((Category.assoc _ _ _).trans ((congrArg (Pi.lift G ≫ ·) (Pi.lift_π _ i)).trans
        (Pi.lift_π G ⟨i⟩))))
  have hE' := hE.2.1
  have := quasicategory_of_iso (asIso r)
  rw [key]
  exact hE.comp (isEquivalence_of_isIso r)

end InfinityCat
