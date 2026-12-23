import Canon.HigherCat.Gamma
import Canon.HigherCat.ZeroTruncated
import Canon.Lemmas.HigherCat.ConstantSegal
import Canon.Lemmas.HigherCat.HoPullbackPi
import Canon.Lemmas.HigherCat.PiWeakEquivalence
import Canon.Lemmas.HigherCat.ToComponents

/-!
# Simplicial sets marked by sets

A Kan complex with a weak equivalence to a set is homotopically discrete. If a functor out of
Segal's category `Γ` has weak equivalences to the sets of a functor that satisfies the Segal
condition, then it satisfies the condition itself. Both properties pass to products.

## Main results

* `FurtherProofs.RelativeLoops.isHomotopicallyDiscrete_of_mark`
* `FurtherProofs.RelativeLoops.isHomotopicallyDiscrete_tensor`
* `FurtherProofs.RelativeLoops.isWeakEquivalence_segal_of_mark`
* `FurtherProofs.RelativeLoops.isWeakEquivalence_segal_tensor`
-/

open CategoryTheory Simplicial Opposite Limits MonoidalCategory CartesianMonoidalCategory

namespace FurtherProofs.RelativeLoops

open HigherCat

/-- A simplicial set with a weak equivalence to a set is homotopically discrete. -/
theorem isHomotopicallyDiscrete_of_mark {K : SSet.{0}} {A : Type} (f : K ⟶ discrete.obj A)
    (hf : IsWeakEquivalence f) : IsHomotopicallyDiscrete K :=
  (isWeakEquivalence_toComponents_iff_exists _).2 ⟨_, f, hf⟩

/-- A product of homotopically discrete Kan complexes is homotopically discrete. -/
theorem isHomotopicallyDiscrete_tensor {K L : SSet.{0}} [SSet.KanComplex K] [SSet.KanComplex L]
    (hK : IsHomotopicallyDiscrete K) (hL : IsHomotopicallyDiscrete L) :
    IsHomotopicallyDiscrete (K ⊗ L) := by
  let e : discrete.obj (SSet.π₀ K) ⊗ discrete.obj (SSet.π₀ L) ⟶
      discrete.obj (SSet.π₀ K × SSet.π₀ L) :=
    { app := fun _ => 𝟙 _ }
  have : IsIso e := (NatTrans.isIso_iff_isIso_app e).2 fun _ => inferInstanceAs (IsIso (𝟙 _))
  exact isHomotopicallyDiscrete_of_mark _
    ((isWeakEquivalence_tensorHom_of_kanComplex hK hL).comp (isWeakEquivalence_of_isIso e))

variable {Q : SegalGamma ⥤ SSet.{0}} (kQ : ∀ m, SSet.KanComplex (Q.obj m))

include kQ

/-- A functor out of `Γ` that is marked by a functor to sets with the Segal condition satisfies the
Segal condition. -/
theorem isWeakEquivalence_segal_of_mark {A : SegalGamma ⥤ Type} (μ : Q ⟶ A ⋙ discrete)
    (hμ : ∀ m, IsWeakEquivalence (μ.app m))
    (hA : ∀ m : ℕ, Function.Bijective fun (a : A.obj m) (β : Fin m) =>
      A.map (SegalGamma.segalMorphism m β) a) (m : ℕ) :
    IsWeakEquivalence (Pi.lift fun β : Fin m => Q.map (SegalGamma.segalMorphism m β)) := by
  have := kQ
  have (m : SegalGamma) : SSet.KanComplex ((A ⋙ discrete).obj m) :=
    inferInstanceAs (SSet.KanComplex (discrete.obj (A.obj m)))
  have h : Pi.lift (fun β : Fin m => Q.map (SegalGamma.segalMorphism m β)) ≫
      Limits.Pi.map (fun _ => μ.app _) = μ.app _ ≫
        Pi.lift fun β => (A ⋙ discrete).map (SegalGamma.segalMorphism m β) := by
    refine Limits.Pi.hom_ext _ _ fun β => ?_
    simp only [Category.assoc, Limits.Pi.map_π, Pi.lift_π, Pi.lift_π_assoc, μ.naturality]
  refine IsWeakEquivalence.of_comp_right (isWeakEquivalence_pi_map fun _ => hμ _) ?_
  rw [h]
  exact (hμ _).comp ((isWeakEquivalence_pi_lift_discrete_map_iff _).2 (hA m))

/-- The Segal condition passes to the product of a functor out of `Γ` with itself. -/
theorem isWeakEquivalence_segal_tensor
    (hQ : ∀ m : ℕ, IsWeakEquivalence
      (Pi.lift fun β : Fin m => Q.map (SegalGamma.segalMorphism m β))) (m : ℕ) :
    IsWeakEquivalence (Pi.lift fun β : Fin m => (Q ⊗ Q).map (SegalGamma.segalMorphism m β)) := by
  have := kQ
  exact isWeakEquivalence_pi_lift_tensorHom _ _ (hQ m) (hQ m)

end FurtherProofs.RelativeLoops
