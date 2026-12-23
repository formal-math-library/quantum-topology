/-
The twist of `H^{N,K}` is a ribbon structure.
-/
import Canon.Homfly.SUNSkein
import Canon.Lemmas.TensorCat.SubcategoryModular

/-!
# The ribbon structure of Blanchet's category `H^{N,K}`

The idempotent completion of the skein category with coupons, its purification and the full
subcategory `H^{N,K}` of the labelled rows are ribbon categories, and the inclusion of `H^{N,K}`
in the purified completion respects the structure.

* `Homfly.SUNSkeinCategory.toPurified`: the inclusion, with
  `Homfly.SUNSkeinCategory.toPurified_preservesTwist`.
* `Homfly.SUNSkeinCategory.isRibbon_purifiedTwist`, `Homfly.SUNSkeinCategory.isRibbon_twist`.
* `Homfly.SUNSkeinCategory.young_obj`: the object of a label in the purified completion.
* `Homfly.SUNSkeinCategory.hopfInvariant_eq`: the invariant of the Hopf link, computed there.
-/

open CategoryTheory MonoidalCategory

noncomputable section

universe w

namespace Homfly.SUNSkeinCategory

/-- The inclusion of `H^{N,K}` in the purified completion. -/
def toPurified (k : Type w) [Field k] (N : ℕ) (x s : kˣ) :
    SUNSkeinCategory k N x s ⥤ purifiedCouponSkein k N x s :=
  (isLabelled k N x s).ι

variable {k : Type w} [Field k] {N : ℕ} (x s : kˣ)

/-- The inclusion is braided. -/
instance toPurifiedBraided : (toPurified k N x s).Braided :=
  inferInstanceAs (isLabelled k N x s).ι.Braided

/-- The inclusion is full. -/
instance toPurified_full : (toPurified k N x s).Full :=
  inferInstanceAs (isLabelled k N x s).ι.Full

/-- The inclusion is faithful. -/
instance toPurified_faithful : (toPurified k N x s).Faithful :=
  inferInstanceAs (isLabelled k N x s).ι.Faithful

/-- The inclusion is additive. -/
instance toPurified_additive : (toPurified k N x s).Additive :=
  inferInstanceAs (isLabelled k N x s).ι.Additive

/-- The inclusion is linear. -/
instance toPurified_linear : (toPurified k N x s).Linear k where
  map_smul _ _ := rfl

/-- The twist of the purified completion: the class of that of the completion. -/
abbrev purifiedTwist : 𝟭 (purifiedCouponSkein k N x s) ≅ 𝟭 (purifiedCouponSkein k N x s) :=
  TensorIdeal.Quotient.natIsoId (sunNegligibleIdeal k N x s)
    (TensorCat.karoubiTwist (CouponSkeinCategory.twist x s))

/-- The inclusion preserves the twists. -/
theorem toPurified_preservesTwist :
    TensorCat.PreservesTwist (toPurified k N x s) (twist x s) (purifiedTwist x s) :=
  fun _ => rfl

/-- The twist of the purified completion is a ribbon structure. -/
theorem isRibbon_purifiedTwist :
    TensorCat.IsRibbon (purifiedTwist (k := k) (N := N) x s) := by
  have h : TensorCat.IsRibbon (C := completedCouponSkein k N x s)
      (TensorCat.karoubiTwist (CouponSkeinCategory.twist x s)) :=
    Idempotents.Karoubi.isRibbon_natIsoId (CouponSkeinCategory.isRibbon_twist x s)
  exact h.quotient _

/-- **The twist of `H^{N,K}` is a ribbon structure.** -/
theorem isRibbon_twist : TensorCat.IsRibbon (twist (k := k) (N := N) x s) :=
  TensorCat.isRibbon_restrictTwist _ _ (fun _ => signedRows_rightDual _)
    (isRibbon_purifiedTwist x s)

/-- The object of a label lies over the class of the image of its Young morphism. -/
theorem young_obj {μ : YoungDiagram} (hμ : μ ∈ completionLabels s)
    (hy : youngMorphism x s (CouponSkeinCategory.obj (k := k) (N := N) x s [false]) μ ≫
        youngMorphism x s (CouponSkeinCategory.obj (k := k) (N := N) x s [false]) μ =
      youngMorphism x s (CouponSkeinCategory.obj (k := k) (N := N) x s [false]) μ) :
    (young (k := k) (N := N) x s μ).obj = (sunNegligibleIdeal k N x s).quotientFunctor.obj
      (TensorCat.idempotentCompletion.mk
        (BraidRep.tensorPow (CouponSkeinCategory.obj x s [false]) μ.cells.card) _ hy) :=
  congrArg ObjectProperty.FullSubcategory.obj (dif_pos hμ)

/-- The invariant of the Hopf link is the scalar of the pairing of the underlying objects. -/
theorem hopfInvariant_eq (μ ν : YoungDiagram) :
    hopfInvariant (k := k) (N := N) x s μ ν =
      TensorCat.endScalar k (TensorCat.sPairing (purifiedTwist x s)
        (young (k := k) (N := N) x s μ).obj (young (k := k) (N := N) x s ν).obj) :=
  TensorCat.endScalar_fullSubcategory k (isLabelled k N x s) _

end Homfly.SUNSkeinCategory

end
