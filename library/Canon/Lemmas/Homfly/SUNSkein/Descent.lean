/-
Functors out of Blanchet's category.
-/
import Canon.Homfly.SUNSkein
import Canon.Lemmas.Homfly.SUNSkein.EndUnit
import Canon.Lemmas.Homfly.SUNSkein.Ribbon
import Canon.Lemmas.TensorCat.NegligibleCompletion
import Canon.Lemmas.TensorCat.NegligibleQuotient
import Canon.Lemmas.TensorCat.TwistPivotalTrace

/-!
# Functors out of `H^{N,K}`

Let `G` be a full braided linear functor from the skein category with coupons to a category `D`
with duals in which idempotents split and no non-zero morphism has vanishing trace pairing, let
`G` preserve the twists and let the unit of `D` be non-zero.  As the endomorphisms of the empty
object of the skein category are its scalars, `G` induces a fully faithful such functor on
`H^{N,K}`, through its inclusion in the purified completion, and the object of a label goes to
the image of its Young idempotent.

## Main results

* `Homfly.SUNSkeinCategory.mem_sunNegligibleIdeal_iff`: the morphisms divided out.
* `Homfly.SUNSkeinCategory.exists_lift`: the induced functor.
-/

open CategoryTheory MonoidalCategory

universe w v u

noncomputable section

namespace Homfly.SUNSkeinCategory

variable {k : Type w} [Field k] {N : ℕ} (x s : kˣ)

/-- The morphisms divided out in `H^{N,K}` are those with vanishing trace pairing for the twist. -/
theorem mem_sunNegligibleIdeal_iff {P Q : completedCouponSkein k N x s} (f : P ⟶ Q) :
    f ∈ (sunNegligibleIdeal k N x s).hom P Q ↔ ∀ g : Q ⟶ P,
      TensorCat.ribbonTrace (TensorCat.karoubiTwist (CouponSkeinCategory.twist x s)) (f ≫ g) =
        0 := by
  have h : TensorCat.IsRibbon (C := completedCouponSkein k N x s)
      (TensorCat.karoubiTwist (CouponSkeinCategory.twist x s)) :=
    Idempotents.Karoubi.isRibbon_natIsoId (CouponSkeinCategory.isRibbon_twist x s)
  let _ := TensorCat.twistPivotal _ h.1
  have := TensorCat.isSpherical_twistPivotal h
  exact forall_congr' fun g => by rw [h.ribbonTrace_eq_leftTrace_twistPivotal]

variable {D : Type u} [Category.{v} D] [MonoidalCategory D] [BraidedCategory D]
  [RightRigidCategory D] [Preadditive D] [Linear k D] [MonoidalPreadditive D]
  [IsIdempotentComplete D] {θ' : 𝟭 D ≅ 𝟭 D}

open Classical in
/-- **Functors out of `H^{N,K}`.**  A full braided linear functor out of the skein category with
coupons that preserves the twists, into a category without negligible morphisms, induces a fully
faithful one out of `H^{N,K}`, which sends the object of a label to the image of its Young
idempotent. -/
theorem exists_lift (hN : 0 < N) (G : CouponSkeinCategory k N x s ⥤ D) [G.Braided] [G.Additive]
    [G.Linear k] [G.Full] (h : TensorCat.PreservesTwist G (CouponSkeinCategory.twist x s) θ')
    (hne : 𝟙 (𝟙_ D) ≠ 0)
    (hD : ∀ {X Y : D} (f : X ⟶ Y), (∀ g : Y ⟶ X, TensorCat.ribbonTrace θ' (f ≫ g) = 0) → f = 0) :
    ∃ (H : SUNSkeinCategory k N x s ⥤ D) (_ : H.Braided), H.Additive ∧ H.Linear k ∧ H.Full ∧
      H.Faithful ∧ TensorCat.PreservesTwist H (twist x s) θ' ∧
      ∀ μ ∈ completionLabels s,
        youngMorphism x s (CouponSkeinCategory.obj (k := k) (N := N) x s [false]) μ ≫
            youngMorphism x s (CouponSkeinCategory.obj (k := k) (N := N) x s [false]) μ =
          youngMorphism x s (CouponSkeinCategory.obj (k := k) (N := N) x s [false]) μ →
        ∃ (i : H.obj (young x s μ) ⟶
            G.obj (BraidRep.tensorPow (CouponSkeinCategory.obj x s [false]) μ.cells.card))
          (r : G.obj (BraidRep.tensorPow (CouponSkeinCategory.obj x s [false]) μ.cells.card) ⟶
            H.obj (young x s μ)),
          i ≫ r = 𝟙 _ ∧ r ≫ i =
            G.map (youngMorphism x s (CouponSkeinCategory.obj x s [false]) μ) := by
  have h1 : ∀ a : 𝟙_ (CouponSkeinCategory k N x s) ⟶ 𝟙_ (CouponSkeinCategory k N x s),
      G.map a = 0 → a = 0 := by
    intro a ha
    obtain ⟨c, rfl⟩ := CouponSkeinCategory.exists_smul_id_unit x s hN a
    rw [G.map_smul, G.map_id, smul_eq_zero] at ha
    rcases ha with rfl | h0
    · exact zero_smul _ _
    · refine absurd ?_ hne
      rw [← Functor.Monoidal.ε_η G, ← Category.comp_id (Functor.LaxMonoidal.ε G), h0,
        Limits.comp_zero, Limits.zero_comp]
  obtain ⟨H, hB, hA, hL, hF, hFa, hP, hr⟩ :=
    TensorCat.exists_lift_negligibleCompletion G h h1 hD (sunNegligibleIdeal k N x s)
      (fun f => mem_sunNegligibleIdeal_iff x s f)
  let H' : purifiedCouponSkein k N x s ⥤ D := H
  let _ : H'.Braided := hB
  have : H'.Additive := hA
  have : H'.Linear k := hL
  have : H'.Full := hF
  have : H'.Faithful := hFa
  refine ⟨toPurified k N x s ⋙ H', inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, fun X => hP ((toPurified k N x s).obj X), fun μ hl hμ => ?_⟩
  change ∃ (i : H.obj (young (k := k) (N := N) x s μ).obj ⟶ _)
    (r : _ ⟶ H.obj (young (k := k) (N := N) x s μ).obj), i ≫ r = 𝟙 _ ∧ r ≫ i = _
  rw [young_obj x s hl hμ]
  exact hr _ _ hμ

end Homfly.SUNSkeinCategory

end
