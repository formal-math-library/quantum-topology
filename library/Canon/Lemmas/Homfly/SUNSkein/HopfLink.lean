/-
The invariants of the coloured Hopf link of Blanchet's category are values of the HOMFLY-PT skein.
-/
import Canon.Lemmas.Homfly.SUNSkein.EvaluationFunctor
import Canon.Lemmas.Homfly.SUNSkein.PointValues
import Canon.Lemmas.Homfly.SUNSkein.PurifiedPoint
import Canon.Lemmas.Homfly.SUNSkein.Ribbon
import Canon.Lemmas.Homfly.SUNSkein.YoungHom
import Canon.Lemmas.Homfly.SUNSkein.YoungImage
import Canon.Lemmas.Homfly.SkeinCategory.EndUnit

/-!
# The coloured Hopf link

The `S`-matrix of Blanchet's category consists of the values of the HOMFLY-PT skein at the Hopf link
of linking number `+1` whose components are coloured by two Young diagrams: each component is
replaced by parallel strands, one for each cell, and the Young idempotent is inserted.

* `TensorCat.sPairing_quotientCompletion_idem`: the pairing of the images of two idempotents.
* `Homfly.SUNSkeinCategory.ribbonTrace_youngMorphism_eq_hopfInvariant`: the coloured Hopf link in
  the framed HOMFLY-PT skein category is `hopfInvariant` times the empty link.
-/

open CategoryTheory MonoidalCategory

universe w v u

noncomputable section

namespace TensorCat

open Idempotents Functor.LaxMonoidal Functor.OplaxMonoidal

attribute [local instance] Karoubi.monoidalCategoryStruct Karoubi.monoidalCategory
  Karoubi.braidedCategory Karoubi.rightRigidCategory

variable {k : Type w} [Field k] {C : LinearMonoidalCat.{w, v, u} k} [BraidedCategory C]
  [RightRigidCategory C]

/-- The Hopf pairing of the images of two idempotents in a quotient of the completion is the trace
of the double braiding with the idempotents inserted, where that is a scalar. -/
theorem sPairing_quotientCompletion_idem (θ : 𝟭 C ≅ 𝟭 C)
    (I : TensorIdeal k (idempotentCompletion C)) [RightRigidCategory I.Quotient] {X Y : C}
    {p : X ⟶ X} {q : Y ⟶ Y} (hp : p ≫ p = p) (hq : q ≫ q = q) {a : k}
    (ha : ribbonTrace θ ((p ⊗ₘ q) ≫ (β_ X Y).hom ≫ (β_ Y X).hom) = a • 𝟙 (𝟙_ C)) :
    sPairing (TensorIdeal.Quotient.natIsoId I (karoubiTwist θ))
        (I.quotientFunctor.obj (idempotentCompletion.mk X p hp))
        (I.quotientFunctor.obj (idempotentCompletion.mk Y q hq)) =
      a • 𝟙 (𝟙_ I.Quotient) := by
  have hF : PreservesTwist I.quotientFunctor (karoubiTwist θ)
      (TensorIdeal.Quotient.natIsoId I (karoubiTwist θ)) := fun _ => rfl
  refine (sPairing_map I.quotientFunctor hF _ _).trans ?_
  have h : sPairing (karoubiTwist θ) (idempotentCompletion.mk X p hp)
      (idempotentCompletion.mk Y q hq) = a • 𝟙 (𝟙_ (idempotentCompletion C)) := by
    refine Karoubi.Hom.ext ((Supplements.karoubi_ribbonTrace_f θ _).trans (Eq.trans ?_ ha))
    refine congrArg (ribbonTrace θ) ?_
    change ((p ⊗ₘ q) ≫ (β_ X Y).hom) ≫ (q ⊗ₘ p) ≫ (β_ Y X).hom = _
    rw [BraidedCategory.braiding_naturality, Category.assoc,
      BraidedCategory.braiding_naturality_assoc, tensorHom_comp_tensorHom_assoc, hp, hq]
  rw [h, I.quotientFunctor.map_smul, I.quotientFunctor.map_id, Linear.smul_comp, Linear.comp_smul]
  exact congrArg (a • ·) ((congrArg (ε I.quotientFunctor ≫ ·) (Category.id_comp _)).trans
    (Functor.Monoidal.ε_η _))

end TensorCat

namespace Homfly.SUNSkeinCategory

variable {k : Type w} [Field k] {N : ℕ} (x s : kˣ)

/-- The invariant of the coloured Hopf link is its value in the skein category with coupons. -/
theorem hopfInvariant_eq_of_ribbonTrace (h : 𝟙 (𝟙_ (SUNSkeinCategory k N x s)) ≠ 0)
    {μ ν : YoungDiagram} (hμ : μ ∈ completionLabels s) (hν : ν ∈ completionLabels s) {a : k}
    (ha : TensorCat.ribbonTrace (CouponSkeinCategory.twist x s)
        ((youngMorphism x s (@CouponSkeinCategory.obj k _ N x s [false]) μ ⊗ₘ
          youngMorphism x s (CouponSkeinCategory.obj x s [false]) ν) ≫
            (β_ _ _).hom ≫ (β_ _ _).hom) =
      a • 𝟙 (𝟙_ (CouponSkeinCategory k N x s))) :
    @hopfInvariant k _ N x s μ ν = a := by
  have hy := fun {μ : YoungDiagram} (hμ : μ ∈ completionLabels s) =>
    youngMorphism_comp_self_of_mem x s _
      (CouponSkeinCategory.crossing_point (k := k) (N := N) x s) hμ
  rw [hopfInvariant_eq, young_obj x s hμ (hy hμ), young_obj x s hν (hy hν)]
  refine (congrArg (TensorCat.endScalar (C := purifiedCouponSkein k N x s) k)
    (TensorCat.sPairing_quotientCompletion_idem (CouponSkeinCategory.twist x s)
      (sunNegligibleIdeal k N x s) (hy hμ) (hy hν) ha)).trans ?_
  exact TensorCat.endScalar_smul_id (C := purifiedCouponSkein k N x s) k
    (fun e => h (ObjectProperty.hom_ext _ e)) _

/-- **The coloured Hopf link.**  Replace the components of the Hopf link of linking number `+1` by
parallel strands, one for each cell of `μ` and of `ν`, and insert the Young idempotents.  In the
framed HOMFLY-PT skein category with the parameters of `H^{N,K}`, without coupons, the result is
`hopfInvariant x s μ ν` times the empty link. -/
theorem ribbonTrace_youngMorphism_eq_hopfInvariant
    (h : 𝟙 (𝟙_ (SUNSkeinCategory k N x s)) ≠ 0) {μ ν : YoungDiagram}
    (hμ : μ ∈ completionLabels s) (hν : ν ∈ completionLabels s) :
    TensorCat.ribbonTrace
        (SkeinCategory.twist x (s ^ N)⁻¹ ((s : k) - (↑s⁻¹ : k)) (QuantumGroup.qInt s N))
        ((youngMorphism x s (SkeinCategory.obj x _ _ _ [false]) μ ⊗ₘ
          youngMorphism x s (SkeinCategory.obj x _ _ _ [false]) ν) ≫
            (β_ _ _).hom ≫ (β_ _ _).hom) =
      @hopfInvariant k _ N x s μ ν • 𝟙 (𝟙_ (SkeinCategory k x _ _ _)) := by
  let v := (s ^ N)⁻¹
  let z := (s : k) - (↑s⁻¹ : k)
  let δ := QuantumGroup.qInt (s : kˣ) (N : ℤ)
  obtain ⟨G, iG, iA, iL, hG, ⟨e⟩⟩ := SkeinCategory.exists_evaluationFunctor
    (CouponSkeinCategory.isRibbon_twist (k := k) (N := N) x s)
    (X := CouponSkeinCategory.obj x s [false]) (x := x) (v := v) (z := z) (δ := δ)
    (CouponSkeinCategory.braiding_point x s) (CouponSkeinCategory.map_kink x s)
    (CouponSkeinCategory.ribbonDim_point x s)
  let W : SkeinCategory k x v z δ := SkeinCategory.obj x v z δ [false]
  let X : CouponSkeinCategory k N x s := CouponSkeinCategory.obj x s [false]
  let P := BraidRep.tensorPow W μ.cells.card
  let P' := BraidRep.tensorPow W ν.cells.card
  let Q := BraidRep.tensorPow X μ.cells.card
  let Q' := BraidRep.tensorPow X ν.cells.card
  let y : P ⟶ P := youngMorphism x s W μ
  let y' : P' ⟶ P' := youngMorphism x s W ν
  let w : Q ⟶ Q := youngMorphism x s X μ
  let w' : Q' ⟶ Q' := youngMorphism x s X ν
  let f : P ⊗ P' ⟶ P ⊗ P' := (y ⊗ₘ y') ≫ (β_ P P').hom ≫ (β_ P' P).hom
  let g : Q ⊗ Q' ⟶ Q ⊗ Q' := (w ⊗ₘ w') ≫ (β_ Q Q').hom ≫ (β_ Q' Q).hom
  obtain ⟨c, hc⟩ := SkeinCategory.exists_smul_id_unit x v z δ
    (TensorCat.ribbonTrace (SkeinCategory.twist x v z δ) f)
  let i : G.obj P ≅ Q := powImageIso G e μ.cells.card
  let j : G.obj P' ≅ Q' := powImageIso G e ν.cells.card
  let E : G.obj (P ⊗ P') ≅ Q ⊗ Q' := (Functor.Monoidal.μIso G P P').symm ≪≫ (i ⊗ᵢ j)
  have hfg : G.map f ≫ E.hom = E.hom ≫ g := by
    have hi : i.hom ≫ w = G.map y ≫ i.hom := (map_youngMorphism G e x s μ).symm
    have hj : j.hom ≫ w' = G.map y' ≫ j.hom := (map_youngMorphism G e x s ν).symm
    simp only [f, g, E, G.map_comp, Functor.Monoidal.map_tensor, Functor.map_braiding,
      Iso.trans_hom, Iso.symm_hom, Functor.Monoidal.μIso_inv, tensorIso_hom, Category.assoc,
      Functor.Monoidal.μ_δ_assoc]
    rw [tensorHom_comp_tensorHom_assoc, hi, hj, ← tensorHom_comp_tensorHom_assoc,
      BraidedCategory.braiding_naturality_assoc i.hom j.hom,
      BraidedCategory.braiding_naturality j.hom i.hom]
  have ha : TensorCat.ribbonTrace (CouponSkeinCategory.twist x s) g =
      c • 𝟙 (𝟙_ (CouponSkeinCategory k N x s)) := by
    rw [show g = E.inv ≫ G.map f ≫ E.hom by rw [hfg, Iso.inv_hom_id_assoc],
      TensorCat.ribbonTrace_conj, TensorCat.ribbonTrace_map G hG, hc, G.map_smul, G.map_id,
      Linear.smul_comp, Linear.comp_smul, Category.id_comp, Functor.Monoidal.ε_η]
  rw [hopfInvariant_eq_of_ribbonTrace x s h hμ hν ha]
  exact hc

end Homfly.SUNSkeinCategory

end
