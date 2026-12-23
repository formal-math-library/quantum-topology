/-
Monoidal functors from the twisted linearised group to twisted graded 2-vector spaces compare the
cocycles.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.GradedTwoVect.Completion.Scalars
import Canon.Lemmas.HigherFusion.FusionTwo.GradedTwoVect.Twist
import Canon.Lemmas.HigherFusion.FusionTwo.TwistedGroup

/-!
# The coboundary of a monoidal functor on the twisted linearised group

Let a linear monoidal functor send every element `a` of a group to a line of degree `a`.  If its
source carries the pentagonator of the 4-cocycle `ω` and its target that of `ω'`, the scalars of its
associativity cells show that the two cocycles differ by a coboundary.

## Main results

* `HigherFusion.GradedTwoVect.exists_coboundary`: the statement.
-/

universe u v

open CategoryTheory Bicategory CategoryTheory.Linearisation
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod Classical

noncomputable section

namespace HigherFusion.GradedTwoVect

private theorem cancel {M : Type*} [CommGroup M] {p q r s t x₁ x₂ x₃ y₁ y₂ z z' : M}
    (h : (p * s / t)⁻¹ * s * (x₁ * (x₂ * ((q * r / t)⁻¹ * q * (x₃ * z')))) =
      (t⁻¹ * t⁻¹)⁻¹ * (z * t⁻¹) * (y₁ * y₂)) :
    x₁ / p * (x₂ / t) * (x₃ / r) * z' = y₁ / t * (y₂ / t) * z := by
  replace h := congrArg Additive.ofMul h
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_div, ofMul_inv] at h ⊢
  rw [← sub_eq_zero] at h ⊢
  rw [← h]
  abel

variable {k : Type u} [Field k] {G : Type v} [Group G]
  {F : MonoidalHomomorphismData (Linearisation.tensorUnit k (Discrete G)) (tensorUnit k G)}
  (hF : ∀ A, Subsingleton (F.obj A).ι)

include hF

/-- The associativity cells multiply by units. -/
theorem exists_assoc_scalar : ∃ ψ : G → G → G → kˣ, ∀ A B C : Linearisation k (Discrete G),
    MultipliesBy (F.ω A B C).hom (ψ A.as.as B.as.as C.as.as : k) := by
  have h (a b c : G) := exists_multipliesBy
    (@instSubsingletonProd _ _ (@instSubsingletonProd _ _ (hF ⟨⟨a⟩⟩) (hF ⟨⟨b⟩⟩)) (hF ⟨⟨c⟩⟩)) (hF _)
    (bijective_src_comp₃ ((bijective_src_χApp F _ _).prodMap Function.bijective_id)
      (bijective_src_χApp F _ _) (bijective_src_map _ _))
    (bijective_src_comp₃ (f := (tensorAssociator k G).assocApp _ _ _)
      Function.bijective_id (Function.bijective_id.prodMap (bijective_src_χApp F _ _))
      (bijective_src_χApp F _ _))
    (F.ω ⟨⟨a⟩⟩ ⟨⟨b⟩⟩ ⟨⟨c⟩⟩)
  choose ψ hψ using h
  exact ⟨ψ, fun A B C => hψ A.as.as B.as.as C.as.as⟩

omit hF in
theorem multipliesBy_pentagonator (ω : (Fin 4 → G) → kˣ) (hd : ∀ A x, (F.obj A).deg x = A.as.as)
    (A B C D : Linearisation k (Discrete G)) :
    MultipliesBy ((pentagonator ω).app (F.obj A) (F.obj B) (F.obj C) (F.obj D)).hom
      (ω ![A.as.as, B.as.as, C.as.as, D.as.as] : k) :=
  (scalesBy_pentagonator ω _ _ _ _).congr fun x => by
    change ((ω ![(F.obj A).deg _, (F.obj B).deg _, (F.obj C).deg _, (F.obj D).deg _] : kˣ) : k) = _
    rw [hd, hd, hd, hd]

variable [F.toPseudofunctor.LocallyLinear k] (hN : ∀ A, Nonempty (F.obj A).ι) {u : G → kˣ}
  (hu : ∀ A : Linearisation k (Discrete G), MultipliesBy (F.mapId A).hom (u A.as.as : k))
  {ψ : G → G → G → kˣ} (hψ : ∀ A B C : Linearisation k (Discrete G),
    MultipliesBy (F.ω A B C).hom (ψ A.as.as B.as.as C.as.as : k)) (ω : (Fin 4 → G) → kˣ)

include hN hu hψ

-- The cells of the pasting are weighed one by one.
set_option maxHeartbeats 3200000 in
set_option backward.isDefEq.respectTransparency false in
/-- The scalar of the side of (HTA1) through the pentagonator of the target. -/
theorem multipliesBy_hta1Left (hd : ∀ A x, (F.obj A).deg x = A.as.as) (a b c d : G) :
    MultipliesBy (F.hta1Left (pentagonator ω) ⟨⟨a⟩⟩ ⟨⟨b⟩⟩ ⟨⟨c⟩⟩ ⟨⟨d⟩⟩)
      ((u (a * b * c) * u d / u (a * b * c * d))⁻¹ * u d *
        (ψ a b c * (ψ a (b * c) d * ((u a * u (b * c * d) / u (a * (b * c * d)))⁻¹ * u a *
          (ψ b c d * ω ![a, b, c, d])))) : kˣ) := by
  have hx := fun {A B A' B' : Linearisation k (Discrete G)} (f : A ⟶ A') (g : B ⟶ B') =>
    multipliesBy_χNat hF hN hu f g
  apply MultipliesBy.congr
  case hη =>
    unfold MonoidalHomomorphismData.hta1Left TensorComparison.hta1Left TensorComparison.ωFig
      TensorAssociator.tensorIso33 bicategoricalComp
    repeat' first
      | with_reducible exact hx _ _
      | with_reducible exact hu _
      | with_reducible exact multipliesBy_pentagonator ω hd _ _ _ _
      | with_reducible apply MultipliesBy.comp
      | with_reducible apply MultipliesBy.whiskerLeft
      | with_reducible apply MultipliesBy.whiskerRight
      | with_reducible apply MultipliesBy.trans
      | with_reducible apply MultipliesBy.symm
      | with_reducible apply MultipliesBy.inv
      | with_reducible apply MultipliesBy.tensorHomIso
      | with_reducible apply MultipliesBy.whiskerLeftIso
      | exact ScalesBy.of_isPlain _
      | exact hψ _ _ _
  case h =>
    simp only [one_mul, mul_one, inv_one, inv_inv, ← Units.val_inv_eq_inv_val, ← Units.val_mul]
    rfl

-- The cells of the pasting are weighed one by one.
set_option maxHeartbeats 3200000 in
set_option backward.isDefEq.respectTransparency false in
/-- The scalar of the side of (HTA1) through the pentagonator of the source. -/
theorem multipliesBy_hta1Right (a b c d : G) :
    MultipliesBy (F.hta1Right (twistedPentagonator ω) ⟨⟨a⟩⟩ ⟨⟨b⟩⟩ ⟨⟨c⟩⟩ ⟨⟨d⟩⟩)
      (((u (a * b * c * d))⁻¹ * (u (a * (b * c) * d))⁻¹)⁻¹ *
        (ω ![a, b, c, d] * (u (a * b * c * d))⁻¹) * (ψ (a * b) c d * ψ a b (c * d)) : kˣ) := by
  have hm := fun {A B C : Linearisation k (Discrete G)} (f : A ⟶ B) (g : B ⟶ C) =>
    multipliesBy_mapComp hF hN hu f g
  apply MultipliesBy.congr
  case hη =>
    unfold MonoidalHomomorphismData.hta1Right TensorComparison.hta1Right TensorComparison.ωFig
      Pseudofunctor.mapComp₃ TensorAssociator.tensorNat idNat bicategoricalComp
    repeat' first
      | with_reducible exact hm _ _
      | with_reducible exact multipliesBy_map₂ F.toPseudofunctor _
      | with_reducible apply MultipliesBy.comp
      | with_reducible apply MultipliesBy.whiskerLeft
      | with_reducible apply MultipliesBy.whiskerRight
      | with_reducible apply MultipliesBy.trans
      | with_reducible apply MultipliesBy.symm
      | with_reducible apply MultipliesBy.inv
      | with_reducible apply MultipliesBy.tensorHomIso
      | with_reducible apply MultipliesBy.whiskerLeftIso
      | exact ScalesBy.of_isPlain _
      | exact hψ _ _ _
  case h =>
    simp only [one_mul, mul_one, inv_one, inv_inv, scalar_twistedPentagonator,
      ← Units.val_inv_eq_inv_val, ← Units.val_mul]
    rfl

omit hN hu hψ

/-- A linear monoidal functor from the linearised group twisted by `ω` to the graded 2-vector spaces
twisted by `ω'`, with a line of degree `a` as value at `a`, shows that `ω` and `ω'` differ by a
coboundary. -/
theorem exists_coboundary (hN : ∀ A, Nonempty (F.obj A).ι)
    (hd : ∀ A x, (F.obj A).deg x = A.as.as) {ω ω' : (Fin 4 → G) → kˣ}
    {hω : IsNormalizedCocycle ω} {hω' : IsNormalizedCocycle ω'}
    (h : F.HTA1 (twistedGroup ω hω) (monoidal ω' hω')) :
    ∃ ψ : G → G → G → kˣ, ∀ a b c d, ψ a b c * ψ a (b * c) d * ψ b c d * ω' ![a, b, c, d] =
      ψ (a * b) c d * ψ a b (c * d) * ω ![a, b, c, d] := by
  obtain ⟨u, hu⟩ := exists_mapId_scalar hF
  obtain ⟨ψ, hψ⟩ := exists_assoc_scalar hF
  refine ⟨fun a b c => ψ a b c / u (a * b * c), fun a b c d => ?_⟩
  have hL := multipliesBy_hta1Left hF hN hu hψ ω' hd a b c d
  have hR := multipliesBy_hta1Right hF hN hu hψ ω a b c d
  have h' : F.hta1Left (pentagonator ω') ⟨⟨a⟩⟩ ⟨⟨b⟩⟩ ⟨⟨c⟩⟩ ⟨⟨d⟩⟩ =
    F.hta1Right (twistedPentagonator ω) ⟨⟨a⟩⟩ ⟨⟨b⟩⟩ ⟨⟨c⟩⟩ ⟨⟨d⟩⟩ := h _ _ _ _
  rw [h'] at hL
  have hb : Function.Bijective (F.hta1Source ⟨⟨a⟩⟩ ⟨⟨b⟩⟩ ⟨⟨c⟩⟩ ⟨⟨d⟩⟩).src :=
    bijective_src_comp
      (((bijective_src_χApp F _ _).prodMap Function.bijective_id).prodMap Function.bijective_id)
      (bijective_src_comp ((bijective_src_χApp F _ _).prodMap Function.bijective_id)
        (bijective_src_comp (bijective_src_χApp F _ _) (bijective_src_comp₃
          (bijective_src_map _ _) (bijective_src_map _ _) (bijective_src_map _ _))))
  obtain ⟨p, -⟩ := hb.2 ((((hN _).some, (hN _).some), (hN _).some), (hN _).some)
  have e : (u (a * b * c) * u d / u (a * b * c * d))⁻¹ * u d *
      (ψ a b c * (ψ a (b * c) d * ((u a * u (b * c * d) / u (a * (b * c * d)))⁻¹ * u a *
        (ψ b c d * ω' ![a, b, c, d])))) =
      ((u (a * b * c * d))⁻¹ * (u (a * (b * c) * d))⁻¹)⁻¹ *
        (ω ![a, b, c, d] * (u (a * b * c * d))⁻¹) * (ψ (a * b) c d * ψ a b (c * d)) :=
    Units.ext (hL.weight_eq hR p (Units.ne_zero _))
  have e₁ : a * b * c * d = a * (b * c * d) := by simp only [mul_assoc]
  have e₂ : a * (b * c) * d = a * (b * c * d) := by simp only [mul_assoc]
  have e₃ : a * b * (c * d) = a * (b * c * d) := by simp only [mul_assoc]
  rw [e₁, e₂] at e
  dsimp only
  rw [e₁, e₂, e₃]
  exact cancel e

end HigherFusion.GradedTwoVect
