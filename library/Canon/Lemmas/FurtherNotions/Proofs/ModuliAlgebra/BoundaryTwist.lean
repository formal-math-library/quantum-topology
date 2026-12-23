import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.Cocone
import Canon.Lemmas.FurtherNotions.ModuliAlgebra.DualTwist
import Canon.Lemmas.FurtherNotions.Proofs.ModuliAlgebra.BoundaryHolonomy

/-!
# A twist of `Rep_q(G)` with the transposed square on duals

The dual of the twist of the braiding of the R-matrix is a twist of the same braiding.  Its inverse
square on a dual is the transpose of `twistSqInv`, for every `q`.

## Main results

* `FurtherNotions.ModuliAlgebra.isTwistOf_of_extends`: the twists with this property.
* `FurtherNotions.ModuliAlgebra.exists_isTwistOf`: there is such a twist.
-/

open CategoryTheory MonoidalCategory MonObj TensorProduct QuantumGroup ChainFactorization
open Canon Canon.GluingPattern FactorizationHomology.Bridge FurtherTheory.CharacterVariety

noncomputable section

namespace FurtherNotions.ModuliAlgebra

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ}

/-- The inverse square of the twist. -/
theorem twistPower_neg_two {A : Type*} [Category A] [MonoidalCategory A] [BraidedCategory A]
    [BalancedBraided A] (X : A) : (twistPower (-2) X).hom =
      (BalancedBraided.twist X).inv ≫ (BalancedBraided.twist X).inv := by
  rw [twistPower, show twistAut A ^ (-2 : ℤ) =
    (twistAut A)⁻¹ * (twistAut A)⁻¹ by group]
  rfl

/-- The transpose of an inverse is the inverse of the transpose. -/
theorem pairing_inv {E W R : Type*} {B : E → W → R} {s s' : E → E} {x y : W → W}
    (h : ∀ f v, B (s f) v = B f (x v)) (hs : ∀ f, s (s' f) = f) (hx : ∀ v, x (y v) = v) (f : E)
    (v : W) : B (s' f) v = B f (y v) := by
  conv_lhs => rw [← hx v, ← h, hs]

/-- The extension of a twist with the transposed components on duals is the twist of the data. -/
theorem isTwistOf_of_extends {D : RibbonDatum G ℂ q}
    {θ : 𝟭 (FreeLusztigRep G ℂ q) ≅ 𝟭 (FreeLusztigRep G ℂ q)}
    (hd : ∀ X : FreeLusztigRep G ℂ q,
      θ.hom.app (Xᘁ) = (show X ⟶ X from (braidTwist D).hom.app X)ᘁ)
    {t : 𝟭 (LocallyFiniteLusztigRep G ℂ q) ≅ 𝟭 (LocallyFiniteLusztigRep G ℂ q)}
    (ht : ∀ (X : LocallyFiniteLusztigRep G ℂ q) (A : FreeLusztigRep G ℂ q) (f : A.obj ⟶ X.obj),
      f ≫ (t.hom.app X).hom = (θ.hom.app A).hom ≫ f)
    (h : letI := braided D; TensorCat.IsTwist t) :
    letI := braided D
    letI := HalfPlane.balancedOfTwist t h
    IsTwistOf D := by
  let _ := FurtherTheory.CharacterVariety.braided (isRMatrixFamily_rFamily D)
  let _ := braided D
  let _ := HalfPlane.balancedOfTwist t h
  intro V _ f v
  have := finite_of_hasRightDual V
  let x : freeObj V ⟶ freeObj V := (braidTwist D).hom.app (freeObj V)
  have h1 : ∀ f v, toForm V (lin (t.hom.app (Vᘁ)) f) v = toForm V f (x.hom.1 v) := fun f v => by
    have hn : t.hom.app (Vᘁ) ≫ toStandardDual V = toStandardDual V ≫ t.hom.app _ :=
      (t.hom.naturality (toStandardDual V)).symm
    have e0 : (t.hom.app (standardDual V).rightDual).hom = (xᘁ).hom :=
      (Category.id_comp _).symm.trans ((ht (standardDual V).rightDual ((freeObj V)ᘁ) (𝟙 _)).trans
        ((Category.comp_id _).trans (congrArg (fun u => u.hom) (hd (freeObj V)))))
    have e2 := LinearMap.congr_fun (congrArg lin hn) f
    rw [← toStandardDual_apply, ← toStandardDual_apply]
    refine (LinearMap.congr_fun e2 v).trans ?_
    exact (LinearMap.congr_fun (congrArg (fun u => u.1 ((toStandardDual V).hom.1 f)) e0) v).trans
      (FreeLusztigRep.rightAdjointMate_apply x _ v)
  have hE : ∀ f, lin (t.hom.app (Vᘁ)) (lin (t.inv.app (Vᘁ)) f) = f := fun f => by
    have e := LinearMap.congr_fun (congrArg lin (t.inv_hom_id_app (Vᘁ))) f
    exact e
  let y : freeObj V ⟶ freeObj V := (braidTwist D).inv.app (freeObj V)
  have hy : ∀ v, x.hom.1 (y.hom.1 v) = v := fun v => congrArg (fun u => u.hom.1 v)
    ((braidTwist D).inv_hom_id_app (freeObj V))
  have h3 := pairing_inv (B := fun f v => toForm V f v) h1 hE hy
  have h4 : toForm V (lin (t.inv.app (Vᘁ)) (lin (t.inv.app (Vᘁ)) f)) v =
      toForm V f (y.hom.1 (y.hom.1 v)) := (h3 _ v).trans (h3 f _)
  have e1 : lin (twistPower (-2) (Vᘁ : LocallyFiniteLusztigRep G ℂ q)).hom f =
      lin (t.inv.app (Vᘁ)) (lin (t.inv.app (Vᘁ)) f) :=
    congrArg (fun u => lin u f) (twistPower_neg_two (Vᘁ))
  have e2 : twistSqInv D (freeObj V) v = y.hom.1 (y.hom.1 v) :=
    LinearMap.congr_fun (twistSqInv_eq D (freeObj V)) v
  rw [e1, e2]
  exact h4

/-- The braiding of the R-matrix has a twist which is the one of the data. -/
theorem exists_isTwistOf (D : RibbonDatum G ℂ q) :
    ∃ θ : @BalancedBraided (LocallyFiniteLusztigRep G ℂ q) _ _ (braided D),
      @IsTwistOf I _ Λ _ _ _ G q (braided D) D θ := by
  let _ := FurtherTheory.CharacterVariety.braided (isRMatrixFamily_rFamily D)
  let _ := braided D
  obtain ⟨θ, hθ, hd⟩ := exists_dual_twist (θ := braidTwist D)
    (FreeLusztigRep.isTwist_twist (0 : Λ →+ ZMod 2) fun _ => rfl)
  obtain ⟨t, ht⟩ := exists_automorphism θ
  exact ⟨HalfPlane.balancedOfTwist t (isTwist_of_extends hθ ht),
    isTwistOf_of_extends hd ht _⟩

end FurtherNotions.ModuliAlgebra

end
