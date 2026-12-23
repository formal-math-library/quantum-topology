import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.Truncated.Linear.Relabel
import Canon.Lemmas.HigherCat.IdentityCompletion
import Canon.Lemmas.FurtherProofs.TVRT.Labels.NumberUnique

/-!
# The numbers at the unit of `Cat_ℂ`

The unit of `Cat_ℂ` is the category of vector spaces.  So the endomorphisms of its identity are the
complex numbers, and their composition is the multiplication.  In a presented `Cat_ℂ` the numbers
are given by the labels.

## Main results

* `HigherFusion.CatCPresentation.exists_mulEquiv_isNumber`: an isomorphism of monoids with the
  complex numbers, under which a label is its number.
-/

open CategoryTheory HigherCat HigherCat.NUpleSimplicialSpace FusionFieldTheory TensorCat
open FurtherProofs.TVRT

noncomputable section

namespace HigherFusion.CatCPresentation

variable {K : SegalGamma ⥤ NUpleSimplicialSpace.{1} 2} {P : CatCPresentation K}
  {x : (K.obj (1 : ℕ)).Obj}

/-- At a unit an endomorphism of the identity is one number only. -/
theorem IsNumber.eq (hx : IsUnitObj K x) {z w : ℂ} {ℓ : (endId (K.obj (1 : ℕ)) x).Obj}
    (hz : P.IsNumber z ℓ) (hw : P.IsNumber w ℓ) : z = w := by
  obtain ⟨A, γ, h₀, h₁, ℓ₁, t₁, i, hi⟩ := hz
  obtain ⟨B, δ, k₀, k₁, ℓ₂, t₂, j, hj⟩ := hw
  have key := @eq_of_isTransport_of_isUnitObj K P x hx
  dsimp only [IsTransport, iteratedLooping_two, iteratedLoopingMap_two] at key
  exact key ⟨γ, h₀, h₁, t₁⟩ ⟨δ, k₀, k₁, t₂⟩ (fun _ => rfl) (fun _ => rfl) hi hj

/-- A map that is the identity is the identity on the arrows between two objects. -/
private theorem homSpaceMapOfEq_eq_id {n : ℕ} {X : NUpleSimplicialSpace.{1} (n + 1)} {f : X ⟶ X}
    (hf : f = 𝟙 X) {x y : X.Obj} (hx : objMap f x = x) (hy : objMap f y = y) :
    homSpaceMapOfEq f hx hy = 𝟙 _ := by
  subst hf
  exact homSpaceMapOfEq_id x y hx hy

variable (P) in
/-- **The endomorphisms of the identity of the unit of `Cat_ℂ` are the complex numbers**, with their
multiplication: `P.IsNumber z ℓ` says that `ℓ` is the number `z` under this isomorphism. -/
theorem exists_mulEquiv_isNumber (hx : IsUnitObj K x) :
    ∃ e : End (hoCat.mk ((K.obj (1 : ℕ)).idHom x)) ≃* ℂ,
      ∀ (ℓ : (endId (K.obj (1 : ℕ)) x).Obj) (z : ℂ),
        P.IsNumber z ℓ ↔ e (hoCat.homMk ℓ) = z := by
  have hK := P.monoidal.2 (1 : ℕ)
  obtain ⟨R, ⟨T, i, _, hR⟩, h⟩ := exists_linked_number P hK.1 (𝟙 _) (y := x)
    (by rw [homSpaceMap_id]; exact isDwyerKanEquivalence_id_hom _)
    (isEquivalentObj_of_isUnitObj P.monoidal.1 hK hx P.isCatC.product.2.1)
  let β := RingEquiv.ofBijective (algebraMap ℂ (End (FGModuleCat.of ℂ ℂ))) bijective_algebraMap_line
  let e : End (hoCat.mk ((K.obj (1 : ℕ)).idHom x)) ≃* ℂ :=
    (T.asEquivalence.fullyFaithfulFunctor.mulEquivEnd _).trans (i.conj.trans β.symm.toMulEquiv)
  have hone : ∀ ℓ : (endId (K.obj (1 : ℕ)) x).Obj, P.IsNumber (e (hoCat.homMk ℓ)) ℓ := fun ℓ => by
    obtain ⟨z, hz, hn⟩ := h ℓ
    have h1 : e (hoCat.homMk ℓ) = z := β.symm_apply_eq.2 <|
      (congrArg (i.inv ≫ ·) (hR _ _ hz)).trans (i.inv_hom_id_assoc _)
    rw [h1]
    exact Eq.mp (congrArg (fun g => P.IsNumber z (objMap g ℓ))
      (homSpaceMapOfEq_eq_id (homSpaceMapOfEq_id x x rfl rfl) _ _)) hn
  exact ⟨e, fun ℓ z => ⟨fun hz => (hone ℓ).eq hx hz, fun hz => hz ▸ hone ℓ⟩⟩

end HigherFusion.CatCPresentation
