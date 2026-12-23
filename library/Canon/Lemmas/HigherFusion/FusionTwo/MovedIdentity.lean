import Canon.HigherFusion.FusionTwo.Classification.SVectNondegenerate
import Mathlib.CategoryTheory.Monoidal.Braided.Transport

/-!
# The identity functor moved along isomorphisms

A family of isomorphisms `X ≅ f X` in a braided fusion category with Müger centre `sVect` moves the
identity to a functor with values `f X`, an endomorphism in the category of compatible equivalences.
Moving along an extension of the parity of `sVect` gives the parity of that category.

## Main definitions

* `HigherFusion.SVectNondegenerate.move`: the identity moved along isomorphisms.

## Main results

* `HigherFusion.SVectNondegenerate.move_comp`: moving along two families in turn.
* `HigherFusion.SVectNondegenerate.move_natIso`: moving along an extension of the parity.
-/

open CategoryTheory MonoidalCategory TensorCat

universe u

namespace HigherFusion.SVectNondegenerate

variable {k : Type u} [Field k] {B : SVectNondegenerate k} {f g : B.carrier → B.carrier}

/-- The identity functor with its values moved along isomorphisms. -/
def moveFunctor (φ : ∀ X, X ≅ f X) : B.carrier ⥤ B.carrier :=
  (𝟭 B.carrier).copyObj f φ

/-- The moved functor is isomorphic to the identity. -/
def moveIso (φ : ∀ X, X ≅ f X) : 𝟭 B.carrier ≅ moveFunctor φ :=
  (𝟭 B.carrier).isoCopyObj f φ

instance (φ : ∀ X, X ≅ f X) : (moveFunctor φ).Monoidal := .transport (moveIso φ)

instance (φ : ∀ X, X ≅ f X) : NatTrans.IsMonoidal (moveIso φ).hom :=
  Functor.Monoidal.natTransIsMonoidal_of_transport (moveIso φ)

instance (φ : ∀ X, X ≅ f X) : (moveFunctor φ).Braided where
  braided := (Functor.LaxBraided.ofNatIso (moveIso φ)).braided

/-- The identity moved along isomorphisms, as a compatible equivalence. -/
def move (φ : ∀ X, X ≅ f X) : B ⟶ B where
  functor := moveFunctor φ
  equivalence := ⟨⟨by intros; simp [moveFunctor, Functor.copyObj]; rfl⟩,
    ⟨by intros; simp [moveFunctor, Functor.copyObj]; rfl⟩,
    Functor.isEquivalence_of_iso (moveIso φ)⟩
  iso := Functor.isoWhiskerLeft B.embedding (moveIso φ).symm ≪≫ B.embedding.rightUnitor
  isMonoidal := by
    dsimp only [Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerLeft_hom]
    infer_instance

/-- Moving along two families in turn is moving along their composite. -/
theorem move_comp (φ : ∀ X, X ≅ f X) (ψ : ∀ X, X ≅ g X) :
    move φ ≫ move ψ = move fun X => φ X ≪≫ ψ (f X) := by
  refine Hom.ext' (Functor.hext (fun _ => rfl) fun X Y h => heq_of_eq ?_) (heq_of_eq ?_)
    (fun X Y => heq_of_eq ?_) (fun e => heq_of_eq ?_)
  · exact (by simp : (ψ (f X)).inv ≫ ((φ X).inv ≫ h ≫ (φ Y).hom) ≫ (ψ (f Y)).hom =
      ((ψ (f X)).inv ≫ (φ X).inv) ≫ h ≫ (φ Y).hom ≫ (ψ (f Y)).hom)
  · refine (Hom.comp_ε (move φ) (move ψ)).trans ?_
    exact (by simp : (𝟙 _ ≫ (ψ (𝟙_ _)).hom) ≫ (ψ (𝟙_ _)).inv ≫ (𝟙 _ ≫ (φ (𝟙_ _)).hom) ≫
        (ψ _).hom = 𝟙 (𝟙_ B.carrier) ≫ (φ (𝟙_ _)).hom ≫ (ψ _).hom)
  · refine (Hom.comp_μ (move φ) (move ψ) X Y).trans ?_
    exact (by simp [tensorHom_comp_tensorHom_assoc] :
      (((ψ (f X)).inv ⊗ₘ (ψ (f Y)).inv) ≫ 𝟙 _ ≫ (ψ (f X ⊗ f Y)).hom) ≫ (ψ (f X ⊗ f Y)).inv ≫
        (((φ X).inv ⊗ₘ (φ Y).inv) ≫ 𝟙 _ ≫ (φ (X ⊗ Y)).hom) ≫ (ψ (f (X ⊗ Y))).hom =
      ((ψ (f X)).inv ≫ (φ X).inv ⊗ₘ (ψ (f Y)).inv ≫ (φ Y).inv) ≫ 𝟙 _ ≫ (φ (X ⊗ Y)).hom ≫
        (ψ (f (X ⊗ Y))).hom)
  · refine (Hom.comp_iso (move φ) (move ψ) e).trans ?_
    exact (by simp : ((ψ (f (B.embedding.obj e))).inv ≫ ((φ (B.embedding.obj e)).inv ≫ 𝟙 _) ≫
        (ψ (B.embedding.obj e)).hom) ≫ (ψ (B.embedding.obj e)).inv ≫ 𝟙 _ =
      ((ψ (f (B.embedding.obj e))).inv ≫ (φ (B.embedding.obj e)).inv) ≫ 𝟙 _)

theorem move_refl : move (fun X : B.carrier => Iso.refl X) = 𝟙 B := by
  refine Hom.ext' (Functor.hext (fun _ => rfl) fun X Y h => heq_of_eq ?_) (heq_of_eq ?_)
    (fun X Y => heq_of_eq ?_) (fun e => heq_of_eq ?_)
  · exact (by simp : 𝟙 X ≫ h ≫ 𝟙 Y = h)
  · exact Category.id_comp _
  · exact (by simp : (𝟙 X ⊗ₘ 𝟙 Y) ≫ 𝟙 _ ≫ 𝟙 (X ⊗ Y) = 𝟙 (X ⊗ Y))
  · exact Category.id_comp _

/-- Moving along an extension of the parity of `sVect` gives the parity. -/
theorem move_natIso (θ : MonoidalInvolution B.carrier)
    (hθ : ∀ e, θ.toIdInvolution.app (B.embedding.obj e) =
      B.embedding.map ((parity k).toIdInvolution.app e)) :
    move (fun X => θ.natIso.app X) = parityAction.app B := by
  have hs (X : B.carrier) : θ.toIdInvolution.app X ≫ θ.toIdInvolution.app X = 𝟙 X :=
    θ.toIdInvolution.square X
  refine Hom.ext' (Functor.hext (fun _ => rfl) fun X Y h => heq_of_eq ?_) (heq_of_eq ?_)
    (fun X Y => heq_of_eq ?_) (fun e => heq_of_eq ?_)
  · exact (by rw [θ.toIdInvolution.naturality, reassoc_of% hs] :
      θ.toIdInvolution.app X ≫ h ≫ θ.toIdInvolution.app Y = h)
  · exact (Category.id_comp _).trans θ.unit
  · exact (by rw [Category.id_comp, ← θ.tensor, hs] :
      (θ.toIdInvolution.app X ⊗ₘ θ.toIdInvolution.app Y) ≫ 𝟙 _ ≫ θ.toIdInvolution.app (X ⊗ Y) =
        𝟙 (X ⊗ Y))
  · exact (Category.comp_id _).trans ((hθ e).trans (twist_app B e).symm)

end HigherFusion.SVectNondegenerate
