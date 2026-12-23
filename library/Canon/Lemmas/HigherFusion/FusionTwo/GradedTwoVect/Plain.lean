/-
Plain relabellings of bases in the 2-category of graded 2-vector spaces.
-/
import Canon.HigherFusion.FusionTwo.GradedTwoVect.Monoidal
import Canon.CategoryTheory.Bicategory.Monoidal.Symmetric

/-!
# Plain 2-morphisms of graded 2-vector spaces

A 2-morphism of graded 2-vector spaces is plain when it relabels the basis without changing any
coefficient. Structural 2-morphisms are plain, plain 2-morphisms compose, and two of them into a
1-morphism with one basis vector at each summand are equal.

## Main results

* `HigherFusion.GradedTwoVect.IsPlain`: plain 2-morphisms.
* `HigherFusion.GradedTwoVect.eq_of_isPlain`: coherence for them.
-/

universe u v

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans Classical

noncomputable section

namespace HigherFusion.GradedTwoVect

variable {k : Type u} [Field k] {G : Type v} {X Y Z W : GradedTwoVect k G}

/-- A 2-morphism that relabels the basis with all coefficients one. -/
class IsPlain {f g : X ⟶ Y} (η : f ⟶ g) : Prop where
  exists_eq : ∃ (e : f.basis ≃ g.basis) (hs : ∀ b, g.src (e b) = f.src b)
    (ht : ∀ b, g.tgt (e b) = f.tgt b), η = monoHom e (fun _ => 1) hs ht

section Closure

variable {f g h : X ⟶ Y}

instance isPlain_monoHom (e : f.basis ≃ g.basis) (hs ht) :
    IsPlain (monoHom (k := k) e (fun _ => 1) hs ht) :=
  ⟨e, hs, ht, rfl⟩

theorem isPlain_monoHom_of_eq_one (e : f.basis ≃ g.basis) (c : f.basis → k) (hs ht)
    (hc : ∀ b, c b = 1) : IsPlain (monoHom e c hs ht) :=
  ⟨e, hs, ht, monoHom_congr (fun _ => rfl) hc⟩

instance isPlain_monoIso (e : f.basis ≃ g.basis) (hs ht) :
    IsPlain (monoIso (k := k) e (fun _ => 1) hs ht).hom :=
  isPlain_monoHom_of_eq_one e _ hs ht fun _ => Units.val_one

instance isPlain_id (f : X ⟶ Y) : IsPlain (𝟙 f) :=
  ⟨Equiv.refl _, refl_src f, refl_tgt f, id_eq_monoHom f⟩

instance isPlain_comp (η : f ⟶ g) (θ : g ⟶ h) [hη : IsPlain η] [hθ : IsPlain θ] :
    IsPlain (η ≫ θ) := by
  obtain ⟨e, hs, ht, rfl⟩ := hη
  obtain ⟨e', hs', ht', rfl⟩ := hθ
  rw [monoHom_comp]
  exact isPlain_monoHom_of_eq_one _ _ _ _ fun _ => mul_one 1

instance isPlain_inv (e : f ≅ g) [h : IsPlain e.hom] : IsPlain e.inv := by
  obtain ⟨φ, hs, ht, h⟩ := h
  have he : e = monoIso φ (fun _ => 1) hs ht :=
    Iso.ext (h.trans (monoHom_congr (hs' := hs) (ht' := ht) (fun _ => rfl) fun _ =>
      Units.val_one.symm))
  rw [he]
  exact isPlain_monoHom_of_eq_one _ _ (symm_src φ hs) (symm_tgt φ ht) fun _ => by simp

instance isPlain_whiskerLeft (f : X ⟶ Y) {g g' : Y ⟶ Z} (η : g ⟶ g') [h : IsPlain η] :
    IsPlain (f ◁ η) := by
  obtain ⟨e, hs, ht, rfl⟩ := h
  rw [whiskerLeft_monoHom]
  infer_instance

instance isPlain_whiskerRight {f f' : X ⟶ Y} (η : f ⟶ f') (g : Y ⟶ Z) [h : IsPlain η] :
    IsPlain (η ▷ g) := by
  obtain ⟨e, hs, ht, rfl⟩ := h
  rw [monoHom_whiskerRight]
  infer_instance

instance isPlain_associator (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ W) : IsPlain (α_ f g h).hom :=
  isPlain_monoIso _ _ _

instance isPlain_leftUnitor (f : X ⟶ Y) : IsPlain (λ_ f).hom := isPlain_monoIso _ _ _

instance isPlain_rightUnitor (f : X ⟶ Y) : IsPlain (ρ_ f).hom := isPlain_monoIso _ _ _

instance isPlain_refl (f : X ⟶ Y) : IsPlain (Iso.refl f).hom := isPlain_id f

instance isPlain_trans (e : f ≅ g) (e' : g ≅ h) [IsPlain e.hom] [IsPlain e'.hom] :
    IsPlain (e ≪≫ e').hom :=
  isPlain_comp e.hom e'.hom

instance isPlain_symm (e : f ≅ g) [IsPlain e.hom] : IsPlain e.symm.hom := isPlain_inv e

instance isPlain_whiskerLeftIso (f : X ⟶ Y) {g g' : Y ⟶ Z} (e : g ≅ g') [IsPlain e.hom] :
    IsPlain (whiskerLeftIso f e).hom :=
  isPlain_whiskerLeft f e.hom

instance isPlain_whiskerRightIso {f f' : X ⟶ Y} (e : f ≅ f') (g : Y ⟶ Z) [IsPlain e.hom] :
    IsPlain (whiskerRightIso e g).hom :=
  isPlain_whiskerRight e.hom g

end Closure

/-! ### Coherence isomorphisms -/

section Coherence

instance isPlain_coherence_refl (f : X ⟶ Y) :
    IsPlain (BicategoricalCoherence.refl f).iso.hom :=
  isPlain_id f

instance isPlain_coherence_whiskerLeft (f : X ⟶ Y) (g h : Y ⟶ Z)
    [c : BicategoricalCoherence g h] [IsPlain c.iso.hom] :
    IsPlain (BicategoricalCoherence.whiskerLeft f g h).iso.hom :=
  isPlain_whiskerLeft f c.iso.hom

instance isPlain_coherence_whiskerRight (f g : X ⟶ Y) (h : Y ⟶ Z)
    [c : BicategoricalCoherence f g] [IsPlain c.iso.hom] :
    IsPlain (BicategoricalCoherence.whiskerRight f g h).iso.hom :=
  isPlain_whiskerRight c.iso.hom h

instance isPlain_coherence_tensorRight (f : X ⟶ Y) (g : Y ⟶ Y)
    [c : BicategoricalCoherence (𝟙 Y) g] [IsPlain c.iso.hom] :
    IsPlain (BicategoricalCoherence.tensorRight f g).iso.hom :=
  isPlain_trans (ρ_ f).symm (whiskerLeftIso f c.iso)

instance isPlain_coherence_tensorRight' (f : X ⟶ Y) (g : Y ⟶ Y)
    [c : BicategoricalCoherence g (𝟙 Y)] [IsPlain c.iso.hom] :
    IsPlain (BicategoricalCoherence.tensorRight' f g).iso.hom :=
  isPlain_trans (whiskerLeftIso f c.iso) (ρ_ f)

instance isPlain_coherence_left (f g : X ⟶ Y) [c : BicategoricalCoherence f g]
    [IsPlain c.iso.hom] : IsPlain (BicategoricalCoherence.left f g).iso.hom :=
  isPlain_trans (λ_ f) c.iso

instance isPlain_coherence_left' (f g : X ⟶ Y) [c : BicategoricalCoherence f g]
    [IsPlain c.iso.hom] : IsPlain (BicategoricalCoherence.left' f g).iso.hom :=
  isPlain_trans c.iso (λ_ g).symm

instance isPlain_coherence_right (f g : X ⟶ Y) [c : BicategoricalCoherence f g]
    [IsPlain c.iso.hom] : IsPlain (BicategoricalCoherence.right f g).iso.hom :=
  isPlain_trans (ρ_ f) c.iso

instance isPlain_coherence_right' (f g : X ⟶ Y) [c : BicategoricalCoherence f g]
    [IsPlain c.iso.hom] : IsPlain (BicategoricalCoherence.right' f g).iso.hom :=
  isPlain_trans c.iso (ρ_ g).symm

instance isPlain_coherence_assoc (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ W) (i : X ⟶ W)
    [c : BicategoricalCoherence (f ≫ g ≫ h) i] [IsPlain c.iso.hom] :
    IsPlain (BicategoricalCoherence.assoc f g h i).iso.hom :=
  isPlain_trans (α_ f g h) c.iso

instance isPlain_coherence_assoc' (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ W) (i : X ⟶ W)
    [c : BicategoricalCoherence i (f ≫ g ≫ h)] [IsPlain c.iso.hom] :
    IsPlain (BicategoricalCoherence.assoc' f g h i).iso.hom :=
  isPlain_trans c.iso (α_ f g h).symm

instance isPlain_bicategoricalComp {f g h i : X ⟶ Y} [c : BicategoricalCoherence g h]
    (η : f ⟶ g) (θ : h ⟶ i) [IsPlain η] [IsPlain θ] [IsPlain c.iso.hom] :
    IsPlain (η ⊗≫ θ) :=
  isPlain_comp η (c.iso.hom ≫ θ)

instance isPlain_bicategoricalIsoComp {f g h i : X ⟶ Y} [c : BicategoricalCoherence g h]
    (η : f ≅ g) (θ : h ≅ i) [IsPlain η.hom] [IsPlain θ.hom] [IsPlain c.iso.hom] :
    IsPlain (η ≪⊗≫ θ).hom :=
  isPlain_trans η (c.iso ≪≫ θ)

end Coherence

/-- Two plain 2-morphisms into a 1-morphism with one basis vector at each summand are equal. -/
theorem eq_of_isPlain {f g : X ⟶ Y} (hg : Function.Injective g.src) (η θ : f ⟶ g)
    [hη : IsPlain η] [hθ : IsPlain θ] : η = θ := by
  obtain ⟨e, hs, ht, rfl⟩ := hη
  obtain ⟨e', hs', ht', rfl⟩ := hθ
  exact monoHom_congr_of_injective hg fun _ => rfl

end HigherFusion.GradedTwoVect

end
