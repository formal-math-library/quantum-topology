/-
Endomorphisms of the unit are transparent along the summands met by the image of the unit.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Flux.TransparentAlong

/-!
# Transparent summands

Let `K` be a linear central homomorphism from a braided monoidal 2-category `Z` with unit `I` to a
fusion 2-category. Let `u : K I ⟶ K b` commute with all endomorphisms of the unit, and let it meet a
simple summand `ε` of the identity of `b`. The double braidings of the endomorphisms of `I` with `b`
are trivial along `u`. 2-morphisms out of a composite that begins with `ε` are determined by their
images along `u`, so the endomorphisms of `I` are transparent along `ε`.

## Main results

* `FurtherProofs.EmergentFermions.whiskerLeft_map₂_injective`: 2-morphisms out of a composite that
  begins with a simple 1-morphism.
* `FurtherProofs.EmergentFermions.transparent_of_hom`: the transparent summands.
-/

universe w₀ w w₁ w₂ v v₁ v₂ u u₁ u₂

open CategoryTheory Bicategory HigherFusion Limits
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace FurtherProofs.EmergentFermions

section Faithful

variable {Z : Type u₁} [Bicategory.{w₁, v₁} Z] {P : Type u₂} [Bicategory.{w₂, v₂} P] {k : Type w₀}
  [Field k] [∀ a b : Z, Preadditive (a ⟶ b)] [∀ a b : Z, Linear k (a ⟶ b)]
  [∀ a b : P, Preadditive (a ⟶ b)] [∀ a b : P, Linear k (a ⟶ b)] [LocallyLinear k P] {G : Z ⥤ᵖ P}
  {a b c : Z} [IsPresemisimple (a ⟶ b)] {ε : a ⟶ b} [Simple ε] {X : P} {t : X ⟶ G.obj a}
  {s : b ⟶ c} {s' : c ⟶ b} {g : a ⟶ c}

/-- Let `ε` be simple and let `t` have a nonzero composite with the image of `ε`. Then 2-morphisms
out of `ε ≫ s` are determined by their images along `t`, if `s` has a right adjoint. -/
theorem whiskerLeft_map₂_injective (hG : G.IsLinear k) (ht : ¬ IsZero (t ≫ G.map ε))
    (adj : s ⊣ s') : Function.Injective fun δ : ε ≫ s ⟶ g => t ◁ G.map₂ δ := by
  intro δ δ' h
  have hφ : t ◁ G.map₂ (adj.homEquiv₂ δ) = t ◁ G.map₂ (adj.homEquiv₂ δ') := by
    have h' : t ◁ (G.map₂ δ ▷ G.map s') = t ◁ (G.map₂ δ' ▷ G.map s') := by
      rw [← cancel_epi (α_ t _ _).hom, ← associator_naturality_middle,
        ← associator_naturality_middle]
      exact congrArg (fun x => x ▷ G.map s' ≫ _) h
    simp only [Adjunction.homEquiv₂_apply, PrelaxFunctor.map₂_comp,
      Pseudofunctor.map₂_whisker_right, Bicategory.whiskerLeft_comp, h']
  have := hG.additive a b
  have := precomp_additive k (G.obj b) t
  refine adj.homEquiv₂.injective (sub_eq_zero.1 (by_contra fun h₀ => ht ?_))
  obtain ⟨q, hq⟩ := exists_retraction_of_simple h₀
  have h₁ : t ◁ G.map₂ (adj.homEquiv₂ δ - adj.homEquiv₂ δ') = 0 :=
    (G.mapFunctor a b ⋙ precomp (G.obj b) t).map_sub.trans (sub_eq_zero.2 hφ)
  rw [IsZero.iff_id_eq_zero, ← Bicategory.whiskerLeft_id, ← G.map₂_id, ← hq, G.map₂_comp,
    Bicategory.whiskerLeft_comp, h₁, zero_comp]

/-- An endomorphism whose image is trivial along `t` fixes the 2-morphisms out of `ε ≫ s`. -/
theorem comp_eq_of_whiskerLeft_map₂_eq_id (hG : G.IsLinear k) (ht : ¬ IsZero (t ≫ G.map ε))
    (adj : s ⊣ s') {δ : g ⟶ g} (hδ : t ◁ G.map₂ δ = 𝟙 _) (x : ε ≫ s ⟶ g) : x ≫ δ = x :=
  whiskerLeft_map₂_injective hG ht adj (by simp [hδ])

end Faithful

section Unit

open FurtherNotions.UnitUnique

variable {M : Type u} [Bicategory.{w, v} M] (MC : MonoidalBicategory M)
  [∀ a b : M, Preadditive (a ⟶ b)] {a b : M}

/-- Simple 1-morphisms tensored with the unit are simple. -/
theorem simple_tensorHom_unit (ε : a ⟶ b) [Simple ε] :
    Simple (MC.tensorHom (𝟙 MC.tensorUnit.unit) ε) := by
  obtain ⟨r, ⟨i⟩, ⟨j⟩⟩ := isEquivalence_lApp MC.tensorUnit a
  obtain ⟨r', ⟨i'⟩, ⟨j'⟩⟩ := isEquivalence_lApp MC.tensorUnit b
  have : Simple (MC.tensorUnit.lApp a ≫ ε) := simple_obj (precompEquivalenceOfIso i j b).functor ε
  exact (simple_obj_iff (postcompEquivalenceOfIso i' j' _).functor _).1
    (Simple.of_iso (MC.tensorUnit.lNat ε))

variable {MC} (k : Type w₀) [Field k] [∀ a b : M, Linear k (a ⟶ b)] [LocallyLinear k M]

include k in
/-- A 1-morphism is zero if it is after tensoring with an object equivalent to the unit. -/
theorem isZero_of_tensorHom_id {x : M} {e : MC.tensorUnit.unit ⟶ x} (he : IsEquivalence e)
    {f : a ⟶ b} (h : IsZero (MC.tensorHom (𝟙 x) f)) : IsZero f := by
  have h₁ : IsZero (MC.tensorHom (𝟙 _) f ≫ MC.tensorHom e (𝟙 b)) :=
    (isZero_comp_right k (MC.tensorHom e (𝟙 a)) h).of_iso (MC.tensorInterchange e f).symm
  have h₂ : IsZero (MC.tensorHom (𝟙 _) f) := (IsZero.iff_id_eq_zero _).2
    ((SymBicatGeneral.isEquivalence_tensorHom MC.toTensorAssociator he
      (.id b)).whiskerRight_injective (h₁.eq_of_src _ _))
  have h₃ : IsZero (MC.tensorUnit.lApp a ≫ f) :=
    (isZero_comp_left k h₂ _).of_iso (MC.tensorUnit.lNat f).symm
  exact (IsZero.iff_id_eq_zero _).2
    ((isEquivalence_lApp _ _).whiskerLeft_injective (h₃.eq_of_src _ _))

end Unit

open FarTopology.Fusion FarTopology.Fusion.Descent MonoidalHomomorphismData

variable {Z : Type u₁} [Bicategory.{w₁, v₁} Z] {MZ : MonoidalBicategory Z}
  {Br : BraidedMonoidalBicategory MZ.toTensorAssociator MZ.pentagonator MZ.associahedron
    MZ.tensorUnit MZ.twoUnitors} {P : Type u₂} [Bicategory.{w₂, v₂} P] {MP : MonoidalBicategory P}
  {k : Type w₀} [Field k] [∀ a b : P, Preadditive (a ⟶ b)] [∀ a b : P, Linear k (a ⟶ b)]

variable (k) in
include k in
/-- If `u : K I ⟶ K b` meets the image of `ε`, then so does `1 ⊗ u` along the tensor comparison. -/
theorem not_isZero_comp_map [LocallyLinear k P] (K : CentralHomomorphism Br MP) {b : Z} {ε : b ⟶ b}
    {u : K.obj MZ.tensorUnit.unit ⟶ K.obj b} (hu : ¬ IsZero (u ≫ K.map ε)) :
    ¬ IsZero ((MP.tensorHom (𝟙 (K.obj MZ.tensorUnit.unit)) u ≫
      (hom K).χApp MZ.tensorUnit.unit b) ≫ K.map (MZ.tensorHom (𝟙 MZ.tensorUnit.unit) ε)) := by
  intro h
  have h₁ : IsZero ((MP.tensorHom (𝟙 (K.obj MZ.tensorUnit.unit)) u ≫
      MP.tensorHom (𝟙 (K.obj MZ.tensorUnit.unit)) (K.map ε)) ≫
        (hom K).χApp MZ.tensorUnit.unit b) :=
    h.of_iso (α_ _ _ _ ≪≫ whiskerLeftIso _ (passSquare K MZ.tensorUnit.unit ε) ≪≫
      (α_ _ _ _).symm)
  exact hu (isZero_of_tensorHom_id (MC := MP) k ⟨K.ι.inv, ⟨K.ι.unit⟩, ⟨K.ι.counit⟩⟩
    (((IsZero.iff_id_eq_zero _).2 ((isEquivalence_χ K _ _).whiskerRight_injective
      (h₁.eq_of_src _ _))).of_iso (leftComp _ u (K.map ε))))

variable [∀ a b : Z, Preadditive (a ⟶ b)] [∀ a b : Z, Linear k (a ⟶ b)]

/-- **Transparent summands.** A 1-morphism from the image of the unit that commutes with the
endomorphisms of the unit makes these transparent along the simple summands that it meets. -/
theorem transparent_of_hom (hZ : ∀ a b : Z, Linear.IsFiniteSemisimple k (a ⟶ b))
    (hadj : ∀ {a b : Z} (f : a ⟶ b), HasAdjoints f) (hP : IsFusionTwoCategory k MP)
    (K : CentralHomomorphism Br MP) (hK : K.toPseudofunctor.IsLinear k) {b : Z} (ε : b ⟶ b)
    (r : Retract ε (𝟙 b)) [Simple ε]
    (hη : Nonempty ((doubleBraiding Br.braiding).app (MZ.tensorUnit.unit, b) ≅ 𝟙 _))
    {u : K.obj MZ.tensorUnit.unit ⟶ K.obj b} (hu : ¬ IsZero (u ≫ K.map ε))
    (hcomm : CommutesWith ⊤ (K.halfBraiding MZ.tensorUnit.unit).squares
      (K.halfBraiding b).squares u) (f : MZ.tensorUnit.unit ⟶ MZ.tensorUnit.unit) :
    ∃ η : (doubleBraiding Br.braiding).app (MZ.tensorUnit.unit, b) ≅ 𝟙 _,
      HigherFusion.CommutesWith (doubleBraiding Br.braiding) η η (f ×ₘ ε) := by
  have := hP.isLinear.toLocallyLinear
  have := (hZ (MZ.tensorObj MZ.tensorUnit.unit b) (MZ.tensorObj MZ.tensorUnit.unit b)).1
  have := simple_tensorHom_unit MZ ε
  obtain ⟨τ⟩ := hη
  obtain ⟨_, ⟨adj⟩⟩ := (hadj (MZ.tensorHom f (𝟙 b))).1
  refine ⟨τ, (collapse_hom_eq_id_iff _ τ τ).1 ?_⟩
  let i : (f ×ₘ ε : (MZ.tensorUnit.unit, b) ⟶ (MZ.tensorUnit.unit, b)) ⟶ (f ×ₘ 𝟙 b) := 𝟙 f ×ₘ r.i
  let q : (f ×ₘ 𝟙 b : (MZ.tensorUnit.unit, b) ⟶ (MZ.tensorUnit.unit, b)) ⟶ (f ×ₘ ε) := 𝟙 f ×ₘ r.r
  have hi : MZ.tensor.map₂ i ≫ MZ.tensor.map₂ q = 𝟙 _ := by
    rw [← MZ.tensor.map₂_comp, ← MZ.tensor.map₂_id]
    exact congrArg _ (Prod.ext (Category.comp_id _) r.retract)
  have h₁ : MZ.tensor.map₂ i ≫
      (collapse ((doubleBraiding Br.braiding).naturality (f ×ₘ 𝟙 b)) τ τ).hom =
        MZ.tensor.map₂ i := by
    let E : MZ.tensorHom f ε ≅ MZ.tensorHom (𝟙 _) ε ≫ MZ.tensorHom f (𝟙 b) :=
      MZ.tensorHomIso (λ_ f).symm (ρ_ ε).symm ≪≫ (tensorator MZ.tensor (𝟙 _) f ε (𝟙 b)).symm
    rw [← cancel_epi E.inv, ← Category.assoc]
    exact comp_eq_of_whiskerLeft_map₂_eq_id hK (not_isZero_comp_map k K hu) adj
      (whiskerLeft_map₂_collapse f τ hcomm) _
  have h₂ := collapse_natural ((doubleBraiding Br.braiding).naturality_naturality i) τ τ
  have h₃ := h₂.symm.trans h₁ =≫ MZ.tensor.map₂ q
  rwa [Category.assoc, hi, Category.comp_id] at h₃

end FurtherProofs.EmergentFermions
