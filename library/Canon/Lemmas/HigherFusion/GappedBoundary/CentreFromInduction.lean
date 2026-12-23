/-
A braided functor into a Drinfeld centre that has the induction as left adjoint is an equivalence.
-/
import Canon.Lemmas.DrinfeldCenter.Factorization
import Canon.Lemmas.DrinfeldCenter.MultifusionRegular
import Canon.Lemmas.TensorCat.Functor
import Canon.Lemmas.TensorCat.MoritaCentre.InductionExistence
import Canon.Lemmas.TensorCat.WittGroup.FullyFaithful
import Canon.TensorCat.BraidedEquivalence
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Recognition of the Drinfeld centre by induction

Let `Φ` be a multifusion category over an algebraically closed field of characteristic zero,
`B` a non-degenerate braided fusion category and `F : B ⥤ Z(Φ)` a braided linear functor.
Suppose that every object `Y` of `Φ` has a universal morphism `η : Y ⟶ F(LY)` in `Φ` and that
the object `F(LY)` of `Φ` is isomorphic to the induction `⊕ᵢ Xᵢ' ⊗ Y ⊗ Xᵢ` of `Y`. Then `F` is
a braided equivalence. For the lines on a gapped boundary `LY` is the transpose of `Y` along
the boundary and its right adjoint, and its image is computed from the same adjunction.

* `HigherFusion.unit_act_eq_zero`: an endomorphism of the unit of the centre that kills `Y`
  kills the induction of `Y`.
* `HigherFusion.isBraidedEquivalence_of_induction`: the recognition theorem.
-/

noncomputable section

universe w' w v u v₂ u₂

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CategoryTheory.Semisimple
open TensorCat (DrinfeldCenter)
open TensorCat.DrinfeldCenter (forget halfBraiding hom_ext)
open TensorCat.MoritaCentre (indCenter indDesc inductionUnit_indDesc indCenter_hom_ext)

namespace HigherFusion

section Action

variable {Φ : Type u} [Category.{v} Φ] [MonoidalCategory Φ]

/-- The endomorphism of `W` given by an endomorphism of the unit object. -/
private def act (e : 𝟙_ Φ ⟶ 𝟙_ Φ) (W : Φ) : W ⟶ W :=
  (λ_ W).inv ≫ e ▷ W ≫ (λ_ W).hom

private theorem act_natural (e : 𝟙_ Φ ⟶ 𝟙_ Φ) {W W' : Φ} (f : W ⟶ W') :
    act e W ≫ f = f ≫ act e W' := by
  simp only [act, Category.assoc]
  rw [← leftUnitor_naturality, ← whisker_exchange_assoc, leftUnitor_inv_naturality_assoc]

private theorem act_tensor_left (e : 𝟙_ Φ ⟶ 𝟙_ Φ) (A B : Φ) :
    act e (A ⊗ B) = act e A ▷ B := by
  simp [act, comp_whiskerRight]

private theorem act_unit (e : 𝟙_ Φ ⟶ 𝟙_ Φ) : act e (𝟙_ Φ) = e := by
  rw [act, ← cancel_epi (λ_ (𝟙_ Φ)).hom, Iso.hom_inv_id_assoc]
  simp [unitors_equal]

private theorem act_tensor_right (e : 𝟙_ Φ ⟶ 𝟙_ Φ)
    (hc : ∀ W : Φ, e ▷ W ≫ (λ_ W).hom ≫ (ρ_ W).inv = (λ_ W).hom ≫ (ρ_ W).inv ≫ W ◁ e)
    (A B : Φ) : act e (A ⊗ B) = A ◁ act e B := by
  have hc' : ∀ W : Φ, act e W = (ρ_ W).inv ≫ W ◁ e ≫ (ρ_ W).hom := fun W => by
    have h := congrArg (fun f => (λ_ W).inv ≫ f ≫ (ρ_ W).hom) (hc W)
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc] at h
    exact h
  rw [hc', hc', tensor_whiskerLeft]
  simp [whiskerLeft_comp]

/-- The underlying morphism of an endomorphism of the unit of the centre is central. -/
private theorem centre_unit_end (e : 𝟙_ (DrinfeldCenter Φ) ⟶ 𝟙_ (DrinfeldCenter Φ)) (W : Φ) :
    (show 𝟙_ Φ ⟶ 𝟙_ Φ from (forget Φ).map e) ▷ W ≫ (λ_ W).hom ≫ (ρ_ W).inv =
      (λ_ W).hom ≫ (ρ_ W).inv ≫ W ◁ (show 𝟙_ Φ ⟶ 𝟙_ Φ from (forget Φ).map e) := by
  have h := TensorCat.DrinfeldCenter.halfBraiding_comm e W
  rw [TensorCat.DrinfeldCenter.halfBraiding_unit] at h
  exact h.trans (Category.assoc _ _ _)

variable [Preadditive Φ] [MonoidalPreadditive Φ] [HasFiniteBiproducts Φ]
  {ι : Type w} [Fintype ι]

open CenterInduction in
/-- A central endomorphism of the unit object whose action on `Y` is zero acts by zero on the
induction of `Y`. -/
theorem unit_act_eq_zero (e : 𝟙_ Φ ⟶ 𝟙_ Φ)
    (hc : ∀ W : Φ, e ▷ W ≫ (λ_ W).hom ≫ (ρ_ W).inv = (λ_ W).hom ≫ (ρ_ W).inv ≫ W ◁ e)
    (X X' : ι → Φ) {Y W : Φ} (hY : (λ_ Y).inv ≫ e ▷ Y ≫ (λ_ Y).hom = 0)
    (a : W ≅ indObj X X' Y) : (λ_ W).inv ≫ e ▷ W ≫ (λ_ W).hom = 0 := by
  classical
  change act _ _ = 0
  have hsum : ∀ i, act e (summand X X' Y i) = 0 := fun i => by
    change act _ (X' i ⊗ Y ⊗ X i) = 0
    rw [act_tensor_right e hc, act_tensor_left, show act e Y = 0 from hY]
    simp
  have hI : act e (indObj X X' Y) = 0 := by
    refine biproduct.hom_ext' _ _ fun i => ?_
    rw [← act_natural, hsum, zero_comp, comp_zero]
  calc act e W = act e W ≫ a.hom ≫ a.inv := by simp
    _ = 0 := by rw [← Category.assoc, act_natural, hI, comp_zero, zero_comp]

end Action

section Recognition

variable {k : Type w'} [Field k] [IsAlgClosed k] [CharZero k]
  {Φ : Type u} [Category.{v} Φ] [Preadditive Φ] [Linear k Φ] [MonoidalCategory Φ]
  [MonoidalPreadditive Φ] [MonoidalLinear k Φ] [TensorCat.IsMultifusion k Φ]
  [RigidCategory Φ] [HasFiniteBiproducts Φ]
  {B : Type u₂} [Category.{v₂} B] [Preadditive B] [Linear k B] [MonoidalCategory B]
  [BraidedCategory B] [TensorCat.IsFusion k B]
  (F : B ⥤ DrinfeldCenter Φ) [F.Braided] [F.Additive] [F.Linear k]

variable {ι : Type w} [Fintype ι] {X : ι → Φ} (X' : ι → Φ) [∀ i, ExactPairing (X i) (X' i)]

/-- **Recognition of the Drinfeld centre.** Let `Φ` be a non-zero multifusion category, `B` a
non-degenerate braided fusion category and `F : B ⥤ Z(Φ)` braided and linear. If every object
`Y` of `Φ` has a universal morphism to the underlying object of some `F (L Y)` and that object
is isomorphic to the induction of `Y`, then `F` is a braided equivalence. -/
theorem isBraidedEquivalence_of_induction (hX : CenterInduction.IsSplitSemisimple k X)
    (hΦ : 𝟙 (𝟙_ Φ) ≠ 0) (hB : TensorCat.HasTrivialMugerCenter B) (L : Φ → B)
    (η : ∀ Y, Y ⟶ (forget Φ).obj (F.obj (L Y)))
    (hη : ∀ Y b, Function.Bijective fun f : L Y ⟶ b => η Y ≫ (forget Φ).map (F.map f))
    (hind : ∀ Y, Nonempty ((forget Φ).obj (F.obj (L Y)) ≅ CenterInduction.indObj X X' Y)) :
    TensorCat.IsBraidedEquivalence k F := by
  classical
  obtain ⟨ab, rfl⟩ := TensorCat.IsLocallyFinite.abelian (k := k) (C := Φ)
  have : MonoidalPreadditive B := TensorCat.IsMultitensor.monoidalPreadditiveB (k := k) (C := B)
  have hreg : ∀ {A A' : DrinfeldCenter Φ} (φ : A ⟶ A'), ∃ ψ : A' ⟶ A, φ ≫ ψ ≫ φ = φ := fun φ =>
    DrinfeldCenter.exists_comp_comp_eq_of_isMultifusion k φ
  have : IsIdempotentComplete B := by
    obtain ⟨abB, rfl⟩ := TensorCat.IsLocallyFinite.abelian (k := k) (C := B)
    infer_instance
  let _ : RigidCategory B := TensorCat.IsMultitensor.rigidCategory k B
  -- idempotent endomorphisms of the unit of the centre are trivial
  have hidem : ∀ e : 𝟙_ (DrinfeldCenter Φ) ⟶ 𝟙_ _, e ≫ e = e → e = 0 ∨ e = 𝟙 _ := by
    intro e he
    let e' : 𝟙_ Φ ⟶ 𝟙_ Φ := (forget Φ).map e
    have he' : e' ≫ e' = e' := ((forget Φ).map_comp e e).symm.trans (congrArg _ he)
    obtain ⟨Y, i, p, hip, hpi⟩ := IsIdempotentComplete.idempotents_split (𝟙_ Φ) (𝟙 _ - e') (by
      simp [Preadditive.sub_comp, Preadditive.comp_sub, he'])
    have hie : i ≫ e' = 0 := by
      calc i ≫ e' = i ≫ (p ≫ i) ≫ e' := by
            rw [← Category.assoc, ← Category.assoc i, hip, Category.id_comp]
        _ = 0 := by simp [hpi, Preadditive.sub_comp, he']
    have hY : act e' Y = 0 := by
      rw [← Category.comp_id (act _ Y), ← hip, ← Category.assoc, act_natural, act_unit, hie,
        zero_comp]
    obtain ⟨a⟩ := hind Y
    have hL : act e' ((forget Φ).obj (F.obj (L Y))) = 0 :=
      unit_act_eq_zero e' (centre_unit_end e) X X' hY a
    by_cases hzero : 𝟙 (L Y) = 0
    · -- then `Y` is zero
      refine Or.inr (hom_ext ?_)
      have hη0 : η Y = 0 := by
        calc η Y = η Y ≫ (forget Φ).map (F.map (𝟙 (L Y))) := by simp
          _ = 0 := by rw [hzero]; simp
      have huniq : ∀ g : Y ⟶ (forget Φ).obj (F.obj (𝟙_ B)), g = 0 := fun g => by
        obtain ⟨f, rfl⟩ := (hη Y (𝟙_ B)).2 g
        simp [hη0]
      let ε' : 𝟙_ Φ ⟶ (forget Φ).obj (F.obj (𝟙_ B)) :=
        (forget Φ).map (Functor.LaxMonoidal.ε F)
      let η' : (forget Φ).obj (F.obj (𝟙_ B)) ⟶ 𝟙_ Φ :=
        (forget Φ).map (Functor.OplaxMonoidal.η F)
      have hεη : ε' ≫ η' = 𝟙 _ := ((forget Φ).map_comp _ _).symm.trans
        ((congrArg _ (Functor.Monoidal.ε_η (F := F))).trans ((forget Φ).map_id _))
      have hi : i = 0 := by
        calc i = (i ≫ ε') ≫ η' := by rw [Category.assoc, hεη, Category.comp_id]
          _ = 0 := by rw [huniq (i ≫ ε'), zero_comp]
      rw [hi, comp_zero, eq_comm, sub_eq_zero] at hpi
      exact (show e' = 𝟙 _ from hpi.symm).trans
        ((forget Φ).map_id (𝟙_ (DrinfeldCenter Φ))).symm
    · -- otherwise the unit is a retract of a product with `L Y`
      refine Or.inl ?_
      have : Simple (𝟙_ B) := TensorCat.simple_unit_of_isSemisimple k
      have hcoev : η_ (L Y) ((L Y)ᘁ : B) ≠ 0 := by
        intro h0
        refine hzero ?_
        have h2 := ExactPairing.evaluation_coevaluation (L Y) ((L Y)ᘁ : B)
        rw [h0] at h2
        simp only [MonoidalPreadditive.zero_whiskerRight, zero_comp] at h2
        calc 𝟙 (L Y) = (λ_ _).inv ≫ ((λ_ (L Y)).hom ≫ (ρ_ _).inv) ≫ (ρ_ _).hom := by simp
          _ = 0 := by rw [← h2]; simp
      obtain ⟨r, hr⟩ : ∃ r : L Y ⊗ ((L Y)ᘁ : B) ⟶ 𝟙_ B, η_ (L Y) ((L Y)ᘁ : B) ≫ r = 𝟙 _ := by
        obtain ⟨abB, rfl⟩ := TensorCat.IsLocallyFinite.abelian (k := k) (C := B)
        obtain ⟨g, hg⟩ := TensorCat.exists_comp_comp_eq_of_isSemisimple k
          (η_ (L Y) ((L Y)ᘁ : B))
        refine ⟨g, ?_⟩
        have : Mono (η_ (L Y) ((L Y)ᘁ : B)) := mono_of_nonzero_from_simple hcoev
        rw [← cancel_mono (η_ (L Y) ((L Y)ᘁ : B)), Category.assoc, hg, Category.id_comp]
      let s := (forget Φ).map (Functor.LaxMonoidal.ε F ≫ F.map (η_ (L Y) ((L Y)ᘁ : B)) ≫
        Functor.OplaxMonoidal.δ F _ _)
      let t := (forget Φ).map (Functor.LaxMonoidal.μ F _ _ ≫ F.map r ≫
        Functor.OplaxMonoidal.η F)
      have hst : s ≫ t = 𝟙 _ := by
        simp only [s, t]
        rw [← Functor.map_comp]
        simp only [Category.assoc, Functor.Monoidal.δ_μ_assoc]
        rw [← F.map_comp_assoc, hr, F.map_id, Category.id_comp, Functor.Monoidal.ε_η]
        simp
      have hw : act e' ((forget Φ).obj (F.obj (L Y)) ⊗ (forget Φ).obj
          (F.obj ((L Y)ᘁ : B))) = 0 := by
        rw [act_tensor_left, hL, MonoidalPreadditive.zero_whiskerRight]
      let s' : 𝟙_ Φ ⟶ (forget Φ).obj (F.obj (L Y)) ⊗ (forget Φ).obj (F.obj ((L Y)ᘁ : B)) := s
      let t' : (forget Φ).obj (F.obj (L Y)) ⊗ (forget Φ).obj (F.obj ((L Y)ᘁ : B)) ⟶ 𝟙_ Φ := t
      refine hom_ext (show e' = 0 from ?_)
      calc e' = (act e' (𝟙_ Φ) ≫ s') ≫ t' := by
            rw [Category.assoc, show s' ≫ t' = 𝟙 _ from hst, Category.comp_id, act_unit]
        _ = 0 := by rw [act_natural, hw, comp_zero, zero_comp]
  -- the endomorphisms of the unit of the centre are the scalars
  have hE0 : 𝟙 (𝟙_ (DrinfeldCenter Φ)) ≠ 0 := fun h => hΦ (by
    exact ((forget Φ).map_id _).symm.trans
      ((congrArg (forget Φ).map h).trans ((forget Φ).map_zero _ _)))
  have : Nontrivial (End (𝟙_ (DrinfeldCenter Φ))) := ⟨⟨𝟙 _, 0, hE0⟩⟩
  have : NoZeroDivisors (End (𝟙_ (DrinfeldCenter Φ))) := ⟨fun {a b} hab => by
    let f : 𝟙_ (DrinfeldCenter Φ) ⟶ 𝟙_ _ := a
    let f' : 𝟙_ (DrinfeldCenter Φ) ⟶ 𝟙_ _ := b
    obtain ⟨g, hg⟩ := hreg f
    rcases hidem (f ≫ g) (by rw [Category.assoc, ← Category.assoc g, ← Category.assoc f (g ≫ f),
      hg]) with h | h
    · refine Or.inl (show f = 0 from ?_)
      rw [← hg, ← Category.assoc, h, zero_comp]
    · refine Or.inr (show f' = 0 from ?_)
      calc f' = f' ≫ f ≫ g := by rw [h, Category.comp_id]
        _ = 0 := by rw [← Category.assoc, show f' ≫ f = 0 from hab, zero_comp]⟩
  have : IsDomain (End (𝟙_ (DrinfeldCenter Φ))) := NoZeroDivisors.to_isDomain _
  have : Module.Finite k ((forget Φ).obj (𝟙_ (DrinfeldCenter Φ)) ⟶ (forget Φ).obj (𝟙_ _)) :=
    TensorCat.IsLocallyFinite.finite_hom _ _
  have : Module.Finite k (𝟙_ (DrinfeldCenter Φ) ⟶ 𝟙_ _) :=
    Module.Finite.of_injective ((forget Φ).mapLinearMap k) fun _ _ h => hom_ext h
  have : Module.Finite k (End (𝟙_ (DrinfeldCenter Φ))) := this
  have hunit : Function.Bijective (algebraMap k (End (𝟙_ (DrinfeldCenter Φ)))) :=
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  have : F.Faithful := TensorCat.faithful_of_monoidal k F hE0
  have : F.Full := TensorCat.full_of_hasTrivialMugerCenter k F hB hunit.2
  -- the image of `L Y` is the induction of `Y`
  have hiso : ∀ Y, Nonempty (indCenter X' hX Y ≅ F.obj (L Y)) := by
    intro Y
    let p := indDesc X' hX (η Y)
    obtain ⟨ψ, hψ⟩ := hreg p
    obtain ⟨g, hg⟩ := F.map_surjective (ψ ≫ p)
    have hg1 : g = 𝟙 (L Y) := by
      refine (hη Y (L Y)).1 ?_
      let p' : CenterInduction.indObj X X' Y ⟶ (forget Φ).obj (F.obj (L Y)) := (forget Φ).map p
      have hp : CenterInduction.inductionUnit X' Y hX ≫ p' = η Y :=
        inductionUnit_indDesc X' hX (η Y)
      have h1 : p' ≫ (forget Φ).map (ψ ≫ p) = p' :=
        ((forget Φ).map_comp p (ψ ≫ p)).symm.trans (congrArg _ hψ)
      calc η Y ≫ (forget Φ).map (F.map g)
          = (CenterInduction.inductionUnit X' Y hX ≫ p') ≫ (forget Φ).map (ψ ≫ p) := by
            rw [hp, hg]
        _ = η Y ≫ (forget Φ).map (F.map (𝟙 (L Y))) := by
            rw [Category.assoc, h1, hp]; simp
    have hψp : ψ ≫ p = 𝟙 _ := by rw [← hg, hg1, F.map_id]
    obtain ⟨a⟩ := hind Y
    let p' : CenterInduction.indObj X X' Y ⟶ (forget Φ).obj (F.obj (L Y)) := (forget Φ).map p
    let q' : (forget Φ).obj (F.obj (L Y)) ⟶ CenterInduction.indObj X X' Y := (forget Φ).map ψ
    have hqp : q' ≫ p' = 𝟙 _ :=
      ((forget Φ).map_comp ψ p).symm.trans ((congrArg _ hψp).trans ((forget Φ).map_id _))
    have : Module.Finite k (End ((forget Φ).obj (F.obj (L Y)))) :=
      TensorCat.IsLocallyFinite.finite_hom _ _
    have : IsArtinianRing (End ((forget Φ).obj (F.obj (L Y)))) := IsArtinianRing.of_finite k _
    let x : End ((forget Φ).obj (F.obj (L Y))) := q' ≫ a.inv
    let y : End ((forget Φ).obj (F.obj (L Y))) := a.hom ≫ p'
    have hxy : y * x = 1 := by
      change (q' ≫ a.inv) ≫ a.hom ≫ p' = 𝟙 _
      rw [Category.assoc, a.inv_hom_id_assoc, hqp]
    have hyx : a.hom ≫ p' ≫ q' ≫ a.inv = 𝟙 _ :=
      (Category.assoc _ _ _).symm.trans (mul_eq_one_symm hxy : x * y = 1)
    have hinv : p' ≫ q' = 𝟙 _ := by
      have h := congrArg (fun f => a.inv ≫ f ≫ a.hom) hyx
      simp only [Category.assoc, Iso.inv_hom_id, Iso.inv_hom_id_assoc, Category.comp_id,
        Category.id_comp] at h
      exact h
    exact ⟨⟨p, ψ, hom_ext (((forget Φ).map_comp p ψ).trans
      (hinv.trans ((forget Φ).map_id (indCenter X' hX Y)).symm)), hψp⟩⟩
  -- every object of the centre is a retract of an induction
  have : F.EssSurj := ⟨fun Z => by
    let c := indDesc X' hX (Y := Z) (𝟙 ((forget Φ).obj Z))
    have hc : CenterInduction.inductionUnit X' ((forget Φ).obj Z) hX ≫ (forget Φ).map c = 𝟙 _ :=
      inductionUnit_indDesc X' hX (Y := Z) _
    obtain ⟨g, hg⟩ := hreg c
    have hgc : g ≫ c = 𝟙 Z := by
      let c' : CenterInduction.indObj X X' ((forget Φ).obj Z) ⟶ (forget Φ).obj Z :=
        (forget Φ).map c
      have h1 : c' ≫ (forget Φ).map (g ≫ c) = c' :=
        ((forget Φ).map_comp c (g ≫ c)).symm.trans (congrArg _ hg)
      refine hom_ext ?_
      calc (forget Φ).map (g ≫ c)
          = (CenterInduction.inductionUnit X' ((forget Φ).obj Z) hX ≫ c') ≫
            (forget Φ).map (g ≫ c) := by rw [show _ ≫ c' = 𝟙 _ from hc, Category.id_comp]
        _ = (forget Φ).map (𝟙 Z) := by
            rw [Category.assoc, h1, show _ ≫ c' = 𝟙 _ from hc, CategoryTheory.Functor.map_id]
    obtain ⟨i⟩ := hiso ((forget Φ).obj Z)
    have := TensorCat.isStableUnderRetracts_essImage F
    exact ObjectProperty.prop_of_retract (P := F.essImage)
      ({ i := g ≫ i.hom, r := i.inv ≫ c, retract := by simp [hgc] } : Retract Z (F.obj _))
      (F.obj_mem_essImage _)⟩
  have : F.IsEquivalence := { }
  exact ⟨TensorCat.IsTensorFunctor.of_isEquivalence F, this⟩

end Recognition

end HigherFusion
