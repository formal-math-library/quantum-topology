/-
Morphisms between strands of algebras.
-/
import Canon.Lemmas.Bimod.Regular
import Canon.Lemmas.FurtherTheory.RTDefect.BimoduleEnds
import Canon.Lemmas.FurtherNotions.RTDefect.PunctureModule
import Mathlib.LinearAlgebra.Projection

/-!
# Morphisms between strands of algebras

A morphism between two modules over a separable algebra is projected to the morphisms of modules
by a strand of the algebra that is joined to it on both sides.  For several algebras whose actions
commute up to the braiding, the projections one after the other are one to the morphisms that
respect all actions.

## Main results

* `FurtherNotions.RTDefect.isSection_opposite`: the opposite of a separable algebra is separable.
* `FurtherNotions.RTDefect.comp_leftAverage_of_braidCommute`: commuting actions are respected.
* `FurtherNotions.RTDefect.isProj_prod`: projections that respect each other's images.
-/

open CategoryTheory MonoidalCategory MonObj ComonObj TensorCat FurtherTheory.RTDefect

universe v u

namespace FurtherNotions.RTDefect

section Linear

variable {k V : Type*} [Semiring k] [AddCommMonoid V] [Module k V]

/-- Projections that respect each other's images are together one to the intersection. -/
theorem isProj_prod : ∀ {n : ℕ} {W : Fin n → Submodule k V} {p : Fin n → Module.End k V},
    (∀ i, LinearMap.IsProj (W i) (p i)) → (∀ i j, ∀ x ∈ W j, p i x ∈ W j) →
      LinearMap.IsProj (⨅ i, W i) (List.ofFn p).prod
  | 0, _, _, _, _ => by
    rw [iInf_of_empty, List.ofFn_zero, List.prod_nil]
    exact ⟨fun _ => trivial, fun _ _ => rfl⟩
  | n + 1, W, p, hp, h => by
    have ih := isProj_prod (fun i : Fin n => hp i.succ) fun i j => h i.succ j.succ
    rw [List.ofFn_succ, List.prod_cons]
    refine ⟨fun x => ?_, fun x hx => ?_⟩
    · refine (Submodule.mem_iInf _).2 (Fin.cases ((hp 0).map_mem _) fun j => ?_)
      exact h 0 j.succ _ ((Submodule.mem_iInf _).1 (ih.map_mem x) j)
    · rw [Submodule.mem_iInf] at hx
      rw [Module.End.mul_apply, ih.map_id x ((Submodule.mem_iInf _).2 fun i => hx i.succ),
        (hp 0).map_id x (hx 0)]

end Linear

section Regular

variable (k : Type*) [CommRing k] {B : Type u} [Category.{v} B] [MonoidalCategory B]
  [Preadditive B] [Linear k B] [MonoidalPreadditive B] [MonoidalLinear k B] (A : B) [FrobeniusObj A]

/-- An endomorphism of an algebra between two strands of it, one on either side. -/
def besideStrands : Module.End k (A ⟶ A) where
  toFun g := Δ ≫ (Δ ≫ A ◁ g ≫ μ) ▷ A ≫ μ
  map_add' f g := by
    simp only [MonoidalPreadditive.add_whiskerRight, MonoidalPreadditive.whiskerLeft_add,
      Preadditive.add_comp, Preadditive.comp_add]
  map_smul' c f := by
    simp only [MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp,
      Linear.comp_smul, RingHom.id_apply]

variable {A}

/-- For a Δ-separable Frobenius algebra these are the endomorphisms as a bimodule. -/
theorem isProj_besideStrands (hA : Δ[A] ≫ μ[A] = 𝟙 A) :
    (∀ g, IsBimoduleEnd ⟨A⟩ (besideStrands k A g)) ∧
      ∀ g, IsBimoduleEnd ⟨A⟩ g → besideStrands k A g = g := by
  have hL : A ◁ Δ[A] ≫ (α_ A A A).inv ≫ μ[A] ▷ A = μ[A] ≫ Δ[A] := (FrobeniusObj.mul_comul' A).symm
  have hR : Δ[A] ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A] = μ[A] ≫ Δ[A] := (FrobeniusObj.mul_comul A).symm
  have hm : μ[A] ▷ A ≫ μ[A] = (α_ A A A).hom ≫ A ◁ μ[A] ≫ μ[A] := MonObj.mul_assoc A
  have hm' : A ◁ μ[A] ≫ μ[A] = (α_ A A A).inv ≫ μ[A] ▷ A ≫ μ[A] := by rw [hm]; simp
  have h₁ (g : A ⟶ A) : Δ ≫ g ▷ A ≫ μ = Bimod.rightAverage Δ[A] μ[A] μ[A] g := by
    rw [Bimod.rightAverage, Bimod.rightSection, Bimod.whiskerLeft_unit_section_mul _ hL]
  have h₂ (g : A ⟶ A) : Δ ≫ A ◁ g ≫ μ = Bimod.leftAverage Δ[A] μ[A] μ[A] g := by
    rw [Bimod.leftAverage, Bimod.leftSection, Bimod.unit_section_whiskerRight_mul _ hR]
  have h (g : A ⟶ A) : besideStrands k A g =
      Bimod.rightAverage Δ[A] μ[A] μ[A] (Bimod.leftAverage Δ[A] μ[A] μ[A] g) := by
    rw [← h₁, ← h₂]
    rfl
  refine ⟨fun g => h g ▸ ⟨?_, ?_⟩, fun g hg => ?_⟩
  · exact (Bimod.comp_rightAverage_of_middle _ _ _ _ _ hm hm _
      (Bimod.comp_leftAverage _ hL hR _ _ hm hm g)).symm
  · exact (Bimod.comp_rightAverage _ hL hR _ _ hm' hm' _).symm
  · rw [h, Bimod.leftAverage_eq_self _ hA _ _ (MonObj.one_mul A) hm g hg.1.symm,
      Bimod.rightAverage_eq_self _ hA _ _ (MonObj.mul_one A) hm' g hg.2.symm]

end Regular

variable {B : Type u} [Category.{v} B] [MonoidalCategory B] [BraidedCategory B]

section Opposite

variable {A : B} [MonObj A] {s : A ⟶ A ⊗ A}

/-- A section of the multiplication that is a morphism of bimodules gives one for the opposite
multiplication. -/
theorem isSection_opposite (hL : A ◁ s ≫ (α_ A A A).inv ≫ μ[A] ▷ A = μ[A] ≫ s)
    (hR : s ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A] = μ[A] ≫ s) :
    A ◁ (s ≫ (β_ A A).inv) ≫ (α_ A A A).inv ≫ ((β_ A A).hom ≫ μ[A]) ▷ A =
        ((β_ A A).hom ≫ μ[A]) ≫ s ≫ (β_ A A).inv ∧
      (s ≫ (β_ A A).inv) ▷ A ≫ (α_ A A A).hom ≫ A ◁ ((β_ A A).hom ≫ μ[A]) =
        ((β_ A A).hom ≫ μ[A]) ≫ s ≫ (β_ A A).inv := by
  constructor
  · have h₁ := BraidedCategory.braiding_naturality_right A (s ≫ (β_ A A).inv)
    have h₂ := BraidedCategory.braiding_inv_naturality_right A μ[A]
    rw [BraidedCategory.braiding_tensor_right_hom] at h₁
    rw [BraidedCategory.braiding_tensor_left_inv] at h₂
    have h₃ : A ◁ (s ≫ (β_ A A).inv) ≫ (α_ A A A).inv ≫ (β_ A A).hom ▷ A =
        (β_ A A).hom ≫ (s ≫ (β_ A A).inv) ▷ A ≫ (α_ A A A).hom ≫ A ◁ (β_ A A).inv ≫
          (α_ A A A).inv := by
      rw [← reassoc_of% h₁]
      simp
    rw [comp_whiskerRight (β_ A A).hom, reassoc_of% h₃, Category.assoc, ← reassoc_of% hR, h₂,
      comp_whiskerRight]
    simp
  · have h₁ := BraidedCategory.braiding_naturality_left (s ≫ (β_ A A).inv) A
    have h₂ := BraidedCategory.braiding_inv_naturality_left μ[A] A
    rw [BraidedCategory.braiding_tensor_left_hom] at h₁
    rw [BraidedCategory.braiding_tensor_right_inv] at h₂
    have h₃ : (s ≫ (β_ A A).inv) ▷ A ≫ (α_ A A A).hom ≫ A ◁ (β_ A A).hom =
        (β_ A A).hom ≫ A ◁ (s ≫ (β_ A A).inv) ≫ (α_ A A A).inv ≫ (β_ A A).inv ▷ A ≫
          (α_ A A A).hom := by
      rw [← reassoc_of% h₁]
      simp
    rw [MonoidalCategory.whiskerLeft_comp A (β_ A A).hom, reassoc_of% h₃, Category.assoc,
      ← reassoc_of% hL, h₂, MonoidalCategory.whiskerLeft_comp]
    simp

end Opposite

section Commute

variable {A X M N : B} [MonObj A] (s : A ⟶ A ⊗ A) {p : A ⊗ M ⟶ M} {q : A ⊗ N ⟶ N} {b : X ⊗ M ⟶ M}
  {b' : X ⊗ N ⟶ N} {f : M ⟶ N}

/-- A strand of an algebra that is joined on both sides of a morphism respects the actions that
commute with those of the algebra. -/
theorem comp_leftAverage_of_braidCommute (h : BraidCommute p b) (h' : BraidCommute q b')
    (hf : b ≫ f = X ◁ f ≫ b') :
    b ≫ Bimod.leftAverage s p q f = X ◁ Bimod.leftAverage s p q f ≫ b' := by
  have hc := BraidedCategory.braiding_naturality_right X (η[A] ≫ s)
  rw [BraidedCategory.braiding_tensor_right_hom, braiding_tensorUnit_right] at hc
  rw [BraidCommute] at h h'
  unfold Bimod.leftAverage Bimod.leftSection
  symm
  calc _ = 𝟙 _ ⊗≫ X ◁ (η[A] ≫ s) ▷ M ⊗≫ X ◁ A ◁ (p ≫ f) ⊗≫ (X ◁ q ≫ b') := by monoidal
    _ = 𝟙 _ ⊗≫ X ◁ (η[A] ≫ s) ▷ M ⊗≫ ((X ⊗ A) ◁ (p ≫ f) ≫ (β_ X A).hom ▷ N) ⊗≫
        A ◁ b' ≫ q := by rw [h']; monoidal
    _ = 𝟙 _ ⊗≫ X ◁ (η[A] ≫ s) ▷ M ⊗≫ (β_ X A).hom ▷ (A ⊗ M) ⊗≫
        A ◁ (X ◁ p ≫ X ◁ f ≫ b') ≫ q := by rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (X ◁ (η[A] ≫ s) ≫ (α_ X A A).inv ≫ (β_ X A).hom ▷ A ≫ (α_ A X A).hom ≫
          A ◁ (β_ X A).hom ≫ (α_ A A X).inv) ▷ M ⊗≫ A ◁ (A ◁ b ≫ p ≫ f) ≫ q := by
      rw [← hf, reassoc_of% h]; monoidal
    _ = 𝟙 _ ⊗≫ ((η[A] ≫ s) ▷ (X ⊗ M) ≫ (A ⊗ A) ◁ b) ⊗≫ A ◁ (p ≫ f) ≫ q := by
      rw [hc]; monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

end Commute

section Strands

variable (k : Type*) [CommRing k] [Preadditive B] [Linear k B] [MonoidalPreadditive B]
  [MonoidalLinear k B] {A M N : B}

/-- The morphisms that commute with two actions. -/
def moduleMaps (a : A ⊗ M ⟶ M) (b : A ⊗ N ⟶ N) : Submodule k (M ⟶ N) where
  carrier := {f | A ◁ f ≫ b = a ≫ f}
  add_mem' {f g} hf hg := by
    simp only [Set.mem_ofPred_eq, MonoidalPreadditive.whiskerLeft_add, Preadditive.add_comp,
      Preadditive.comp_add] at hf hg ⊢
    rw [hf, hg]
  zero_mem' := by simp
  smul_mem' c f hf := by
    simp only [Set.mem_ofPred_eq, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp,
      Linear.comp_smul] at hf ⊢
    rw [hf]

variable [FrobeniusObj A]

/-- A morphism with a strand of an algebra, or of its opposite, that is joined before it and after
it. -/
def betweenStrands (s : ℤˣ) (a : A ⊗ M ⟶ M) (b : A ⊗ N ⟶ N) : (M ⟶ N) →ₗ[k] (M ⟶ N) where
  toFun f := (λ_ M).inv ≫ (η[A] ≫ Δ[A] ≫ if s = 1 then 𝟙 _ else (β_ A A).inv) ▷ M ≫
    (α_ A A M).hom ≫ A ◁ (a ≫ f) ≫ b
  map_add' f g := by
    simp only [MonoidalPreadditive.whiskerLeft_add, Preadditive.add_comp, Preadditive.comp_add]
  map_smul' c f := by
    simp only [MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul,
      RingHom.id_apply]

variable {k}

/-- For a Δ-separable Frobenius algebra this is a projection to the morphisms of modules. -/
theorem isProj_betweenStrands (hA : Δ[A] ≫ μ[A] = 𝟙 A) {s : ℤˣ} {a : A ⊗ M ⟶ M} {b : A ⊗ N ⟶ N}
    (ha : IsSignedAction ⟨A⟩ s a) (hb : IsSignedAction ⟨A⟩ s b) :
    LinearMap.IsProj (moduleMaps k a b) (betweenStrands k s a b) := by
  have key (A : Mon B) (t : A.X ⟶ A.X ⊗ A.X) (h₁ : t ≫ μ = 𝟙 A.X)
      (hL : A.X ◁ t ≫ (α_ _ _ _).inv ≫ μ ▷ A.X = μ ≫ t)
      (hR : t ▷ A.X ≫ (α_ _ _ _).hom ≫ A.X ◁ μ = μ ≫ t) {a : A.X ⊗ M ⟶ M} {b : A.X ⊗ N ⟶ N}
      (ha : IsAction A a) (hb : IsAction A b) :
      (∀ f, Bimod.leftAverage t a b f ∈ moduleMaps k a b) ∧
        ∀ f ∈ moduleMaps k a b, Bimod.leftAverage t a b f = f :=
    ⟨fun f => (Bimod.comp_leftAverage t hL hR a b ha.2 hb.2 f).symm,
      fun f hf => Bimod.leftAverage_eq_self t h₁ a b ha.1 ha.2 f hf.symm⟩
  have hL : A ◁ Δ[A] ≫ (α_ A A A).inv ≫ μ[A] ▷ A = μ[A] ≫ Δ[A] := (FrobeniusObj.mul_comul' A).symm
  have hR : Δ[A] ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A] = μ[A] ≫ Δ[A] := (FrobeniusObj.mul_comul A).symm
  have hs (f : M ⟶ N) : betweenStrands k s a b f = Bimod.leftAverage (A := A)
      (Δ[A] ≫ if s = 1 then 𝟙 _ else (β_ A A).inv) a b f := by
    simp [betweenStrands, Bimod.leftAverage, Bimod.leftSection]
  rcases Int.units_eq_one_or s with rfl | rfl
  · have h := key ⟨A⟩ Δ[A] hA hL hR (ha.1 rfl) (hb.1 rfl)
    rw [if_pos rfl, Category.comp_id] at hs
    exact ⟨fun f => hs f ▸ h.1 f, fun f hf => (hs f).trans (h.2 f hf)⟩
  · have ho := isSection_opposite hL hR
    have h := key (Mon.braidedOpposite ⟨A⟩) (Δ[A] ≫ (β_ A A).inv)
      ((Category.assoc _ _ _).trans ((congrArg (Δ[A] ≫ ·) (Iso.inv_hom_id_assoc _ _)).trans hA))
      ho.1 ho.2 (ha.2 rfl) (hb.2 rfl)
    rw [if_neg (by decide)] at hs
    exact ⟨fun f => (congrArg (· ∈ moduleMaps k a b) (hs f)).mpr (h.1 f),
      fun f hf => (hs f).trans (h.2 f hf)⟩

/-- The strand respects the actions that commute with those of the algebra up to the braiding. -/
theorem betweenStrands_mem_moduleMaps {X : B} {s : ℤˣ} {a : A ⊗ M ⟶ M} {b : A ⊗ N ⟶ N}
    {c : X ⊗ M ⟶ M} {d : X ⊗ N ⟶ N}
    (h : BraidCommute a c ∧ BraidCommute b d ∨ BraidCommute c a ∧ BraidCommute d b) {f : M ⟶ N}
    (hf : f ∈ moduleMaps k c d) : betweenStrands k s a b f ∈ moduleMaps k c d := by
  have hs : betweenStrands k s a b f = Bimod.leftAverage (A := A)
      (Δ[A] ≫ if s = 1 then 𝟙 _ else (β_ A A).inv) a b f := by
    simp [betweenStrands, Bimod.leftAverage, Bimod.leftSection]
  have hr {M : B} {a : A ⊗ M ⟶ M} {c : X ⊗ M ⟶ M} (h : BraidCommute c a) :
      @BraidCommute B _ _ (reverseBraiding B) _ _ _ a c := by
    rw [BraidCommute] at h
    change X ◁ a ≫ c = (α_ X A M).inv ≫ (β_ A X).inv ▷ M ≫ (α_ A X M).hom ≫ A ◁ c ≫ a
    rw [h]
    simp
  rw [hs]
  obtain h | h := h
  · exact (comp_leftAverage_of_braidCommute _ h.1 h.2 hf.symm).symm
  · exact (@comp_leftAverage_of_braidCommute _ _ _ (reverseBraiding B) _ _ _ _ _ _ _ _ _ _ _
      (hr h.1) (hr h.2) hf.symm).symm

end Strands

end FurtherNotions.RTDefect
