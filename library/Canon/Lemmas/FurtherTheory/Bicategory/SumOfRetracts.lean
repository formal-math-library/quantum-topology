/-
Objects and shifted 1-morphisms whose identity is a sum of orthogonal projections.
-/
import Canon.Lemmas.Bicategory.FormalSumsAdjunction
import Canon.Lemmas.Bicategory.ShiftedFormalSums

/-!
# Sums of orthogonal retracts

* `FurtherTheory.nonempty_iso_biprod_biproduct`: an object whose identity is a sum of orthogonal
  projections is the direct sum of their images.
* `FurtherTheory.nonempty_iso_oneSum_of_retracts`: the same for a 1-morphism of a graded
  bicategory and homogeneous projections, in the formal sums of shifted 1-morphisms.
* `FurtherTheory.singleComp`: the composite of two formal sums with one summand.
-/

open CategoryTheory Bicategory Limits

universe w v u

namespace FurtherTheory

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

/-- An object whose identity is a sum of orthogonal projections to `G` and to the `U t` is their
direct sum. -/
theorem nonempty_iso_biprod_biproduct {D : Type u} [Category.{v} D] [Preadditive D]
    [HasFiniteBiproducts D] {F G : D} {ι : Type} [Fintype ι] [DecidableEq ι] {U : ι → D}
    (S : F ⟶ G) (T : G ⟶ F) (P : ∀ t, F ⟶ U t) (Q : ∀ t, U t ⟶ F)
    (h₁ : S ≫ T + ∑ t, P t ≫ Q t = 𝟙 F) (h₂ : T ≫ S = 𝟙 G) (h₃ : ∀ t, Q t ≫ P t = 𝟙 (U t))
    (h₀ : ∀ t s, t ≠ s → Q t ≫ P s = 0) : Nonempty (F ≅ G ⊞ ⨁ U) := by
  have hT : ∀ s, T ≫ P s = 0 := fun s => by
    have h := congrArg (fun x => T ≫ x ≫ P s) h₁
    simp only [Preadditive.add_comp, Preadditive.comp_add, Preadditive.sum_comp,
      Preadditive.comp_sum, Category.assoc, Category.id_comp] at h
    rw [Finset.sum_eq_single s (fun t _ ht => by rw [h₀ t s ht]; simp) (by simp), h₃,
      ← Category.assoc, h₂] at h
    simpa using h
  have hS : ∀ s, Q s ≫ S = 0 := fun s => by
    have h := congrArg (fun x => Q s ≫ x ≫ S) h₁
    simp only [Preadditive.add_comp, Preadditive.comp_add, Preadditive.sum_comp,
      Preadditive.comp_sum, Category.assoc, Category.id_comp] at h
    rw [Finset.sum_eq_single s
      (fun t _ ht => by rw [← Category.assoc, h₀ s t (Ne.symm ht), zero_comp]) (by simp), h₂,
      Category.comp_id, ← Category.assoc (Q s) (P s), h₃, Category.id_comp] at h
    simpa using h
  refine ⟨⟨biprod.lift S (biproduct.lift P), biprod.desc T (biproduct.desc Q), ?_, ?_⟩⟩
  · rw [biprod.lift_desc, biproduct.lift_desc, h₁]
  · refine biprod.hom_ext' _ _ ?_ ?_
    · refine biprod.hom_ext _ _ ?_ (biproduct.hom_ext _ _ fun s => ?_)
      · simp [h₂]
      · simp [hT]
    · refine biproduct.hom_ext' _ _ fun t => biprod.hom_ext _ _ ?_
        (biproduct.hom_ext _ _ fun s => ?_)
      · simp [hS]
      · rcases eq_or_ne t s with rfl | hts
        · simp [h₃]
        · simp [h₀ t s hts, biproduct.ι_π_ne _ hts]

section FormalSums

variable {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)] [LocallyPreadditive B]

attribute [local instance] FormalSums.bicategory

/-- The composite of two formal sums with one summand has one summand. -/
def singleComp {a b c : B} (f : a ⟶ b) (g : b ⟶ c) :
    FormalSums.single f ≫ FormalSums.single g ≅ FormalSums.single (f ≫ g) where
  hom := fun _ _ => 𝟙 (f ≫ g)
  inv := fun _ _ => 𝟙 (f ≫ g)
  hom_inv_id := by
    refine funext fun ⟨⟨⟩, ⟨⟩⟩ => funext fun ⟨⟨⟩, ⟨⟩⟩ => ?_
    refine (Mat_.comp_apply _ _ _ _).trans ((Fintype.sum_unique _).trans ?_)
    exact (Category.comp_id _).trans
      (Mat_.id_apply_self (FormalSums.single f ≫ FormalSums.single g : Mat_ (a ⟶ c)) _).symm
  inv_hom_id := by
    refine funext fun ⟨⟩ => funext fun ⟨⟩ => ?_
    refine (Mat_.comp_apply _ _ _ _).trans
      ((Fintype.sum_eq_single (PUnit.unit, PUnit.unit) fun _ h => absurd rfl h).trans ?_)
    exact (Category.comp_id _).trans (FormalSums.id_single _).symm

end FormalSums

section Graded

variable {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)] [Grading B] {a b : B}

/-- A 1-morphism whose identity is a sum of orthogonal homogeneous projections is the formal sum of
their shifted images. -/
theorem nonempty_iso_oneSum_of_retracts (f g u : a ⟶ b) {ι : Type} [Fintype ι] [DecidableEq ι]
    (r : ι → ℤ) (σ : f ⟶ g) (ψ : g ⟶ f) (p : ι → (f ⟶ u)) (q : ι → (u ⟶ f))
    (hσ : σ ∈ Grading.deg f g 0) (hψ : ψ ∈ Grading.deg g f 0)
    (hp : ∀ t, p t ∈ Grading.deg f u (-r t)) (hq : ∀ t, q t ∈ Grading.deg u f (r t))
    (h₁ : σ ≫ ψ + ∑ t, p t ≫ q t = 𝟙 f) (h₂ : ψ ≫ σ = 𝟙 g)
    (h₃ : ∀ t s, q t ≫ p s = if t = s then 𝟙 u else 0) (s : ℤ) :
    let one : (a ⟶ b) → ℤ → (FormalSums.of (Shifted.mk a) ⟶ FormalSums.of (Shifted.mk b)) :=
      fun x t => Shifted.oneSum (Shifted.shift x t)
    Nonempty (one f s ≅ one g s ⊞ ⨁ fun t => one u (s + r t)) := by
  intro one
  let X : (a ⟶ b) → ℤ → ((Shifted.mk a : Shifted B) ⟶ Shifted.mk b) := Shifted.shift
  let S : X f s ⟶ X g s := ⟨σ, Grading.mem_of_eq (sub_self s).symm hσ⟩
  let T : X g s ⟶ X f s := ⟨ψ, Grading.mem_of_eq (sub_self s).symm hψ⟩
  let P : ∀ t, X f s ⟶ X u (s + r t) := fun t => ⟨p t, Grading.mem_of_eq (by ring) (hp t)⟩
  let Q : ∀ t, X u (s + r t) ⟶ X f s := fun t => ⟨q t, Grading.mem_of_eq (by ring) (hq t)⟩
  have H₁ : S ≫ T + ∑ t, P t ≫ Q t = 𝟙 (X f s) := by
    refine Subtype.ext ?_
    refine (congrArg (fun x => σ ≫ ψ + x) (AddSubgroup.val_finsetSum _ _ _)).trans ?_
    exact h₁
  let E := Mat_.embedding ((Shifted.mk a : Shifted B) ⟶ Shifted.mk b)
  refine nonempty_iso_biprod_biproduct (E.map S) (E.map T) (fun t => E.map (P t))
    (fun t => E.map (Q t)) ?_ ?_ (fun t => ?_) fun t t' h => ?_
  · have h := congrArg E.map H₁
    simp only [Functor.map_add, Functor.map_sum, Functor.map_comp, E.map_id] at h
    exact h
  · exact (E.map_comp T S).symm.trans ((congrArg E.map (Subtype.ext h₂)).trans (E.map_id _))
  · exact (E.map_comp (Q t) (P t)).symm.trans
      ((congrArg E.map (Subtype.ext ((h₃ t t).trans (if_pos rfl)))).trans (E.map_id _))
  · exact (E.map_comp (Q t) (P t')).symm.trans
      ((congrArg E.map (Subtype.ext ((h₃ t t').trans (if_neg h)))).trans (E.map_zero _ _))

end Graded

end FurtherTheory
