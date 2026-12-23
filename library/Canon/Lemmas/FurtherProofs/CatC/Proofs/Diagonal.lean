/-
Functors of two disjoint groups of variables.
-/
import Canon.Lemmas.FurtherProofs.CatC.Proofs.Restriction
import Canon.Lemmas.FurtherProofs.CatC.Proofs.RightExact

/-!
# Functors of two disjoint groups of variables

Two copies of a family of categories can be merged: take the variables of one group from the first
copy and the others from the second.  So functors of two disjoint groups of variables are the
functors of two copies that depend on one group in each, restricted to the diagonal.

## Main results

* `FurtherProofs.CatC.bijective_whiskerLeft_diag`: transformations.
* `FurtherProofs.CatC.IsMultiRex.exists_family`: functors.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Prod

namespace FurtherProofs.CatC

variable {ι : Type} {A : ι → Type} [∀ i, SmallCategory (A i)] {S S' : Set ι}

section Diagonal

variable [∀ i, HasInitial (A i)] {E : Type*} [Category* E]

/-- Transformations between functors of two copies of a family that depend on disjoint groups of
variables are determined by their restriction to the diagonal. -/
theorem bijective_whiskerLeft_diag (hS : Disjoint S S') {B B' : (∀ i, A i) × (∀ i, A i) ⥤ E}
    (hB : ∀ {a b : (∀ i, A i) × (∀ i, A i)} (f : a ⟶ b), (∀ i ∈ S, IsIso (f.1 i)) →
      (∀ i ∈ S', IsIso (f.2 i)) → IsIso (B.map f))
    (hB' : ∀ {a b : (∀ i, A i) × (∀ i, A i)} (f : a ⟶ b), (∀ i ∈ S, IsIso (f.1 i)) →
      (∀ i ∈ S', IsIso (f.2 i)) → IsIso (B'.map f)) :
    Function.Bijective (Functor.whiskerLeft (Functor.diag (∀ i, A i)) : (B ⟶ B') → _) := by
  let P := ∀ i, A i
  have key (i : ι) : ∃ (σ ω ω' : P × P ⥤ A i) (α : ω ⟶ CategoryTheory.Prod.fst P P ⋙ Pi.eval A i)
      (α' : ω' ⟶ CategoryTheory.Prod.snd P P ⋙ Pi.eval A i) (β : ω ⟶ σ) (β' : ω' ⟶ σ)
      (γ : Functor.diag P ⋙ σ ⟶ Pi.eval A i),
      (∀ x, β.app (x, x) ≫ γ.app x = α.app (x, x)) ∧
      (∀ x, β'.app (x, x) ≫ γ.app x = α'.app (x, x)) ∧
      (i ∈ S → ∀ x, IsIso (α.app x) ∧ IsIso (β.app x)) ∧
      (i ∈ S' → ∀ x, IsIso (α'.app x) ∧ IsIso (β'.app x)) := by
    let o : P × P ⥤ A i := (Functor.const _).obj (⊥_ (A i))
    let t (F : P × P ⥤ A i) : o ⟶ F :=
      { app := fun _ => initial.to _, naturality := fun _ _ _ => initial.hom_ext _ _ }
    by_cases hi : i ∈ S
    · let F := CategoryTheory.Prod.fst P P ⋙ Pi.eval A i
      exact ⟨F, F, o, 𝟙 F, t _, 𝟙 F, t F, 𝟙 (Pi.eval A i), fun _ => Category.id_comp _,
        fun _ => initial.hom_ext _ _, fun _ _ => ⟨inferInstance, inferInstance⟩,
        fun h => (Set.disjoint_left.1 hS hi h).elim⟩
    · let F := CategoryTheory.Prod.snd P P ⋙ Pi.eval A i
      exact ⟨F, o, F, t _, 𝟙 F, t F, 𝟙 F, 𝟙 (Pi.eval A i), fun _ => initial.hom_ext _ _,
        fun _ => Category.id_comp _, fun h => (hi h).elim,
        fun _ _ => ⟨inferInstance, inferInstance⟩⟩
  choose σ ω ω' α α' β β' γ h₁ h₂ h₃ h₄ using key
  let ω₀ : P × P ⥤ P × P := (Functor.pi' ω).prod' (Functor.pi' ω')
  let α₀ : ω₀ ⟶ 𝟭 (P × P) :=
    { app := fun x => (fun i => (α i).app x) ×ₘ (fun i => (α' i).app x)
      naturality := fun _ _ f => Prod.hom_ext (funext fun i => (α i).naturality f)
        (funext fun i => (α' i).naturality f) }
  let β₀ : ω₀ ⟶ Functor.pi' σ ⋙ Functor.diag P :=
    { app := fun x => (fun i => (β i).app x) ×ₘ (fun i => (β' i).app x)
      naturality := fun _ _ f => Prod.hom_ext (funext fun i => (β i).naturality f)
        (funext fun i => (β' i).naturality f) }
  let γ₀ : Functor.diag P ⋙ Functor.pi' σ ⟶ 𝟭 P :=
    { app := fun x i => (γ i).app x
      naturality := fun _ _ f => funext fun i => (γ i).naturality f }
  exact bijective_whiskerLeft_of_zigzag α₀ β₀ γ₀
    (fun x => Prod.hom_ext (funext fun i => h₁ i x) (funext fun i => h₂ i x))
    (fun y => hB _ (fun i hi => (h₃ i hi y).1) fun i hi => (h₄ i hi y).1)
    (fun y => hB' _ (fun i hi => (h₃ i hi y).2) fun i hi => (h₄ i hi y).2)

end Diagonal

variable [∀ i, Preadditive (A i)] [∀ i, Linear ℂ (A i)] {E : Type 1} [Category.{0} E]
  [Preadditive E] [Linear ℂ E] {T : (∀ i, A i) ⥤ E}

/-- Fixing the variables outside `S'` leaves a functor of those in `S ∩ S'`. -/
theorem IsMultiRex.inter (hT : IsMultiRex S T) {u : (∀ i, A i) ⥤ ∀ i, A i}
    (hu : ∀ i ∈ S', Nonempty (u ⋙ Pi.eval A i ≅ Pi.eval A i))
    (hu' : ∀ i ∉ S', ∃ c, Nonempty (u ⋙ Pi.eval A i ≅ (Functor.const _).obj c)) :
    IsMultiRex (S ∩ S') (u ⋙ T) where
  isRex i hi φ hφ := by
    refine hT.isRex i hi.1 (φ ⋙ u) ⟨?_, fun j hj => ?_⟩
    · obtain ⟨e⟩ := hu i hi.2
      obtain ⟨e'⟩ := hφ.eval
      exact ⟨Functor.isoWhiskerLeft φ e ≪≫ e'⟩
    · by_cases h : j ∈ S'
      · obtain ⟨e⟩ := hu j h
        obtain ⟨b, ⟨e'⟩⟩ := hφ.const j hj
        exact ⟨b, ⟨Functor.isoWhiskerLeft φ e ≪≫ e'⟩⟩
      · obtain ⟨c, ⟨e⟩⟩ := hu' j h
        exact ⟨c, ⟨Functor.isoWhiskerLeft φ e⟩⟩
  isIso_map f hf := hT.isIso_map _ fun i hi => by
    by_cases h : i ∈ S'
    · obtain ⟨e⟩ := hu i h
      have := hf i ⟨hi, h⟩
      exact (NatIso.isIso_map_iff e f).2 this
    · obtain ⟨c, ⟨e⟩⟩ := hu' i h
      exact (NatIso.isIso_map_iff e f).2 (IsIso.id c)

/-- A functor of two disjoint groups of variables comes from the diagonal. -/
theorem IsMultiRex.exists_family (hS : Disjoint S S') (hT : IsMultiRex (S ∪ S') T) :
    ∃ B : (∀ i, A i) × (∀ i, A i) ⥤ E, (∀ b, IsMultiRex S (Prod.sectL _ b ⋙ B)) ∧
      (∀ a, IsMultiRex S' (Prod.sectR a _ ⋙ B)) ∧ Nonempty (Functor.diag _ ⋙ B ≅ T) := by
  classical
  let P := ∀ i, A i
  let σ : P × P ⥤ P := Functor.pi' fun i =>
    if i ∈ S then CategoryTheory.Prod.fst P P ⋙ Pi.eval A i
    else CategoryTheory.Prod.snd P P ⋙ Pi.eval A i
  have hσ (i : ι) (hi : i ∈ S) : σ ⋙ Pi.eval A i = CategoryTheory.Prod.fst P P ⋙ Pi.eval A i :=
    if_pos hi
  have hσ' (i : ι) (hi : i ∉ S) : σ ⋙ Pi.eval A i = CategoryTheory.Prod.snd P P ⋙ Pi.eval A i :=
    if_neg hi
  have e : Functor.diag P ⋙ σ ≅ 𝟭 P := NatIso.pi' fun i => eqToIso <| by
    by_cases hi : i ∈ S
    · exact congrArg (Functor.diag P ⋙ ·) (hσ i hi)
    · exact congrArg (Functor.diag P ⋙ ·) (hσ' i hi)
  refine ⟨σ ⋙ T, fun b => ?_, fun a => ?_, ⟨Functor.isoWhiskerRight e T⟩⟩
  · have h := hT.inter (u := Prod.sectL P b ⋙ σ) (S' := S)
      (fun i hi => ⟨eqToIso (congrArg (Prod.sectL P b ⋙ ·) (hσ i hi))⟩)
      fun i hi => ⟨b i, ⟨eqToIso (congrArg (Prod.sectL P b ⋙ ·) (hσ' i hi))⟩⟩
    rwa [Set.union_inter_cancel_left] at h
  · have h := hT.inter (u := Prod.sectR a P ⋙ σ) (S' := Sᶜ)
      (fun i hi => ⟨eqToIso (congrArg (Prod.sectR a P ⋙ ·) (hσ' i hi))⟩)
      fun i hi => ⟨a i, ⟨eqToIso (congrArg (Prod.sectR a P ⋙ ·) (hσ i (not_not.1 hi)))⟩⟩
    rwa [← Set.sdiff_eq, Set.union_sdiff_cancel_left hS.le_bot] at h

/-- A functor of two copies of a family that depends on one group of variables in each inverts the
morphisms that are invertible at these. -/
theorem isIso_map_of_sect {B : (∀ i, A i) × (∀ i, A i) ⥤ E}
    (hB : ∀ b, IsMultiRex S (Prod.sectL _ b ⋙ B)) (hB' : ∀ a, IsMultiRex S' (Prod.sectR a _ ⋙ B))
    {a b : (∀ i, A i) × (∀ i, A i)} (f : a ⟶ b) (hf : ∀ i ∈ S, IsIso (f.1 i))
    (hf' : ∀ i ∈ S', IsIso (f.2 i)) : IsIso (B.map f) := by
  have : IsIso (B.map (𝟙 a.1 ×ₘ f.2)) := (hB' a.1).isIso_map f.2 hf'
  have : IsIso (B.map (f.1 ×ₘ 𝟙 b.2)) := (hB b.2).isIso_map f.1 hf
  rw [Prod.fac f, B.map_comp]
  infer_instance

end FurtherProofs.CatC
