/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Fold.HalfLabels
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Rows.StrandMaps
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Rows.SideSum

/-!
# A triangle of a row that is cut in halves

A strand passes a row of triangles that begins with the halves of a triangle.  The sum over the
labels of the cuts and over the states of the halves is the vector of the strand that passes the
triangle, with a morphism on the side that is cut.

## Main definitions

* `FurtherTheory.GraphHQFT.labelStep`: a triangle with labels.
* `FurtherTheory.GraphHQFT.halfStep`: its halves.

## Main results

* `FurtherTheory.GraphHQFT.sum_bilinear`: sums over both sides of a bilinear map.
* `FurtherTheory.GraphHQFT.exists_cut`: the sum over the cuts.
-/

open CategoryTheory MonoidalCategory TensorCat TensorNetwork DefectTQFT HQFT.StateSum
open FurtherTheorems.GraphHQFT.Region (halfLabel halfWeight)
open FurtherTheorems.GraphHQFT (cutSide)

universe w w' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

section Sum

variable {k : Type w} [CommSemiring k] {M N E : Type*} [AddCommMonoid M] [AddCommMonoid N]
  [AddCommMonoid E] [Module k M] [Module k N] [Module k E] {ι : Type*}

theorem sum_piFinset_bool_prod (S : Bool × Bool → Finset ℕ) (f : (Bool → Bool → ℕ) → E) :
    ∑ r ∈ Fintype.piFinset S, f (fun o b => r (o, b)) =
      ∑ i ∈ S (false, true), ∑ j ∈ S (false, false), ∑ i' ∈ S (true, true), ∑ j' ∈ S (true, false),
        f fun o => bif o then fun b => bif b then i' else j' else fun b => bif b then i else j := by
  simp only [← Finset.sum_product']
  refine Finset.sum_bij' (fun r _ => (r (false, true), r (false, false), r (true, true),
    r (true, false))) (fun p _ a => bif a.1 then (bif a.2 then p.2.2.1 else p.2.2.2) else
      (bif a.2 then p.1 else p.2.1)) (fun r hr => ?_) (fun p hp => ?_) (fun r _ => ?_)
      (fun p _ => rfl) fun r _ => congrArg f ?_
  · simp [Fintype.mem_piFinset.1 hr]
  · simp only [Finset.mem_product] at hp
    rw [Fintype.mem_piFinset]
    rintro ⟨_ | _, _ | _⟩ <;> simp [hp]
  · funext ⟨o, b⟩
    cases o <;> cases b <;> rfl
  · funext o b
    cases o <;> cases b <;> rfl

/-- **The sum over both sides of a bilinear map.** -/
theorem sum_bilinear (Φ : M →ₗ[k] N →ₗ[k] E) (c : k) (w : ι → k) (T : Finset ℕ)
    (Z : Bool → Finset ι) (S : Bool → ι → Bool → Finset ℕ) (h : Bool → ι → ℕ → (Bool → ℕ) → k)
    (x : ι → (Bool → ℕ) → M) (x' : ι → (Bool → ℕ) → N) :
    ∑ z₀ ∈ Z false, ∑ z₁ ∈ Z true, (c * w z₀ * w z₁) • ∑ t ∈ T,
      ∑ r ∈ Fintype.piFinset fun a : Bool × Bool => S a.1 (bif a.1 then z₁ else z₀) a.2,
        (∏ o, h o (bif o then z₁ else z₀) t fun b => r (o, b)) •
          Φ (x z₁ fun b => r (true, b)) (x' z₀ fun b => r (false, b)) =
      c • ∑ t ∈ T, Φ (∑ z ∈ Z true, w z • ∑ i ∈ S true z true, ∑ j ∈ S true z false,
          h true z t (fun b => bif b then i else j) • x z fun b => bif b then i else j)
        (∑ z ∈ Z false, w z • ∑ i ∈ S false z true, ∑ j ∈ S false z false,
          h false z t (fun b => bif b then i else j) • x' z fun b => bif b then i else j) := by
  have h₁ (z₀ z₁ : ι) (t : ℕ) :
      (∑ r ∈ Fintype.piFinset fun a : Bool × Bool => S a.1 (bif a.1 then z₁ else z₀) a.2,
        (∏ o, h o (bif o then z₁ else z₀) t fun b => r (o, b)) •
          Φ (x z₁ fun b => r (true, b)) (x' z₀ fun b => r (false, b))) =
      Φ (∑ i ∈ S true z₁ true, ∑ j ∈ S true z₁ false,
          h true z₁ t (fun b => bif b then i else j) • x z₁ fun b => bif b then i else j)
        (∑ i ∈ S false z₀ true, ∑ j ∈ S false z₀ false,
          h false z₀ t (fun b => bif b then i else j) • x' z₀ fun b => bif b then i else j) := by
    rw [sum_piFinset_bool_prod (fun a => S a.1 (bif a.1 then z₁ else z₀) a.2) fun r =>
      (∏ o, h o (bif o then z₁ else z₀) t (r o)) • Φ (x z₁ (r true)) (x' z₀ (r false))]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Fintype.prod_bool,
      Finset.smul_sum, smul_smul, cond_true, cond_false, mul_comm]
  have h₂ (X : ι → ℕ → M) (X' : ι → ℕ → N) :
      ∑ z₀ ∈ Z false, ∑ z₁ ∈ Z true, (c * w z₀ * w z₁) • ∑ t ∈ T, Φ (X z₁ t) (X' z₀ t) =
        c • ∑ t ∈ T, Φ (∑ z ∈ Z true, w z • X z t) (∑ z ∈ Z false, w z • X' z t) := by
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.smul_sum,
      smul_smul, mul_assoc]
    rw [Finset.sum_congr rfl fun z₀ _ => Finset.sum_comm, Finset.sum_comm]
  simp only [h₁]
  exact h₂ _ _

end Sum

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- A morphism between vectors of both sides, as a bilinear map. -/
theorem exists_between {U A B X Y : C} (f : A ⊗ X ⊗ B ⟶ U ⊗ A ⊗ Y ⊗ B) (L R : C) :
    ∃ Φ : (L ⟶ X) →ₗ[k] (Y ⟶ R) →ₗ[k] (A ⊗ L ⊗ B ⟶ U ⊗ A ⊗ R ⊗ B),
      ∀ x x', Φ x x' = A ◁ x ▷ B ≫ f ≫ U ◁ A ◁ x' ▷ B :=
  ⟨LinearMap.mk₂ k (fun x x' => A ◁ x ▷ B ≫ f ≫ U ◁ A ◁ x' ▷ B) (by simp) (by simp) (by simp)
    (by simp), fun _ _ => rfl⟩

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C] {γ : Grading G C}
  {R : Reps k γ} {U V : C} (y : ∀ L R : C, L ⟶ V ⊗ R) (κ : ∀ A : C, A ⊗ V ⟶ U ⊗ A)

variable (R) in
/-- A triangle with labels on its sides. -/
abbrev labelStep (front : Bool) (L : Bool → Fin 3 → R.Label) (s : Bool → ℕ) : Step C :=
  ⟨front, fun o i => R.obj (L o i), s⟩

variable (R) in
/-- The halves of a triangle. -/
abbrev halfStep (front : Bool) (L : Bool → Fin 3 → R.Label) (u z : Bool → R.Label)
    (r : Bool × Bool → ℕ) (upper : Bool) : Step C :=
  labelStep R front (fun o => halfLabel front (L o) u (z o) upper) fun o => r (o, upper)

variable (hR : IsStandardReps R) (front : Bool) (L : Bool → Fin 3 → R.Label) (s : Bool → ℕ)
  (ts : List (Step C)) (A B : C) {g₀ g₁ : G}

include hR in
/-- **The sum over the cuts of a triangle** on both sides of a strip. -/
theorem exists_cut {P : C → Prop}
    (hκ : ∀ {A A' : C}, P A → P A' → ∀ a : A ⟶ A', a ▷ V ≫ κ A' = κ A ≫ U ◁ a)
    (hL : L false (cutSide front) = L true (cutSide front))
    (hP : front → P (objFrontOf ts (A ⊗ R.obj (L true 0))))
    (hP' : front → ∀ u₀ ∈ R.labelsOfDegree g₀, ∀ u₁ ∈ R.labelsOfDegree g₁,
      P (objFrontOf ts ((A ⊗ R.obj u₁) ⊗ R.obj u₀))) :
    ∃ Θ : (R.obj (L true (cutSide front)) ⟶ R.obj (L true (cutSide front))) →ₗ[k]
        (A ⊗ R.obj (L true 1) ⊗ B ⟶ U ⊗ A ⊗ R.obj (L false 1) ⊗ B),
      Θ (𝟙 _) = rowStrand k y κ (labelStep R front L s :: ts) A _ _ B ∧
      ∀ u₀ ∈ R.labelsOfDegree g₀, ∀ u₁ ∈ R.labelsOfDegree g₁,
        (∑ z₀ ∈ R.labelsOfDegree (bif front then g₀ * (L false 2).1 else (L false 0).1 * g₁),
        ∑ z₁ ∈ R.labelsOfDegree (bif front then g₀ * (L true 2).1 else (L true 0).1 * g₁),
          let u : Bool → R.Label := fun b => bif b then u₁ else u₀
          let z : Bool → R.Label := fun o => bif o then z₁ else z₀
          let L' : Bool → Bool → Fin 3 → R.Label := fun o => halfLabel front (L o) u (z o)
          (R.weight u₀ * R.weight u₁ * R.weight z₀ * R.weight z₁) •
            ∑ t ∈ Finset.range (R.rank u₁ (L true (cutSide front)) u₀),
            ∑ r ∈ Fintype.piFinset fun a : Bool × Bool =>
                Finset.range (R.rank (L' a.1 a.2 0) (L' a.1 a.2 1) (L' a.1 a.2 2)),
              (∏ o, halfWeight R front (o != front) (L o) u (z o) (s o) t
                fun upper => r (o, upper)) •
                rowStrand k y κ (halfStep R front L u z r front ::
                  halfStep R front L u z r (!front) :: ts) A (R.obj (L true 1))
                    (R.obj (L false 1)) B) =
        (R.weight u₀ * R.weight u₁) • ∑ t ∈ Finset.range (R.rank u₁ (L true (cutSide front)) u₀),
          Θ (vec k _ (R.obj u₁ ⊗ R.obj u₀) t ≫ covec k _ _ t) := by
  cases front
  · let f := rowStrand k y κ ts A (R.obj (L true 0)) (R.obj (L false 0)) (R.obj (L true 2) ⊗ B)
    let Θ : (R.obj (L true 2) ⟶ R.obj (L true 2)) →ₗ[k]
        (A ⊗ R.obj (L true 1) ⊗ B ⟶ U ⊗ A ⊗ R.obj (L false 1) ⊗ B) :=
      { toFun := fun g => A ◁ vec k _ (R.obj (L true 0) ⊗ R.obj (L true 2)) (s true) ▷ B ⊗≫ f ⊗≫
          U ◁ A ◁ (R.obj (L false 0) ◁ g ≫ covec k _ _ (s false)) ▷ B
        map_add' := by simp [monoidalComp]
        map_smul' := by simp [monoidalComp] }
    refine ⟨Θ, ?_, fun u₀ hu₀ u₁ hu₁ => ?_⟩
    · change A ◁ vec k _ (R.obj (L true 0) ⊗ R.obj (L true 2)) (s true) ▷ B ⊗≫ f ⊗≫
          U ◁ A ◁ (R.obj (L false 0) ◁ 𝟙 (R.obj (L true 2)) ≫ covec k _ _ (s false)) ▷ B = _
      rw [MonoidalCategory.whiskerLeft_id, Category.id_comp]
      rfl
    · let u : Bool → R.Label := fun b => bif b then u₁ else u₀
      obtain ⟨Φ, hΦ⟩ := exists_between k
        (𝟙 (A ⊗ (R.obj (L true 0) ⊗ R.obj u₁ ⊗ R.obj u₀) ⊗ B) ⊗≫
          rowStrand k y κ ts A (R.obj (L true 0)) (R.obj (L false 0)) (R.obj u₁ ⊗ R.obj u₀ ⊗ B) ⊗≫
            𝟙 (U ⊗ A ⊗ (R.obj (L false 0) ⊗ R.obj u₁ ⊗ R.obj u₀) ⊗ B))
        (R.obj (L true 1)) (R.obj (L false 1))
      have key := sum_bilinear Φ (R.weight u₀ * R.weight u₁) R.weight
        (Finset.range (R.rank u₁ (L true 2) u₀)) (fun o => R.labelsOfDegree ((L o 0).1 * g₁))
        (fun o z b => Finset.range (R.rank (halfLabel false (L o) u z b 0)
          (halfLabel false (L o) u z b 1) (halfLabel false (L o) u z b 2)))
        (fun o z t r => halfWeight R false (o != false) (L o) u z (s o) t r)
        (fun z r => sideVec k false (R.obj (L true 1)) (R.obj z) (R.obj (L true 0)) (R.obj u₁)
          (R.obj u₀) fun b => bif b then r false else r true)
        fun z r => sideCovec k false (R.obj (L false 1)) (R.obj z) (R.obj (L false 0)) (R.obj u₁)
          (R.obj u₀) fun b => bif b then r false else r true
      refine Eq.trans ?_ (key.trans ?_)
      · refine Finset.sum_congr rfl fun z₀ _ => Finset.sum_congr rfl fun z₁ _ => congrArg _
          (Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun r _ => congrArg _ ?_)
        rw [hΦ]
        exact rowStrand_false_false y κ _ _ _ _ ts A _ _ B
      · refine congrArg _ (Finset.sum_congr rfl fun t _ => ?_)
        have h₁ := sideVec_true_eq_sum hR u₀ (L true 2) u₁ (L true 0) (L true 1)
          (by rw [R.mem_labelsOfDegree.1 hu₁]) fun b => bif b then s true else t
        have h₂ := sideCovec_true_eq_sum hR u₀ (L false 2) u₁ (L false 0)
          (L false 1) (by rw [R.mem_labelsOfDegree.1 hu₁]) fun b => bif b then s false else t
        refine (congrArg₂ (fun x x' => Φ x x') h₁.symm h₂.symm).trans ?_
        rw [hΦ, show L false 2 = L true 2 from hL]
        exact rowStrand_back y κ ts A B _ _ _ _ _ _ _ _ _
  · let f := rowStrand k y κ ts (A ⊗ R.obj (L true 0)) (R.obj (L true 2)) (R.obj (L false 2)) B
    let Θ : (R.obj (L true 0) ⟶ R.obj (L true 0)) →ₗ[k]
        (A ⊗ R.obj (L true 1) ⊗ B ⟶ U ⊗ A ⊗ R.obj (L false 1) ⊗ B) :=
      { toFun := fun g => A ◁ vec k _ (R.obj (L true 0) ⊗ R.obj (L true 2)) (s true) ▷ B ⊗≫ f ⊗≫
          U ◁ A ◁ (g ▷ R.obj (L false 2) ≫ covec k _ _ (s false)) ▷ B
        map_add' := by simp [monoidalComp]
        map_smul' := by simp [monoidalComp] }
    refine ⟨Θ, ?_, fun u₀ hu₀ u₁ hu₁ => ?_⟩
    · change A ◁ vec k _ (R.obj (L true 0) ⊗ R.obj (L true 2)) (s true) ▷ B ⊗≫ f ⊗≫
          U ◁ A ◁ (𝟙 (R.obj (L true 0)) ▷ R.obj (L false 2) ≫ covec k _ _ (s false)) ▷ B = _
      rw [id_whiskerRight, Category.id_comp]
      rfl
    · let u : Bool → R.Label := fun b => bif b then u₁ else u₀
      obtain ⟨Φ, hΦ⟩ := exists_between k
        (𝟙 (A ⊗ (R.obj u₁ ⊗ R.obj u₀ ⊗ R.obj (L true 2)) ⊗ B) ⊗≫
          rowStrand k y κ ts ((A ⊗ R.obj u₁) ⊗ R.obj u₀) (R.obj (L true 2)) (R.obj (L false 2)) B ⊗≫
            𝟙 (U ⊗ A ⊗ (R.obj u₁ ⊗ R.obj u₀ ⊗ R.obj (L false 2)) ⊗ B))
        (R.obj (L true 1)) (R.obj (L false 1))
      have key := sum_bilinear Φ (R.weight u₀ * R.weight u₁) R.weight
        (Finset.range (R.rank u₁ (L true 0) u₀)) (fun o => R.labelsOfDegree (g₀ * (L o 2).1))
        (fun o z b => Finset.range (R.rank (halfLabel true (L o) u z b 0)
          (halfLabel true (L o) u z b 1) (halfLabel true (L o) u z b 2)))
        (fun o z t r => halfWeight R true (o != true) (L o) u z (s o) t r)
        (fun z r => sideVec k true (R.obj (L true 1)) (R.obj z) (R.obj u₁) (R.obj u₀)
          (R.obj (L true 2)) fun b => bif b then r true else r false)
        fun z r => sideCovec k true (R.obj (L false 1)) (R.obj z) (R.obj u₁) (R.obj u₀)
          (R.obj (L false 2)) fun b => bif b then r true else r false
      refine Eq.trans ?_ (key.trans ?_)
      · refine Finset.sum_congr rfl fun z₀ _ => Finset.sum_congr rfl fun z₁ _ => congrArg _
          (Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun r _ => congrArg _ ?_)
        rw [hΦ]
        exact rowStrand_true_true y κ _ _ _ _ ts A _ _ B
      · refine congrArg _ (Finset.sum_congr rfl fun t _ => ?_)
        have h₁ := sideVec_false_eq_sum hR (L true 2) u₀ u₁ (L true 0) (L true 1)
          (fun b => bif b then s true else t) (by rw [R.mem_labelsOfDegree.1 hu₀])
        have h₂ := sideCovec_false_eq_sum hR (L false 2) u₀ u₁ (L false 0) (L false 1)
          (fun b => bif b then s false else t) (by rw [R.mem_labelsOfDegree.1 hu₀])
        refine (congrArg₂ (fun x x' => Φ x x') h₁.symm h₂.symm).trans ?_
        rw [hΦ, show L false 0 = L true 0 from hL]
        exact rowStrand_front y κ ts A B _ _ _ _ _ _ _ _ _ hκ (hP rfl) (hP' rfl u₀ hu₀ u₁ hu₁)

end FurtherTheory.GraphHQFT

end
