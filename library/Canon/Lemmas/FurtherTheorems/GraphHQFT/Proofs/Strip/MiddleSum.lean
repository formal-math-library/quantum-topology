/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Contract
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Strip.StrandIso

/-!
# Sums over the states of arcs in their middles

The two halves of an arc start in its middle with dual vectors.  The sum over these states does not
depend on the bases: the vectors may be taken for an isomorphic colour.

## Main definitions

* `FurtherTheory.GraphHQFT.midStrand`: the halves of an arc for a vector and a dual vector.
* `FurtherTheory.GraphHQFT.Dress.IsJoined`: the objects on both sides of the arcs agree in their
  middles.

## Main results

* `FurtherTheory.GraphHQFT.Dress.sum_mid_iso`
-/

open CategoryTheory MonoidalCategory TensorCat Function

universe w w' v v'' u u'

noncomputable section

/-- A multilinear function of vectors that depend on other vectors, one each. -/
theorem MultilinearMap.exists_comp {k : Type*} [CommSemiring k] {H K : Type*} {V : H → Type*}
    [∀ h, AddCommMonoid (V h)] [∀ h, Module k (V h)] {U : K → Type*} [∀ r, AddCommMonoid (U r)]
    [∀ r, Module k (U r)] (Θ : MultilinearMap k V k) (l : K → H) (g : (∀ r, U r) → ∀ h, V h)
    (hg : ∀ [DecidableEq K] u r, IsLinearMap k fun v => g (update u r v) (l r))
    (hg' : ∀ [DecidableEq K] u r v h, h ≠ l r → g (update u r v) h = g u h) :
    ∃ Φ : MultilinearMap k U k, ∀ u, Φ u = Θ (g u) := by
  classical
  have key : ∀ [DecidableEq K] u r v,
      g (update u r v) = update (g u) (l r) (g (update u r v) (l r)) :=
    fun u r v => funext fun h => by
      by_cases hh : h = l r
      · subst hh
        rw [update_self]
      · rw [update_of_ne hh, hg' u r v h hh]
  refine ⟨⟨fun u => Θ (g u), fun u r v v' => ?_, fun u r c v => ?_⟩, fun u => rfl⟩
  · rw [key, (hg u r).map_add, Θ.map_update_add, ← key, ← key]
  · rw [key, (hg u r).map_smul, Θ.map_update_smul, ← key]

namespace FurtherTheory.GraphHQFT

section Strand

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] {D : Type u'}
  [Category.{v''} D] [MonoidalCategory D] [RightRigidCategory D] [PivotalCategoryB D] (F : D ⥤ C)
  [F.Monoidal] {V V' : D} {L R : C}

open scoped Classical in
/-- The half of an arc of colour `V` that starts in its middle, between `L` and `R`, and goes to its
end `e`.  It is given by the vector `u` for the end `true` and by the dual vector `v`, turned, for
the other end, which has `R` on its left. -/
def midStrand (u : L ⟶ F.obj V ⊗ R) (v : F.obj V ⊗ R ⟶ L) :
    ∀ (e : Bool) (i j : C), i ⟶ F.obj (signed (e != false) V) ⊗ j
  | true, i, j => if h : i = L ∧ j = R then eqToHom h.1 ≫ u ≫ _ ◁ eqToHom h.2.symm else 0
  | false, i, j => if h : i = R ∧ j = L then
      turnBack F V (_ ◁ eqToHom h.1 ≫ v ≫ eqToHom h.2.symm) else 0

theorem midStrand_true (u : L ⟶ F.obj V ⊗ R) (v : F.obj V ⊗ R ⟶ L) :
    midStrand F u v true L R = u := by
  have h : 𝟙 L ≫ u ≫ F.obj V ◁ 𝟙 R = u := by simp
  exact (dif_pos ⟨rfl, rfl⟩).trans h

theorem midStrand_false (u : L ⟶ F.obj V ⊗ R) (v : F.obj V ⊗ R ⟶ L) :
    midStrand F u v false R L = turnBack F V v := by
  have h : F.obj V ◁ 𝟙 R ≫ v ≫ 𝟙 L = v := by simp
  exact (dif_pos ⟨rfl, rfl⟩).trans (congrArg (turnBack F V) h)

/-- The halves of an arc are natural in its colour. -/
theorem midStrand_comp (φ : V' ≅ V) (u : L ⟶ F.obj V' ⊗ R) (v : F.obj V' ⊗ R ⟶ L) (e : Bool)
    {i j : C} (hi : i = bif e then L else R) (hj : j = bif e then R else L) :
    midStrand F (u ≫ F.map φ.hom ▷ R) (F.map φ.inv ▷ R ≫ v) e i j = midStrand F u v e i j ≫
      F.map (signedIso (𝟭 D) (Y := V) φ (rfl : (e != false) = (e != false))).hom ▷ j := by
  cases e <;> obtain rfl := hi <;> obtain rfl := hj
  · refine (midStrand_false F _ _).trans ((turnBack_comp F φ.inv v).trans ?_)
    rw [← signedIso_id_false φ rfl]
    exact congrArg (· ≫ _) (midStrand_false F _ _).symm
  · refine (midStrand_true F _ _).trans ?_
    exact congrArg (· ≫ _) (midStrand_true F _ _).symm

variable {k : Type w} [Field k] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]

theorem isLinearMap_turnBack (V : D) {i j : C} :
    IsLinearMap k fun y : F.obj V ⊗ i ⟶ j => turnBack F V y where
  map_add y y' := by
    simp only [turnBack, MonoidalPreadditive.whiskerLeft_add, Preadditive.comp_add]
  map_smul c y := by
    simp only [turnBack, MonoidalLinear.whiskerLeft_smul, Linear.comp_smul]

/-- A half of an arc is linear in the vector and in the dual vector. -/
theorem isLinearMap_midStrand (i j : C) :
    (∀ v, IsLinearMap k fun u : L ⟶ F.obj V ⊗ R => midStrand F u v true i j) ∧
      ∀ u, IsLinearMap k fun v : F.obj V ⊗ R ⟶ L => midStrand F u v false i j := by
  constructor
  · intro v
    by_cases h : i = L ∧ j = R
    · obtain ⟨rfl, rfl⟩ := h
      simp only [midStrand_true]
      exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
    · have h₀ : ∀ u, midStrand F u v true i j = 0 := fun u => dif_neg h
      simp only [h₀]
      exact ⟨fun _ _ => (add_zero 0).symm, fun _ _ => (smul_zero _).symm⟩
  · intro u
    by_cases h : i = R ∧ j = L
    · obtain ⟨rfl, rfl⟩ := h
      simp only [midStrand_false]
      exact isLinearMap_turnBack F V
    · have h₀ : ∀ v, midStrand F u v false i j = 0 := fun v => dif_neg h
      simp only [h₀]
      exact ⟨fun _ _ => (add_zero 0).symm, fun _ _ => (smul_zero _).symm⟩

variable [RightRigidCategory C] [PivotalCategoryB C] [IsAdditiveSpherical k C]

theorem midStrand_vec (n : ℕ) (e : Bool) {i j : C} (hi : i = bif e then L else R)
    (hj : j = bif e then R else L) : midStrand F (vec k L (F.obj V ⊗ R) n)
      (covec k L (F.obj V ⊗ R) n) e i j = fromMiddle k F V n i j e := by
  cases e <;> obtain rfl := hi <;> obtain rfl := hj
  exacts [midStrand_false F _ _, midStrand_true F _ _]

end Strand

namespace Dress

variable {W : HQFT.Cobordism.{0} 2} {Γ : RibbonGraph W} {k : Type w} [Field k] {C : Type u}
  [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C] [IsAdditiveSpherical k C]
  {D : Type u'} [Category.{v''} D] [MonoidalCategory D] [RightRigidCategory D] [PivotalCategoryB D]
  {F : D ⥤ C} [F.Monoidal] {ι : Type} {tip : ι → Fin Γ.arcs × Bool} (d : Dress F Γ tip)
  (ρ : Γ.Flank → Bool) (out : ι → Bool) (b : ι → ℕ) {ob : Γ.Leg ⊕ ι → Bool → Bool → Fin 3 → C}
  (s : Γ.Leg ⊕ ι → Bool → Bool → ℕ) (hm : IsMatched fun l => ob (.inl l))

variable (tip ob) in
/-- The objects on both sides of an arc in its middle are `L` and `R`, for both of its halves. -/
structure IsJoined (L R : Fin Γ.arcs → C) : Prop where
  left : ∀ h, ob h false true (bif ρ (endOf tip h, false) then 0 else 2) =
    bif (endOf tip h).2 then L (endOf tip h).1 else R (endOf tip h).1
  right : ∀ h, ob h false false (bif ρ (endOf tip h, true) then 0 else 2) =
    bif (endOf tip h).2 then R (endOf tip h).1 else L (endOf tip h).1

variable {G : Type w'} [Group G] {γ : Grading G C} (hγ : γ.IsGFusion k) {ρ} {L R : Fin Γ.arcs → C}
  (hj : IsJoined tip ρ ob L R) (ht : Bijective (endOf tip))

include hγ hj ht in
/-- **The sum over the states of the arcs** in their middles may be taken for isomorphic colours. -/
theorem sum_mid_iso [Finite ι] {V : Fin Γ.arcs → D} (φ : ∀ r, V r ≅ d.mid r) :
    ∑ᶠ m, d.value out b hm (d.strandVec (k := k) ρ ob s m) =
      ∑ᶠ m : Fin Γ.arcs → ℕ, d.value (k := k) out b hm fun h => halfStrand k
        (fun L R => fromMiddle k F (V (endOf tip h).1) (m (endOf tip h).1) L R (endOf tip h).2 ≫
          F.map (signedIso (𝟭 D) (Y := d.mid _) (φ _) rfl).hom ▷ R)
        (d.pass h) (fun o => ρ (endOf tip h, !o)) (ob h) (s h) := by
  obtain ⟨Θ, hΘ⟩ := d.exists_value (k := k) out b hm
  let g (u : ∀ r, L r ⟶ F.obj (d.mid r) ⊗ R r) (v : ∀ r, F.obj (d.mid r) ⊗ R r ⟶ L r)
      (h : Γ.Leg ⊕ ι) : d.Strand ob h :=
    halfStrand k
      (fun i j => midStrand F (u (endOf tip h).1) (v (endOf tip h).1) (endOf tip h).2 i j)
      (d.pass h) (fun o => ρ (endOf tip h, !o)) (ob h) (s h)
  let l (e : Bool) (r : Fin Γ.arcs) : Γ.Leg ⊕ ι := (Equiv.ofBijective _ ht).symm (r, e)
  have hl : ∀ e r, endOf tip (l e r) = (r, e) := fun e r =>
    (Equiv.ofBijective _ ht).apply_symm_apply (r, e)
  have hl' : ∀ e r h, h ≠ l e r → (endOf tip h).2 = e → (endOf tip h).1 ≠ r := by
    rintro e r h hh rfl rfl
    exact hh ((Equiv.ofBijective _ ht).symm_apply_apply h).symm
  have key := finsum_dual_iso hγ.isNonDegenerate (fun r => whiskerRightIso (F.mapIso (φ r)) (R r))
    (fun u v => Θ (g u v)) (fun v => Θ.exists_comp (l true) (g · v) ?_ ?_)
    fun u => Θ.exists_comp (l false) (g u ·) ?_ ?_
  · refine Eq.trans (finsum_congr fun m => ?_) (key.trans (finsum_congr fun m => ?_))
    · refine (hΘ _).symm.trans (congrArg Θ (funext fun h => ?_))
      exact congrArg (strand _ · _ _) (midStrand_vec F _ _ (hj.left h) (hj.right h)).symm
    · refine (congrArg Θ (funext fun h => ?_)).trans (hΘ _)
      refine congrArg (strand _ · _ _)
        ((midStrand_comp F (φ _) _ _ _ (hj.left h) (hj.right h)).trans ?_)
      exact congrArg (· ≫ _) (midStrand_vec F _ _ (hj.left h) (hj.right h))
  · intro _ u r
    have h₁ : ∀ h, endOf tip h = (r, true) → IsLinearMap k fun v' => g (update u r v') v h := by
      intro h hh
      obtain rfl : (endOf tip h).1 = r := congrArg Prod.fst hh
      simp only [g, update_self]
      refine isLinearMap_halfStrand k (fun i j => ?_) _ _ _ _
      have h₂ : ∀ e, e = true → IsLinearMap k fun u : L (endOf tip h).1 ⟶ _ =>
          midStrand F u (v (endOf tip h).1) e i j := by
        rintro _ rfl
        exact (isLinearMap_midStrand F i j).1 _
      exact h₂ _ (congrArg Prod.snd hh)
    exact h₁ _ (hl true r)
  · intro _ u r v' h hh
    refine congrArg (strand _ · _ _) ?_
    by_cases he : (endOf tip h).2 = true
    · rw [update_of_ne (hl' true r h hh he)]
    · have h₂ : ∀ e, e = false → ∀ (u u' : L (endOf tip h).1 ⟶ _) i j,
          midStrand F u (v (endOf tip h).1) e i j = midStrand F u' (v (endOf tip h).1) e i j := by
        rintro _ rfl _ _ _ _
        rfl
      exact h₂ _ (Bool.eq_false_iff.2 he) _ _ _ _
  · intro _ v r
    have h₁ : ∀ h, endOf tip h = (r, false) → IsLinearMap k fun v' => g u (update v r v') h := by
      intro h hh
      obtain rfl : (endOf tip h).1 = r := congrArg Prod.fst hh
      simp only [g, update_self]
      refine isLinearMap_halfStrand k (fun i j => ?_) _ _ _ _
      have h₂ : ∀ e, e = false → IsLinearMap k fun v : _ ⟶ L (endOf tip h).1 =>
          midStrand F (u (endOf tip h).1) v e i j := by
        rintro _ rfl
        exact (isLinearMap_midStrand F i j).2 _
      exact h₂ _ (congrArg Prod.snd hh)
    exact h₁ _ (hl false r)
  · intro _ v r v' h hh
    refine congrArg (strand _ · _ _) ?_
    by_cases he : (endOf tip h).2 = false
    · rw [update_of_ne (hl' false r h hh he)]
    · have h₂ : ∀ e, e = true → ∀ (v v' : _ ⟶ L (endOf tip h).1) i j,
          midStrand F (u (endOf tip h).1) v e i j = midStrand F (u (endOf tip h).1) v' e i j := by
        rintro _ rfl _ _ _ _
        rfl
      exact h₂ _ (by simpa using he) _ _ _ _

end Dress

end FurtherTheory.GraphHQFT

end
