/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.CouponWeight
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Dress
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.StandardBasis

/-!
# The weight of a graph as a contraction

The weight of a dressed graph is a sum over states of the arcs in their middles and at their ends.
The sum over the states at the ends is a contraction: it puts the vectors of the strands into the
weights of the coupons.

## Main definitions

* `FurtherTheory.GraphHQFT.Dress.strandVec`: the vectors of the strands.
* `FurtherTheory.GraphHQFT.Dress.value`: the product of the weights of the coupons and ends.

## Main results

* `FurtherTheory.GraphHQFT.Dress.openWeight_eq`
-/

open CategoryTheory MonoidalCategory TensorCat Function

universe w w' v v'' u u'

noncomputable section

section Multilinear

variable {k : Type*} [CommSemiring k] {H K : Type*} {V : H → Type*} [∀ h, AddCommMonoid (V h)]
  [∀ h, Module k (V h)]

/-- **Products of functions of different variables** are multilinear if each function is linear in
each of its variables. -/
theorem exists_multilinearMap_prod [Fintype K] (π : H → K) (f : K → (∀ h, V h) → k)
    (hf : ∀ κ y y', (∀ h, π h = κ → y h = y' h) → f κ y = f κ y')
    (hl : ∀ [DecidableEq H] y h, IsLinearMap k fun v => f (π h) (update y h v)) :
    ∃ Θ : MultilinearMap k V k, ∀ y, Θ y = ∏ κ, f κ y := by
  classical
  have key : ∀ [DecidableEq H] (y : ∀ h, V h) (h : H) (v : V h), ∏ κ, f κ (update y h v) =
      f (π h) (update y h v) * ∏ κ ∈ Finset.univ.erase (π h), f κ y := by
    intro _ y h v
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (π h))]
    refine congrArg _ (Finset.prod_congr rfl fun κ hκ => hf _ _ _ fun h' hh' => ?_)
    rw [update_of_ne]
    rintro rfl
    exact Finset.ne_of_mem_erase hκ hh'.symm
  refine ⟨⟨fun y => ∏ κ, f κ y, fun y h v v' => ?_, fun y h c v => ?_⟩, fun y => rfl⟩
  · rw [key, key, key, (hl y h).map_add, add_mul]
  · rw [key, key, (hl y h).map_smul, smul_eq_mul, smul_eq_mul, mul_assoc]

/-- A function that is linear in each variable, of linear functions of some variables. -/
theorem isLinearMap_update {I : Type*} {A : I → Type*} [∀ i, AddCommMonoid (A i)]
    [∀ i, Module k (A i)] [DecidableEq H] [DecidableEq I] {Φ : (∀ i, A i) → k}
    (hΦ : ∀ x i, IsLinearMap k fun v => Φ (update x i v)) {l : I → H} (hl : Injective l)
    {g : ∀ i, V (l i) → A i} (hg : ∀ i, IsLinearMap k (g i)) (y : ∀ h, V h) (i : I) :
    IsLinearMap k fun v => Φ fun j => g j (update y (l i) v (l j)) := by
  have h : ∀ v, (fun j => g j (update y (l i) v (l j))) =
      update (fun j => g j (y (l j))) i (g i v) := fun v => funext fun j => by
      rw [← apply_update, ← update_comp_eq_of_injective' y hl]
  simp only [h]
  exact ⟨fun v v' => by rw [(hg i).map_add, (hΦ _ i).map_add],
    fun c v => by rw [(hg i).map_smul, (hΦ _ i).map_smul]⟩

end Multilinear

namespace FurtherTheory.GraphHQFT

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] [IsAdditiveSpherical k C] {D : Type u'} [Category.{v''} D]
  [MonoidalCategory D] [RightRigidCategory D] [PivotalCategoryB D] {F : D ⥤ C} [F.Monoidal]

omit [RightRigidCategory C] [PivotalCategoryB C] [IsAdditiveSpherical k C] in
theorem isLinearMap_asOutput (U : D) (e : Bool) (i j : C) :
    IsLinearMap k fun x : i ⟶ F.obj (signed (e != false) U) ⊗ j => asOutput F U e x where
  map_add x y := by
    simp only [asOutput, MonoidalPreadditive.whiskerLeft_add, Preadditive.add_comp]
  map_smul c x := by
    simp only [asOutput, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp]

theorem vec_eqToHom {X X' Y : C} (h : X' = X) (n : ℕ) : vec k X' Y n = eqToHom h ≫ vec k X Y n := by
  subst h
  exact (Category.id_comp _).symm

theorem asOutput_vec (U : D) (e : Bool) {X Y Y' : C} (h : Y = Y') (n : ℕ) :
    asOutput F U e (vec k X (F.obj _ ⊗ Y') n) =
      asOutput F U e (vec k X (F.obj _ ⊗ Y) n) ≫ eqToHom h := by
  subst h
  exact (Category.comp_id _).symm

variable {W : HQFT.Cobordism.{0} 2} {Γ : RibbonGraph W}

/-- The objects next to the strands at a coupon agree along its bases. -/
structure IsMatched (ob : Γ.Leg → Bool → Bool → Fin 3 → C) : Prop where
  bottom : ∀ c (i : Fin (Γ.legs c false).length),
    besideCoupon ob c false i.castSucc = ob ⟨c, false, i⟩ true true 1
  top : ∀ c (i : Fin (Γ.legs c true).length),
    besideCoupon ob c true i.castSucc = ob ⟨c, true, i⟩ true false 1

namespace Dress

variable {ι : Type} {tip : ι → Fin Γ.arcs × Bool} (d : Dress F Γ tip) (ρ : Γ.Flank → Bool)
  (out : ι → Bool) (b : ι → ℕ) (ob : Γ.Leg ⊕ ι → Bool → Bool → Fin 3 → C)
  (s : Γ.Leg ⊕ ι → Bool → Bool → ℕ)

/-- The vectors of the strand at an end of an arc. -/
abbrev Strand (h : Γ.Leg ⊕ ι) : Type _ :=
  ob h true true 1 ⟶ F.obj (signed ((endOf tip h).2 != false) (d.near h)) ⊗ ob h true false 1

/-- **The vectors of the strands** at the ends of the arcs, for states of the arcs in their
middles. -/
def strandVec (m : Fin Γ.arcs → ℕ) (h : Γ.Leg ⊕ ι) : d.Strand ob h :=
  halfStrand k (fun L R => fromMiddle k F (d.mid (endOf tip h).1) (m (endOf tip h).1) L R
    (endOf tip h).2) (d.pass h) (fun o => ρ (endOf tip h, !o)) (ob h) (s h)

variable {ob}

/-- The value of a vector of the strand at an end on the boundary. -/
def endValue (a : ι) (y : d.Strand ob (.inr a)) : k :=
  if out a then StateSum.sphericalTrace k _ (y ≫ covec k _ _ (b a))
  else StateSum.sphericalTrace k _ (vec k _ _ (b a) ≫ asOutput F (d.near (.inr a)) (tip a).2 y)

variable (hm : IsMatched fun l => ob (.inl l))

/-- A vector of a strand as an input of a coupon. -/
def input (c : Fin Γ.coupons) (i : Fin (Γ.legs c false).length)
    (x : d.Strand ob (.inl ⟨c, false, i⟩)) :
      besideCoupon (fun l => ob (.inl l)) c false i.castSucc ⟶
        F.obj (signed (((Γ.legs c false).get i).2 != false) (d.near (.inl ⟨c, false, i⟩))) ⊗
          besideCoupon (fun l => ob (.inl l)) c false i.succ :=
  eqToHom (hm.bottom c i) ≫ x

/-- A vector of a strand as an output of a coupon. -/
def output (c : Fin Γ.coupons) (i : Fin (Γ.legs c true).length)
    (x : d.Strand ob (.inl ⟨c, true, i⟩)) :
      F.obj (signed (((Γ.legs c true).get i).2 != true) (d.near (.inl ⟨c, true, i⟩))) ⊗
        besideCoupon (fun l => ob (.inl l)) c true i.succ ⟶
          besideCoupon (fun l => ob (.inl l)) c true i.castSucc :=
  asOutput F _ _ x ≫ eqToHom (hm.top c i).symm

/-- **The value of vectors of the strands**: the product of the weights of the coupons and of the
values at the ends on the boundary. -/
def value (y : ∀ h, d.Strand ob h) : k :=
  (∏ c, couponWeight k F (d.hom c) _ _ (fun i => d.input hm c i (y (.inl ⟨c, false, i⟩)))
    fun i => d.output hm c i (y (.inl ⟨c, true, i⟩))) * ∏ᶠ a, d.endValue out b a (y (.inr a))

omit [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C]
  [IsAdditiveSpherical k C] [PivotalCategoryB D] [F.Monoidal] in
theorem isLinearMap_input (c i) : IsLinearMap k (d.input hm c i) :=
  ⟨fun _ _ => Preadditive.comp_add _ _ _ _ _ _, fun _ _ => Linear.comp_smul _ _ _ _ _ _⟩

omit [RightRigidCategory C] [PivotalCategoryB C] [IsAdditiveSpherical k C] in
theorem isLinearMap_output (c i) : IsLinearMap k (d.output hm c i) := by
  have h := isLinearMap_asOutput (k := k) (F := F) (d.near (.inl ⟨c, true, i⟩))
    ((Γ.legs c true).get i).2 (ob (.inl ⟨c, true, i⟩) true true 1)
    (ob (.inl ⟨c, true, i⟩) true false 1)
  refine ⟨fun x y => ?_, fun a x => ?_⟩
  · exact (congrArg (· ≫ _) (h.map_add x y)).trans (Preadditive.add_comp _ _ _ _ _ _)
  · exact (congrArg (· ≫ _) (h.map_smul a x)).trans (Linear.smul_comp _ _ _ _ _ _)

theorem isLinearMap_endValue (a : ι) :
    IsLinearMap k (d.endValue (k := k) (ob := ob) out b a) := by
  have h := isLinearMap_asOutput (k := k) (F := F) (d.near (.inr a)) (tip a).2
    (ob (.inr a) true true 1) (ob (.inr a) true false 1)
  unfold endValue
  split_ifs
  · exact ⟨fun x y => by rw [Preadditive.add_comp, map_add],
      fun c x => by rw [Linear.smul_comp, map_smul]⟩
  · refine ⟨fun x y => ?_, fun c x => ?_⟩
    · refine (congrArg (fun z => StateSum.sphericalTrace k _ (_ ≫ z)) (h.map_add x y)).trans ?_
      rw [Preadditive.comp_add, map_add]
    · refine (congrArg (fun z => StateSum.sphericalTrace k _ (_ ≫ z)) (h.map_smul c x)).trans ?_
      rw [Linear.comp_smul, map_smul]

/-- The values of vectors of the strands are multilinear. -/
theorem exists_value [Finite ι] :
    ∃ Θ : MultilinearMap k (d.Strand ob) k, ∀ y, Θ y = d.value out b hm y := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨Θ, hΘ⟩ := exists_multilinearMap_prod (k := k) (V := d.Strand ob)
    (K := Fin Γ.coupons ⊕ ι) (Sum.map (·.1) id)
    (Sum.elim (fun c y => couponWeight k F (d.hom c) _ _
      (fun i => d.input hm c i (y (.inl ⟨c, false, i⟩)))
      fun i => d.output hm c i (y (.inl ⟨c, true, i⟩)))
      fun a y => d.endValue out b a (y (.inr a))) (by
        rintro (c | a) y y' h
        · have h₁ : ∀ top i, y (.inl ⟨c, top, i⟩) = y' (.inl ⟨c, top, i⟩) := fun top i => h _ rfl
          simp only [Sum.elim_inl, h₁]
        · exact congrArg (d.endValue out b a) (h _ rfl)) (by
        intro _ y h
        rcases h with ⟨c, top, i⟩ | a
        · have hi : Injective fun i => (Sum.inl ⟨c, top, i⟩ : Γ.Leg ⊕ ι) := fun i j h => by
            simpa using h
          have h₂ : ∀ v i', update y (.inl ⟨c, top, i⟩) v (.inl ⟨c, !top, i'⟩) =
              y (.inl ⟨c, !top, i'⟩) := fun v i' => update_of_ne (by simp) _ _
          cases top
          · refine (congrArg (IsLinearMap k) (funext fun v => ?_)).mpr (isLinearMap_update
              (Φ := fun x => couponWeight k F (d.hom c) _ _ x fun i =>
                d.output hm c i (y (.inl ⟨c, true, i⟩)))
              (fun _ => isLinearMap_couponWeight_left F (d.hom c) _ _ _ _) hi
              (d.isLinearMap_input hm c) y i)
            exact congrArg (couponWeight k F (d.hom c) _ _ _)
              (funext fun i' => congrArg _ (h₂ v i'))
          · refine (congrArg (IsLinearMap k) (funext fun v => ?_)).mpr (isLinearMap_update
              (Φ := couponWeight k F (d.hom c) _ _ fun i => d.input hm c i (y (.inl ⟨c, false, i⟩)))
              (fun _ => isLinearMap_couponWeight_right F (d.hom c) _ _ _ _) hi
              (d.isLinearMap_output hm c) y i)
            exact congrArg (couponWeight k F (d.hom c) _ _ · _)
              (funext fun i' => congrArg _ (h₂ v i'))
        · have h := d.isLinearMap_endValue (k := k) (ob := ob) out b a
          simp only [Sum.elim_inr, Sum.map_inr, id, update_self]
          exact h)
  refine ⟨Θ, fun y => (hΘ y).trans ?_⟩
  rw [Fintype.prod_sum_type, value, finprod_eq_prod_of_fintype]
  rfl

variable {G : Type w'} [Group G] {γ : Grading G C} (hγ : γ.IsGFusion k)

include hγ in
/-- **The weight of a dressed graph** is the sum of the values of the vectors of its strands. -/
theorem openWeight_eq [Finite ι] :
    d.openWeight (k := k) ρ out b ob s =
      ∑ᶠ m, d.value out b hm (d.strandVec (k := k) ρ ob s m) := by
  have := Fintype.ofFinite ι
  refine finsum_congr fun m => ?_
  obtain ⟨Θ, hΘ⟩ := d.exists_value out b hm (k := k)
  rw [← hΘ, ← finsum_contract hγ.isNonDegenerate]
  refine finsum_congr fun n => ?_
  rw [mul_assoc]
  by_cases hn : ∀ h, n h < Module.finrank k (d.Strand ob h)
  · refine congrArg _ ((congrArg₂ (· * ·) (Finset.prod_congr rfl fun c _ => ?_)
      (finprod_congr fun a => ?_)).trans (hΘ _).symm)
    · exact congrArg₂ (couponWeight k F (d.hom c) _ _)
        (funext fun i => vec_eqToHom (hm.bottom c i) _)
        (funext fun i => asOutput_vec _ _ (hm.top c i).symm _)
    · refine ite_congr rfl (fun _ => ?_) fun _ => rfl
      have hn := hn (.inr a)
      by_cases hb : b a < Module.finrank k (d.Strand ob (.inr a))
      · exact (if_congr eq_comm rfl rfl).trans
          (sphericalTrace_vec_covec hγ.isNonDegenerate _ _ hn hb).symm
      · rw [if_neg (ne_of_lt (hn.trans_le (not_lt.1 hb))).symm, covec_eq_zero (not_lt.1 hb),
          Limits.comp_zero, map_zero]
  · push Not at hn
    obtain ⟨h, hn⟩ := hn
    have h₀ : ∏ᶠ h, StateSum.sphericalTrace k _
        (d.strandVec (k := k) ρ ob s m h ≫ covec k _ _ (n h)) = 0 := by
      rw [finprod_eq_prod_of_fintype]
      exact Finset.prod_eq_zero (Finset.mem_univ h)
        (by rw [covec_eq_zero hn, Limits.comp_zero, map_zero])
    exact (congrArg (· * _) h₀).trans ((zero_mul _).trans
      ((congrArg (· * _) h₀).trans (zero_mul _)).symm)

end Dress

end FurtherTheory.GraphHQFT

end
