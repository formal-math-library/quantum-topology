/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.MatrixFactorization.Equivariant.Linear
import Canon.MatrixFactorization.Equivariant.Strict

/-!
# Factorizations on a point

Where no copy of the Borel subgroup acts there are no forms, so maps of factorizations on a point
are linear maps that keep the parity and the weight.

## Main results

* `FurtherTheory.EquivariantTensor.trivialLine`: the trivial line on any space.
* `FurtherTheory.EquivariantTensor.isEmpty_iso_of_sign`, `isEmpty_iso_of_weight`: an odd line, or
  one of another weight, is not isomorphic to an even and invariant one up to homotopy.
-/

noncomputable section

open CategoryTheory MatrixFactorization MatrixFactorization.EquivariantFactorization

namespace FurtherTheory.EquivariantTensor

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)}

theorem totalOp_totalOp_zero {S : BorelSpace G R₀ n ℓ} {m : Finset (Root n ℓ) → S.Point → ℂ}
    (hm : m ∈ S.cochains ℂ) :
    S.totalOp (1 : Representation ℂ _ ℂ) .id 0 (S.totalOp 1 .id 0 m) = S.potentialMul 0 m := by
  have h (m : Finset (Root n ℓ) → S.Point → ℂ) : S.totalOp 1 .id 0 m = S.ce 1 m := by
    rw [BorelSpace.totalOp, BorelSpace.zero_act, add_zero]
  rw [h, h]
  exact (BorelSpace.ceOn_ceOn isRationalRep_trivial hm).trans
    (funext fun _ => funext fun _ => (zero_smul ℂ _).symm)

/-- The trivial line, without differential. -/
def trivialLine (S : BorelSpace G R₀ n ℓ) : MixedFactorization S 0 where
  carrier := ℂ
  rep := 1
  rational v := const_mem_regularMaps v
  sign := .id
  sign_sign _ := rfl
  sign_rep _ _ := rfl
  diff := 0
  homogeneous := BorelSpace.isHomogeneous_zero 1
  filtered := ⟨1, fun k => if k = 0 then ⊤ else ⊥, rfl, rfl,
    antitone_nat_of_succ_le fun _ => bot_le, by simp⟩
  total_total _ := totalOp_totalOp_zero

theorem diff_trivialLine (S : BorelSpace G R₀ n ℓ) : (trivialLine S).diff = 0 :=
  rfl

/-- A point, with no copy of the Borel subgroup. -/
def pointSpace : BorelSpace Unit (⊤ : Subalgebra ℂ (Unit → ℂ)) 1 0 where
  Point := Unit
  action := { smul := fun _ _ => (), one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
  ring := ⊤
  regular_inv _ _ := Algebra.mem_top
  regular_smul a _ := Subalgebra.algebraMap_mem _ (a ())

/-- The weights `μ` and `1`. -/
def weightRep : Representation ℂ (EquivGroup Unit 1 0) (ℂ × ℂ) where
  toFun h := LinearMap.prodMap ((h.2.2.2 : ℂ) • LinearMap.id) LinearMap.id
  map_one' := by ext <;> simp
  map_mul' g h := by ext <;> simp

theorem isRationalRep_weightRep : IsRationalRep (⊤ : Subalgebra ℂ (Unit → ℂ)) weightRep := by
  intro v
  have hμ : (fun h : EquivGroup Unit 1 0 => (h.2.2.2 : ℂ)) ∈
      equivGroupRing (⊤ : Subalgebra ℂ (Unit → ℂ)) 1 0 :=
    Algebra.subset_adjoin (Or.inr (by simp))
  have := add_mem (smul_vec_mem_regularMaps hμ ((v.1, 0) : ℂ × ℂ))
    (const_mem_regularMaps ((0, v.2) : ℂ × ℂ))
  convert this using 1
  funext h
  ext <;> simp [weightRep]

/-- The map that sends the first summand to the second. -/
def shiftMap : ℂ × ℂ →ₗ[ℂ] ℂ × ℂ :=
  LinearMap.prod 0 (LinearMap.fst ℂ ℂ ℂ)

/-- A factorization of zero on the point with a nonzero differential, from the even summand to the
odd one. -/
def pointObject : MixedFactorization pointSpace 0 :=
  ofStrict pointSpace 0 weightRep isRationalRep_weightRep
    (LinearMap.prodMap LinearMap.id (-LinearMap.id)) (fun v => by simp)
    (fun h v => by simp [weightRep]) (fun _ => shiftMap) (fun v => const_mem_regularMaps _)
    (fun z v => by simp [shiftMap]) (fun s z v => by simp [shiftMap, weightRep, strongIncl])
    (fun a => a.copy.elim0) (fun z v => by simp [shiftMap])

theorem diff_pointObject : pointObject.diff ∅ () ((1 : ℂ), (0 : ℂ)) = ((0 : ℂ), (1 : ℂ)) :=
  congrArg (fun f : pointSpace.Point → ℂ × ℂ →ₗ[ℂ] ℂ × ℂ => f () (1, 0))
    (Forms.single_apply_self (∅ : Finset (Root 1 0)) fun _ => shiftMap)

variable {E : pointSpace.Point → ℂ} {A B : MixedFactorization pointSpace E}

/-- If all maps vanish between two factorizations on the point, the first of them nonzero and
without differential, then they are not isomorphic up to homotopy. -/
theorem isEmpty_iso (h0 : A.diff = 0) {v : A.carrier} (hv : v ≠ 0)
    (hf : ∀ (f : A ⟶ B) T z w, f.field T z w = 0) :
    IsEmpty ((Quotient.functor homotopic).obj A ≅ (Quotient.functor homotopic).obj B) := by
  refine ⟨fun r => ?_⟩
  obtain ⟨f, hr⟩ : ∃ f : A ⟶ B, (Quotient.functor homotopic).map f = r.hom :=
    (Quotient.functor homotopic).map_surjective r.hom
  obtain ⟨g, hr'⟩ : ∃ g : B ⟶ A, (Quotient.functor homotopic).map g = r.inv :=
    (Quotient.functor homotopic).map_surjective r.inv
  obtain ⟨k, -, e⟩ := (Quotient.functor_map_eq_iff _ _ _).1
    (((Functor.map_comp _ f g).trans ((congrArg₂ (· ≫ ·) hr hr').trans r.hom_inv_id)).trans
      ((Quotient.functor homotopic).map_id A).symm).symm
  have hfg : (f ≫ g).field = 0 := by
    rw [comp_field, show f.field = 0 from funext fun T => funext fun z => LinearMap.ext (hf f T z)]
    simp [BorelSpace.compField]
  have h1 := congrFun (congrFun (e _ (BorelSpace.const_mem_cochains v)) ∅) ()
  rw [id_field, hfg, sub_zero, BorelSpace.act_idField A.sign_sign, Forms.single_apply_self] at h1
  have hc : ∀ m, pointSpace.ce A.rep m = 0 := fun m => by
    simp [BorelSpace.ce, BorelSpace.ceOn, BorelSpace.bracketForm]
  simp only [total, BorelSpace.totalOp, hc, h0, BorelSpace.zero_act, BorelSpace.act_zero,
    add_zero] at h1
  exact hv h1

/-- An odd factorization without differential is not isomorphic to an even one. -/
theorem isEmpty_iso_of_sign (h0 : A.diff = 0) {v : A.carrier} (hv : v ≠ 0)
    (hA : ∀ w, A.sign w = -w) (hB : ∀ w, B.sign w = w) :
    IsEmpty ((Quotient.functor homotopic).obj A ≅ (Quotient.functor homotopic).obj B) := by
  refine isEmpty_iso h0 hv fun f T z w => ?_
  obtain rfl : T = ∅ := Finset.eq_empty_of_forall_notMem fun a => a.copy.elim0
  have hp := f.homogeneous.parity ∅ z w
  rw [hA, hB, map_neg, Finset.card_empty, Nat.cast_zero, add_zero, zpow_zero, one_smul] at hp
  exact (smul_eq_zero.1 (show (2 : ℂ) • f.field ∅ z w = 0 by
    rw [two_smul]; exact eq_neg_iff_add_eq_zero.1 hp)).resolve_left two_ne_zero

/-- A factorization of degree one without differential is not isomorphic to one of degree zero. -/
theorem isEmpty_iso_of_weight (h0 : A.diff = 0) {v : A.carrier} (hv : v ≠ 0)
    (hA : ∀ h w, A.rep h w = (h.2.2.2 : ℂ) • w) (hB : ∀ h w, B.rep h w = w) :
    IsEmpty ((Quotient.functor homotopic).obj A ≅ (Quotient.functor homotopic).obj B) := by
  refine isEmpty_iso h0 hv fun f T z w => ?_
  obtain rfl : T = ∅ := Finset.eq_empty_of_forall_notMem fun a => a.copy.elim0
  have hp := f.homogeneous.equivariant (1, 1, 1, Units.mk0 2 two_ne_zero) ∅ z w
  rw [hA, hB, map_smul, zpow_zero, monomialWeight, Finset.prod_empty, MonoidHom.one_apply,
    Units.val_one, one_mul, one_smul] at hp
  exact add_eq_left.1 ((two_smul ℂ _).symm.trans hp)

end FurtherTheory.EquivariantTensor

end
