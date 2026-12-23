/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.PushPull.Verlinde.RowOrthogonality

/-!
# The basis of the classes of the Verlinde ring

Let `C` be the Cartan datum of a simple Lie algebra and `k` a level.  The Verlinde ring is the
group of the integral combinations of the classes of the weights of level `k`, and it is closed
under complex conjugation.

* `Verlinde.mem_ring_iff_exists_sum`: the classes span the ring.
* `Verlinde.conjClass_mem_ring`: the conjugate of a class is in the ring.
-/

noncomputable section

namespace Verlinde

open QuantumGroup QuantumGroup.CartanDatum AlcoveComplex

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : ℕ}

/-- A function of the weights of level `k` as a function of the families with one member. -/
def familyFunction (C : CartanDatum I) (k : ℕ) :
    (CommFrobAlgCat.ofTraces fun σ : {σ // σ ∈ levelWeights C k} => (projectorTrace C k σ : ℂ)) →+*
      ((∀ _ : Unit, {σ // σ ∈ levelWeights C k}) → ℂ) where
  toFun f σ := f (σ ())
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The Verlinde ring of one factor is the ring of the families with one member. -/
theorem mem_ring_iff_mem_productRing
    (g : CommFrobAlgCat.ofTraces
      fun σ : {σ // σ ∈ levelWeights C k} => (projectorTrace C k σ : ℂ)) :
    g ∈ ring C k ↔ familyFunction C k g ∈ productRing (fun _ : Unit => C) fun _ => k := by
  have hinj : Function.Injective (familyFunction C k) := fun f g h =>
    funext fun σ => congrFun h fun _ => σ
  have hmap : (ring C k).map (familyFunction C k) =
      productRing (fun _ : Unit => C) fun _ => k := by
    rw [ring, RingHom.map_closure, productRing]
    refine congrArg Subring.closure (Set.ext fun f => ?_)
    constructor
    · rintro ⟨-, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨fun _ => x, fun _ => hx, funext fun σ => Fintype.prod_unique _⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨_, ⟨x (), hx (), rfl⟩, funext fun σ => (Fintype.prod_unique
        fun j : Unit => simpleClass C k (x j) (σ j)).symm⟩
  rw [← hmap]
  exact ⟨fun h => ⟨g, h, rfl⟩, fun ⟨g', h, he⟩ => hinj he ▸ h⟩

variable (C k) in
/-- The complex conjugate of the class of a weight. -/
def conjClass (y : I → ℤ) : CommFrobAlgCat.ofTraces
    fun σ : {σ // σ ∈ levelWeights C k} => (projectorTrace C k σ : ℂ) :=
  fun σ => (starRingEnd ℂ) (simpleClass C k y σ)

variable (hC : C.IsSimple)

include hC

/-- **The classes of the weights of level `k` span the Verlinde ring.** -/
theorem mem_ring_iff_exists_sum
    (g : CommFrobAlgCat.ofTraces
      fun σ : {σ // σ ∈ levelWeights C k} => (projectorTrace C k σ : ℂ)) :
    g ∈ ring C k ↔ ∃ c : {σ // σ ∈ levelWeights C k} → ℤ,
      ∑ x, c x • simpleClass C k x = g := by
  have hC' : ∀ _ : Unit, C.IsSimple := fun _ => hC
  rw [← Submodule.mem_span_range_iff_exists_fun]
  constructor
  · intro hg
    rw [mem_ring_iff_mem_productRing, ← mem_range_valueMap_iff hC'] at hg
    obtain ⟨f, hf⟩ := hg
    let L : ((Unit → {σ // σ ∈ levelWeights C k}) → ℂ) →ₗ[ℤ] CommFrobAlgCat.ofTraces
        fun σ : {σ // σ ∈ levelWeights C k} => (projectorTrace C k σ : ℂ) :=
      { toFun := fun u σ => u fun _ => σ
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hg : g = L (valueMap (fun _ : Unit => C) (fun _ => k) f) := by
      rw [hf]
      rfl
    obtain ⟨a, ha, r, hr, rfl⟩ := Submodule.mem_sup.mp
      ((isCompl_alcove_relations hC' (ℓ := shiftedLevelInt (fun _ : Unit => C) fun _ => k)
        (fun j => Int.natCast_pos.mpr (shiftedLevel_pos j))).sup_eq_top.ge
          (Submodule.mem_top (x := f)))
    rw [hg, map_add, relations_le_ker_valueMap hC' hr, add_zero, ← Finsupp.sum_single a,
      map_finsuppSum, map_finsuppSum]
    refine sum_mem fun y hy => ?_
    simp only
    rw [← Finsupp.smul_single_one, map_smul, map_smul]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨y () - C.rho, ?_⟩, ?_⟩)
    · refine (mem_levelWeights_iff_forall_wallValue_pos (k := fun _ => k) hC' () _).mpr
        fun i => ?_
      rw [sub_add_cancel]
      exact forall_wallValue_pos_of_supported ha (Finsupp.mem_support_iff.mp hy) () i
    · have h : valueMap (fun _ : Unit => C) (fun _ => k) (Finsupp.single y 1) =
          productClass (fun _ : Unit => C) (fun _ => k) fun _ => y () - C.rho := by
        rw [← valueMap_single_add_rho hC']
        refine congrArg (fun z => valueMap _ _ (Finsupp.single z 1)) (funext fun j => ?_)
        exact (sub_add_cancel _ _).symm
      rw [h]
      exact funext fun σ => (Fintype.prod_unique
        fun j : Unit => simpleClass C k (y () - C.rho) σ).symm
  · intro hg
    refine Submodule.span_induction (fun f hf => ?_) (zero_mem _) (fun _ _ _ _ => add_mem)
      (fun c _ _ h => zsmul_mem h c) hg
    obtain ⟨x, rfl⟩ := hf
    exact Subring.subset_closure ⟨x, x.2, rfl⟩

/-- The conjugate of an alternant is the alternant of the opposite weight. -/
theorem conj_alternant (ℓ : ℕ) (x y : I → ℤ) :
    (starRingEnd ℂ) (alternant C ℓ x y) = alternant C ℓ (-x) y := by
  have := hC.1.finite_weylGroup
  let _ : Fintype C.weylGroup := Fintype.ofFinite _
  rw [alternant, alternant, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, map_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [map_mul, map_intCast, conj_character, map_neg]

/-- The conjugate of the class of a weight is in the Verlinde ring. -/
theorem conjClass_mem_ring (y : I → ℤ) : conjClass C k y ∈ ring C k := by
  have hC' : ∀ _ : Unit, C.IsSimple := fun _ => hC
  rw [mem_ring_iff_mem_productRing, ← mem_range_valueMap_iff hC']
  refine ⟨Finsupp.single (fun _ => -(y + C.rho))
    ((-1) ^ hC.1.finite_positiveRoots.toFinset.card), funext fun σ => ?_⟩
  have h0 : 0 < k + C.dualCoxeterNumber := Nat.add_pos_right k (Nat.succ_pos _)
  have hne := productAlternant_rho_ne_zero hC' (k := fun _ => k) σ
  have h1 := congrArg (starRingEnd ℂ) (simpleClass_mul_alternant hC y (σ ()))
  rw [map_mul, conj_alternant_rho hC h0, conj_alternant hC] at h1
  have h2 : ((-1 : ℂ) ^ hC.1.finite_positiveRoots.toFinset.card) *
      (-1) ^ hC.1.finite_positiveRoots.toFinset.card = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  rw [valueMap, Finsupp.linearCombination_single, Pi.smul_apply, zsmul_eq_mul, ← mul_div_assoc,
    div_eq_iff hne, productAlternant, productAlternant, Fintype.prod_unique, Fintype.prod_unique]
  push_cast
  refine (congrArg (_ * ·) h1.symm).trans ?_
  change _ = (starRingEnd ℂ) (simpleClass C k y (σ ())) *
    alternant C (k + C.dualCoxeterNumber) C.rho ((σ ()).1 + C.rho)
  linear_combination (starRingEnd ℂ) (simpleClass C k y (σ ())) *
    alternant C (k + C.dualCoxeterNumber) C.rho ((σ ()).1 + C.rho) * h2

end Verlinde
