/-
The two forms of the standard classical r-matrix of a semisimple Lie algebra.
-/
import Canon.Lemmas.FurtherTheory.DualPoissonGroup.FiniteType
import Canon.Lemmas.FurtherTheory.DualPoissonGroup.TypeA
import Canon.Lemmas.FurtherTheory.StandardRMatrix.YangBaxter
import Canon.Lemmas.Lie.CasimirSymm
import Canon.Lemmas.Lie.StandardRMatrix
import Canon.Lemmas.QuantumGroup.CartanExamples

/-!
# The standard r-matrices of an invariant form and of a Cartan datum

Let `C` be a Cartan datum of finite type, `H` the subalgebra spanned by the `H i` and `α` the simple
roots.  A tensor is a standard r-matrix of the Lie algebra of `C`
(`CartanMatrix.IsStandardRMatrix`) exactly when it is the standard r-matrix of some nondegenerate
invariant symmetric form for `H` and `α` (`LieSubalgebra.IsStandardRMatrix`).

* `FurtherTheory.DualPoissonLink.nilradical_eq`: the nilradicals are the spans of the positive and
  of the negative root vectors.
* `FurtherTheory.DualPoissonLink.isStandardRMatrix_iff`: the two notions agree.
* `FurtherTheory.DualPoissonLink.exists_cartan_typeA`: `H` and `α` exist in type `A_n`.
-/

noncomputable section

open TensorProduct CartanMatrix CartanMatrix.DualPoissonUnique QuantumGroup

namespace FurtherTheory.DualPoissonLink

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I}
  {H : LieSubalgebra ℂ (Matrix.ToLieAlgebra ℂ C.cartan)} {α : I → Module.Dual ℂ H}
  {κ : LinearMap.BilinForm ℂ (Matrix.ToLieAlgebra ℂ C.cartan)}

omit [Fintype I] in
/-- The simple root vectors have the simple roots as weights. -/
theorem lie_generators (hH : H.toSubmodule = cartanSpan C.cartan)
    (hα : ∀ i j (h : H), (h : Matrix.ToLieAlgebra ℂ C.cartan) = serreH C.cartan j →
      α i h = C.cartan j i) (i : I) (h : H) :
    ⁅(h : Matrix.ToLieAlgebra ℂ C.cartan), serreE C.cartan i⁆ = α i h • serreE C.cartan i ∧
      ⁅(h : Matrix.ToLieAlgebra ℂ C.cartan), serreF C.cartan i⁆ =
        -(α i h • serreF C.cartan i) := by
  have hmem : ∀ {x}, x ∈ cartanSpan C.cartan → x ∈ H := fun hx => by
    rw [← hH] at hx
    exact hx
  suffices key : ∀ x ∈ cartanSpan C.cartan, ∀ h : H, (h : Matrix.ToLieAlgebra ℂ C.cartan) = x →
      ⁅x, serreE C.cartan i⁆ = α i h • serreE C.cartan i ∧
        ⁅x, serreF C.cartan i⁆ = -(α i h • serreF C.cartan i) from
    key _ (hH ▸ h.2) h rfl
  intro x hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨j, rfl⟩ := hy
    intro h hh
    rw [hα i j h hh, serre_lie_H_E, serre_lie_H_F, Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul]
    exact ⟨rfl, rfl⟩
  | zero =>
    intro h hh
    obtain rfl : h = 0 := Subtype.ext hh
    simp
  | add u v hu hv ihu ihv =>
    intro h hh
    obtain rfl : h = ⟨u, hmem hu⟩ + ⟨v, hmem hv⟩ := Subtype.ext hh
    have hu' := ihu ⟨u, hmem hu⟩ rfl
    have hv' := ihv ⟨v, hmem hv⟩ rfl
    rw [map_add, add_lie, add_lie, add_smul, add_smul, hu'.1, hv'.1, hu'.2, hv'.2, neg_add]
    exact ⟨rfl, rfl⟩
  | smul c u hu ihu =>
    intro h hh
    obtain rfl : h = c • ⟨u, hmem hu⟩ := Subtype.ext hh
    have hu' := ihu ⟨u, hmem hu⟩ rfl
    rw [map_smul, smul_lie, smul_lie, hu'.1, hu'.2, smul_neg, smul_eq_mul, mul_smul, mul_smul]
    exact ⟨rfl, rfl⟩

/-- A sum of parts grows with the set of heights. -/
theorem heightSum_mono {S T : Set ℤ} (h : S ⊆ T) : heightSum C S ≤ heightSum C T :=
  iSup_le fun k => le_iSup (fun k : T => heightPart C k.1) ⟨k.1, h k.2⟩

/-- Sums of parts with different heights meet in zero, when there is a nondegenerate invariant
form. -/
theorem eq_zero_of_mem_heightSum (hC : C.IsFiniteType) (hκ : κ.Nondegenerate)
    (hinv : κ.lieInvariant (Matrix.ToLieAlgebra ℂ C.cartan)) {S T : Set ℤ} (hST : Disjoint S T)
    {z : Matrix.ToLieAlgebra ℂ C.cartan} (hS : z ∈ heightSum C S) (hT : z ∈ heightSum C T) :
    z = 0 := by
  have hi : ∀ x y z, κ ⁅x, y⁆ z = κ x ⁅y, z⁆ := fun x y z => by
    rw [← lie_skew, map_neg, LinearMap.neg_apply, hinv, neg_neg]
  refine hκ.1 z fun w => ?_
  have hw : w ∈ heightSum C Set.univ := by rw [heightSum_univ]; trivial
  induction hw using Submodule.iSup_induction' with
  | mem k w hw =>
    have hw' : w ∈ heightSum C {k.1} := Submodule.mem_iSup_of_mem ⟨k.1, rfl⟩ hw
    by_cases hk : -k.1 ∈ S
    · exact DualPoissonFiniteType.form_eq_zero_sums hC hi
        (fun a ha b (hb : b = k.1) e => Set.disjoint_left.1 hST hk (by
          rwa [show -k.1 = a by omega])) hT hw'
    · exact DualPoissonFiniteType.form_eq_zero_sums hC hi
        (fun a ha b (hb : b = k.1) e => hk (by rwa [show -k.1 = a by omega])) hS hw'
  | zero => rw [map_zero]
  | add u v _ _ hu hv => rw [map_add, hu, hv, add_zero]

section Cartan

variable (hH : H.toSubmodule = cartanSpan C.cartan)
  (hα : ∀ i j (h : H), (h : Matrix.ToLieAlgebra ℂ C.cartan) = serreH C.cartan j →
    α i h = C.cartan j i)

include hH hα

/-- The nilradicals are made of root vectors. -/
theorem nilradical_le :
    (posNilradical C.cartan).toSubmodule ≤ H.positiveRootSpan α ∧
      (negNilradical C.cartan).toSubmodule ≤ H.positiveRootSpan (-α) := by
  have hs : ∀ i : I, (Pi.single i 1 : I → ℕ) ≠ 0 := fun i e => by simpa using congrFun e i
  constructor <;> intro x hx <;> induction hx using LieSubalgebra.lieSpan_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    refine Submodule.subset_span ⟨Pi.single i 1, hs i, fun h => ?_⟩
    have e := lie_generators hH hα i h
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, zero_smul])
      fun h => absurd (Finset.mem_univ i) h, Pi.single_eq_same, one_smul]
    first
      | exact e.1
      | exact e.2.trans (neg_smul _ _).symm
  | zero => exact zero_mem _
  | add u v _ _ hu hv => exact add_mem hu hv
  | smul r u _ hu => exact Submodule.smul_mem _ r hu
  | lie u v _ _ hu hv => exact LieSubalgebra.lie_mem_positiveRootSpan hu hv

/-- The simple roots have the value `index` at the element that grades by height. -/
theorem root_heightElement (i : I) (η : H)
    (hη : (η : Matrix.ToLieAlgebra ℂ C.cartan) = heightElement C) : α i η = C.index := by
  have hmem : ∀ j, serreH C.cartan j ∈ H := fun j => by
    have h : serreH C.cartan j ∈ cartanSpan C.cartan := Submodule.subset_span ⟨j, rfl⟩
    rw [← hH] at h
    exact h
  have e : η = ∑ j, ((∑ k, C.cartan.adjugate k j : ℤ) : ℂ) • ⟨serreH C.cartan j, hmem j⟩ := by
    refine Subtype.ext ?_
    rw [hη, heightElement]
    simp
  rw [e, map_sum, ← sum_adjugate_mul_cartan C i, Int.cast_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, hα i j _ rfl, smul_eq_mul, Int.cast_mul]

/-- With a nondegenerate invariant form, root vectors lie in the nilradicals. -/
theorem le_nilradical (hC : C.IsFiniteType) (hκ : κ.Nondegenerate)
    (hinv : κ.lieInvariant (Matrix.ToLieAlgebra ℂ C.cartan)) :
    H.positiveRootSpan α ≤ (posNilradical C.cartan).toSubmodule ∧
      H.positiveRootSpan (-α) ≤ (negNilradical C.cartan).toSubmodule := by
  obtain ⟨η, hη⟩ : ∃ η : H, (η : Matrix.ToLieAlgebra ℂ C.cartan) = heightElement C := by
    have h : heightElement C ∈ cartanSpan C.cartan := Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    rw [← hH] at h
    exact ⟨⟨_, h⟩, rfl⟩
  have hpart : ∀ (c : I → ℕ) (x : Matrix.ToLieAlgebra ℂ C.cartan),
      (⁅heightElement C, x⁆ = (∑ i, c i • α i η) • x → x ∈ heightPart C (∑ i, (c i : ℤ))) ∧
        (⁅heightElement C, x⁆ = (∑ i, c i • (-α) i η) • x →
          x ∈ heightPart C (-∑ i, (c i : ℤ))) := fun c x => by
    have e : ∑ i, c i • α i η = ((∑ i, (c i : ℤ)) * C.index : ℤ) := by
      rw [Finset.sum_mul, Int.cast_sum]
      exact Finset.sum_congr rfl fun i _ => by
        rw [root_heightElement hH hα i η hη, nsmul_eq_mul, Int.cast_mul, Int.cast_natCast]
    refine ⟨fun h => (mem_heightPart C).2 (h.trans (by rw [e])), fun h =>
      (mem_heightPart C).2 (h.trans ?_)⟩
    simp only [Pi.neg_apply, LinearMap.neg_apply, smul_neg, Finset.sum_neg_distrib]
    rw [e, neg_mul, Int.cast_neg]
  have hpos : ∀ c : I → ℕ, c ≠ 0 → 1 ≤ ∑ i, (c i : ℤ) := fun c hc => by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hc
    have h := Finset.single_le_sum (f := fun i => (c i : ℤ)) (fun i _ => Int.natCast_nonneg _)
      (Finset.mem_univ i)
    have : c i ≠ 0 := hi
    omega
  constructor <;> refine Submodule.span_le.2 ?_ <;> rintro x ⟨c, hc, hx⟩ <;>
    obtain ⟨p, hp, h, hh, m, hm, hsum⟩ := DualPoissonFiniteType.exists_decomposition x <;>
    have hx' := hx η <;> rw [hη] at hx' <;> have hk := hpos c hc
  · have e : x - p = 0 := eq_zero_of_mem_heightSum hC hκ hinv (S := {k | 1 ≤ k}) (T := {k | k ≤ 0})
      (Set.disjoint_left.2 fun k (h1 : 1 ≤ k) (h2 : k ≤ 0) => by omega)
      (sub_mem (Submodule.mem_iSup_of_mem ⟨_, hk⟩ ((hpart c x).1 hx')) (pos_mem C hp)) (by
        rw [← hsum, add_assoc, add_sub_cancel_left]
        exact add_mem (Submodule.mem_iSup_of_mem ⟨0, le_refl (0 : ℤ)⟩ (cartanSpan_le C hh))
          (heightSum_mono (fun k (hk : k ≤ -1) => show k ≤ 0 by omega) (neg_mem_heightSum C hm)))
    exact sub_eq_zero.1 e ▸ hp
  · have e : x - m = 0 := eq_zero_of_mem_heightSum hC hκ hinv (S := {k | k ≤ -1}) (T := {k | 0 ≤ k})
      (Set.disjoint_left.2 fun k (h1 : k ≤ -1) (h2 : 0 ≤ k) => by omega)
      (sub_mem (Submodule.mem_iSup_of_mem ⟨_, neg_le_neg hk⟩ ((hpart c x).2 hx'))
        (neg_mem_heightSum C hm)) (by
        rw [← hsum, add_sub_cancel_right]
        exact add_mem (heightSum_mono (fun k (hk : 1 ≤ k) => show 0 ≤ k by omega) (pos_mem C hp))
          (Submodule.mem_iSup_of_mem ⟨0, le_refl (0 : ℤ)⟩ (cartanSpan_le C hh)))
    exact sub_eq_zero.1 e ▸ hm

/-- The nilradicals are the spans of the positive and of the negative root vectors. -/
theorem nilradical_eq (hC : C.IsFiniteType) (hκ : κ.Nondegenerate)
    (hinv : κ.lieInvariant (Matrix.ToLieAlgebra ℂ C.cartan)) :
    (posNilradical C.cartan).toSubmodule = H.positiveRootSpan α ∧
      (negNilradical C.cartan).toSubmodule = H.positiveRootSpan (-α) :=
  ⟨le_antisymm (nilradical_le hH hα).1 (le_nilradical hH hα hC hκ hinv).1,
    le_antisymm (nilradical_le hH hα).2 (le_nilradical hH hα hC hκ hinv).2⟩

omit hH hα [Fintype I] in
/-- The Casimir tensor of a nondegenerate invariant symmetric form is an invariant pairing. -/
theorem isInvariantPairing_casimirTensor [FiniteDimensional ℂ (Matrix.ToLieAlgebra ℂ C.cartan)]
    (hκ : κ.Nondegenerate) (hs : κ.IsSymm)
    (hinv : κ.lieInvariant (Matrix.ToLieAlgebra ℂ C.cartan)) :
    LieAlgebra.IsInvariantPairing ℂ (LieAlgebra.casimirTensor κ) := by
  have hbij : Function.Bijective κ := (LinearMap.BilinForm.toDual κ hκ).bijective
  refine ⟨LieAlgebra.comm_casimirTensor_of_isSymm κ hs,
    LieAlgebra.lie_casimirTensor_of_lieInvariant κ hinv, ?_⟩
  have key : ∀ t z, TensorProduct.lid ℂ _ ((κ z).rTensor (Matrix.ToLieAlgebra ℂ C.cartan) t) =
      κ.tensorOperator t z := fun t z => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [hs.eq z a]
    | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  have h : ((fun ξ : Module.Dual ℂ (Matrix.ToLieAlgebra ℂ C.cartan) => TensorProduct.lid ℂ _
      (ξ.rTensor (Matrix.ToLieAlgebra ℂ C.cartan) (LieAlgebra.casimirTensor κ))) ∘ κ) = id :=
    funext fun z => by
      rw [Function.comp_apply, key, LinearMap.BilinForm.tensorOperator_casimirTensor hbij]
      rfl
  exact (Function.Bijective.of_comp_iff _ hbij).1 (h ▸ Function.bijective_id)

/-- **The two notions of a standard r-matrix agree.** For a Cartan datum of finite type, with `H`
the span of the `H i` and `α` the simple roots, a tensor is a standard r-matrix exactly when it is
the standard r-matrix of a nondegenerate invariant symmetric form. -/
theorem isStandardRMatrix_iff (hC : C.IsFiniteType)
    [FiniteDimensional ℂ (Matrix.ToLieAlgebra ℂ C.cartan)]
    (r : Matrix.ToLieAlgebra ℂ C.cartan ⊗[ℂ] Matrix.ToLieAlgebra ℂ C.cartan) :
    CartanMatrix.IsStandardRMatrix C.cartan r ↔
      ∃ κ : LinearMap.BilinForm ℂ (Matrix.ToLieAlgebra ℂ C.cartan), κ.Nondegenerate ∧ κ.IsSymm ∧
        κ.lieInvariant (Matrix.ToLieAlgebra ℂ C.cartan) ∧ H.IsStandardRMatrix κ α r := by
  constructor
  · intro hr
    obtain ⟨B, hs, hi, -, hc⟩ := DualPoissonFiniteType.exists_form_of_pairing hr.1
    let κ : LinearMap.BilinForm ℂ (Matrix.ToLieAlgebra ℂ C.cartan) := B
    have hsymm : κ.IsSymm := ⟨hs⟩
    have h0 : ∀ x, (∀ y, κ x y = 0) → x = 0 := fun x hx => by
      have e : B x = 0 := LinearMap.ext hx
      rw [← hc x, e]
      simp [contract]
    have hκ : κ.Nondegenerate := ⟨h0, fun x hx => h0 x fun y => (hs x y).trans (hx y)⟩
    have hbij : Function.Bijective κ := (LinearMap.BilinForm.toDual κ hκ).bijective
    have hinv : κ.lieInvariant (Matrix.ToLieAlgebra ℂ C.cartan) := fun x y z => by
      change B ⁅x, y⁆ z = -B y ⁅x, z⁆
      rw [← hi, ← lie_skew, map_neg, LinearMap.neg_apply]
    have hop : ∀ t z, κ.tensorOperator t z = contract (B z) t := fun t z => by
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul a b =>
        rw [LinearMap.BilinForm.tensorOperator_tmul, contract_tmul]
        exact congrArg (· • b) (hs a z)
      | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
    refine ⟨κ, hκ, hsymm, hinv, ?_, ?_⟩
    · refine (LinearMap.BilinForm.tensorOperator_bijective hbij).injective
        (LinearMap.ext fun z => ?_)
      rw [LinearMap.BilinForm.tensorOperator_casimirTensor hbij, hop, hc]
      rfl
    · have hcar : ∀ h : H, (h : Matrix.ToLieAlgebra ℂ C.cartan) ∈ cartanSpan C.cartan :=
        fun h => hH ▸ h.2
      have hzero : ∀ h : H, (h : Matrix.ToLieAlgebra ℂ C.cartan) ∈ heightSum C ({0} : Set ℤ) :=
        fun h => Submodule.mem_iSup_of_mem ⟨0, rfl⟩ (cartanSpan_le C (hcar h))
      have hP : ∀ x ∈ (posNilradical C.cartan).toSubmodule, ∀ h : H, κ x h = 0 := fun x hx h =>
        DualPoissonFiniteType.form_eq_zero_sums hC hi
          (fun a (ha : 1 ≤ a) b (hb : b = 0) => by omega) (pos_mem C hx) (hzero h)
      have hN : ∀ x ∈ (negNilradical C.cartan).toSubmodule, ∀ h : H, κ x h = 0 := fun x hx h =>
        DualPoissonFiniteType.form_eq_zero_sums hC hi
          (fun a (ha : a ≤ -1) b (hb : b = 0) => by omega) (neg_mem_heightSum C hx) (hzero h)
      have hspan : ∀ x, ∃ p ∈ (posNilradical C.cartan).toSubmodule,
          ∃ m ∈ (negNilradical C.cartan).toSubmodule, ∃ h : H,
            x = p + m + (h : Matrix.ToLieAlgebra ℂ C.cartan) := fun x => by
        obtain ⟨p, hp, h, hh, m, hm, rfl⟩ := DualPoissonFiniteType.exists_decomposition x
        rw [← hH] at hh
        exact ⟨p, hp, m, hm, ⟨h, hh⟩, add_right_comm _ _ _⟩
      have hhalf : ∀ h : H, κ.tensorOperator r h = (2 : ℂ)⁻¹ •
          (h : Matrix.ToLieAlgebra ℂ C.cartan) := fun h => by
        have e := (DualPoissonFiniteType.halfMap_values hC
          (r := TensorProduct.comm ℂ _ _ r) (by rwa [comm_comm]) hi
          (fun z => by rw [comm_comm, add_comm, hc]) h).2.1 (hcar h)
        rw [hop, ← e]
        exact congrArg _ (comm_comm ..).symm
      obtain ⟨p, hp, s, hs', rfl⟩ := Submodule.mem_sup.1 hr.2
      have hs0 : ∀ z, (∀ h : H, κ z h = 0) → κ.tensorOperator s z = 0 := fun z hz => by
        have hz' : ∀ x ∈ cartanSpan C.cartan, B z x = 0 := fun x hx => by
          rw [← hH] at hx
          exact hz ⟨x, hx⟩
        rw [hop]
        refine (Submodule.span_le.2 ?_ : _ ≤ LinearMap.ker (contract (B z))) hs'
        rintro _ ⟨x, hx, y, hy, rfl⟩
        simp [contract_tmul, hz' x hx, hz' y hy]
      have hp0 : ∀ h : H, κ.tensorOperator p h = 0 := fun h => by
        rw [hop]
        refine (Submodule.span_le.2 ?_ : _ ≤ LinearMap.ker (contract (B h))) hp
        rintro _ ⟨x, hx, y, -, rfl⟩
        have e : B h x = 0 := (hs _ _).trans (hP x hx h)
        simp [contract_tmul, e]
      have e : s = (2 : ℂ)⁻¹ • TensorProduct.map
          (H.incl : H →ₗ[ℂ] Matrix.ToLieAlgebra ℂ C.cartan)
          (H.incl : H →ₗ[ℂ] Matrix.ToLieAlgebra ℂ C.cartan)
          (LieAlgebra.casimirTensor (κ.compl₁₂ (H.incl : H →ₗ[ℂ] Matrix.ToLieAlgebra ℂ C.cartan)
            (H.incl : H →ₗ[ℂ] Matrix.ToLieAlgebra ℂ C.cartan))) := by
        refine (LinearMap.BilinForm.tensorOperator_bijective hbij).injective
          (LinearMap.ext fun z => ?_)
        obtain ⟨x, hx, m, hm, h, rfl⟩ := hspan z
        rw [map_smul, LinearMap.smul_apply,
          StandardRMatrix.tensorOperator_cartan hκ hsymm hspan hP hN hx hm h, map_add, map_add,
          hs0 x (hP x hx), hs0 m (hN m hm), zero_add, zero_add, ← hhalf h, map_add,
          LinearMap.add_apply, hp0, zero_add]
      rw [← e, add_sub_cancel_right]
      refine (Submodule.span_le.2 ?_ : _ ≤ LinearMap.range _) hp
      rintro _ ⟨x, hx, y, hy, rfl⟩
      exact ⟨⟨x, (nilradical_le hH hα).1 hx⟩ ⊗ₜ ⟨y, (nilradical_le hH hα).2 hy⟩, by simp⟩
  · rintro ⟨κ, hκ, hs, hinv, hr⟩
    have hfin : FiniteDimensional ℂ H := inferInstanceAs (Module.Finite ℂ H.toSubmodule)
    refine ⟨hr.1 ▸ isInvariantPairing_casimirTensor hκ hs hinv, ?_⟩
    obtain ⟨z, hz⟩ := hr.2
    rw [eq_sub_iff_add_eq] at hz
    rw [← hz]
    refine add_mem (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_)
    · clear hz
      induction z using TensorProduct.induction_on with
      | zero => rw [map_zero]; exact zero_mem _
      | tmul a b =>
        exact Submodule.subset_span ⟨a, (le_nilradical hH hα hC hκ hinv).1 a.2, b,
          (le_nilradical hH hα hC hκ hinv).2 b.2, rfl⟩
      | add a b ha hb => rw [map_add]; exact add_mem ha hb
    · set κH : LinearMap.BilinForm ℂ H :=
        κ.compl₁₂ (H.incl : H →ₗ[ℂ] Matrix.ToLieAlgebra ℂ C.cartan)
          (H.incl : H →ₗ[ℂ] Matrix.ToLieAlgebra ℂ C.cartan) with hκH
      have hsym : TensorProduct.comm ℂ H H (LieAlgebra.casimirTensor κH) =
          LieAlgebra.casimirTensor κH :=
        LieAlgebra.comm_casimirTensor_of_isSymm κH ⟨fun a b => hs.eq _ _⟩
      have hhalf : LieAlgebra.casimirTensor κH = (2 : ℂ)⁻¹ • (LieAlgebra.casimirTensor κH +
          TensorProduct.comm ℂ H H (LieAlgebra.casimirTensor κH)) := by
        rw [hsym, ← two_smul ℂ, inv_smul_smul₀ two_ne_zero]
      rw [hhalf, map_smul]
      refine Submodule.smul_mem _ _ (Submodule.smul_mem _ _ ?_)
      generalize LieAlgebra.casimirTensor κH = t
      have hmem : ∀ a : H, (a : Matrix.ToLieAlgebra ℂ C.cartan) ∈ cartanSpan C.cartan :=
        fun a => hH ▸ a.2
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul a b =>
        exact Submodule.subset_span ⟨a, hmem a, b, hmem b, by simp⟩
      | add a b ha hb =>
        rw [map_add (TensorProduct.comm ℂ H H), add_add_add_comm, LinearMap.map_add]
        exact add_mem ha hb

end Cartan

omit [Fintype I] in
/-- The `H i` span a subalgebra. -/
theorem exists_toSubmodule_eq_cartanSpan (C : CartanDatum I) :
    ∃ H : LieSubalgebra ℂ (Matrix.ToLieAlgebra ℂ C.cartan),
      H.toSubmodule = cartanSpan C.cartan :=
  ⟨{ cartanSpan C.cartan with
      lie_mem' := fun {x y} hx hy => by
        rw [DualPoissonFiniteType.lie_cartan_cartan hx hy]
        exact (cartanSpan C.cartan).zero_mem }, rfl⟩

/-- In type `A_n` the simple roots are linear forms on the span of the `H i`. -/
theorem exists_cartan_typeA (n : ℕ) :
    ∃ (H : LieSubalgebra ℂ (Matrix.ToLieAlgebra ℂ (CartanDatum.typeA n).cartan))
      (α : Fin n → Module.Dual ℂ H), H.toSubmodule = cartanSpan (CartanDatum.typeA n).cartan ∧
        ∀ i j (h : H), (h : Matrix.ToLieAlgebra ℂ (CartanDatum.typeA n).cartan) =
          serreH (CartanDatum.typeA n).cartan j → α i h = (CartanDatum.typeA n).cartan j i := by
  obtain ⟨H, hH⟩ := exists_toSubmodule_eq_cartanSpan (CartanDatum.typeA n)
  let φ : Fin n → Module.Dual ℂ (Matrix.ToLieAlgebra ℂ (CartanDatum.typeA n).cartan) := fun i =>
    (Matrix.entryLinearMap ℂ ℂ i.castSucc i.castSucc - Matrix.entryLinearMap ℂ ℂ i.succ i.succ) ∘ₗ
      DualPoissonTypeA.toMatrix n
  have hφ : ∀ i j, φ i (serreH (CartanDatum.typeA n).cartan j) = (CartanDatum.typeA n).cartan j i :=
    fun i j => by
    change DualPoissonTypeA.toMatrix n (serreH (CartanMatrix.A n) j) i.castSucc i.castSucc -
      DualPoissonTypeA.toMatrix n (serreH (CartanMatrix.A n) j) i.succ i.succ = _
    rw [(DualPoissonTypeA.toMatrix_gen n j).1]
    change _ = ((CartanMatrix.A n j i : ℤ) : ℂ)
    rw [DualPoissonTypeA.cartanA_apply]
    simp only [DualPoissonTypeA.diagVec, DualPoissonTypeA.unit, Matrix.sub_apply, Matrix.of_apply,
      Fin.val_castSucc, Fin.val_succ, and_self, Fin.ext_iff]
    split_ifs <;> first | omega | norm_num
  exact ⟨H, fun i => φ i ∘ₗ H.toSubmodule.subtype, hH, fun i j h hh => (congrArg (φ i) hh).trans
    (hφ i j)⟩

end FurtherTheory.DualPoissonLink

end
