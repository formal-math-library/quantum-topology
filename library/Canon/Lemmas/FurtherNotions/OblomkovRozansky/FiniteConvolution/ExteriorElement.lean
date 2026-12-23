/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ExteriorAlgebra.Supercommute
import Canon.Lemmas.FurtherTheory.EquivariantSplitting.FormMap
import Canon.Lemmas.FurtherTheorems.ReducedOdd.Contraction
import Canon.Lemmas.StatementNotions.OblomkovRozansky.StrictKoszul

/-!
# Koszul factorizations with corrections in the exterior algebra

Let the group act on a vector space `M`, and let `r` be an invariant family of linear forms on `M`.
On the forms with values in the exterior algebra of `M` the Chevalley–Eilenberg differential plus
the contraction with `r` is an odd derivation `δ` of square zero.  So `δ` plus the multiplication by
an odd form `Ω` is the total operator of a factorization of `F` as soon as `δ Ω = F`.

## Main definitions

* `FurtherNotions.OblomkovRozansky.koszulOp`: the derivation `δ`.
* `FurtherNotions.OblomkovRozansky.elementFactorization`: the factorization of a form `Ω`.
-/

noncomputable section

open MatrixFactorization MatrixFactorization.BorelSpace FurtherTheory
open FurtherTheory.EquivariantSplitting
open OblomkovRozansky.ExteriorDerivation (contractLeft_mul)

namespace FurtherNotions.OblomkovRozansky

section Wedge

variable {I Z M : Type*} [LinearOrder I] [AddCommGroup M] [Module ℂ M]

variable (M) in
/-- The sign of the exterior degree. -/
abbrev exteriorSign : ExteriorAlgebra ℂ M →ₗ[ℂ] ExteriorAlgebra ℂ M :=
  CliffordAlgebra.involute.toLinearMap

/-- The product of forms with values in an exterior algebra. -/
def wedge (x m : Finset I → Z → ExteriorAlgebra ℂ M) : Finset I → Z → ExteriorAlgebra ℂ M :=
  Forms.mul (LinearMap.mul ℂ _) (exteriorSign M) x m

omit [LinearOrder I] in
/-- The contraction of forms with values in an exterior algebra with a family of linear forms. -/
def contract (r : Z → Module.Dual ℂ M) (m : Finset I → Z → ExteriorAlgebra ℂ M) :
    Finset I → Z → ExteriorAlgebra ℂ M :=
  Forms.signedMap (fun z => CliffordAlgebra.contractLeft (r z)) m

/-- The powers of the sign on an eigenvector. -/
theorem pow_apply_of_eq_smul {V : Type*} [AddCommGroup V] [Module ℂ V] {σ : V →ₗ[ℂ] V} {c : ℂ}
    {v : V} (h : σ v = c • v) (k : ℕ) : (σ ^ k) v = c ^ k • v := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', Module.End.mul_apply, ih, map_smul, h, smul_smul, pow_succ]

/-- Elements with a parity commute up to sign. -/
theorem mul_comm_of_parity {v w : ExteriorAlgebra ℂ M} {p q : ℕ}
    (hv : exteriorSign M v = (-1 : ℂ) ^ p • v) (hw : exteriorSign M w = (-1 : ℂ) ^ q • w) :
    v * w = (-1 : ℂ) ^ (p * q) • (w * v) := by
  rcases q.even_or_odd with hq | hq
  · rw [hq.neg_one_pow, one_smul] at hw
    rw [(hq.mul_left p).neg_one_pow, one_smul]
    exact ExteriorAlgebra.commute_of_involute_eq_self v hw
  · rw [hq.neg_one_pow, neg_one_smul] at hw
    rw [ExteriorAlgebra.mul_eq_mul_involute_of_involute_eq_neg v hw, mul_comm p, pow_mul,
      hq.neg_one_pow, ← mul_smul_comm]
    exact congrArg _ hv

omit [LinearOrder I] in
/-- The coefficients of an odd form. -/
theorem exteriorSign_of_odd {x : Finset I → Z → ExteriorAlgebra ℂ M}
    (hx : Forms.totalSign (exteriorSign M) x = -x) (A : Finset I) (z : Z) :
    exteriorSign M (x A z) = (-1 : ℂ) ^ (A.card + 1) • x A z := by
  have h : (-1 : ℂ) ^ A.card • exteriorSign M (x A z) = -x A z := congrFun (congrFun hx A) z
  rw [pow_succ, mul_neg_one, neg_smul, ← smul_neg, ← h, smul_smul, ← mul_pow]
  simp

variable [Fintype I]

/-- The square of an odd form vanishes. -/
theorem wedge_self {x : Finset I → Z → ExteriorAlgebra ℂ M}
    (hx : Forms.totalSign (exteriorSign M) x = -x) : wedge x x = 0 := by
  have hσ := exteriorSign_of_odd hx
  let t (A C : Finset I) : Finset I → Z → ExteriorAlgebra ℂ M :=
    wedge (Forms.single A (x A)) (Forms.single C (x C))
  have ht (A C : Finset I) : t A C = -t C A := by
    by_cases h : Disjoint A C
    · simp only [t, wedge, Forms.mul_single, if_pos h, if_pos h.symm, Finset.union_comm C A]
      funext T z
      by_cases hT : T = A ∪ C
      · subst hT
        have hs : (-1 : ℂ) ^ (A.card * C.card) * ((-1 : ℂ) ^ (C.card + 1)) ^ A.card *
            (-1 : ℂ) ^ ((C.card + 1) * (A.card + 1)) = -((-1 : ℂ) ^ (A.card + 1)) ^ C.card := by
          rcases A.card.even_or_odd with hA | hA <;> rcases C.card.even_or_odd with hC | hC <;>
            simp [pow_mul, pow_succ, hA.neg_one_pow, hC.neg_one_pow]
        simp only [Pi.neg_apply, Forms.single_apply_self, pow_apply_of_eq_smul (hσ _ z),
          LinearMap.mul_apply', smul_mul_assoc, smul_smul, ← neg_smul, Forms.shuffle_comm h,
          mul_comm_of_parity (hσ C z) (hσ A z)]
        congr 1
        linear_combination Forms.shuffle A C * hs
      · simp only [Pi.neg_apply, Forms.single_apply_ne hT, Pi.zero_apply, neg_zero]
    · simp only [t, wedge, Forms.mul_single, if_neg h, if_neg fun e => h (Disjoint.symm e),
        neg_zero]
  have hsum : wedge x x = ∑ A, ∑ C, t A C := by
    conv_lhs => rw [← Forms.sum_single x, wedge, Forms.sum_mul]
    exact Finset.sum_congr rfl fun A _ => Forms.mul_sum _ _ _ _ _
  have h : wedge x x = -wedge x x := by
    conv_lhs => rw [hsum, Finset.sum_comm]
    rw [hsum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun A _ => by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun C _ => ht C A
  refine (smul_eq_zero.1 (?_ : (2 : ℂ) • wedge x x = 0)).resolve_left two_ne_zero
  rw [two_smul]
  exact add_eq_zero_iff_eq_neg.2 h

omit [Fintype I] in
/-- Contraction is an odd derivation of the product of forms. -/
theorem contract_wedge (r : Z → Module.Dual ℂ M) (x y : Finset I → Z → ExteriorAlgebra ℂ M) :
    contract r (wedge x y) = wedge (contract r x) y +
      wedge (Forms.totalSign (exteriorSign M) x) (contract r y) := by
  funext T z
  have h (k : ℕ) (v : ExteriorAlgebra ℂ M) : CliffordAlgebra.contractLeft (r z)
      ((exteriorSign M ^ k) v) =
        (-1 : ℂ) ^ k • (exteriorSign M ^ k) (CliffordAlgebra.contractLeft (r z) v) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have e := involute_contractLeft (r z) ((exteriorSign M ^ k) v)
      rw [ih, map_smul, eq_comm, neg_eq_iff_eq_neg] at e
      simp only [pow_succ', Module.End.mul_apply, neg_one_mul, neg_smul]
      exact e
  simp only [contract, Forms.signedMap, wedge, Forms.mul, Pi.add_apply, map_sum, Finset.smul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun U hU => ?_
  have hc : T.card = U.card + (T \ U).card := by
    rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff,
      Finset.union_sdiff_of_subset (Finset.mem_powerset.1 hU)]
  have hs : (-1 : ℂ) ^ (T \ U).card * (-1 : ℂ) ^ (T \ U).card = 1 := by simp [← mul_pow]
  have hσ (v : ExteriorAlgebra ℂ M) : (exteriorSign M ^ (T \ U).card) (exteriorSign M v) =
      CliffordAlgebra.involute ((exteriorSign M ^ (T \ U).card) v) := by
    rw [← Module.End.mul_apply, ← pow_succ, pow_succ', Module.End.mul_apply]
    rfl
  simp only [LinearMap.mul_apply', map_smul, LinearMap.smul_apply, contractLeft_mul, h, hσ, hc,
    pow_add, Forms.totalSign, smul_mul_assoc, smul_add, smul_smul]
  congr 2
  · linear_combination (-1 : ℂ) ^ U.card * Forms.shuffle U (T \ U) * hs
  · ring

end Wedge

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {S : BorelSpace G R₀ n ℓ}
  {F : S.Point → ℂ} {M M' : Type} [AddCommGroup M] [Module ℂ M] [AddCommGroup M'] [Module ℂ M']

/-- The action on a generator. -/
theorem exteriorAction_ι (ρ : Representation ℂ (EquivGroup G n ℓ) M) (g : EquivGroup G n ℓ)
    (v : M) : exteriorAction ρ g (ExteriorAlgebra.ι ℂ v) = ExteriorAlgebra.ι ℂ (ρ g v) :=
  ExteriorAlgebra.map_apply_ι (ρ g) v

/-- The action is by maps of algebras. -/
theorem exteriorAction_mul (ρ : Representation ℂ (EquivGroup G n ℓ) M) (g : EquivGroup G n ℓ)
    (v w : ExteriorAlgebra ℂ M) :
    exteriorAction ρ g (v * w) = exteriorAction ρ g v * exteriorAction ρ g w :=
  map_mul (ExteriorAlgebra.map (ρ g)) v w

/-- A regular family of linear forms on a representation which the group multiplies by the degree
`t`. -/
structure IsLinearFamily (ρ : Representation ℂ (EquivGroup G n ℓ) M)
    (r : S.Point → Module.Dual ℂ M) : Prop where
  rational : IsRationalRep R₀ ρ
  regular : ∀ v, (fun z => r z v) ∈ S.ring
  weight : ∀ h z v, r (h • z) (ρ h v) = (h.2.2.2 : ℂ) * r z v

/-- The Chevalley–Eilenberg differential plus the contraction with a family of linear forms. -/
def koszulOp (ρ : Representation ℂ (EquivGroup G n ℓ) M) (r : S.Point → Module.Dual ℂ M)
    (m : Finset (Root n ℓ) → S.Point → ExteriorAlgebra ℂ M) :
    Finset (Root n ℓ) → S.Point → ExteriorAlgebra ℂ M :=
  S.ce (exteriorAction ρ) m + contract r m

variable {ρ : Representation ℂ (EquivGroup G n ℓ) M} {r : S.Point → Module.Dual ℂ M}
  {Ω m m' : Finset (Root n ℓ) → S.Point → ExteriorAlgebra ℂ M}

/-- The value without forms of the operator on a map. -/
theorem koszulOp_single_apply_empty (f : S.Point → ExteriorAlgebra ℂ M) (z : S.Point) :
    koszulOp ρ r (Forms.single ∅ f) ∅ z = CliffordAlgebra.contractLeft (r z) (f z) := by
  rw [koszulOp, ce, ceOn_single_empty, Pi.add_apply, Pi.add_apply, Finset.sum_apply,
    Finset.sum_apply, Finset.sum_eq_zero fun a _ => ?_, zero_add, contract, Forms.signedMap,
    Forms.single_apply_self]
  · simp
  · rw [Forms.ext_single, if_neg (Finset.notMem_empty a), Forms.single_apply_ne (by simp)]
    rfl

/-- The other coefficients of the operator on a map are its derivatives. -/
theorem koszulOp_single_apply_of_ne (f : S.Point → ExteriorAlgebra ℂ M) {T : Finset (Root n ℓ)}
    (hT : T ≠ ∅) (z : S.Point) : koszulOp ρ r (Forms.single ∅ f) T z =
      ∑ a, if T = {a} then S.lie (exteriorAction ρ) a f z else 0 := by
  have h : contract r (Forms.single ∅ f) T z = 0 := by
    rw [contract, Forms.signedMap, Forms.single_apply_ne hT]
    simp
  rw [koszulOp, ce, ceOn_single_empty, Pi.add_apply, Pi.add_apply, h, add_zero, Finset.sum_apply,
    Finset.sum_apply, Finset.filter_true_of_mem fun _ _ => Finset.mem_univ _]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Forms.ext_single, if_neg (Finset.notMem_empty a), Finset.union_empty]
  by_cases hT : T = {a}
  · subst hT
    rw [if_pos rfl, Forms.single_apply_self]
    simp
  · rw [if_neg hT, Forms.single_apply_ne hT, Pi.zero_apply]

namespace IsLinearFamily

variable (h : IsLinearFamily ρ r)
include h

theorem contractLeft_mem (w : ExteriorAlgebra ℂ M) :
    (fun z => CliffordAlgebra.contractLeft (r z) w) ∈
      regularMaps S.ring (ExteriorAlgebra ℂ M) := by
  induction w using CliffordAlgebra.left_induction with
  | algebraMap c =>
    simp only [CliffordAlgebra.contractLeft_algebraMap]
    exact zero_mem _
  | add x y hx hy =>
    simp only [map_add]
    exact add_mem hx hy
  | ι_mul x v hx =>
    simp only [CliffordAlgebra.contractLeft_ι_mul]
    exact sub_mem (smul_vec_mem_regularMaps (h.regular v) x)
      (linearMap_comp_mem_regularMaps (LinearMap.mulLeft ℂ (CliffordAlgebra.ι 0 v)) hx)

/-- The group multiplies the contraction by the degree `t`. -/
theorem contractLeft_smul (g : EquivGroup G n ℓ) (z : S.Point) (w : ExteriorAlgebra ℂ M) :
    CliffordAlgebra.contractLeft (r (g • z)) (exteriorAction ρ g w) =
      (g.2.2.2 : ℂ) • exteriorAction ρ g (CliffordAlgebra.contractLeft (r z) w) := by
  refine (contractLeft_map _ _ _).trans ?_
  rw [show r (g • z) ∘ₗ ρ g = (g.2.2.2 : ℂ) • r z from LinearMap.ext (h.weight g z), map_smul,
    LinearMap.smul_apply, map_smul]
  rfl

theorem koszulOp_mem (hm : m ∈ S.cochains (ExteriorAlgebra ℂ M)) :
    koszulOp ρ r m ∈ S.cochains (ExteriorAlgebra ℂ M) :=
  add_mem (ceOn_mem_cochains (exteriorAction_rational h.rational) hm)
    (signedMap_mem_cochains h.contractLeft_mem hm)

theorem koszulOp_add (hm : m ∈ S.cochains (ExteriorAlgebra ℂ M))
    (hm' : m' ∈ S.cochains (ExteriorAlgebra ℂ M)) :
    koszulOp ρ r (m + m') = koszulOp ρ r m + koszulOp ρ r m' := by
  rw [koszulOp, ce, ceOn_add (exteriorAction_rational h.rational) hm hm', contract,
    Forms.signedMap_add]
  exact add_add_add_comm _ _ _ _

/-- The square of the operator vanishes. -/
theorem koszulOp_koszulOp (hm : m ∈ S.cochains (ExteriorAlgebra ℂ M)) :
    koszulOp ρ r (koszulOp ρ r m) = 0 := by
  have hρ := exteriorAction_rational h.rational
  have h₁ : S.ce (exteriorAction ρ) (contract r m) = -contract r (S.ce (exteriorAction ρ) m) :=
    ceOn_signedMap hρ hρ h.contractLeft_mem
      (fun a t z w => (h.contractLeft_smul _ z w).trans (one_smul ℂ _)) _ hm
  have h₂ : contract r (contract r m) = 0 := by
    rw [contract, contract, Forms.signedMap_signedMap]
    exact funext fun T => funext fun z => CliffordAlgebra.contractLeft_contractLeft _ _
  have h₃ : S.ce (exteriorAction ρ) (S.ce (exteriorAction ρ) m) = 0 := ceOn_ceOn hρ hm
  have hc : S.ce (exteriorAction ρ) m ∈ S.cochains _ := ceOn_mem_cochains hρ hm
  have hr : contract r m ∈ S.cochains _ := signedMap_mem_cochains h.contractLeft_mem hm
  refine (h.koszulOp_add hc hr).trans ?_
  rw [koszulOp, koszulOp, h₁, h₂, h₃, zero_add, add_zero, add_neg_cancel]

/-- The operator is an odd derivation. -/
theorem koszulOp_wedge (hm : m ∈ S.cochains (ExteriorAlgebra ℂ M))
    (hm' : m' ∈ S.cochains (ExteriorAlgebra ℂ M)) :
    koszulOp ρ r (wedge m m') = wedge (koszulOp ρ r m) m' +
      wedge (Forms.totalSign (exteriorSign M) m) (koszulOp ρ r m') := by
  have hρ := exteriorAction_rational h.rational
  have h₁ : S.ce (exteriorAction ρ) (wedge m m') = wedge (S.ce (exteriorAction ρ) m) m' +
      wedge (Forms.totalSign (exteriorSign M) m) (S.ce (exteriorAction ρ) m') :=
    ceOn_mul hρ hρ hρ (LinearMap.mul ℂ _) (fun g v w => map_mul (ExteriorAlgebra.map _) v w)
      CliffordAlgebra.involute_involute (fun g v => involute_map _ v) hm hm'
  rw [koszulOp, h₁, contract_wedge, add_add_add_comm]
  exact congrArg₂ (· + ·) (Forms.add_mul _ _ _ _ _).symm (Forms.mul_add _ _ _ _ _).symm

/-- The operator exchanges even and odd forms. -/
theorem totalSign_koszulOp (hm : m ∈ S.cochains (ExteriorAlgebra ℂ M)) :
    Forms.totalSign (exteriorSign M) (koszulOp ρ r m) =
      -koszulOp ρ r (Forms.totalSign (exteriorSign M) m) := by
  have h₁ : Forms.totalSign (exteriorSign M) (S.ce (exteriorAction ρ) m) =
      -S.ce (exteriorAction ρ) (Forms.totalSign (exteriorSign M) m) :=
    totalSign_ceOn (exteriorAction_rational h.rational) (fun g v => involute_map _ v) hm
  have h₂ : Forms.totalSign (exteriorSign M) (contract r m) =
      -contract r (Forms.totalSign (exteriorSign M) m) := funext fun T => funext fun z => by
    have e := involute_contractLeft (r z) (m T z)
    simp only [Forms.totalSign, contract, Forms.signedMap, Pi.neg_apply, map_smul,
      AlgHom.toLinearMap_apply, e, smul_neg]
  rw [koszulOp, Forms.totalSign_add, h₁, h₂, koszulOp, neg_add]

/-- The operator raises the degree `t` by one. -/
theorem koszulOp_weight (hm : m ∈ S.cochains (ExteriorAlgebra ℂ M)) {p : ℕ}
    (hw : ∀ s T z, m T (strongIncl G n ℓ s • z) = ((monomialWeight G T s : ℂ) * s.2.2.2 ^ p) •
      exteriorAction ρ (strongIncl G n ℓ s) (m T z)) (s : StrongGroup G n ℓ)
    (T : Finset (Root n ℓ)) (z : S.Point) : koszulOp ρ r m T (strongIncl G n ℓ s • z) =
      ((monomialWeight G T s : ℂ) * s.2.2.2 ^ (p + 1)) •
        exteriorAction ρ (strongIncl G n ℓ s) (koszulOp ρ r m T z) := by
  have hρ := exteriorAction_rational h.rational
  have hT (T : Finset (Root n ℓ)) : (∏ a ∈ T, (rootWeight G a s : ℂ)) = monomialWeight G T s := by
    simp [monomialWeight]
  have e₁ : weightC (exteriorAction ρ) s (⟨m, hm⟩ : S.cochains _) =
      ((s.2.2.2 : ℂ) ^ p)⁻¹ • ⟨m, hm⟩ := Subtype.ext <| funext fun T => funext fun z => by
    have := hw s T ((strongIncl G n ℓ s)⁻¹ • z)
    rw [smul_inv_smul] at this
    rw [coe_weightC, hT]
    show _ = ((s.2.2.2 : ℂ) ^ p)⁻¹ • m T z
    rw [this, mul_comm, mul_smul, inv_smul_smul₀ (pow_ne_zero _ (Units.ne_zero _))]
  have e₂ := congrArg (fun x : S.cochains _ => x.1 T (strongIncl G n ℓ s • z))
    ((ceC_weightC hρ s ⟨m, hm⟩).symm.trans (congrArg (ceC hρ) e₁))
  have e₃ : S.ce (exteriorAction ρ) m T (strongIncl G n ℓ s • z) =
      ((monomialWeight G T s : ℂ) * s.2.2.2 ^ (p + 1)) •
        exteriorAction ρ (strongIncl G n ℓ s) (S.ce (exteriorAction ρ) m T z) := by
    rw [map_smul] at e₂
    replace e₂ : (s.2.2.2 : ℂ) • (∏ a ∈ T, (rootWeight G a s : ℂ)) •
      exteriorAction ρ (strongIncl G n ℓ s) (S.ce (exteriorAction ρ) m T
        ((strongIncl G n ℓ s)⁻¹ • strongIncl G n ℓ s • z)) =
      ((s.2.2.2 : ℂ) ^ p)⁻¹ • S.ce (exteriorAction ρ) m T (strongIncl G n ℓ s • z) := e₂
    rw [inv_smul_smul, hT, eq_comm, inv_smul_eq_iff₀ (pow_ne_zero _ (Units.ne_zero _)), smul_smul,
      smul_smul] at e₂
    rw [e₂]
    congr 1
    ring
  have e₄ : contract r m T (strongIncl G n ℓ s • z) =
      ((monomialWeight G T s : ℂ) * s.2.2.2 ^ (p + 1)) •
        exteriorAction ρ (strongIncl G n ℓ s) (contract r m T z) := by
    simp only [contract, Forms.signedMap, hw, map_smul, h.contractLeft_smul, smul_smul]
    congr 1
    simp [strongIncl]
    ring
  have hk (z : S.Point) : koszulOp ρ r m T z = S.ce (exteriorAction ρ) m T z + contract r m T z :=
    rfl
  rw [hk, hk, e₃, e₄, map_add, smul_add]

/-- The operator is natural. -/
theorem koszulOp_map {ρ' : Representation ℂ (EquivGroup G n ℓ) M'} {r' : S.Point → Module.Dual ℂ M'}
    (hρ' : IsRationalRep R₀ ρ') {J : M →ₗ[ℂ] M'} (hJ : ∀ g v, J (ρ g v) = ρ' g (J v))
    (hr : ∀ z v, r' z (J v) = r z v) (hm : m ∈ S.cochains (ExteriorAlgebra ℂ M)) :
    koszulOp ρ' r' (fun T z => ExteriorAlgebra.map J (m T z)) =
      fun T z => ExteriorAlgebra.map J (koszulOp ρ r m T z) := by
  have hL (g : EquivGroup G n ℓ) (w : ExteriorAlgebra ℂ M) :
      ExteriorAlgebra.map J (exteriorAction ρ g w) =
        exteriorAction ρ' g (ExteriorAlgebra.map J w) := by
    have e : (ExteriorAlgebra.map J).comp (ExteriorAlgebra.map (ρ g)) =
        (ExteriorAlgebra.map (ρ' g)).comp (ExteriorAlgebra.map J) := by
      rw [ExteriorAlgebra.map_comp_map, ExteriorAlgebra.map_comp_map]
      exact congrArg _ (LinearMap.ext (hJ g))
    exact AlgHom.congr_fun e w
  have hp (x : Finset (Root n ℓ) → S.Point → ExteriorAlgebra ℂ M) :
      pullForm 1 id (ExteriorAlgebra.map J).toLinearMap x =
        fun T z => ExteriorAlgebra.map J (x T z) := funext fun T => funext fun z => by simp
  have h₁ : (fun T z => ExteriorAlgebra.map J (S.ce (exteriorAction ρ) m T z)) =
      S.ce (exteriorAction ρ') fun T z => ExteriorAlgebra.map J (m T z) := by
    have e := pullForm_ceOn (S := S) (Q := S) (φ := id) (L := (ExteriorAlgebra.map J).toLinearMap)
      (κ := 1) (θ := 1) (c := 1) (exteriorAction_rational h.rational) (exteriorAction_rational hρ')
      (fun a ha => ha) (fun a => by simp) (fun a j _ _ => by simp) (fun a t u => by simp)
      (fun a t w => by simpa using hL _ w) Finset.univ hm
    rwa [hp, hp, one_smul] at e
  have h₂ : contract r' (fun T z => ExteriorAlgebra.map J (m T z)) =
      fun T z => ExteriorAlgebra.map J (contract r m T z) := funext fun T => funext fun z => by
    simp only [contract, Forms.signedMap, FurtherTheorems.ReducedOdd.contractLeft_map, map_smul,
      show r' z ∘ₗ J = r z from LinearMap.ext (hr z)]
  rw [koszulOp, ← h₁, h₂]
  exact funext fun T => funext fun z => (map_add (ExteriorAlgebra.map J) _ _).symm

end IsLinearFamily

/-- The contraction with linear forms and the multiplication by a form, as a field of operators. -/
def elementField (r : S.Point → Module.Dual ℂ M)
    (Ω : Finset (Root n ℓ) → S.Point → ExteriorAlgebra ℂ M) :
    S.Field (ExteriorAlgebra ℂ M) (ExteriorAlgebra ℂ M) :=
  (Forms.single ∅ fun z => CliffordAlgebra.contractLeft (r z)) +
    fun T z => LinearMap.mulLeft ℂ (Ω T z)

theorem elementField_empty (z : S.Point) (w : ExteriorAlgebra ℂ M) :
    elementField r Ω ∅ z w = CliffordAlgebra.contractLeft (r z) w + Ω ∅ z * w := by
  rw [elementField, Pi.add_apply, Forms.single_apply_self]
  rfl

theorem elementField_of_ne {T : Finset (Root n ℓ)} (hT : T ≠ ∅) (z : S.Point)
    (w : ExteriorAlgebra ℂ M) : elementField r Ω T z w = Ω T z * w := by
  rw [elementField, Pi.add_apply, Forms.single_apply_ne hT, zero_add]
  rfl

/-- The total operator of this field. -/
theorem totalOp_elementField (m : Finset (Root n ℓ) → S.Point → ExteriorAlgebra ℂ M) :
    S.totalOp (exteriorAction ρ) (exteriorSign M) (elementField r Ω) m =
      koszulOp ρ r m + wedge Ω m := by
  rw [totalOp, elementField, add_act, act_single_empty CliffordAlgebra.involute_involute fun z w =>
    involute_contractLeft (r z) w, ← add_assoc]
  congr 1
  funext T z
  refine Finset.sum_congr rfl fun U _ => congrArg _ ?_
  have h (k : ℕ) (v : ExteriorAlgebra ℂ M) : (conjParity (exteriorSign M) (exteriorSign M) ^ k)
      (LinearMap.mulLeft ℂ v) = LinearMap.mulLeft ℂ ((exteriorSign M ^ k) v) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', Module.End.mul_apply, ih, pow_succ', Module.End.mul_apply]
      refine LinearMap.ext fun w => ?_
      simp
  rw [h]
  rfl

/-- The square of the product with an odd form vanishes. -/
theorem wedge_wedge_self (hodd : Forms.totalSign (exteriorSign M) Ω = -Ω) :
    wedge Ω (wedge Ω m) = 0 := by
  have h := Forms.mul_assoc' (LinearMap.mul ℂ (ExteriorAlgebra ℂ M)) (LinearMap.mul ℂ _)
    (LinearMap.mul ℂ _) (LinearMap.mul ℂ _) (exteriorSign M) (exteriorSign M) (exteriorSign M)
    (fun a b c => mul_assoc a b c) (fun a b => map_mul CliffordAlgebra.involute a b) Ω Ω m
  exact h.symm.trans ((congrArg (wedge · m) (wedge_self hodd)).trans (Forms.zero_mul _ _ _))

/-- The square of the total operator of an odd form. -/
theorem totalOp_totalOp_elementField (h : IsLinearFamily ρ r)
    (hΩ : Ω ∈ S.cochains (ExteriorAlgebra ℂ M)) (hodd : Forms.totalSign (exteriorSign M) Ω = -Ω)
    (hF : koszulOp ρ r Ω = Forms.single ∅ fun z => algebraMap ℂ _ (F z))
    (hm : m ∈ S.cochains (ExteriorAlgebra ℂ M)) :
    S.totalOp (exteriorAction ρ) (exteriorSign M) (elementField r Ω)
        (S.totalOp (exteriorAction ρ) (exteriorSign M) (elementField r Ω) m) =
      S.potentialMul F m := by
  have hw : wedge Ω m ∈ S.cochains _ := mul_mem_cochains _ _ hΩ hm
  have h₁ : koszulOp ρ r (wedge Ω m) = S.potentialMul F m - wedge Ω (koszulOp ρ r m) := by
    rw [h.koszulOp_wedge hΩ hm, hodd, hF, sub_eq_add_neg]
    refine congrArg₂ (· + ·) ((Forms.single_empty_mul _ _ _ _).trans ?_) (Forms.neg_mul _ _ _ _)
    funext T z
    have e : exteriorSign M (algebraMap ℂ _ (F z)) = (1 : ℂ) • algebraMap ℂ _ (F z) := by simp
    rw [pow_apply_of_eq_smul e, one_pow, one_smul, LinearMap.mul_apply', ← Algebra.smul_def]
    rfl
  have h₂ : wedge Ω (koszulOp ρ r m + wedge Ω m) = wedge Ω (koszulOp ρ r m) + wedge Ω (wedge Ω m) :=
    Forms.mul_add _ _ _ _ _
  rw [totalOp_elementField, totalOp_elementField, h.koszulOp_add (h.koszulOp_mem hm) hw,
    h.koszulOp_koszulOp hm, h₁, h₂, wedge_wedge_self hodd]
  abel

/-- The factorization of an odd form with values in the exterior algebra that the Koszul operator
maps to the potential. -/
def elementFactorization (h : IsLinearFamily ρ r) (hΩ : Ω ∈ S.cochains (ExteriorAlgebra ℂ M))
    (hodd : Forms.totalSign (exteriorSign M) Ω = -Ω)
    (hweight : ∀ s T z, Ω T (strongIncl G n ℓ s • z) =
      ((monomialWeight G T s : ℂ) * s.2.2.2) • exteriorAction ρ (strongIncl G n ℓ s) (Ω T z))
    (hF : koszulOp ρ r Ω = Forms.single ∅ fun z => algebraMap ℂ _ (F z))
    (hΦ : ∃ (N : ℕ) (Φ : ℕ → Submodule ℂ (ExteriorAlgebra ℂ M)), Φ 0 = ⊤ ∧ Φ N = ⊥ ∧ Antitone Φ ∧
      (∀ k g, ∀ w ∈ Φ k, exteriorAction ρ g w ∈ Φ k) ∧ (∀ k, ∀ w ∈ Φ k, exteriorSign M w ∈ Φ k) ∧
        ∀ T : Finset (Root n ℓ), T ≠ ∅ → ∀ z k, ∀ w ∈ Φ k, Ω T z * w ∈ Φ (k + 1)) :
    MixedFactorization S F where
  carrier := ExteriorAlgebra ℂ M
  rep := exteriorAction ρ
  rational := exteriorAction_rational h.rational
  sign := exteriorSign M
  sign_sign := CliffordAlgebra.involute_involute
  sign_rep _ := involute_map _
  diff := elementField r Ω
  homogeneous :=
    { regular := fun T w => by
        have hT := linearMap_comp_mem_regularMaps (LinearMap.mulRight ℂ w) (hΩ T)
        by_cases h0 : T = ∅
        · subst h0
          simp only [elementField_empty]
          exact add_mem (h.contractLeft_mem w) hT
        · simp only [elementField_of_ne h0]
          exact hT
      parity := fun T z w => by
        have hT : exteriorSign M (Ω T z * w) =
            (-1 : ℂ) ^ (T.card + 1) • (Ω T z * exteriorSign M w) :=
          (map_mul CliffordAlgebra.involute _ _).trans
            ((congrArg (· * _) (exteriorSign_of_odd hodd T z)).trans (smul_mul_assoc _ _ _))
        rw [add_comm, ← Nat.cast_add_one, zpow_natCast]
        by_cases h0 : T = ∅
        · subst h0
          rw [elementField_empty, elementField_empty, map_add, hT, smul_add]
          refine congrArg (· + _) ((involute_contractLeft _ w).trans ?_)
          simp
        · rw [elementField_of_ne h0, elementField_of_ne h0, hT]
      equivariant := fun s T z w => by
        have hT : Ω T (strongIncl G n ℓ s • z) * exteriorAction ρ (strongIncl G n ℓ s) w =
            ((monomialWeight G T s : ℂ) * s.2.2.2) •
              exteriorAction ρ (strongIncl G n ℓ s) (Ω T z * w) := by
          rw [hweight, smul_mul_assoc]
          exact congrArg _ (map_mul (ExteriorAlgebra.map _) _ _).symm
        rw [zpow_one]
        by_cases h0 : T = ∅
        · subst h0
          rw [elementField_empty, elementField_empty, map_add, hT, smul_add, h.contractLeft_smul]
          simp [strongIncl]
        · rw [elementField_of_ne h0, elementField_of_ne h0, hT] }
  filtered := by
    obtain ⟨N, Φ, h0, hN, hanti, hrep, hsign, hmul⟩ := hΦ
    exact ⟨N, Φ, h0, hN, hanti, hrep, hsign, fun T hT z k w hw => by
      rw [elementField_of_ne hT]
      exact hmul T hT z k w hw⟩
  total_total _ := totalOp_totalOp_elementField h hΩ hodd hF

end FurtherNotions.OblomkovRozansky
