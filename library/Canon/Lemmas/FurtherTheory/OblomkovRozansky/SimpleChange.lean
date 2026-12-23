/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.RegularCharacter
import Canon.Lemmas.StatementNotions.OblomkovRozansky.KoszulPresentation
import Canon.Lemmas.StatementNotions.OblomkovRozansky.StrictKoszul

/-!
# Koszul matrices with one change of a generator

If one simple root of the unipotent radicals changes the generator `θ_p` of a Koszul matrix by a
multiple of `θ_q`, all others fixing the generators, and the columns are invariant under this
action, then the exterior algebra with the Koszul differential and this single correction is an
equivariant factorization.

## Main definitions

* `FurtherTheory.changedKoszul`: the factorization of such a matrix.
-/

noncomputable section

open MatrixFactorization OblomkovRozansky

namespace FurtherTheory

variable {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {n ℓ : ℕ} {S : BorelSpace G R₀ n ℓ}
  {F : S.Point → ℂ} {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The derivative of a function times a vector that the radicals fix. -/
theorem lie_smul_fixed {W : Type*} [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ (EquivGroup G n ℓ) W} {r : Root n ℓ} {w : W}
    (hw : ∀ t, ρ (rootSubgroup r t) w = w) {φ : S.Point → ℂ} (hφ : φ ∈ S.ring) :
    S.lie ρ r (fun z => φ z • w) =
      fun z => S.lie (1 : Representation ℂ (EquivGroup G n ℓ) ℂ) r φ z • w := by
  have h := curveDeriv_linearMap
    (LinearMap.pi fun z => (LinearMap.toSpanSingleton ℂ W w).comp (LinearMap.proj z) :
      (S.Point → ℂ) →ₗ[ℂ] S.Point → W)
    (BorelSpace.curve_mem isRationalRep_trivial r (regularMaps_complex.2 hφ))
  refine Eq.trans ?_ h
  rw [BorelSpace.lie]
  congr 1
  funext t z
  simp [hw]

/-- The change `θ_p ↦ θ_q`, as a derivation of the exterior algebra. -/
def generatorChange (p q : ι) : ExteriorAlgebra ℂ (ι → ℂ) →ₗ[ℂ] ExteriorAlgebra ℂ (ι → ℂ) :=
  LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ (Pi.single q 1)) ∘ₗ
    CliffordAlgebra.contractLeft (LinearMap.proj p)

omit [Fintype ι] in
theorem generatorChange_apply (p q : ι) (v : ExteriorAlgebra ℂ (ι → ℂ)) :
    generatorChange p q v = ExteriorAlgebra.ι ℂ (Pi.single q 1) *
      CliffordAlgebra.contractLeft (LinearMap.proj p) v :=
  rfl

/-- The commutator of the Koszul differential with a change of a generator. -/
theorem koszulMap_generatorChange (a b : ι → ℂ) (p q : ι) (v : ExteriorAlgebra ℂ (ι → ℂ)) :
    koszulMap a b (generatorChange p q v) - generatorChange p q (koszulMap a b v) =
      koszulMap (Pi.single q (-a p)) (Pi.single p (b q)) v := by
  let e := ExteriorAlgebra.ι ℂ (Pi.single q 1 : ι → ℂ)
  let π : Module.Dual ℂ (ι → ℂ) := LinearMap.proj p
  let β : Module.Dual ℂ (ι → ℂ) := ∑ k, b k • LinearMap.proj k
  have h1 : ExteriorAlgebra.ι ℂ a * e = -(e * ExteriorAlgebra.ι ℂ a) :=
    eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _)
  have hβ : β (Pi.single q 1) = b q := by
    simp [β, Pi.single_apply]
  have h2 : (∑ k, (Pi.single p (b q) : ι → ℂ) k • LinearMap.proj k : Module.Dual ℂ (ι → ℂ)) =
      b q • π := by
    rw [Finset.sum_eq_single p (fun k _ hk => by simp [hk]) fun h => absurd (Finset.mem_univ p) h,
      Pi.single_eq_same]
  have h3 : ExteriorAlgebra.ι ℂ (Pi.single q (-a p) : ι → ℂ) = -a p • e := by
    rw [← map_smul, ← Pi.single_smul, smul_eq_mul, mul_one]
  have h4 : ∀ x w, CliffordAlgebra.contractLeft π (ExteriorAlgebra.ι ℂ x * w) =
      x p • w - ExteriorAlgebra.ι ℂ x * CliffordAlgebra.contractLeft π w := fun x w =>
    CliffordAlgebra.contractLeft_ι_mul _ _ _
  have h5 : ∀ w, CliffordAlgebra.contractLeft β (e * w) =
      b q • w - e * CliffordAlgebra.contractLeft β w := fun w =>
    (CliffordAlgebra.contractLeft_ι_mul _ _ _).trans (by rw [hβ])
  have h6 : CliffordAlgebra.contractLeft π (CliffordAlgebra.contractLeft β v) =
      -CliffordAlgebra.contractLeft β (CliffordAlgebra.contractLeft π v) :=
    CliffordAlgebra.contractLeft_comm _ _ _
  show ExteriorAlgebra.ι ℂ a * (e * CliffordAlgebra.contractLeft π v) +
      CliffordAlgebra.contractLeft β (e * CliffordAlgebra.contractLeft π v) -
    e * CliffordAlgebra.contractLeft π (ExteriorAlgebra.ι ℂ a * v +
      CliffordAlgebra.contractLeft β v) =
    ExteriorAlgebra.ι ℂ _ * v + CliffordAlgebra.contractLeft _ v
  rw [h2, h3, map_add, h4, h5, h6, ← mul_assoc, h1, map_smul, LinearMap.smul_apply]
  simp only [mul_add, mul_sub, mul_neg, neg_mul, mul_smul_comm, smul_mul_assoc, neg_smul, mul_assoc]
  abel

omit [Fintype ι] in
theorem involute_generatorChange (p q : ι) (v : ExteriorAlgebra ℂ (ι → ℂ)) :
    CliffordAlgebra.involute (generatorChange p q v) =
      generatorChange p q (CliffordAlgebra.involute v) := by
  have h : CliffordAlgebra.involute (ExteriorAlgebra.ι ℂ (Pi.single q 1 : ι → ℂ)) =
      -ExteriorAlgebra.ι ℂ (Pi.single q 1 : ι → ℂ) := CliffordAlgebra.involute_ι _
  show CliffordAlgebra.involute (ExteriorAlgebra.ι ℂ (Pi.single q 1 : ι → ℂ) *
    CliffordAlgebra.contractLeft (LinearMap.proj p) v) = _
  rw [map_mul, h, involute_contractLeft, neg_mul_neg]
  rfl

omit [Fintype ι] in
theorem generatorChange_exteriorRep {c : ι → EquivGroup G n ℓ →* ℂˣ} (p q : ι)
    (h : EquivGroup G n ℓ) (v : ExteriorAlgebra ℂ (ι → ℂ)) :
    (c q h : ℂ) • generatorChange p q (exteriorRep c h v) =
      (c p h : ℂ) • exteriorRep c h (generatorChange p q v) := by
  let g := LinearMap.mulLeft ℂ fun k => (c k h : ℂ)
  have h1 : ExteriorAlgebra.map g (ExteriorAlgebra.ι ℂ (Pi.single q 1)) =
      (c q h : ℂ) • ExteriorAlgebra.ι ℂ (Pi.single q 1 : ι → ℂ) := by
    rw [ExteriorAlgebra.map_apply_ι, ← map_smul]
    congr 1
    funext k
    rcases eq_or_ne k q with rfl | hk
    · simp [g]
    · simp [g, hk]
  have h2 : (LinearMap.proj p : (ι → ℂ) →ₗ[ℂ] ℂ) ∘ₗ g = (c p h : ℂ) • LinearMap.proj p :=
    LinearMap.ext fun x => rfl
  show (c q h : ℂ) • (ExteriorAlgebra.ι ℂ (Pi.single q 1 : ι → ℂ) *
      CliffordAlgebra.contractLeft (LinearMap.proj p) (ExteriorAlgebra.map g v)) =
    (c p h : ℂ) • ExteriorAlgebra.map g (ExteriorAlgebra.ι ℂ (Pi.single q 1 : ι → ℂ) *
      CliffordAlgebra.contractLeft (LinearMap.proj p) v)
  rw [contractLeft_map, h2, map_mul, h1, map_smul, LinearMap.smul_apply, map_smul,
    mul_smul_comm, smul_mul_assoc, smul_comm]

/-- The Koszul differential as a combination of products and contractions. -/
theorem koszulMap_eq_sum (a b : ι → ℂ) (v : ExteriorAlgebra ℂ (ι → ℂ)) :
    koszulMap a b v = ∑ k, a k • (ExteriorAlgebra.ι ℂ (Pi.single k 1) * v) +
      ∑ k, b k • CliffordAlgebra.contractLeft (LinearMap.proj k) v := by
  have h : a = ∑ k, a k • Pi.single k 1 := by
    funext k
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [koszulMap, h]
  simp [Finset.sum_mul]

omit [Fintype ι] [DecidableEq ι] in
/-- Regular characters of the generators are trivial on the root subgroups. -/
theorem exteriorRep_rootSubgroup {c : ι → EquivGroup G n ℓ →* ℂˣ}
    (hc : ∀ k, (fun h => (c k h : ℂ)) ∈ equivGroupRing R₀ n ℓ) (r : Root n ℓ) (t : ℂ)
    (w : ExteriorAlgebra ℂ (ι → ℂ)) : exteriorRep c (rootSubgroup r t) w = w := by
  have h : characterAction c (rootSubgroup r t) = LinearMap.id :=
    LinearMap.ext fun x => funext fun k => by
      simp [characterAction, character_rootSubgroup (hc k)]
  show ExteriorAlgebra.map _ w = w
  rw [h, ExteriorAlgebra.map_id]
  rfl

/-- Where the radicals fix the generators, they act on the Koszul differential by its columns. -/
theorem lie_koszulMap {c : ι → EquivGroup G n ℓ →* ℂˣ}
    (hc : ∀ k, (fun h => (c k h : ℂ)) ∈ equivGroupRing R₀ n ℓ) {a b : ι → S.Point → ℂ}
    (ha : ∀ k, a k ∈ S.ring) (hb : ∀ k, b k ∈ S.ring) (r : Root n ℓ)
    (v : ExteriorAlgebra ℂ (ι → ℂ)) :
    S.lie (exteriorRep c) r (fun z => koszulMap (fun k => a k z) (fun k => b k z) v) = fun z =>
      koszulMap (fun k => S.lie (1 : Representation ℂ (EquivGroup G n ℓ) ℂ) r (a k) z)
        (fun k => S.lie (1 : Representation ℂ (EquivGroup G n ℓ) ℂ) r (b k) z) v := by
  have hρ := exteriorRep_rational hc
  have hfix := exteriorRep_rootSubgroup hc r
  have h1 : (fun z => koszulMap (fun k => a k z) (fun k => b k z) v) =
      (∑ k, fun z => a k z • (ExteriorAlgebra.ι ℂ (Pi.single k 1) * v)) +
        ∑ k, fun z => b k z • CliffordAlgebra.contractLeft (LinearMap.proj k) v := by
    funext z
    simp [koszulMap_eq_sum]
  have m1 : ∀ k, (fun z => a k z • (ExteriorAlgebra.ι ℂ (Pi.single k 1) * v)) ∈
      regularMaps S.ring (ExteriorAlgebra ℂ (ι → ℂ)) := fun k => smul_vec_mem_regularMaps (ha k) _
  have m2 : ∀ k, (fun z => b k z • CliffordAlgebra.contractLeft (LinearMap.proj k) v) ∈
      regularMaps S.ring (ExteriorAlgebra ℂ (ι → ℂ)) := fun k => smul_vec_mem_regularMaps (hb k) _
  rw [h1, BorelSpace.lie_add hρ r (sum_mem fun k _ => m1 k) (sum_mem fun k _ => m2 k),
    BorelSpace.lie_sum hρ r _ _ fun k _ => m1 k, BorelSpace.lie_sum hρ r _ _ fun k _ => m2 k]
  funext z
  simp [koszulMap_eq_sum, lie_smul_fixed (fun t => hfix t _) (ha _),
    lie_smul_fixed (fun t => hfix t _) (hb _)]

/-- A field with values at one set of roots is homogeneous when its operators are. -/
theorem isHomogeneous_single {W W' : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup W']
    [Module ℂ W'] {ρ : Representation ℂ (EquivGroup G n ℓ) W} {σ : W →ₗ[ℂ] W}
    {ρ' : Representation ℂ (EquivGroup G n ℓ) W'} {σ' : W' →ₗ[ℂ] W'} {d : ℤ}
    {A : Finset (Root n ℓ)} {L : S.Point → W →ₗ[ℂ] W'}
    (hreg : ∀ w, (fun z => L z w) ∈ regularMaps S.ring W')
    (hpar : ∀ z w, σ' (L z w) = (-1 : ℂ) ^ (d + A.card) • L z (σ w))
    (heq : ∀ s z w, L (strongIncl G n ℓ s • z) (ρ (strongIncl G n ℓ s) w) =
      ((monomialWeight G A s : ℂ) * (s.2.2.2 : ℂ) ^ d) • ρ' (strongIncl G n ℓ s) (L z w)) :
    S.IsHomogeneous ρ σ ρ' σ' d (Forms.single A L) where
  regular T w := by
    by_cases h : T = A
    · subst h
      simpa only [Forms.single_apply_self] using hreg w
    · simp only [Forms.single_apply_ne h]
      exact Submodule.zero_mem _
  parity T z w := by
    by_cases h : T = A
    · subst h
      simpa only [Forms.single_apply_self] using hpar z w
    · simp [Forms.single_apply_ne h]
  equivariant s T z w := by
    by_cases h : T = A
    · subst h
      simpa only [Forms.single_apply_self] using heq s z w
    · simp [Forms.single_apply_ne h]

/-- The Koszul differential with the correction that changes `θ_p` by `κ θ_q` along `r`. -/
def changedField (a b : ι → S.Point → ℂ) (κ : S.Point → ℂ) (p q : ι) (r : Root n ℓ) :
    S.Field (ExteriorAlgebra ℂ (ι → ℂ)) (ExteriorAlgebra ℂ (ι → ℂ)) :=
  Forms.single ∅ (fun z => koszulMap (fun k => a k z) fun k => b k z) +
    Forms.single {r} fun z => κ z • generatorChange p q

theorem changedField_empty (a b : ι → S.Point → ℂ) (κ : S.Point → ℂ) (p q : ι) (r : Root n ℓ)
    (z : S.Point) :
    changedField a b κ p q r ∅ z = koszulMap (fun k => a k z) fun k => b k z := by
  rw [changedField, Pi.add_apply, Pi.add_apply, Forms.single_apply_self,
    Forms.single_apply_ne (Finset.singleton_ne_empty r).symm, Pi.zero_apply, add_zero]

theorem changedField_of_ne (a b : ι → S.Point → ℂ) (κ : S.Point → ℂ) (p q : ι) (r : Root n ℓ)
    {T : Finset (Root n ℓ)} (hT : T ≠ ∅) (z : S.Point) :
    changedField a b κ p q r T z = if T = {r} then κ z • generatorChange p q else 0 := by
  rw [changedField, Pi.add_apply, Pi.add_apply, Forms.single_apply_ne hT, Pi.zero_apply, zero_add]
  split_ifs with h
  · rw [h, Forms.single_apply_self]
  · rw [Forms.single_apply_ne h, Pi.zero_apply]

section OneRoot

variable {W W' : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']
  {ρ : Representation ℂ (EquivGroup G n ℓ) W} {σ : W →ₗ[ℂ] W}
  {ρ' : Representation ℂ (EquivGroup G n ℓ) W'} {σ' : W' →ₗ[ℂ] W'} {r : Root n ℓ}

/-- An odd field with one correction acts on a form that has no others. -/
theorem act_two {A B : S.Point → W →ₗ[ℂ] W'} (hσ : ∀ w, σ (σ w) = w)
    (hodd : ∀ z w, σ' (A z w) = -A z (σ w)) (u w : S.Point → W) :
    S.act σ σ' (Forms.single ∅ A + Forms.single {r} B) (Forms.single ∅ u + Forms.single {r} w) =
      Forms.single ∅ (fun z => A z (u z)) + Forms.single {r} fun z => B z (u z) - A z (w z) := by
  have hconj : ∀ z w, (conjParity σ σ' ^ 1) (A z) w = -A z w := fun z w => by
    rw [pow_one, conjParity_apply, hodd, hσ]
  rw [BorelSpace.act, Forms.add_mul, Forms.mul_add, Forms.mul_add, Forms.mul_single,
    Forms.mul_single, Forms.mul_single, Forms.mul_single]
  simp only [Finset.disjoint_empty_left, Finset.disjoint_empty_right, if_true, Finset.card_empty,
    Finset.card_singleton, Finset.empty_union, Finset.union_empty, Finset.disjoint_singleton,
    ne_eq, not_true_eq_false, if_false, add_zero, Forms.shuffle_empty_left,
    Forms.shuffle_empty_right, one_smul, pow_zero, LinearMap.id_apply, Module.End.one_apply, hconj]
  funext T z
  rcases eq_or_ne T ∅ with rfl | h0
  · simp [Forms.single]
  rcases eq_or_ne T {r} with rfl | h2
  · simp [Forms.single, sub_eq_neg_add]
  · simp [Forms.single_apply_ne h0, Forms.single_apply_ne h2]

/-- The Chevalley–Eilenberg differential of such a form that the other roots fix. -/
theorem ce_two (hρ : IsRationalRep R₀ ρ) (hr : IsEmpty {j : Fin n // r.row < j ∧ j < r.col})
    {u w : S.Point → W} (hu : u ∈ regularMaps S.ring W) (hw : w ∈ regularMaps S.ring W)
    (lu : ∀ t ≠ r, S.lie ρ t u = 0) (lw : ∀ t ≠ r, S.lie ρ t w = 0) :
    S.ce ρ (Forms.single ∅ u + Forms.single {r} w) = Forms.single {r} (S.lie ρ r u) := by
  have h0 : ∀ (t : Root n ℓ) (A : Finset (Root n ℓ)),
      Forms.ext t (Forms.single A (0 : S.Point → W)) = 0 := fun t A => by
    funext T y
    simp [Forms.ext_apply, Forms.single]
  have e1 : ∑ t ∈ Finset.univ.filter fun t : Root n ℓ => t.copy ∈ Finset.univ,
      Forms.ext t (Forms.single ∅ (S.lie ρ t u)) = Forms.single {r} (S.lie ρ r u) := by
    rw [Finset.sum_eq_single r (fun t _ ht => ?_) fun h => absurd (by simp) h,
      Forms.single_singleton]
    rw [lu t ht, h0]
  have e2 : S.ceOn ρ Finset.univ (Forms.single {r} w) = 0 := by
    rw [Forms.single_singleton, BorelSpace.ceOn_ext_single_empty r (Finset.mem_univ _)]
    refine (sub_eq_self.2 (Fintype.sum_empty _)).trans (Finset.sum_eq_zero fun t _ => ?_)
    rcases eq_or_ne t r with rfl | ht
    · funext T y
      simp [Forms.ext_apply]
    · rw [lw t ht, h0]
      funext T y
      simp [Forms.ext_apply]
  rw [BorelSpace.ce, BorelSpace.ceOn_add hρ (BorelSpace.single_mem_cochains ∅ hu)
    (BorelSpace.single_mem_cochains {r} hw), BorelSpace.ceOn_single_empty, e1, e2, add_zero]

/-- The total of a differential with one correction on such a form. -/
theorem totalOp_two (hρ : IsRationalRep R₀ ρ) (hσ : ∀ w, σ (σ w) = w)
    (hr : IsEmpty {j : Fin n // r.row < j ∧ j < r.col}) {D N : S.Point → W →ₗ[ℂ] W}
    (hodd : ∀ z w, σ (D z w) = -D z (σ w)) {u w : S.Point → W} (hu : u ∈ regularMaps S.ring W)
    (hw : w ∈ regularMaps S.ring W) (lu : ∀ t ≠ r, S.lie ρ t u = 0)
    (lw : ∀ t ≠ r, S.lie ρ t w = 0) :
    S.totalOp ρ σ (Forms.single ∅ D + Forms.single {r} N)
        (Forms.single ∅ u + Forms.single {r} w) =
      Forms.single ∅ (fun z => D z (u z)) +
        Forms.single {r} fun z => S.lie ρ r u z + N z (u z) - D z (w z) := by
  rw [BorelSpace.totalOp, ce_two hρ hr hu hw lu lw, act_two hσ hodd]
  funext T z
  rcases eq_or_ne T ∅ with rfl | h0
  · simp [Forms.single]
  rcases eq_or_ne T {r} with rfl | h2
  · simp [Forms.single, add_sub_assoc]
  · simp [Forms.single_apply_ne h0, Forms.single_apply_ne h2]

omit [Module ℂ W] in
/-- A constant is such a form. -/
theorem const_eq_two (r : Root n ℓ) (v : W) : (Forms.single ∅ fun _ : S.Point => v) =
    Forms.single ∅ (fun _ => v) + Forms.single {r} fun _ => (0 : W) := by
  funext T z
  simp [Forms.single]
  split_ifs <;> rfl

end OneRoot

/-- The columns `a` and `b` have the weights of the generators and `a · b = F`, and they are
invariant when the simple root `r` changes `θ_p` by `κ θ_q` and all others fix the generators. -/
structure IsInvariantMatrix (F : S.Point → ℂ) (a b : ι → S.Point → ℂ)
    (c : ι → EquivGroup G n ℓ →* ℂˣ) (κ : S.Point → ℂ) (p q : ι) (r : Root n ℓ) : Prop where
  ne : p ≠ q
  simple : IsEmpty {j : Fin n // r.row < j ∧ j < r.col}
  character_mem : ∀ k, (fun h => (c k h : ℂ)) ∈ equivGroupRing R₀ n ℓ
  left_mem : ∀ k, a k ∈ S.ring
  right_mem : ∀ k, b k ∈ S.ring
  change_mem : κ ∈ S.ring
  left_weight : ∀ k s z, a k (strongIncl G n ℓ s • z) =
    s.2.2.2 * c k (strongIncl G n ℓ s) * a k z
  right_weight : ∀ k s z, c k (strongIncl G n ℓ s) * b k (strongIncl G n ℓ s • z) =
    s.2.2.2 * b k z
  change_weight : ∀ s z, κ (strongIncl G n ℓ s • z) * c p (strongIncl G n ℓ s) =
    monomialWeight G {r} s * s.2.2.2 * c q (strongIncl G n ℓ s) * κ z
  left_lie : ∀ t k, S.lie (1 : Representation ℂ (EquivGroup G n ℓ) ℂ) t (a k) =
    if t = r ∧ k = q then -(κ * a p) else 0
  right_lie : ∀ t k, S.lie (1 : Representation ℂ (EquivGroup G n ℓ) ℂ) t (b k) =
    if t = r ∧ k = p then κ * b q else 0
  change_lie : ∀ t ≠ r, S.lie (1 : Representation ℂ (EquivGroup G n ℓ) ℂ) t κ = 0
  sum_mul : ∀ z, ∑ k, a k z * b k z = F z

namespace IsInvariantMatrix

variable {a b : ι → S.Point → ℂ} {c : ι → EquivGroup G n ℓ →* ℂˣ} {κ : S.Point → ℂ} {p q : ι}
  {r : Root n ℓ}

theorem isHomogeneous (h : IsInvariantMatrix F a b c κ p q r) :
    S.IsHomogeneous (exteriorRep c) CliffordAlgebra.involute.toLinearMap (exteriorRep c)
      CliffordAlgebra.involute.toLinearMap 1 (changedField a b κ p q r) := by
  refine BorelSpace.IsHomogeneous.add
    (isHomogeneous_single (koszulMap_mem_regularMaps h.left_mem h.right_mem)
      (fun z v => ?_) fun s z v => ?_)
    (isHomogeneous_single (fun v => smul_vec_mem_regularMaps h.change_mem _)
      (fun z v => ?_) fun s z v => ?_)
  · simpa using involute_koszulMap (fun k => a k z) (fun k => b k z) v
  · simpa using koszulMap_exteriorRep (fun k => h.left_weight k s z)
      (fun k => h.right_weight k s z) v
  · simpa using congrArg (κ z • ·) (involute_generatorChange p q v)
  · refine (smul_right_inj (Units.ne_zero (c q (strongIncl G n ℓ s)))).1 ?_
    show (c q _ : ℂ) • κ (strongIncl G n ℓ s • z) • generatorChange p q _ =
      (c q _ : ℂ) • _ • exteriorRep c _ (κ z • generatorChange p q v)
    rw [smul_comm, generatorChange_exteriorRep, map_smul, smul_smul, smul_smul, smul_smul,
      h.change_weight]
    congr 1
    rw [zpow_one]
    ring

/-- The derivatives of the Koszul differential are its commutators with the correction. -/
theorem lie_koszulMap_apply (h : IsInvariantMatrix F a b c κ p q r) (t : Root n ℓ)
    (v : ExteriorAlgebra ℂ (ι → ℂ)) :
    S.lie (exteriorRep c) t (fun z => koszulMap (fun k => a k z) (fun k => b k z) v) =
      if t = r then fun z =>
        koszulMap (fun k => a k z) (fun k => b k z) (κ z • generatorChange p q v) -
          κ z • generatorChange p q (koszulMap (fun k => a k z) (fun k => b k z) v)
      else 0 := by
  have h1 : ∀ (x : ℂ) (a' b' : ι → ℂ), koszulMap (x • a') (x • b') v = x • koszulMap a' b' v :=
    fun x a' b' => by simp [koszulMap_eq_sum, Finset.smul_sum, smul_smul]
  rw [lie_koszulMap h.character_mem h.left_mem h.right_mem]
  funext z
  split_ifs with ht
  · show _ = koszulMap _ _ (κ z • generatorChange p q v) -
      κ z • generatorChange p q (koszulMap _ _ v)
    rw [map_smul, ← smul_sub, koszulMap_generatorChange, ← h1]
    congr 2 <;> funext k
    · by_cases hk : k = q <;> simp [h.left_lie, ht, hk]
    · by_cases hk : k = p <;> simp [h.right_lie, ht, hk]
  · simp [h.left_lie, h.right_lie, ht, koszulMap_eq_sum]

/-- The derivatives of the correction along the other roots vanish. -/
theorem lie_change_apply (h : IsInvariantMatrix F a b c κ p q r) {t : Root n ℓ} (ht : t ≠ r)
    (v : ExteriorAlgebra ℂ (ι → ℂ)) :
    S.lie (exteriorRep c) t (fun z => κ z • generatorChange p q v) = 0 := by
  refine (lie_smul_fixed (exteriorRep_rootSubgroup h.character_mem t · _) h.change_mem).trans ?_
  rw [h.change_lie t ht]
  funext z
  simp

/-- The total operator on constants. -/
theorem total_const (h : IsInvariantMatrix F a b c κ p q r) (v : ExteriorAlgebra ℂ (ι → ℂ)) :
    S.totalOp (exteriorRep c) CliffordAlgebra.involute.toLinearMap (changedField a b κ p q r)
        (Forms.single ∅ fun _ => v) =
      Forms.single ∅ (fun z => koszulMap (fun k => a k z) (fun k => b k z) v) +
        Forms.single {r} fun z => κ z • generatorChange p q v := by
  have hl : ∀ t, S.lie (exteriorRep c) t (fun _ : S.Point => v) = 0 := fun t => by
    rw [BorelSpace.lie, show (fun x => S.mapRep (exteriorRep c) (rootSubgroup t x) fun _ => v) =
      fun _ => fun _ => v from funext fun x => funext fun y => by
        simp [exteriorRep_rootSubgroup h.character_mem]]
    exact curveDeriv_const _
  have hl0 : ∀ t, S.lie (exteriorRep c) t (fun _ : S.Point => 0) = 0 := fun t => by
    rw [BorelSpace.lie, show (fun x => S.mapRep (exteriorRep c) (rootSubgroup t x) fun _ => 0) =
      fun _ => fun _ => 0 from funext fun x => funext fun y => by simp]
    exact curveDeriv_const _
  rw [const_eq_two r v, changedField, totalOp_two (exteriorRep_rational h.character_mem)
    CliffordAlgebra.involute_involute h.simple (fun z w => involute_koszulMap _ _ w)
    (const_mem_regularMaps v) (const_mem_regularMaps 0) (fun t _ => hl t) fun t _ => hl0 t, hl]
  simp

theorem total_total_const (h : IsInvariantMatrix F a b c κ p q r)
    (v : ExteriorAlgebra ℂ (ι → ℂ)) :
    S.totalOp (exteriorRep c) CliffordAlgebra.involute.toLinearMap (changedField a b κ p q r)
        (S.totalOp (exteriorRep c) CliffordAlgebra.involute.toLinearMap (changedField a b κ p q r)
          (Forms.single ∅ fun _ => v)) = S.potentialMul F (Forms.single ∅ fun _ => v) := by
  rw [h.total_const, changedField, totalOp_two (exteriorRep_rational h.character_mem)
    CliffordAlgebra.involute_involute h.simple (fun z w => involute_koszulMap _ _ w)
    (koszulMap_mem_regularMaps h.left_mem h.right_mem v) (smul_vec_mem_regularMaps h.change_mem _)
    (fun t ht => (h.lie_koszulMap_apply t v).trans (if_neg ht)) fun t ht => h.lie_change_apply ht v,
    h.lie_koszulMap_apply, if_pos rfl]
  funext T z
  have hsq : koszulMap (fun k => a k z) (fun k => b k z)
      (koszulMap (fun k => a k z) (fun k => b k z) v) = F z • v :=
    (CliffordAlgebra.wedge_add_contract_sq _ _ v).trans (by
      rw [← h.sum_mul z]
      simp [mul_comm])
  rcases eq_or_ne T ∅ with rfl | h0
  · simp [BorelSpace.potentialMul, Forms.single, hsq]
  rcases eq_or_ne T {r} with rfl | h2
  · simp [BorelSpace.potentialMul, Forms.single]
  · simp [BorelSpace.potentialMul, Forms.single_apply_ne h0, Forms.single_apply_ne h2]

end IsInvariantMatrix

section Factorization

variable {a b : ι → S.Point → ℂ} {c : ι → EquivGroup G n ℓ →* ℂˣ} {κ : S.Point → ℂ} {p q : ι}
  {r : Root n ℓ}

/-- The factorization of a Koszul matrix whose generator `θ_p` a simple root `r` changes by
`κ θ_q`. -/
def changedKoszul (h : IsInvariantMatrix F a b c κ p q r) : MixedFactorization S F where
  carrier := ExteriorAlgebra ℂ (ι → ℂ)
  rep := exteriorRep c
  rational := exteriorRep_rational h.character_mem
  sign := CliffordAlgebra.involute.toLinearMap
  sign_sign := CliffordAlgebra.involute_involute
  sign_rep := fun h v => involute_map _ v
  diff := changedField a b κ p q r
  homogeneous := h.isHomogeneous
  filtered := by
    let K : Submodule ℂ (ExteriorAlgebra ℂ (ι → ℂ)) :=
      LinearMap.ker (LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ (Pi.single q 1)))
    have hK : ∀ w, w ∈ K ↔ ExteriorAlgebra.ι ℂ (Pi.single q 1) * w = 0 := fun w => Iff.rfl
    have hrep : ∀ h, ∀ w ∈ K, exteriorRep c h w ∈ K := fun h w hw => by
      have h1 : exteriorRep c h (ExteriorAlgebra.ι ℂ (Pi.single q 1) * w) =
          (c q h : ℂ) • (ExteriorAlgebra.ι ℂ (Pi.single q 1) * exteriorRep c h w) := by
        have e : characterAction c h (Pi.single q 1) = (c q h : ℂ) • (Pi.single q 1 : ι → ℂ) := by
          funext k
          rcases eq_or_ne k q with rfl | hk
          · simp [characterAction]
          · simp [characterAction, hk]
        show ExteriorAlgebra.map _ (_ * w) = _
        rw [map_mul, ExteriorAlgebra.map_apply_ι, e, map_smul, smul_mul_assoc]
        rfl
      rw [(hK w).1 hw, map_zero] at h1
      exact (hK _).2 ((smul_eq_zero.1 h1.symm).resolve_left (Units.ne_zero _))
    have hsign : ∀ w ∈ K, CliffordAlgebra.involute w ∈ K := fun w hw => by
      have h1 : CliffordAlgebra.involute (ExteriorAlgebra.ι ℂ (Pi.single q 1) * w) =
          -(ExteriorAlgebra.ι ℂ (Pi.single q 1) * CliffordAlgebra.involute w) := by
        rw [map_mul, show CliffordAlgebra.involute (ExteriorAlgebra.ι ℂ (Pi.single q 1 : ι → ℂ)) =
          -ExteriorAlgebra.ι ℂ (Pi.single q 1) from CliffordAlgebra.involute_ι _, neg_mul]
      rw [(hK w).1 hw, map_zero] at h1
      exact (hK _).2 (neg_eq_zero.1 h1.symm)
    refine ⟨2, fun k => if k = 0 then ⊤ else if k = 1 then K else ⊥, rfl, rfl, fun i j hij => ?_,
      fun k h w hw => ?_, fun k w hw => ?_, fun T hT z k w hw => ?_⟩
    · beta_reduce
      split_ifs <;> first | exact le_top | exact bot_le | exact le_rfl | omega
    · beta_reduce at hw ⊢
      split_ifs at hw ⊢ with h0 h1
      · exact Submodule.mem_top
      · exact hrep h w hw
      · rw [(Submodule.mem_bot ℂ).1 hw, map_zero]
        exact Submodule.zero_mem _
    · beta_reduce at hw ⊢
      split_ifs at hw ⊢ with h0 h1
      · exact Submodule.mem_top
      · exact hsign w hw
      · rw [(Submodule.mem_bot ℂ).1 hw, map_zero]
        exact Submodule.zero_mem _
    · rw [changedField_of_ne _ _ _ _ _ _ hT]
      split_ifs
      swap
      · exact Submodule.zero_mem _
      refine Submodule.smul_mem _ _ ?_
      rcases k with _ | _ | k
      · refine (hK _).2 ?_
        show ExteriorAlgebra.ι ℂ (Pi.single q 1 : ι → ℂ) * (ExteriorAlgebra.ι ℂ (Pi.single q 1) *
          CliffordAlgebra.contractLeft (LinearMap.proj p) w) = 0
        rw [← mul_assoc, ExteriorAlgebra.ι_sq_zero, zero_mul]
      · have h1 : CliffordAlgebra.contractLeft (LinearMap.proj p)
            (ExteriorAlgebra.ι ℂ (Pi.single q 1 : ι → ℂ) * w) =
              (Pi.single q 1 : ι → ℂ) p • w - generatorChange p q w :=
          CliffordAlgebra.contractLeft_ι_mul _ _ _
        rw [(hK w).1 hw, map_zero, Pi.single_eq_of_ne h.ne, zero_smul, zero_sub] at h1
        exact neg_eq_zero.1 h1.symm
      · rw [(Submodule.mem_bot ℂ).1 hw, map_zero]
        exact Submodule.zero_mem _
  total_total :=
    EquivariantFactorization.total_total_of_const (exteriorRep_rational h.character_mem)
      CliffordAlgebra.involute_involute h.isHomogeneous.regular h.isHomogeneous.parity
      h.total_total_const

theorem changedKoszul_congr {a' b' : ι → S.Point → ℂ} {κ' : S.Point → ℂ}
    (h : IsInvariantMatrix F a b c κ p q r) (h' : IsInvariantMatrix F a' b' c κ' p q r)
    (ha : a = a') (hb : b = b') (hκ : κ = κ') : changedKoszul h = changedKoszul h' := by
  subst ha hb hκ
  rfl

/-- It is presented by the two columns, with this change of the generators as its correction. -/
theorem exists_presentation_changedKoszul (h : IsInvariantMatrix F a b c κ p q r) :
    ∃ P : KoszulPresentation a b (fun h => LinearMap.mulLeft ℂ fun k => (c k h : ℂ))
        (changedKoszul h),
      P.HasCorrections (Forms.single {r} fun z => κ z • generatorChange p q) := by
  refine ⟨.ofDiff (LinearEquiv.refl _ _) (fun _ _ => rfl) (fun _ => rfl) fun z v =>
      LinearMap.congr_fun (changedField_empty a b κ p q r z) v,
    fun T hT z v => LinearMap.congr_fun ((changedField_of_ne a b κ p q r hT z).trans ?_) v⟩
  split_ifs with h
  · rw [h, Forms.single_apply_self]
  · rw [Forms.single_apply_ne h]
    rfl

end Factorization

section Monomials

variable {ι : Type} [Fintype ι] [LinearOrder ι] {p q : ι}

/-- The change of a generator takes no monomial to a multiple of itself. -/
theorem repr_generatorChange (hpq : p ≠ q) (R : Finset ι) :
    (Pi.basisFun ℂ ι).ExteriorAlgebra.repr
      (generatorChange p q ((Pi.basisFun ℂ ι).ExteriorAlgebra R)) R = 0 := by
  have h1 : CliffordAlgebra.contractLeft (LinearMap.proj p) ((Pi.basisFun ℂ ι).ExteriorAlgebra R) =
      _ := ExteriorMonomial.contractLeft_basis (Pi.basisFun ℂ ι) p R
  have h2 := ExteriorMonomial.ι_mul_basis (Pi.basisFun ℂ ι) q (R.erase p)
  rw [Pi.basisFun_apply] at h2
  rw [generatorChange_apply, h1]
  split_ifs with h
  · rw [mul_smul_comm, h2]
    split_ifs
    · simp
    · have hR : insert q (R.erase p) ≠ R := fun e => by
        have h3 := e ▸ h
        simp [hpq] at h3
      simp [hR]
  · simp

/-- With such a change alone no monomial goes to a multiple of itself. -/
theorem KoszulPresentation.isNormalised_of_change {a b : ι → S.Point → ℂ}
    {ρ : EquivGroup G n ℓ → (ι → ℂ) →ₗ[ℂ] (ι → ℂ)} {X : MixedFactorization S F}
    {κ : S.Point → ℂ} {r : Root n ℓ} {P : KoszulPresentation a b ρ X}
    (h : P.HasCorrections (Forms.single {r} fun z => κ z • generatorChange p q))
    (hpq : p ≠ q) (R : Finset ι) : P.IsNormalised R := by
  intro t z
  rw [h _ (Finset.singleton_ne_empty t), LinearEquiv.symm_apply_apply]
  rcases eq_or_ne t r with rfl | ht
  · rw [Forms.single_apply_self, LinearMap.smul_apply, map_smul, Finsupp.smul_apply,
      repr_generatorChange hpq, smul_zero]
  · rw [Forms.single_apply_ne (by simpa using ht)]
    simp

end Monomials

end FurtherTheory
