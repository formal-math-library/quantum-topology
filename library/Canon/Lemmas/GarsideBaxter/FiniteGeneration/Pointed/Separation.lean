/-
Skew primitive elements are separated by linear forms.
-/
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Pointed.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Coalgebra.Convolution
import Mathlib.Tactic.LinearCombination

/-!
# Skew primitive elements are separated by linear forms

For linear forms `φ`, `ξ`, `ψ` on a coalgebra with `ξ` zero on group-like elements, the product
`φ ξ ψ` takes the value `φ g * ξ y * ψ h` at an element with `Δ y = y ⊗ h + g ⊗ y`.  So elements
`y` with distinct pairs `(g, h)` are independent modulo the group-like elements.

## Main statements

* `GarsideBaxter.FiniteGeneration.Pointed.convMul_convMul_apply_skew`: that value.
* `GarsideBaxter.FiniteGeneration.Pointed.linearIndependent_sumElim`: a criterion for the
  independence of a family of skew primitive elements over a group.
* `GarsideBaxter.FiniteGeneration.Pointed.eq_smul_one_sub_of_mem_span`: a skew primitive element
  in the span of the group is a multiple of `1 - g`.
-/

noncomputable section

open TensorProduct WithConv Coalgebra

namespace GarsideBaxter.FiniteGeneration.Pointed

variable {k C : Type*} [Field k] [AddCommGroup C] [Module k C] [Coalgebra k C]

/-- The convolution product is pointwise at a group-like element. -/
theorem convMul_apply_groupLike (φ ψ : WithConv (C →ₗ[k] k)) {g : C}
    (hg : comul (R := k) g = g ⊗ₜ g) : (φ * ψ) g = φ g * ψ g := by
  simp [LinearMap.convMul_apply, hg]

/-- The convolution product at a skew primitive element. -/
theorem convMul_apply_skew (φ ψ : WithConv (C →ₗ[k] k)) {g h y : C}
    (hy : comul (R := k) y = y ⊗ₜ h + g ⊗ₜ y) : (φ * ψ) y = φ y * ψ h + φ g * ψ y := by
  simp [LinearMap.convMul_apply, hy]

/-- The value of `φ ξ ψ` at a `(g, h)` skew primitive element, for `ξ` zero at `g` and `h`. -/
theorem convMul_convMul_apply_skew (φ ξ ψ : WithConv (C →ₗ[k] k)) {g h y : C}
    (hg : comul (R := k) g = g ⊗ₜ g) (hy : comul (R := k) y = y ⊗ₜ h + g ⊗ₜ y)
    (hξg : ξ g = 0) (hξh : ξ h = 0) : (φ * ξ * ψ) y = φ g * ξ y * ψ h := by
  rw [convMul_apply_skew _ _ hy, convMul_apply_skew _ _ hy, convMul_apply_groupLike _ _ hg, hξg,
    hξh]
  ring

variable {A Γ : Type*} [Ring A] [Bialgebra k A]

section group

variable [CommGroup Γ] {group : Γ →* A}

/-- Distinct group-like elements of an injective family are independent. -/
theorem linearIndependent_group (hgl : ∀ a, IsGroupLikeElem k (group a))
    (hinj : Function.Injective group) : LinearIndependent k group :=
  (linearIndepOn_isGroupLikeElem (R := k) (A := A)).linearIndependent.comp
    (fun a => ⟨group a, hgl a⟩) fun _ _ h => hinj (congrArg Subtype.val h)

/-- A functional that is one at one group-like element and zero at the others. -/
theorem exists_dual_group (hgl : ∀ a, IsGroupLikeElem k (group a))
    (hinj : Function.Injective group) (a : Γ) :
    ∃ φ : WithConv (A →ₗ[k] k), φ (group a) = 1 ∧ ∀ b, b ≠ a → φ (group b) = 0 := by
  have hli := linearIndependent_group hgl hinj
  obtain ⟨φ, hφ⟩ := LinearMap.exists_extend (Finsupp.lapply a ∘ₗ hli.repr)
  have key : ∀ b, φ (group b) = Finsupp.single b (1 : k) a := fun b => by
    have h := LinearMap.congr_fun hφ ⟨group b, Submodule.subset_span ⟨b, rfl⟩⟩
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hli.repr_eq_single b ⟨group b, _⟩ rfl] at h
    simpa using h
  exact ⟨toConv φ, by simpa using key a, fun b hb => by simpa [hb] using key b⟩

/-- A group element times a skew primitive element is skew primitive. -/
theorem comul_group_mul (hgl : ∀ a, IsGroupLikeElem k (group a)) {g a : Γ} {x : A}
    (hx : comul (R := k) x = x ⊗ₜ 1 + group g ⊗ₜ x) :
    comul (R := k) (group a * x) =
      (group a * x) ⊗ₜ group a + group (a * g) ⊗ₜ (group a * x) := by
  rw [Bialgebra.comul_mul, (hgl a).comul_eq_tmul_self, hx, mul_add,
    Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, map_mul]

variable {ι : Type*} {deg : ι → Γ} {x : ι → A}

/-- A form zero on the group sees only one degree of a combination of skew primitive elements. -/
theorem exists_form_apply (hgl : ∀ a, IsGroupLikeElem k (group a))
    (hinj : Function.Injective group)
    (hx : ∀ i, comul (R := k) (x i) = x i ⊗ₜ 1 + group (deg i) ⊗ₜ x i) (a g : Γ)
    (ξ : WithConv (A →ₗ[k] k)) (hξ : ∀ b, ξ (group b) = 0) :
    ∃ θ : WithConv (A →ₗ[k] k), (∀ b, θ (group b) = 0) ∧
      (∀ i, deg i = g → θ (group a * x i) = ξ (group a * x i)) ∧
      ∀ b i, ¬(b = a ∧ deg i = g) → θ (group b * x i) = 0 := by
  obtain ⟨φ, hφ, hφ'⟩ := exists_dual_group hgl hinj (a * g)
  obtain ⟨ψ, hψ, hψ'⟩ := exists_dual_group hgl hinj a
  refine ⟨φ * ξ * ψ, fun b => ?_, fun i hi => ?_, fun b i h => ?_⟩
  · rw [convMul_apply_groupLike _ _ (hgl b).comul_eq_tmul_self,
      convMul_apply_groupLike _ _ (hgl b).comul_eq_tmul_self, hξ, mul_zero, zero_mul]
  · rw [convMul_convMul_apply_skew φ ξ ψ (hgl _).comul_eq_tmul_self (comul_group_mul hgl (hx i))
      (hξ _) (hξ _), hi, hφ, hψ, one_mul, mul_one]
  · rw [convMul_convMul_apply_skew φ ξ ψ (hgl _).comul_eq_tmul_self (comul_group_mul hgl (hx i))
      (hξ _) (hξ _)]
    by_cases hb : b = a
    · subst hb
      rw [hφ' _ fun h' => h ⟨rfl, mul_left_cancel h'⟩, zero_mul, zero_mul]
    · rw [hψ' b hb, mul_zero]

omit [Bialgebra k A] in
/-- The span of the group is kept by its elements. -/
theorem mem_span_group_of_group_mul_mem [Algebra k A] (a : Γ) {y : A}
    (hy : group a * y ∈ Submodule.span k (Set.range group)) :
    y ∈ Submodule.span k (Set.range group) := by
  have hle : (Submodule.span k (Set.range group)).map (LinearMap.mulLeft k (group a⁻¹)) ≤
      Submodule.span k (Set.range group) := by
    rw [Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨b, rfl⟩, rfl⟩
    exact Submodule.subset_span ⟨a⁻¹ * b, map_mul group _ _⟩
  have h := hle (Submodule.mem_map_of_mem hy)
  rwa [LinearMap.mulLeft_apply, ← mul_assoc, ← map_mul group, inv_mul_cancel, map_one group,
    one_mul] at h

/-- In a relation between skew primitive elements and the group, the part of each degree lies
in the span of the group. -/
theorem sum_mem_span_of_relation [Fintype ι] [DecidableEq ι] [DecidableEq Γ]
    (hgl : ∀ a, IsGroupLikeElem k (group a))
    (hinj : Function.Injective group)
    (hx : ∀ i, comul (R := k) (x i) = x i ⊗ₜ 1 + group (deg i) ⊗ₜ x i) {t : Finset (Γ × ι)}
    {c : Γ × ι → k} (hc : ∀ p ∉ t, c p = 0) {v : A}
    (hv : v ∈ Submodule.span k (Set.range group))
    (hsum : v + ∑ p ∈ t, c p • (group p.1 * x p.2) = 0) (a g : Γ) :
    ∑ i, (if deg i = g then c (a, i) else 0) • x i ∈ Submodule.span k (Set.range group) := by
  refine mem_span_group_of_group_mul_mem a ?_
  rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff (W := Submodule.span k _)]
  intro ξ hξ
  rw [Submodule.mem_dualAnnihilator] at hξ
  obtain ⟨θ, hθ, hθ₁, hθ₂⟩ := exists_form_apply hgl hinj hx a g (toConv ξ)
    fun b => hξ _ (Submodule.subset_span ⟨b, rfl⟩)
  have hθv : θ.ofConv v = 0 := by
    have hle : Submodule.span k (Set.range group) ≤ LinearMap.ker θ.ofConv := by
      rw [Submodule.span_le]
      rintro _ ⟨b, rfl⟩
      exact hθ b
    exact hle hv
  have h0 := congrArg θ.ofConv hsum
  rw [map_add, hθv, zero_add, map_sum, map_zero] at h0
  simp only [map_smul, smul_eq_mul] at h0
  rw [Finset.mul_sum, map_sum]
  set emb : ι ↪ Γ × ι := ⟨fun i => (a, i), fun i j hij => congrArg Prod.snd hij⟩
  rw [Finset.sum_subset (Finset.subset_union_left (s₂ := Finset.univ.map emb))
      fun p _ hp => by rw [hc p hp, zero_mul],
    ← Finset.sum_subset (Finset.subset_union_right (s₁ := t)) fun p _ hp => ?_,
    Finset.sum_map] at h0
  · refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h0
    rw [mul_smul_comm, map_smul, smul_eq_mul]
    change _ = c (a, i) * θ (group a * x i)
    by_cases hi : deg i = g
    · rw [hθ₁ i hi, if_pos hi]
    · rw [hθ₂ a i fun h' => hi h'.2, if_neg hi, zero_mul, mul_zero]
  · rw [hθ₂ p.1 p.2 fun h' => hp (Finset.mem_map.2 ⟨p.2, Finset.mem_univ _,
      Prod.ext h'.1.symm rfl⟩), mul_zero]

/-- **Independence over the group.**  A family of skew primitive elements is independent over a
group of group-like elements once, in each degree, no non-zero combination lies in the span of
the group. -/
theorem linearIndependent_sumElim [Fintype ι] (hgl : ∀ a, IsGroupLikeElem k (group a))
    (hinj : Function.Injective group)
    (hx : ∀ i, comul (R := k) (x i) = x i ⊗ₜ 1 + group (deg i) ⊗ₜ x i)
    (h : ∀ (g : Γ) (c : ι → k), (∀ i, deg i ≠ g → c i = 0) →
      ∑ i, c i • x i ∈ Submodule.span k (Set.range group) → c = 0) :
    LinearIndependent k (Sum.elim group fun p : Γ × ι => group p.1 * x p.2) := by
  classical
  rw [linearIndependent_iff']
  intro s c hs
  set cr : Γ × ι → k := fun p => if p ∈ s.toRight then c (Sum.inr p) else 0 with hcr
  have hsum : ∑ a ∈ s.toLeft, c (Sum.inl a) • group a +
      ∑ p ∈ s.toRight, cr p • (group p.1 * x p.2) = 0 := by
    rw [← hs]
    conv_rhs => rw [← Finset.toLeft_disjSum_toRight (u := s), Finset.sum_disjSum]
    exact congrArg₂ _ rfl (Finset.sum_congr rfl fun p hp => by rw [hcr]; simp [hp])
  have hzero : ∀ p : Γ × ι, cr p = 0 := by
    rintro ⟨a, i⟩
    have hd := h (deg i) (fun j => if deg j = deg i then cr (a, j) else 0)
      (fun j hj => if_neg hj)
      (sum_mem_span_of_relation hgl hinj hx (fun p hp => if_neg hp)
        (Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, rfl⟩))
        hsum a (deg i))
    simpa using congrFun hd i
  rw [Finset.sum_eq_zero (s := s.toRight) fun p _ => by rw [hzero p, zero_smul], add_zero] at hsum
  have hl := linearIndependent_iff'.1 (linearIndependent_group hgl hinj) _ _ hsum
  rintro (a | p) hp
  · exact hl a (Finset.mem_toLeft.2 hp)
  · simpa [hcr, hp] using hzero p

/-- A skew primitive element in the span of the group is a multiple of `1 - g`. -/
theorem eq_smul_one_sub_of_mem_span (hgl : ∀ a, IsGroupLikeElem k (group a))
    (hinj : Function.Injective group) {g : Γ} {w : A}
    (hw : comul (R := k) w = w ⊗ₜ 1 + group g ⊗ₜ w)
    (hmem : w ∈ Submodule.span k (Set.range group)) : ∃ c : k, w = c • (1 - group g) := by
  classical
  obtain ⟨d, hd⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hmem
  refine ⟨d 1, ?_⟩
  have hval : ∀ θ : WithConv (A →ₗ[k] k), θ w = ∑ b ∈ d.support, d b * θ (group b) :=
    fun θ => by rw [← hd]; simp [Finsupp.sum, map_sum]
  have hcoef : ∀ a (φ : WithConv (A →ₗ[k] k)), φ (group a) = 1 →
      (∀ b, b ≠ a → φ (group b) = 0) → φ w = d a := fun a φ hφ hφ' => by
    rw [hval, Finset.sum_eq_single a (fun b _ hb => by rw [hφ' b hb, mul_zero])
      fun hn => by rw [Finsupp.notMem_support_iff.1 hn, zero_mul], hφ, mul_one]
  have hsquare : ∀ a, ∃ φ : WithConv (A →ₗ[k] k), φ (group a) = 1 ∧
      (∀ b, b ≠ a → φ (group b) = 0) ∧ d a = d a * φ 1 + φ (group g) * d a := by
    intro a
    obtain ⟨φ, hφ, hφ'⟩ := exists_dual_group hgl hinj a
    refine ⟨φ, hφ, hφ', ?_⟩
    have h2 : (φ * φ) w = d a := hcoef a _
      (by rw [convMul_apply_groupLike _ _ (hgl a).comul_eq_tmul_self, hφ, mul_one])
      fun b hb => by
        rw [convMul_apply_groupLike _ _ (hgl b).comul_eq_tmul_self, hφ' b hb, zero_mul]
    rwa [convMul_apply_skew _ _ hw, hcoef a φ hφ hφ', eq_comm] at h2
  -- only `1` and `g` occur
  have hsupp : ∀ a, a ≠ 1 → a ≠ g → d a = 0 := by
    intro a h1 hag
    obtain ⟨φ, -, hφ', h2⟩ := hsquare a
    have h1' := hφ' 1 (Ne.symm h1)
    rw [map_one group] at h1'
    rw [h1', hφ' g (Ne.symm hag)] at h2
    simpa using h2
  obtain ⟨φ, hφ, hφ', h2⟩ := hsquare 1
  rw [map_one group] at hφ
  rw [← hd, Finsupp.sum]
  by_cases hg : g = 1
  · subst hg
    rw [map_one group, hφ, mul_one, one_mul] at h2
    have h1 : d 1 = 0 := by linear_combination -h2
    rw [h1, zero_smul]
    refine Finset.sum_eq_zero fun b _ => ?_
    by_cases hb : b = 1
    · rw [hb, h1, zero_smul]
    · rw [hsupp b hb hb, zero_smul]
  · obtain ⟨ψ, hψ, hψ'⟩ := exists_dual_group hgl hinj g
    have h3 : (ψ * φ) w = 0 := by
      rw [hval]
      refine Finset.sum_eq_zero fun b _ => ?_
      rw [convMul_apply_groupLike _ _ (hgl b).comul_eq_tmul_self]
      by_cases hb : b = g
      · subst hb
        rw [hφ' b hg, mul_zero, mul_zero]
      · rw [hψ' b hb, zero_mul, mul_zero]
    rw [convMul_apply_skew _ _ hw, hcoef g ψ hψ hψ',
      hcoef 1 φ (by rwa [map_one group]) hφ', hψ, hφ, one_mul, mul_one] at h3
    have hg1 : d g = -d 1 := by linear_combination h3
    rw [Finset.sum_subset (Finset.subset_union_left (s₂ := {1, g}))
        (fun b _ hb => by rw [Finsupp.notMem_support_iff.1 hb, zero_smul]),
      ← Finset.sum_subset (Finset.subset_union_right (s₁ := d.support) (s₂ := {1, g}))
        (fun b _ hb => by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
          rw [hsupp b hb.1 hb.2, zero_smul]),
      Finset.sum_pair (Ne.symm hg), map_one group, hg1, smul_sub, neg_smul, sub_eq_add_neg]

end group

end GarsideBaxter.FiniteGeneration.Pointed
