/-
The form of intersection numbers on relations, read from functionals.
-/
import Canon.Lemmas.Goeritz.Signature
import Canon.Lemmas.LinearAlgebra.MaslovCocycle
import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-!
# The form on relations, read from functionals

Let `α`, `β`, `γ` be families of vectors in a symplectic space which span Lagrangians, each `β i`
having a nonzero product with at most one `γ j`, and this product being `±1`.  A relation
`A + B + C = 0` with parts in the three spans gives the functional `x ↦ ω x A`.  It vanishes on the
`α i` and on each `β i` that is orthogonal to all `γ j`, and all functionals with these zeros arise
so.  The product of the last two parts of a relation is a form in the values of the functional on
the `β i` and `γ j`.  So minus the Maslov index of the spans is the signature of this form on the
space of values.

## Main definitions

* `FloerTheory.CobordismDegree.partnerForm`: the form in the values.
* `FloerTheory.CobordismDegree.IsPartnerPair`: the position of the families `β`, `γ`.

## Main results

* `FloerTheory.CobordismDegree.exists_relation`: functionals come from relations.
* `FloerTheory.CobordismDegree.partnerForm_eq`: the value of the form.
* `FloerTheory.CobordismDegree.sig_partnerForm`: the signature.
-/

open Module QuadraticMap LinearMap.BilinForm

noncomputable section

namespace FloerTheory.CobordismDegree

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V] [Fintype ι]
  {ω : LinearMap.BilinForm K V} {α β γ : ι → V}

/-- The form `((v, w), (v', w')) ↦ -∑ i, ∑ j, M i j * v i * w' j` of a matrix `M`. -/
def partnerForm (M : ι → ι → K) : LinearMap.BilinForm K ((ι → K) × (ι → K)) :=
  LinearMap.mk₂ K (fun p q => -∑ i, ∑ j, M i j * p.1 i * q.2 j)
    (fun p p' q => by simp [mul_add, add_mul, Finset.sum_add_distrib]; ring)
    (fun r p q => by simp [Finset.mul_sum, mul_left_comm, mul_assoc])
    (fun p q q' => by simp [mul_add, Finset.sum_add_distrib]; ring)
    fun r p q => by simp [Finset.mul_sum, mul_left_comm]

/-- The value of the form. -/
theorem partnerForm_apply (M : ι → ι → K) (p q : (ι → K) × (ι → K)) :
    partnerForm M p q = -∑ i, ∑ j, M i j * p.1 i * q.2 j := rfl

variable (ω β γ) in
/-- Each `β i` is orthogonal to all `γ j` but its partner, with which its product is `0`, `1` or
`-1`. -/
structure IsPartnerPair (σ : Equiv.Perm ι) : Prop where
  off : ∀ i j, j ≠ σ i → ω (β i) (γ j) = 0
  cube : ∀ i, ω (β i) (γ (σ i)) ^ 3 = ω (β i) (γ (σ i))

/-- **Functionals come from relations.**  A functional that vanishes on the `α i` and on each `β i`
orthogonal to all `γ j` is the product with the first part of a relation. -/
theorem exists_relation [FiniteDimensional K V] (hn : ω.Nondegenerate) (halt : ω.IsAlt)
    (hα : ω.orthogonal (Submodule.span K (Set.range α)) ≤ Submodule.span K (Set.range α))
    (hβ : ω.orthogonal (Submodule.span K (Set.range β)) ≤ Submodule.span K (Set.range β))
    {σ : Equiv.Perm ι} (h : IsPartnerPair ω β γ σ) {Φ : Dual K V} (hΦα : ∀ i, Φ (α i) = 0)
    (hΦβ : ∀ i, (∀ j, ω (β i) (γ j) = 0) → Φ (β i) = 0) :
    ∃ A ∈ Submodule.span K (Set.range α), ∃ B ∈ Submodule.span K (Set.range β),
      ∃ C ∈ Submodule.span K (Set.range γ), A + B + C = 0 ∧ ∀ x, Φ x = ω x A := by
  have hA : ∀ x, Φ x = ω x (-(ω.toDual hn).symm Φ) := fun x => by
    rw [map_neg, LinearMap.IsAlt.neg halt, apply_toDual_symm_apply]
  set A := -(ω.toDual hn).symm Φ
  have hAα : A ∈ Submodule.span K (Set.range α) := hα fun x hx => by
    refine Submodule.span_induction (p := fun x _ => ω x A = 0) ?_ (by simp)
      (fun x y _ _ hx hy => by simp [hx, hy]) (fun r x _ hx => by simp [hx]) hx
    rintro _ ⟨i, rfl⟩
    rw [← hA, hΦα]
  have hAs : A ∈ Submodule.span K (Set.range β) ⊔ Submodule.span K (Set.range γ) := by
    rw [← orthogonal_orthogonal hn halt.isRefl (_ ⊔ _)]
    intro x hx
    obtain ⟨r, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).1
      (hβ (orthogonal_le le_sup_left hx))
    have hr : ∀ i, r i * ω (β i) (γ (σ i)) = 0 := fun i => by
      have h0 := hx (γ (σ i)) (Submodule.mem_sup_right (Submodule.subset_span ⟨_, rfl⟩))
      rw [halt.isRefl.eq_iff, map_sum, LinearMap.sum_apply,
        Finset.sum_eq_single i (fun j _ hj => by
          rw [map_smul, LinearMap.smul_apply, h.off j _ fun e => hj (σ.injective e).symm,
            smul_zero]) fun hi => absurd (Finset.mem_univ i) hi] at h0
      simpa using h0
    show ω _ A = 0
    rw [← hA, map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [map_smul, smul_eq_mul]
    rcases mul_eq_zero.1 (hr i) with h0 | h0
    · rw [h0, zero_mul]
    · rw [hΦβ i fun j => ?_, mul_zero]
      rcases eq_or_ne j (σ i) with rfl | hj
      exacts [h0, h.off i j hj]
  obtain ⟨B, hB, C, hC, hBC⟩ := Submodule.mem_sup.1 hAs
  exact ⟨A, hAα, -B, neg_mem hB, -C, neg_mem hC, by rw [← hBC]; abel, hA⟩

/-- **The value of the form** on the functionals of two relations is the product of the second part
of one with the third part of the other. -/
theorem partnerForm_relation (halt : ω.IsAlt) (hβ : ∀ i j, ω (β i) (β j) = 0)
    (hγ : ∀ i j, ω (γ i) (γ j) = 0) {σ : Equiv.Perm ι} (h : IsPartnerPair ω β γ σ)
    {A B C A' B' C' : V} (hB : B ∈ Submodule.span K (Set.range β))
    (hC : C ∈ Submodule.span K (Set.range γ)) (e : A + B + C = 0)
    (hB' : B' ∈ Submodule.span K (Set.range β)) (hC' : C' ∈ Submodule.span K (Set.range γ))
    (e' : A' + B' + C' = 0) :
    partnerForm (fun i j => ω (β i) (γ j)) (fun i => ω (β i) A, fun j => ω (γ j) A)
      (fun i => ω (β i) A', fun j => ω (γ j) A') = ω B' C := by
  obtain ⟨r, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hB
  obtain ⟨t, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hC
  obtain ⟨r', rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hB'
  obtain ⟨t', rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hC'
  have hsum : ∀ i (f : ι → K), (∀ j, j ≠ σ i → f j = 0) → ∑ j, f j = f (σ i) := fun i f hf =>
    Finset.sum_eq_single _ (fun j _ => hf j) fun hi => absurd (Finset.mem_univ _) hi
  have hv : ∀ i, ω (β i) A = -(t (σ i) * ω (β i) (γ (σ i))) := fun i => by
    rw [show A = -(∑ j, r j • β j) - ∑ j, t j • γ j by rw [← sub_eq_zero, ← e]; abel, map_sub,
      map_neg, map_sum, map_sum, Finset.sum_eq_zero fun j _ => by rw [map_smul, hβ, smul_zero],
      hsum i _ fun j hj => by rw [map_smul, h.off i j hj, smul_zero], map_smul, smul_eq_mul]
    ring
  have hw : ∀ i, ω (γ (σ i)) A' = r' i * ω (β i) (γ (σ i)) := fun i => by
    rw [show A' = -(∑ j, r' j • β j) - ∑ j, t' j • γ j by rw [← sub_eq_zero, ← e']; abel, map_sub,
      map_neg, map_sum, map_sum, Finset.sum_eq_single i, Finset.sum_eq_zero fun j _ => by
        rw [map_smul, hγ, smul_zero], map_smul, smul_eq_mul, ← LinearMap.IsAlt.neg halt]
    · ring
    · intro j _ hj
      rw [map_smul, ← LinearMap.IsAlt.neg halt, h.off j _ fun e => hj (σ.injective e).symm,
        neg_zero, smul_zero]
    · exact fun hi => absurd (Finset.mem_univ i) hi
  rw [partnerForm_apply, map_sum ω, LinearMap.sum_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hsum i _ fun j hj => by rw [h.off i j hj, zero_mul, zero_mul], map_smul,
    LinearMap.smul_apply, map_sum, hsum i _ fun j hj => by rw [map_smul, h.off i j hj, smul_zero],
    map_smul, smul_eq_mul, smul_eq_mul]
  simp only [hv, hw]
  linear_combination (t (σ i) * r' i) * h.cube i

/-- **The signature.**  On the values of the functionals that vanish on the `α i` and on each `β i`
orthogonal to all `γ j`, the form has minus the Maslov index of the three spans as signature. -/
theorem sig_partnerForm {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {ω : LinearMap.BilinForm ℝ V} {α β γ : ι → V} (hn : ω.Nondegenerate) (halt : ω.IsAlt)
    (hα : ω.orthogonal (Submodule.span ℝ (Set.range α)) = Submodule.span ℝ (Set.range α))
    (hβ : ω.orthogonal (Submodule.span ℝ (Set.range β)) = Submodule.span ℝ (Set.range β))
    (hγ : ω.orthogonal (Submodule.span ℝ (Set.range γ)) = Submodule.span ℝ (Set.range γ))
    {σ : Equiv.Perm ι} (h : IsPartnerPair ω β γ σ) {R : Submodule ℝ ((ι → ℝ) × (ι → ℝ))}
    (hR : ∀ p, p ∈ R ↔ ∃ Φ : Dual ℝ V, (∀ i, Φ (α i) = 0) ∧
      (∀ i, (∀ j, ω (β i) (γ j) = 0) → Φ (β i) = 0) ∧ p = (fun i => Φ (β i), fun i => Φ (γ i))) :
    Goeritz.sig ((LinearMap.BilinMap.toQuadraticMap
        (partnerForm fun i j => ω (β i) (γ j))).restrict R) =
      -maslovIndexB ω (Submodule.span ℝ (Set.range α)) (Submodule.span ℝ (Set.range β))
        (Submodule.span ℝ (Set.range γ)) := by
  set La := Submodule.span ℝ (Set.range α)
  set Lb := Submodule.span ℝ (Set.range β)
  set Lc := Submodule.span ℝ (Set.range γ)
  have hiso : ∀ {δ : ι → V}, ω.orthogonal (Submodule.span ℝ (Set.range δ)) =
      Submodule.span ℝ (Set.range δ) → ∀ x ∈ Submodule.span ℝ (Set.range δ),
        ∀ y ∈ Submodule.span ℝ (Set.range δ), ω x y = 0 := fun hδ x hx y hy => by
    rw [← hδ] at hy
    exact hy x hx
  let ev : V →ₗ[ℝ] (ι → ℝ) × (ι → ℝ) :=
    (LinearMap.pi fun i => ω (β i)).prod (LinearMap.pi fun i => ω (γ i))
  let f : maslovDomain La Lb Lc →ₗ[ℝ] R :=
    (ev ∘ₗ LinearMap.fst ℝ V V ∘ₗ (maslovDomain La Lb Lc).subtype).codRestrict R fun p => by
      obtain ⟨⟨A, B⟩, hp⟩ := p
      simp only [maslovDomain, Submodule.mem_inf, Submodule.mem_prod, Submodule.mem_comap,
        LinearMap.add_apply, LinearMap.fst_apply, LinearMap.snd_apply] at hp
      refine (hR _).2 ⟨ω.flip A, fun i => hiso hα _ (Submodule.subset_span ⟨i, rfl⟩) _ hp.1.1,
        fun i hi => ?_, rfl⟩
      have h1 : ω (β i) (A + B) = 0 := by
        refine Submodule.span_induction (p := fun x _ => ω (β i) x = 0) ?_ (by simp)
          (fun x y _ _ hx hy => by simp [hx, hy]) (fun r x _ hx => by simp [hx]) hp.2
        rintro _ ⟨j, rfl⟩
        exact hi j
      rwa [map_add, hiso hβ _ (Submodule.subset_span ⟨i, rfl⟩) _ hp.1.2, add_zero] at h1
  have hf : Function.Surjective f := by
    rintro ⟨p, hp⟩
    obtain ⟨Φ, h1, h2, rfl⟩ := (hR p).1 hp
    obtain ⟨A, hA, B, hB, C, hC, e, hΦ⟩ := exists_relation hn halt hα.le hβ.le h h1 h2
    refine ⟨⟨(A, B), ?_⟩, Subtype.ext (Prod.ext (funext fun i => (hΦ _).symm)
      (funext fun i => (hΦ _).symm))⟩
    simp only [maslovDomain, Submodule.mem_inf, Submodule.mem_prod, Submodule.mem_comap,
      LinearMap.add_apply, LinearMap.fst_apply, LinearMap.snd_apply]
    exact ⟨⟨hA, hB⟩, eq_neg_of_add_eq_zero_left e ▸ neg_mem hC⟩
  rw [← Goeritz.sig_comp_of_surjective _ f hf, ← neg_eq_iff_eq_neg, ← Goeritz.sig_neg]
  refine congrArg Goeritz.sig (QuadraticMap.ext fun p => ?_)
  obtain ⟨⟨A, B⟩, hp⟩ := p
  have hp' := hp
  simp only [maslovDomain, Submodule.mem_inf, Submodule.mem_prod, Submodule.mem_comap,
    LinearMap.add_apply, LinearMap.fst_apply, LinearMap.snd_apply] at hp'
  have key := partnerForm_relation halt (fun i j => hiso hβ _ (Submodule.subset_span ⟨i, rfl⟩) _
    (Submodule.subset_span ⟨j, rfl⟩)) (fun i j => hiso hγ _ (Submodule.subset_span ⟨i, rfl⟩) _
    (Submodule.subset_span ⟨j, rfl⟩)) h hp'.1.2 (neg_mem hp'.2) (add_neg_cancel (A + B)) hp'.1.2
    (neg_mem hp'.2) (add_neg_cancel (A + B))
  rw [map_neg] at key
  exact neg_eq_iff_eq_neg.2 key

end FloerTheory.CobordismDegree
