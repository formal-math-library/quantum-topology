import Canon.Lemmas.InvariantTheory.MatrixInvariants
import Canon.Lemmas.InvariantTheory.PermutationKernel
import Mathlib.Algebra.FreeMonoid.Basic
import Mathlib.LinearAlgebra.Finsupp.Span

/-!
# Relations between traces of words in generic matrices

Let `K` be a field of characteristic zero.  A function `t` on a monoid with values in a
commutative `K`-algebra that is invariant under cyclic permutations, takes the value `n` at `1`
and satisfies the trace identity of degree `n + 1` satisfies every polynomial relation between
the traces of words in generic `n × n` matrices (`InvariantTheory.aeval_eq_zero_of_generic`).
-/

namespace InvariantTheory

open Equiv Finset Function Matrix MvPolynomial

universe u v w

section Naturality

variable {ι : Type u} [Fintype ι] {M : Type v} [Monoid M] {A : Type w} [CommMonoid A]
  {B : Type*} [CommMonoid B]

/-- Trace monomials commute with monoid maps of the values. -/
theorem map_permTrace (f : A →* B) (t : M → A) (ht : ∀ a b, t (a * b) = t (b * a)) (σ : Perm ι)
    (s : ι → M) :
    f (permTrace t ht σ s) =
      permTrace (fun a => f (t a)) (fun a b => congrArg f (ht a b)) σ s := by
  rw [permTrace, map_prod]
  refine Fintype.prod_congr _ _ fun q => ?_
  induction q using Quotient.inductionOn with
  | h c => rfl

/-- Trace monomials commute with monoid maps of the labels. -/
theorem permTrace_comp_hom {N : Type*} [Monoid N] (g : N →* M) (t : M → A)
    (ht : ∀ a b, t (a * b) = t (b * a)) (σ : Perm ι) (s : ι → N) :
    permTrace (t ∘ g) (fun a b => by simp only [Function.comp_apply, map_mul, ht]) σ s =
      permTrace t ht σ (g ∘ s) := by
  refine Fintype.prod_congr _ _ fun q => ?_
  induction q using Quotient.inductionOn with
  | h c =>
    change t (g (orbitProd σ s _ c)) = t (orbitProd σ (g ∘ s) _ c)
    rw [orbitProd, map_list_prod, List.map_map]
    rfl

/-- Two labellings with the same counts differ by a relabelling of the points. -/
theorem exists_equiv_of_sum_single_eq {κ : Type*} [Fintype κ] {β : Type*} {f : ι → β} {g : κ → β}
    (h : ∑ x, Finsupp.single (f x) 1 = ∑ y, Finsupp.single (g y) (1 : ℕ)) :
    ∃ e : ι ≃ κ, g ∘ e = f := by
  classical
  have hf : ∀ b, (∑ x, Finsupp.single (f x) (1 : ℕ)) b = Fintype.card {x // f x = b} := fun b => by
    rw [Finsupp.finsetSum_apply, Fintype.card_subtype, Finset.card_filter]
    exact Finset.sum_congr rfl fun x _ => Finsupp.single_apply
  have hg : ∀ b, (∑ x, Finsupp.single (g x) (1 : ℕ)) b = Fintype.card {x // g x = b} := fun b => by
    rw [Finsupp.finsetSum_apply, Fintype.card_subtype, Finset.card_filter]
    exact Finset.sum_congr rfl fun x _ => Finsupp.single_apply
  have he : ∀ b, {x // f x = b} ≃ {y // g y = b} := fun b =>
    Fintype.equivOfCardEq (by rw [← hf, ← hg, h])
  exact ⟨Equiv.ofFiberEquiv he, funext fun x => Equiv.ofFiberEquiv_map he x⟩

end Naturality

section Generic

variable {K : Type v} [Field K] {n : ℕ} {ι : Type u} [Fintype ι] {L : Type*}

variable (K n) in
/-- The generic matrix of a letter. -/
noncomputable def genMatrix (l : L) : Matrix (Fin n) (Fin n) (MvPolynomial (L × Fin n × Fin n) K) :=
  Matrix.of fun a b => X (l, a, b)

/-- The monomial of a letter, a row and a column at each point. -/
noncomputable def entryCount (s : ι → L) (i j : ι → Fin n) : L × Fin n × Fin n →₀ ℕ :=
  ∑ x, Finsupp.single (s x, i x, j x) 1

/-- A product of entries of generic matrices is a monomial. -/
theorem prod_genMatrix (s : ι → L) (i j : ι → Fin n) :
    ∏ x, genMatrix K n (s x) (i x) (j x) = monomial (entryCount s i j) 1 := by
  rw [entryCount, monomial_sum_one]
  rfl

variable [CharZero K] {M : Type*} [Monoid M] {A : Type w} [CommRing A] [Algebra K A]
  (t : M → A) (ht : ∀ a b, t (a * b) = t (b * a))
  (hF : ∀ w : Fin (n + 1) → M, ∑ π, (Perm.sign π : ℤ) • permTrace t ht π w = 0)
  (lab : L → M)

include hF in
/-- A relation between the trace monomials of one labelling in generic matrices holds for `t`. -/
theorem sum_permTrace_eq_zero_of_generic_labelling [DecidableEq ι] (s : ι → L) {x : Perm ι → K}
    (hx : ∑ σ, x σ • permTrace Matrix.trace trace_mul_comm σ (genMatrix K n ∘ s) = 0) :
    ∑ σ, x σ • permTrace t ht σ (lab ∘ s) = 0 := by
  classical
  let H : Finset (Perm ι) := Finset.univ.filter fun π => s ∘ π = s
  let x' : Perm ι → K := fun σ => ∑ π ∈ H, x (π.permCongr.symm σ)
  have hsum : ∀ {N : Type w} [AddCommGroup N] [Module K N] (F : Perm ι → N),
      ∑ σ, x' σ • F σ = ∑ π ∈ H, ∑ σ, x σ • F (π.permCongr σ) := by
    intro N _ _ F
    simp only [x', Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun π _ => ?_
    exact Fintype.sum_equiv π.permCongr.symm _ _ fun σ => by rw [Equiv.apply_symm_apply]
  have hker : ∑ σ, x' σ • permMatrix (n := n) K σ = 0 := by
    refine Matrix.ext fun i j => ?_
    rw [Matrix.sum_apply, Matrix.zero_apply]
    simp only [x', Finset.sum_smul]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm]
    have hreindex : ∀ π : Perm ι, ∑ σ, x (π.permCongr.symm σ) * permMatrix (n := n) K σ i j =
        ∑ σ, x σ * (if j ∘ π = (i ∘ π) ∘ σ then 1 else 0) := by
      intro π
      refine Fintype.sum_equiv π.permCongr.symm _ _ fun σ => ?_
      congr 1
      simp only [permMatrix, Matrix.of_apply]
      refine if_congr ?_ rfl rfl
      constructor
      · intro h
        funext z
        simp [h]
      · intro h
        funext z
        simpa using congrFun h (π.symm z)
    rw [Finset.sum_congr rfl fun π _ => hreindex π, Finset.sum_comm]
    let S : Finset (Perm ι) := H.filter fun π => i ∘ π = i ∧ j ∘ π = j
    have hcount : ∀ σ : Perm ι, ∑ π ∈ H, (if j ∘ π = (i ∘ π) ∘ σ then (1 : K) else 0) =
        S.card * ∑ k : ι → Fin n, if entryCount s k (k ∘ σ) = entryCount s i j then 1 else 0 := by
      intro σ
      calc ∑ π ∈ H, (if j ∘ π = (i ∘ π) ∘ σ then (1 : K) else 0)
          = ∑ π ∈ H, ∑ k : ι → Fin n, if i ∘ π = k ∧ j ∘ π = k ∘ σ then (1 : K) else 0 := by
            refine Finset.sum_congr rfl fun π _ => ?_
            rw [Finset.sum_eq_single (i ∘ π) (fun k _ hk => if_neg fun h => hk h.1.symm) (by simp)]
            simp
        _ = _ := by
            rw [Finset.sum_comm, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_one]
            split_ifs with hk
            · obtain ⟨π₀, hπ₀⟩ := exists_equiv_of_sum_single_eq
                (f := fun z => (s z, k z, k (σ z))) (g := fun z => (s z, i z, j z)) hk
              have e1 : s ∘ π₀ = s := funext fun z => congrArg Prod.fst (congrFun hπ₀ z)
              have e2 : i ∘ π₀ = k := funext fun z => congrArg (·.2.1) (congrFun hπ₀ z)
              have e3 : j ∘ π₀ = k ∘ σ := funext fun z => congrArg (·.2.2) (congrFun hπ₀ z)
              rw [mul_one, Nat.cast_inj]
              refine Finset.card_bij (fun π _ => π * π₀⁻¹) (fun π hπ => ?_)
                (fun _ _ _ _ h => mul_right_cancel h)
                (fun π hπ => ⟨π * π₀, ?_, by simp [mul_assoc]⟩)
              · simp only [H, S, Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
                obtain ⟨h1, h2, h3⟩ := hπ
                refine ⟨?_, ?_, ?_⟩ <;> funext z <;> simp only [Perm.coe_mul, Function.comp_apply]
                · rw [show s (π (π₀⁻¹ z)) = s (π₀⁻¹ z) from congrFun h1 _]
                  simpa using (congrFun e1 (π₀⁻¹ z)).symm
                · rw [show i (π (π₀⁻¹ z)) = k (π₀⁻¹ z) from congrFun h2 _]
                  simpa using (congrFun e2 (π₀⁻¹ z)).symm
                · rw [show j (π (π₀⁻¹ z)) = k (σ (π₀⁻¹ z)) from congrFun h3 _]
                  simpa using (congrFun e3 (π₀⁻¹ z)).symm
              · simp only [H, S, Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
                obtain ⟨h1, h2, h3⟩ := hπ
                refine ⟨?_, ?_, ?_⟩ <;> funext z <;> simp only [Perm.coe_mul, Function.comp_apply]
                · exact (congrFun h1 _).trans (congrFun e1 z)
                · exact (congrFun h2 _).trans (congrFun e2 z)
                · exact (congrFun h3 _).trans (congrFun e3 z)
            · rw [mul_zero, Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
              intro π hπ h
              obtain ⟨h2, h3⟩ := h
              simp only [H, Finset.mem_filter, Finset.mem_univ, true_and] at hπ
              apply hk
              rw [← h3, ← h2]
              unfold entryCount
              conv_lhs => rw [← hπ]
              exact Equiv.sum_comp π fun z => Finsupp.single (s z, i z, j z) 1
    simp only [← Finset.mul_sum, hcount, mul_left_comm (x _) (S.card : K)]
    refine mul_eq_zero_of_right _ ?_
    have h := congrArg (coeff (entryCount s i j)) hx
    rw [coeff_zero, coeff_sum] at h
    refine Eq.trans (Finset.sum_congr rfl fun σ _ => ?_) h
    rw [MvPolynomial.coeff_smul, smul_eq_mul, ← sum_prod_entries_eq_permTrace]
    simp only [Function.comp_apply]
    rw [coeff_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    exact ((congrArg (coeff _) (prod_genMatrix s k (k ∘ σ))).trans (coeff_monomial _ _ _)).symm
  have h := sum_smul_eq_zero_of_permMatrix (fun σ => permTrace t ht σ (lab ∘ s))
    (fun e σ => sum_sign_permTrace_eq_zero t ht hF e σ (lab ∘ s)) hker
  rw [hsum] at h
  have hinv : ∀ π ∈ H, ∑ σ, x σ • permTrace t ht (π.permCongr σ) (lab ∘ s) =
      ∑ σ, x σ • permTrace t ht σ (lab ∘ s) := fun π hπ => by
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [permTrace_relabel, Function.comp_assoc, (Finset.mem_filter.1 hπ).2]
  rw [Finset.sum_congr rfl hinv, Finset.sum_const, ← Nat.cast_smul_eq_nsmul K] at h
  refine (smul_eq_zero_iff_right ?_).1 h
  rw [Nat.cast_ne_zero, ← Nat.pos_iff_ne_zero, Finset.card_pos]
  exact ⟨1, by simp [H]⟩

end Generic

section Reindex

variable {K : Type v} [CommRing K] {L : Type*} {N : Type*} [Monoid N] {B : Type w} [CommRing B]
  [Algebra K B]

/-- A combination of trace monomials whose labellings are relabellings of one labelling is a
combination of trace monomials of that labelling. -/
theorem sum_permTrace_relabel (r : N → B) (hr : ∀ a b, r (a * b) = r (b * a)) (f : L → N)
    (T : Finset (Σ d, Perm (Fin d) × (Fin d → L))) (x : (Σ d, Perm (Fin d) × (Fin d → L)) → K)
    {d₀ : ℕ} (s₀ : Fin d₀ → L) (σ' : (Σ d, Perm (Fin d) × (Fin d → L)) → Perm (Fin d₀))
    (h : ∀ p ∈ T, ∃ e : Fin p.1 ≃ Fin d₀, σ' p = e.permCongr p.2.1 ∧ s₀ ∘ e = p.2.2) :
    ∑ p ∈ T, x p • permTrace r hr p.2.1 (f ∘ p.2.2) =
      ∑ τ, (∑ p ∈ T with σ' p = τ, x p) • permTrace r hr τ (f ∘ s₀) := by
  classical
  simp only [Finset.sum_smul]
  rw [← Finset.sum_fiberwise T σ']
  refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun p hp => ?_
  obtain ⟨hpT, rfl⟩ := Finset.mem_filter.1 hp
  obtain ⟨e, he, hs⟩ := h p hpT
  rw [he, permTrace_relabel, Function.comp_assoc, hs]

end Reindex

section Relations

variable {K : Type v} [Field K] [CharZero K] {n : ℕ} {L : Type*} {M : Type*} [Monoid M]
  {A : Type w} [CommRing A] [Algebra K A]
  (t : M → A) (ht : ∀ a b, t (a * b) = t (b * a))
  (hF : ∀ w : Fin (n + 1) → M, ∑ π, (Perm.sign π : ℤ) • permTrace t ht π w = 0)
  (lab : L → M)

include hF in
/-- A relation between trace monomials in generic matrices holds for `t`. -/
theorem sum_permTrace_eq_zero_of_generic (T : Finset (Σ d, Perm (Fin d) × (Fin d → L)))
    (x : (Σ d, Perm (Fin d) × (Fin d → L)) → K)
    (hx : ∑ p ∈ T, x p • permTrace Matrix.trace trace_mul_comm p.2.1 (genMatrix K n ∘ p.2.2) = 0) :
    ∑ p ∈ T, x p • permTrace t ht p.2.1 (lab ∘ p.2.2) = 0 := by
  classical
  let μ : (Σ d, Perm (Fin d) × (Fin d → L)) → (L →₀ ℕ) := fun p =>
    ∑ z, Finsupp.single (p.2.2 z) 1
  have hmarg : ∀ {ι : Type} [Fintype ι] (s : ι → L) (i j : ι → Fin n),
      Finsupp.mapDomain Prod.fst (entryCount s i j) = ∑ z, Finsupp.single (s z) 1 := by
    intro ι _ s i j
    rw [entryCount, Finsupp.mapDomain_finsetSum]
    simp only [Finsupp.mapDomain_single]
  rw [← Finset.sum_fiberwise_of_maps_to (t := T.image μ) (g := μ)
    fun p hp => Finset.mem_image_of_mem _ hp]
  refine Finset.sum_eq_zero fun ν hν => ?_
  obtain ⟨p₀, -, rfl⟩ := Finset.mem_image.1 hν
  have hfib : ∑ p ∈ T with μ p = μ p₀,
      x p • permTrace Matrix.trace trace_mul_comm p.2.1 (genMatrix K n ∘ p.2.2) = 0 := by
    ext m
    have hzero : ∀ p : (Σ d, Perm (Fin d) × (Fin d → L)), Finsupp.mapDomain Prod.fst m ≠ μ p →
        coeff m (permTrace Matrix.trace trace_mul_comm p.2.1 (genMatrix K n ∘ p.2.2)) = 0 := by
      intro p hp
      rw [← sum_prod_entries_eq_permTrace, coeff_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      refine ((congrArg (coeff m) (prod_genMatrix p.2.2 i (i ∘ p.2.1))).trans ?_)
      rw [coeff_monomial, if_neg]
      rintro rfl
      exact hp (hmarg _ _ _)
    rw [coeff_zero, coeff_sum]
    by_cases hm : Finsupp.mapDomain Prod.fst m = μ p₀
    · have h := congrArg (coeff m) hx
      rw [coeff_zero, coeff_sum, ← Finset.sum_filter_add_sum_filter_not T (fun p => μ p = μ p₀),
        Finset.sum_eq_zero (s := T.filter fun p => ¬μ p = μ p₀) fun p hp => by
          rw [MvPolynomial.coeff_smul, hzero p fun h' => (Finset.mem_filter.1 hp).2
            (h'.symm.trans hm), smul_zero], add_zero] at h
      exact h
    · refine Finset.sum_eq_zero fun p hp => ?_
      rw [MvPolynomial.coeff_smul, hzero p fun h' => hm (h'.trans (Finset.mem_filter.1 hp).2),
        smul_zero]
  have hex : ∀ p : (Σ d, Perm (Fin d) × (Fin d → L)), μ p = μ p₀ →
      ∃ e : Fin p.1 ≃ Fin p₀.1, p₀.2.2 ∘ e = p.2.2 := fun p hp => exists_equiv_of_sum_single_eq hp
  let σ' : (Σ d, Perm (Fin d) × (Fin d → L)) → Perm (Fin p₀.1) := fun p =>
    if h : μ p = μ p₀ then (hex p h).choose.permCongr p.2.1 else 1
  have hσ' : ∀ p ∈ T.filter (fun p => μ p = μ p₀),
      ∃ e' : Fin p.1 ≃ Fin p₀.1, σ' p = e'.permCongr p.2.1 ∧ p₀.2.2 ∘ e' = p.2.2 := fun p hp =>
    ⟨(hex p (Finset.mem_filter.1 hp).2).choose, dif_pos (Finset.mem_filter.1 hp).2,
      (hex p (Finset.mem_filter.1 hp).2).choose_spec⟩
  rw [sum_permTrace_relabel t ht lab _ x p₀.2.2 σ' hσ']
  refine sum_permTrace_eq_zero_of_generic_labelling t ht hF lab p₀.2.2 ?_
  rw [← sum_permTrace_relabel Matrix.trace trace_mul_comm (genMatrix K n) _ x p₀.2.2 σ' hσ']
  exact hfib

/-- The word evaluation of generic matrices. -/
noncomputable def wordMatrix (K : Type v) [Field K] (n : ℕ) {L : Type*} :
    FreeMonoid L →* Matrix (Fin n) (Fin n) (MvPolynomial (L × Fin n × Fin n) K) :=
  FreeMonoid.lift (genMatrix K n)

include hF in
/-- Second fundamental theorem: a polynomial relation between traces of words in generic
matrices holds for every cyclic function that is `n` at `1` and satisfies the trace identity of
degree `n + 1`. -/
theorem aeval_eq_zero_of_generic (h1 : t 1 = (n : A)) {P : MvPolynomial (FreeMonoid L) K}
    (hP : aeval (fun w => (wordMatrix K n w).trace) P = 0) :
    aeval (fun w => t (FreeMonoid.lift lab w)) P = 0 := by
  classical
  let τ : FreeMonoid L → MvPolynomial (L × Fin n × Fin n) K × A := fun w =>
    ((wordMatrix K n w).trace, t (FreeMonoid.lift lab w))
  have hτ : ∀ a b, τ (a * b) = τ (b * a) := fun a b => by
    refine Prod.ext ?_ ?_
    · simp only [τ, map_mul]
      exact trace_mul_comm _ _
    · simp only [τ, map_mul, ht]
  let E : (Σ d, Perm (Fin d) × (Fin d → L)) → MvPolynomial (L × Fin n × Fin n) K × A := fun p =>
    permTrace τ hτ p.2.1 (FreeMonoid.of ∘ p.2.2)
  set S := Submodule.span K (Set.range E)
  have hmem : ∀ {ι : Type} [Fintype ι] (σ : Perm ι) (s : ι → L),
      permTrace τ hτ σ (FreeMonoid.of ∘ s) ∈ S := by
    intro ι _ σ s
    let e := Fintype.equivFin ι
    refine Submodule.subset_span ⟨⟨_, e.permCongr σ, s ∘ e.symm⟩, ?_⟩
    change permTrace τ hτ _ _ = _
    rw [permTrace_relabel]
    simp [Function.comp_def]
  have hone : (1 : MvPolynomial (L × Fin n × Fin n) K × A) ∈ S := by
    have := hmem (1 : Perm (Fin 0)) Fin.elim0
    rwa [permTrace_of_isEmpty] at this
  have hmul : ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S := by
    intro a ha b hb
    have hab := Submodule.mul_mem_mul ha hb
    rw [Submodule.span_mul_span] at hab
    refine Submodule.span_le.2 ?_ hab
    rintro _ ⟨_, ⟨p, rfl⟩, _, ⟨q, rfl⟩, rfl⟩
    have h := hmem (Perm.sumCongr p.2.1 q.2.1) (Sum.elim p.2.2 q.2.2)
    rwa [permTrace_sumCongr] at h
  have hword : ∀ w : FreeMonoid L, ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (σ : Perm ι)
      (s : ι → L) (a : ι), permTrace τ hτ σ
        (update (FreeMonoid.of ∘ s) a (FreeMonoid.of (s a) * w)) ∈ S := by
    intro w
    induction w using FreeMonoid.inductionOn' with
    | one =>
      intro ι _ _ σ s a
      rw [mul_one, show update (FreeMonoid.of ∘ s) a (FreeMonoid.of (s a)) = FreeMonoid.of ∘ s from
        update_eq_self a _]
      exact hmem σ s
    | of_mul b w ih =>
      intro ι _ _ σ s a
      let sp : Perm (Option ι) := Equiv.swap none (some (σ a)) * Equiv.optionCongr σ
      have ha : sp (some a) = none := by simp [sp]
      have h := ih sp (fun o => o.elim b s) none
      rw [permTrace_option_merge _ _ _ _ ha] at h
      have hrem : sp.removeNone = σ := by
        refine Equiv.ext fun c => Option.some_injective _ ?_
        rcases eq_or_ne c a with rfl | hc
        · rw [Equiv.removeNone_none _ ha]
          simp [sp]
        · rw [removeNone_apply_of_ne _ fun h' => hc
            (Option.some_injective _ (sp.injective (h'.trans ha.symm)))]
          simp [sp, Equiv.swap_apply_of_ne_of_ne, σ.injective.ne hc]
      rw [hrem] at h
      convert h using 2
      funext c
      rcases eq_or_ne c a with rfl | hc
      · simp
      · simp [hc]
  have hval : ∀ w, τ w ∈ S := by
    intro w
    induction w using FreeMonoid.inductionOn' with
    | one =>
      have h : τ 1 = (n : K) • (1 : MvPolynomial (L × Fin n × Fin n) K × A) := by
        refine Prod.ext ?_ ?_ <;> simp [τ, h1, Algebra.smul_def]
      rw [h]
      exact S.smul_mem _ hone
    | of_mul a w _ =>
      have h := hword w (1 : Perm (Fin 1)) (fun _ => a) 0
      have e : permTrace τ hτ (1 : Perm (Fin 1))
          (update (FreeMonoid.of ∘ fun _ => a) 0 (FreeMonoid.of a * w)) =
            τ (FreeMonoid.of a * w) := by
        unfold permTrace
        rw [Fintype.prod_eq_single (Quotient.mk _ (0 : Fin 1)) fun q hq => absurd
          (Quotient.inductionOn q fun c => congrArg _ (Subsingleton.elim c 0)) hq]
        change cycleTrace τ 1 _ 0 = _
        simp [cycleTrace, orbitProd, minimalPeriod_eq_one_iff_isFixedPt.2 (Subsingleton.elim _ _)]
      rwa [e] at h
  have hall : ∀ Q : MvPolynomial (FreeMonoid L) K, aeval τ Q ∈ S := by
    intro Q
    induction Q using MvPolynomial.induction_on with
    | C r =>
      rw [aeval_C, Algebra.algebraMap_eq_smul_one]
      exact S.smul_mem _ hone
    | add p q hp hq =>
      rw [map_add]
      exact add_mem hp hq
    | mul_X p w hp =>
      rw [map_mul, aeval_X]
      exact hmul _ hp _ (hval w)
  have hpair : aeval τ P = (aeval (fun w => (wordMatrix K n w).trace) P,
      aeval (fun w => t (FreeMonoid.lift lab w)) P) := by
    refine Prod.ext ?_ ?_
    · exact (comp_aeval_apply τ (AlgHom.fst K _ A) P)
    · exact (comp_aeval_apply τ (AlgHom.snd K _ A) P)
  obtain ⟨l, hl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 (hall P)
  rw [hpair, hP] at hl
  rw [Finsupp.sum] at hl
  have hfst : ∀ p,
      (E p).1 = permTrace Matrix.trace trace_mul_comm p.2.1 (genMatrix K n ∘ p.2.2) := by
    intro p
    have h := map_permTrace (MonoidHom.fst _ A) τ hτ p.2.1 (FreeMonoid.of ∘ p.2.2)
    refine h.trans ?_
    refine (permTrace_comp_hom (wordMatrix K n) Matrix.trace trace_mul_comm p.2.1 _).trans ?_
    congr 1
  have hsnd : ∀ p, (E p).2 = permTrace t ht p.2.1 (lab ∘ p.2.2) := by
    intro p
    have h := map_permTrace (MonoidHom.snd _ A) τ hτ p.2.1 (FreeMonoid.of ∘ p.2.2)
    refine h.trans ?_
    refine (permTrace_comp_hom (FreeMonoid.lift lab) t ht p.2.1 _).trans ?_
    congr 1
  have h1' := congrArg Prod.fst hl
  have h2' := congrArg Prod.snd hl
  simp only [Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, hfst, hsnd] at h1' h2'
  rw [← h2']
  exact sum_permTrace_eq_zero_of_generic t ht hF lab l.support l h1'

end Relations

end InvariantTheory
