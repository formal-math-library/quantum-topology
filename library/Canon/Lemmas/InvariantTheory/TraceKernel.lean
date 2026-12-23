import Canon.Lemmas.InvariantTheory.TraceRelations
import Mathlib.Algebra.Group.Submonoid.Membership
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.GroupTheory.Finiteness
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.RingTheory.Nilpotent.Defs
import Mathlib.RingTheory.Nullstellensatz

/-!
# Polynomial relations between traces on representations in `SL_n`

Let `G` be a finitely generated group, `K` an algebraically closed field of characteristic zero
and `t` a function from `G` to a commutative `K`-algebra that is invariant under cyclic
permutations, is `n` at `1`, satisfies the trace identity of degree `n + 1`, and gives every
element determinant one through the alternating trace sum of degree `n`.  A polynomial that
vanishes on the traces of all representations of `G` in `SL_n(K)` takes a nilpotent value at `t`
(`InvariantTheory.isNilpotent_aeval_of_forall_trace`).
-/

namespace InvariantTheory

open Equiv Function Matrix MvPolynomial
open scoped MatrixGroups

universe u v w

section Slot

variable {ι : Type u} [Fintype ι] {n : ℕ} {R : Type w} [CommRing R]

/-- The trace monomial is additive in the matrix at one point. -/
theorem permTrace_slot_sub (σ : Perm (Option ι)) (M N : Matrix (Fin n) (Fin n) R)
    (Y : ι → Matrix (Fin n) (Fin n) R) :
    permTrace Matrix.trace trace_mul_comm σ (fun o => o.elim (M - N) Y) =
      permTrace Matrix.trace trace_mul_comm σ (fun o => o.elim M Y) -
        permTrace Matrix.trace trace_mul_comm σ (fun o => o.elim N Y) := by
  classical
  simp only [← sum_prod_entries_eq_permTrace, Fintype.prod_option, Option.elim_none,
    Option.elim_some, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]

/-- The trace monomial is homogeneous in the matrix at one point. -/
theorem permTrace_slot_smul (σ : Perm (Option ι)) (r : R) (M : Matrix (Fin n) (Fin n) R)
    (Y : ι → Matrix (Fin n) (Fin n) R) :
    permTrace Matrix.trace trace_mul_comm σ (fun o => o.elim (r • M) Y) =
      r * permTrace Matrix.trace trace_mul_comm σ (fun o => o.elim M Y) := by
  classical
  simp only [← sum_prod_entries_eq_permTrace, Fintype.prod_option, Option.elim_none,
    Option.elim_some, Matrix.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

/-- The alternating trace sum of degree `n` of one matrix is `n!` times its determinant. -/
theorem sum_sign_permTrace_const (M : Matrix (Fin n) (Fin n) R) :
    ∑ π : Perm (Fin n), (Perm.sign π : ℤ) • permTrace Matrix.trace trace_mul_comm π (fun _ => M) =
      (n.factorial : R) * M.det := by
  classical
  calc ∑ π : Perm (Fin n), (Perm.sign π : ℤ) • permTrace Matrix.trace trace_mul_comm π (fun _ => M)
      = ∑ i : Fin n → Fin n, (M.submatrix i i)ᵀ.det := by
        simp only [← sum_prod_entries_eq_permTrace, Finset.smul_sum, det_apply, Units.smul_def]
        rw [Finset.sum_comm]
        rfl
    _ = ∑ i : Fin n → Fin n, if Injective i then M.det else 0 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [det_transpose]
        split_ifs with h
        · exact det_submatrix_equiv_self
            (Equiv.ofBijective i (Finite.injective_iff_bijective.1 h)) M
        · obtain ⟨a, b, hab, hne⟩ := not_injective_iff.1 h
          exact det_zero_of_row_eq hne (by funext c; simp [hab])
    _ = _ := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        congr 2
        rw [← Fintype.card_subtype, Fintype.card_congr (Equiv.subtypeInjectiveEquivEmbedding _ _),
          Fintype.card_embedding_eq, Fintype.card_fin, Nat.descFactorial_self]

end Slot

section Core

variable {K : Type v} [Field K] {n : ℕ} {L : Type*} {G : Type u} [Group G]

/-- The product over the cycles of a permutation of the indeterminates of the words around them. -/
noncomputable def wordPoly (K : Type v) [Field K] {W : Type*} [Monoid W] {ι : Type*} [Fintype ι]
    (σ : Perm ι) (s : ι → W) : MvPolynomial W K :=
  ∏ q : Cycles σ, X (orbitProd σ s (minimalPeriod σ q.out) q.out)

/-- The value of `wordPoly` at a cyclic function is its trace monomial. -/
theorem aeval_wordPoly {W : Type*} [Monoid W] {ι : Type*} [Fintype ι] {B : Type*} [CommRing B]
    [Algebra K B] (f : W → B) (hf : ∀ a b, f (a * b) = f (b * a)) (σ : Perm ι) (s : ι → W) :
    aeval f (wordPoly K σ s) = permTrace f hf σ s := by
  rw [wordPoly, map_prod]
  refine Fintype.prod_congr _ _ fun q => ?_
  conv_rhs => rw [← Quotient.out_eq q]
  rw [aeval_X]
  rfl

/-- The sets of relations in generic matrices: a word relation or a determinant. -/
abbrev RelationKind (φ : FreeMonoid L →* G) : Type _ :=
  {p : FreeMonoid L × FreeMonoid L // φ p.1 = φ p.2} ⊕ L

variable (K n) in
/-- The matrix of a relation. -/
noncomputable def relationMatrix (φ : FreeMonoid L →* G) :
    RelationKind φ → Matrix (Fin n) (Fin n) (MvPolynomial (L × Fin n × Fin n) K) :=
  Sum.elim (fun p => wordMatrix K n p.1.1 - wordMatrix K n p.1.2)
    fun l => ((genMatrix K n l).det - 1) • 1

variable (K n) in
/-- The combinations of products of one entry of a relation and `d` entries of words. -/
noncomputable def relationSpan (φ : FreeMonoid L →* G) (d : ℕ) :
    Submodule K (MvPolynomial (L × Fin n × Fin n) K) :=
  Submodule.span K (Set.range fun p : (RelationKind φ × (Fin d → FreeMonoid L)) ×
      (Option (Fin d) → Fin n) × (Option (Fin d) → Fin n) =>
    ∏ x, (Option.elim x (relationMatrix K n φ p.1.1) fun z => wordMatrix K n (p.1.2 z))
      (p.2.1 x) (p.2.2 x))

/-- One more entry of a word. -/
theorem mul_entry_mem_relationSpan (φ : FreeMonoid L →* G) (w : FreeMonoid L) (a b : Fin n) {d : ℕ}
    {x : MvPolynomial (L × Fin n × Fin n) K} (hx : x ∈ relationSpan K n φ d) :
    x * wordMatrix K n w a b ∈ relationSpan K n φ (d + 1) := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨⟨⟨k, ws⟩, i, j⟩, rfl⟩ := hy
    refine Submodule.subset_span ⟨⟨(k, Fin.snoc ws w),
      fun o => o.elim (i none) (Fin.snoc (fun z => i (some z)) a),
      fun o => o.elim (j none) (Fin.snoc (fun z => j (some z)) b)⟩, ?_⟩
    simp only [Fintype.prod_option, Option.elim_none, Option.elim_some, Fin.prod_univ_castSucc,
      Fin.snoc_castSucc, Fin.snoc_last, mul_assoc]
  | zero => rw [zero_mul]; exact zero_mem _
  | add y z _ _ hy hz => rw [add_mul]; exact add_mem hy hz
  | smul r y _ hy => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r hy

/-- More entries give everything that fewer give. -/
theorem relationSpan_mono [NeZero n] (φ : FreeMonoid L →* G) {d e : ℕ} (h : d ≤ e) :
    relationSpan K n φ d ≤ relationSpan K n φ e := by
  induction h with
  | refl => exact le_rfl
  | step _ ih =>
    refine ih.trans fun x hx => ?_
    simpa using mul_entry_mem_relationSpan φ 1 0 0 hx

/-- The spans of relation products are stable under multiplication, in higher degree. -/
theorem exists_mul_mem_relationSpan [NeZero n] (φ : FreeMonoid L →* G)
    (r : MvPolynomial (L × Fin n × Fin n) K) {d : ℕ} {x : MvPolynomial (L × Fin n × Fin n) K}
    (hx : x ∈ relationSpan K n φ d) : ∃ e, r * x ∈ relationSpan K n φ e := by
  induction r using MvPolynomial.induction_on with
  | C a => exact ⟨d, by rw [C_mul']; exact Submodule.smul_mem _ a hx⟩
  | add p q hp hq =>
    obtain ⟨e, he⟩ := hp
    obtain ⟨e', he'⟩ := hq
    exact ⟨max e e', by
      rw [add_mul]
      exact add_mem (relationSpan_mono φ (le_max_left _ _) he)
        (relationSpan_mono φ (le_max_right _ _) he')⟩
  | mul_X p v hp =>
    obtain ⟨e, he⟩ := hp
    refine ⟨e + 1, ?_⟩
    have h := mul_entry_mem_relationSpan φ (FreeMonoid.of v.1) v.2.1 v.2.2 he
    rw [wordMatrix, FreeMonoid.lift_eval_of] at h
    rw [mul_right_comm]
    exact h

variable (K n) in
/-- The ideal of the representation space: the entries of the word relations and the determinant
conditions. -/
noncomputable def relationIdeal (φ : FreeMonoid L →* G) :
    Ideal (MvPolynomial (L × Fin n × Fin n) K) :=
  Ideal.span (Set.range fun p : RelationKind φ × Fin n × Fin n =>
    relationMatrix K n φ p.1 p.2.1 p.2.2)

variable [CharZero K] [NeZero n] {A : Type w} [CommRing A] [Algebra K A]

/-- A polynomial in traces of words in generic matrices that lies in the ideal of the
representation space takes the value zero at every function with the skein properties. -/
theorem aeval_eq_zero_of_mem_relationIdeal (φ : FreeMonoid L →* G) (t : G → A)
    (ht : ∀ a b, t (a * b) = t (b * a)) (h1 : t 1 = (n : A))
    (hF : ∀ w : Fin (n + 1) → G, ∑ π, (Perm.sign π : ℤ) • permTrace t ht π w = 0)
    (hdet : ∀ g, ∑ π : Perm (Fin n), (Perm.sign π : ℤ) • permTrace t ht π (fun _ => g) =
      (n.factorial : A))
    {Q : MvPolynomial (FreeMonoid L) K}
    (hQ : aeval (fun w => (wordMatrix K n w).trace) Q ∈ relationIdeal K n φ) :
    aeval (fun w => t (φ w)) Q = 0 := by
  classical
  set T : FreeMonoid L → MvPolynomial (L × Fin n × Fin n) K :=
    fun w => (wordMatrix K n w).trace with hT
  have hTc : ∀ a b, T (a * b) = T (b * a) := fun a b => by
    simp only [hT, map_mul]
    exact trace_mul_comm _ _
  have htc : ∀ a b, (fun w => t (φ w)) (a * b) = (fun w => t (φ w)) (b * a) := fun a b => by
    simp only [map_mul, ht]
  -- the conjugation action on generic matrices
  let c : GL (Fin n) K → MvPolynomial (L × Fin n × Fin n) K →ₐ[K]
      MvPolynomial (L × Fin n × Fin n) K := fun g => aeval fun v =>
    (g.1.map (algebraMap K (MvPolynomial (L × Fin n × Fin n) K)) * genMatrix K n v.1 *
      (g⁻¹).1.map (algebraMap K (MvPolynomial (L × Fin n × Fin n) K))) v.2.1 v.2.2
  have hgi : ∀ g : GL (Fin n) K,
      (g⁻¹).1.map (algebraMap K (MvPolynomial (L × Fin n × Fin n) K)) * g.1.map (algebraMap K _) =
        1 := fun g => by
    rw [← Matrix.map_mul, Units.inv_mul, Matrix.map_one _ (map_zero _) (map_one _)]
  have hig : ∀ g : GL (Fin n) K,
      g.1.map (algebraMap K (MvPolynomial (L × Fin n × Fin n) K)) * (g⁻¹).1.map (algebraMap K _) =
        1 := fun g => by
    rw [← Matrix.map_mul, Units.mul_inv, Matrix.map_one _ (map_zero _) (map_one _)]
  have hgen : ∀ g l, (genMatrix K n l).map (c g) =
      g.1.map (algebraMap K _) * genMatrix K n l * (g⁻¹).1.map (algebraMap K _) := by
    intro g l
    refine Matrix.ext fun a b => ?_
    rw [Matrix.map_apply]
    exact aeval_X _ (l, a, b)
  have hword : ∀ g w, (wordMatrix K n w).map (c g) =
      g.1.map (algebraMap K _) * wordMatrix K n w * (g⁻¹).1.map (algebraMap K _) := by
    intro g w
    induction w using FreeMonoid.inductionOn' with
    | one => rw [map_one, Matrix.map_one _ (map_zero _) (map_one _), mul_one, hig]
    | of_mul l w ih =>
      rw [map_mul, Matrix.map_mul, ih, wordMatrix, FreeMonoid.lift_eval_of, hgen]
      simp only [mul_assoc]
      rw [← mul_assoc ((g⁻¹).1.map _) (g.1.map _), hgi, one_mul]
  have hrel : ∀ g k, (relationMatrix K n φ k).map (c g) =
      g.1.map (algebraMap K _) * relationMatrix K n φ k * (g⁻¹).1.map (algebraMap K _) := by
    intro g k
    rcases k with p | l
    · simp only [relationMatrix, Sum.elim_inl]
      rw [Matrix.map_sub _ (map_sub (c g)), hword, hword, Matrix.mul_sub, Matrix.sub_mul]
    · simp only [relationMatrix, Sum.elim_inr]
      rw [Matrix.map_smul' _ _ _ (map_mul (c g)), Matrix.map_one _ (map_zero _) (map_one _),
        map_sub,
        map_one, show (c g) (genMatrix K n l).det = (genMatrix K n l).det by
          rw [AlgHom.map_det, AlgHom.mapMatrix_apply, hgen g, det_mul_right_comm, hig g, one_mul],
        Matrix.mul_smul, Matrix.smul_mul, mul_one, hig]
  -- padding
  obtain ⟨d, hd⟩ : ∃ d, aeval T Q ∈ relationSpan K n φ d := by
    revert hQ
    generalize aeval T Q = f
    intro hQ
    induction hQ using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨⟨k, a, b⟩, rfl⟩ := hx
      exact ⟨0, Submodule.subset_span ⟨⟨(k, Fin.elim0), fun _ => a, fun _ => b⟩,
        by beta_reduce; rw [Fintype.prod_option]; simp⟩⟩
    | zero => exact ⟨0, zero_mem _⟩
    | add x y _ _ hx hy =>
      obtain ⟨e, he⟩ := hx
      obtain ⟨e', he'⟩ := hy
      exact ⟨max e e', add_mem (relationSpan_mono φ (le_max_left _ _) he)
        (relationSpan_mono φ (le_max_right _ _) he')⟩
    | smul r x _ hx =>
      obtain ⟨e, he⟩ := hx
      exact exists_mul_mem_relationSpan φ r he
  have hmem := mem_span_permTrace_of_invariant
    (fun (s : RelationKind φ × (Fin d → FreeMonoid L)) (o : Option (Fin d)) =>
      Option.elim o (relationMatrix K n φ s.1) fun z => wordMatrix K n (s.2 z))
    c (fun g s o => by cases o <;> simp [hrel, hword]) hd fun g => by
      rw [comp_aeval_apply]
      refine congrArg (fun f => aeval f Q) (funext fun w => ?_)
      rw [hT, AddMonoidHom.map_trace (c g), hword g, trace_mul_cycle, hgi g, one_mul]
  -- lifts of the invariant relations to polynomials in words
  have hlift : ∀ (k : RelationKind φ) (ws : Fin d → FreeMonoid L) (σ : Perm (Option (Fin d))),
      ∃ q : MvPolynomial (FreeMonoid L) K, aeval T q = permTrace Matrix.trace trace_mul_comm σ
          (fun o => Option.elim o (relationMatrix K n φ k) fun z => wordMatrix K n (ws z)) ∧
        aeval (fun w => t (φ w)) q = 0 := by
    intro k ws σ
    have hT' : ∀ {ι : Type} [Fintype ι] (σ : Perm ι) (s : ι → FreeMonoid L),
        aeval T (wordPoly K σ s) = permTrace Matrix.trace trace_mul_comm σ (wordMatrix K n ∘ s) :=
      fun σ s => (aeval_wordPoly T hTc σ s).trans
        (permTrace_comp_hom (wordMatrix K n) Matrix.trace trace_mul_comm σ s)
    have ht' : ∀ {ι : Type} [Fintype ι] (σ : Perm ι) (s : ι → FreeMonoid L),
        aeval (fun w => t (φ w)) (wordPoly K σ s) = permTrace t ht σ (φ ∘ s) :=
      fun σ s => (aeval_wordPoly _ htc σ s).trans (permTrace_comp_hom φ t ht σ s)
    have hslot : ∀ u, wordMatrix K n ∘ (fun o => Option.elim o u ws) =
        fun o => Option.elim o (wordMatrix K n u) fun z => wordMatrix K n (ws z) := fun u => by
      funext o
      cases o <;> rfl
    rcases k with p | l
    · refine ⟨wordPoly K σ (fun o => Option.elim o p.1.1 ws) -
        wordPoly K σ (fun o => Option.elim o p.1.2 ws), ?_, ?_⟩
      · rw [map_sub, hT', hT', hslot, hslot]
        exact (permTrace_slot_sub σ _ _ _).symm
      · rw [map_sub, ht', ht', show φ ∘ (fun o => Option.elim o p.1.1 ws) =
          φ ∘ (fun o => Option.elim o p.1.2 ws) from funext fun o => by cases o <;> simp [p.2],
          sub_self]
    · let D : MvPolynomial (FreeMonoid L) K := (n.factorial : K)⁻¹ •
        ∑ π : Perm (Fin n), (Perm.sign π : ℤ) • wordPoly K π (fun _ => FreeMonoid.of l)
      have hfac : (n.factorial : K) ≠ 0 := Nat.cast_ne_zero.2 n.factorial_ne_zero
      refine ⟨(D - 1) * wordPoly K σ (fun o => Option.elim o 1 ws), ?_, ?_⟩
      · have hD : aeval T D = (genMatrix K n l).det := by
          simp only [D, map_smul, map_sum, map_zsmul]
          simp only [hT']
          have hconst : (wordMatrix K n ∘ fun _ : Fin n => FreeMonoid.of l) =
              fun _ => genMatrix K n l := funext fun _ => FreeMonoid.lift_eval_of _ _
          rw [hconst, sum_sign_permTrace_const, Algebra.smul_def, ← mul_assoc,
            ← map_natCast (algebraMap K (MvPolynomial (L × Fin n × Fin n) K)), ← map_mul,
            inv_mul_cancel₀ hfac, map_one, one_mul]
        rw [map_mul, map_sub, map_one, hD, hT', hslot, map_one]
        exact (permTrace_slot_smul σ _ 1 _).symm
      · have hD : aeval (fun w => t (φ w)) D = 1 := by
          simp only [D, map_smul, map_sum, map_zsmul]
          simp only [ht']
          simp only [comp_def, hdet]
          rw [Algebra.smul_def, ← map_natCast (algebraMap K A), ← map_mul, inv_mul_cancel₀ hfac,
            map_one]
        rw [map_mul, map_sub, map_one, hD, sub_self, zero_mul]
  obtain ⟨l, hl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hmem
  choose q hq1 hq2 using hlift
  have hzero : aeval T (Q - l.sum fun p a => a • q p.1.1 p.1.2 p.2) = 0 := by
    rw [map_sub, map_finsuppSum, ← hl, sub_eq_zero]
    exact Finsupp.sum_congr fun p _ => by rw [map_smul, hq1]
  have hφ : φ = FreeMonoid.lift (φ ∘ FreeMonoid.of) := FreeMonoid.hom_eq fun x => by simp
  have h := aeval_eq_zero_of_generic t ht hF (φ ∘ FreeMonoid.of) h1 hzero
  rw [← hφ, map_sub, map_finsuppSum, sub_eq_zero] at h
  rw [h]
  exact Finset.sum_eq_zero fun p _ => by simp [map_smul, hq2]

/-- A polynomial that vanishes on the traces of all representations of a finitely generated group
in `SL_n` over an algebraically closed field of characteristic zero takes a nilpotent value at
every function with the skein properties. -/
theorem isNilpotent_aeval_of_forall_trace [IsAlgClosed K] [Group.FG G] (t : G → A)
    (ht : ∀ a b, t (a * b) = t (b * a)) (h1 : t 1 = (n : A))
    (hF : ∀ w : Fin (n + 1) → G, ∑ π, (Perm.sign π : ℤ) • permTrace t ht π w = 0)
    (hdet : ∀ g, ∑ π : Perm (Fin n), (Perm.sign π : ℤ) • permTrace t ht π (fun _ => g) =
      (n.factorial : A))
    {P : MvPolynomial G K}
    (hP : ∀ ρ : G →* SL(n, K),
      aeval (fun g => (ρ g : Matrix (Fin n) (Fin n) K).trace) P = 0) :
    IsNilpotent (aeval t P) := by
  classical
  obtain ⟨S, hS⟩ := (Monoid.fg_iff.1 (Group.fg_iff_monoid_fg.1 ‹Group.FG G›))
  obtain ⟨hS, hfin⟩ := hS
  have : Fintype S := hfin.fintype
  let φ : FreeMonoid S →* G := FreeMonoid.lift Subtype.val
  have hφ : Surjective φ := by
    rw [← MonoidHom.mrange_eq_top, ← Submonoid.closure_eq_mrange, hS]
  choose sec hsec using hφ
  let Q : MvPolynomial (FreeMonoid S) K := rename sec P
  have hvan : aeval (fun w => (wordMatrix K n w).trace) Q ∈
      vanishingIdeal K (zeroLocus K (relationIdeal K n φ)) := by
    rw [mem_vanishingIdeal_iff]
    intro z hz
    let e : FreeMonoid S →* Matrix (Fin n) (Fin n) K :=
      ((aeval z : MvPolynomial (S × Fin n × Fin n) K →ₐ[K] K).toRingHom.mapMatrix :
        _ →+* _).toMonoidHom.comp (wordMatrix K n)
    have hrel : ∀ k a b, aeval z (relationMatrix K n φ k a b) = 0 := fun k a b =>
      hz _ (Ideal.subset_span ⟨(k, a, b), rfl⟩)
    have hwell : ∀ u w, φ u = φ w → e u = e w := fun u w huw => by
      ext a b
      have := hrel (Sum.inl ⟨(u, w), huw⟩) a b
      simpa [e, relationMatrix, sub_eq_zero] using this
    have hgl : ∀ l, ((genMatrix K n l).map (aeval z)).det = 1 := fun l => by
      have := hrel (Sum.inr l) 0 0
      simp only [relationMatrix, Sum.elim_inr, Matrix.smul_apply, one_apply_eq, smul_eq_mul,
        mul_one, map_sub, map_one, sub_eq_zero] at this
      rwa [← AlgHom.mapMatrix_apply, ← AlgHom.map_det]
    have hdet1 : ∀ w, (e w).det = 1 := fun w => by
      induction w using FreeMonoid.inductionOn' with
      | one => rw [map_one, det_one]
      | of_mul l w ih =>
        rw [map_mul, det_mul, ih, mul_one]
        simpa [e, wordMatrix] using hgl l
    let ρ : G →* SL(n, K) :=
      { toFun := fun g => ⟨e (sec g), hdet1 _⟩
        map_one' := Subtype.ext ((hwell _ 1 (by rw [hsec, map_one])).trans (map_one e))
        map_mul' := fun g h => Subtype.ext
          ((hwell _ (sec g * sec h) (by rw [hsec, map_mul, hsec, hsec])).trans (map_mul e _ _)) }
    rw [aeval_rename, comp_aeval_apply]
    refine Eq.trans (congrArg (fun f => aeval f P) (funext fun g => ?_)) (hP ρ)
    change aeval z (wordMatrix K n (sec g)).trace = (e (sec g)).trace
    exact AddMonoidHom.map_trace (aeval z) _
  rw [vanishingIdeal_zeroLocus_eq_radical, Ideal.mem_radical_iff] at hvan
  obtain ⟨N, hN⟩ := hvan
  refine ⟨N, ?_⟩
  rw [← map_pow] at hN
  have h := aeval_eq_zero_of_mem_relationIdeal φ t ht h1 hF hdet hN
  rw [map_pow, aeval_rename] at h
  simpa [comp_def, hsec] using h

end Core

end InvariantTheory
