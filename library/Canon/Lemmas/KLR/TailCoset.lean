import Canon.Lemmas.KLR.TailIdem
import Canon.Lemmas.KLR.Spanning
import Canon.GradedModule.Shift

/-!
# The corner of `R(ν' + n j)` on a module with no sequence ending in `j^(n+1)`

Let `e = 1_{ν',nj}` be the idempotent of `R(ν' + n j)` of the sequences ending in `j^n`. On a
module in which no sequence ending in `j^(n+1)` occurs, the corner `e R(ν' + n j) e` acts through
the image of `ι : R(ν') ⊗ R(n j) → R(ν' + n j)` (`KLRAlgebra.exists_juxt_smul_eq_of_tail`).

The proof writes `R(ν' + n j)` as the span of the products `w s` of a product `w` of crossings
`τ_a ⋯ τ_{p-1}`, one for each `p` from `|ν'|` to `|ν'| + n - 1`, and an element `s` of the
subalgebra of the first `|ν'|` strands (`KLRAlgebra.strandSub_le_span_isTailWord`). Either `w`
is a diagram of the last `n` strands, or it carries the strand `|ν'| - 1` to one of the last `n`
positions (`KLRAlgebra.IsTailWord`); in the second case `e w e` kills the module.
-/

universe u v w

open scoped TensorProduct

namespace KLRAlgebra

section Juxt

variable {I : Type u} {k : Type v} [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k)
  (ν ν' : Multiset I)

/-- Every entry of a sequence of content `n j` is `j`. -/
theorem Seq.apply_nsmul_singleton {j : I} {n : ℕ} (i : Seq (n • ({j} : Multiset I)))
    (b : Fin (Multiset.card (n • ({j} : Multiset I)))) : i b = j := by
  have h := i.mem b
  rw [Multiset.mem_nsmul] at h
  exact Multiset.mem_singleton.1 h.2

variable {ν ν'} in
/-- `1_{ν,ν'}` kills the idempotent of a sequence that is not a concatenation. -/
theorem splitIdem_mul_idem_of_forall_ne {s : Seq (ν + ν')}
    (h : ∀ (i : Seq ν) (j : Seq ν'), i.append j ≠ s) : splitIdem Q ν ν' * idem Q s = 0 := by
  rw [splitIdem, Finset.sum_mul]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Finset.sum_mul]
  exact Finset.sum_eq_zero fun j _ => idem_mul_idem_of_ne Q (h i j)

/-- The image of `ι_{ν,ν'}` is fixed by `1_{ν,ν'}` on the left. -/
theorem splitIdem_mul_juxt (t : KLRAlgebra Q ν ⊗[k] KLRAlgebra Q ν') :
    splitIdem Q ν ν' * juxt Q ν ν' t = juxt Q ν ν' t := by
  rw [← juxt_one, ← map_mul, one_mul]

/-- The image of `ι_{ν,ν'}` is fixed by `1_{ν,ν'}` on the right. -/
theorem juxt_mul_splitIdem (t : KLRAlgebra Q ν ⊗[k] KLRAlgebra Q ν') :
    juxt Q ν ν' t * splitIdem Q ν ν' = juxt Q ν ν' t := by
  rw [← juxt_one, ← map_mul, mul_one]

/-- A diagram with vertical strands on its left is fixed by `1_{ν,ν'}` on the left. -/
theorem splitIdem_mul_juxtSecond (y : KLRAlgebra Q ν') :
    splitIdem Q ν ν' * juxtSecond Q ν ν' y = juxtSecond Q ν ν' y := by
  rw [← juxtSecond_one, ← map_mul, one_mul]

/-- `ι_{ν,ν'}(x ⊗ 1)` is `x` with vertical strands on its right. -/
theorem juxt_tmul_one_eq_juxtFirst (x : KLRAlgebra Q ν) :
    juxt Q ν ν' (x ⊗ₜ[k] 1) = juxtFirst Q ν ν' x := by
  rw [juxt_tmul, juxtSecond_one, ← juxtFirst_one, ← map_mul, mul_one]

/-- `ι_{ν,ν'}(1 ⊗ y)` is `y` with vertical strands on its left. -/
theorem juxt_one_tmul_eq_juxtSecond (y : KLRAlgebra Q ν') :
    juxt Q ν ν' (1 ⊗ₜ[k] y) = juxtSecond Q ν ν' y := by
  rw [juxt_tmul, juxtFirst_one, ← juxtSecond_one, ← map_mul, one_mul]

variable {ν ν'}

/-- A dot of the left diagram: `x_a` with vertical strands on its right is `x_a 1_{ν,ν'}`. -/
theorem juxtFirst_dotSum (a : Fin (Multiset.card ν)) :
    juxtFirst Q ν ν' (dotSum Q a) = dotSum Q (posLeft ν ν' a) * splitIdem Q ν ν' := by
  have h : dotSum Q a = ∑ i : Seq ν, dot Q a i := rfl
  rw [h, map_sum, splitIdem, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [juxtFirst_dot, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => (dotSum_mul_idem Q _ _).symm

/-- A crossing of the left diagram: `τ_a` with vertical strands on its right is
`τ_a 1_{ν,ν'}`. -/
theorem juxtFirst_crossSum (a : Fin (Multiset.card ν - 1)) :
    juxtFirst Q ν ν' (crossSum Q a) = crossSum Q (crossLeft ν ν' a) * splitIdem Q ν ν' := by
  have h : crossSum Q a = ∑ i : Seq ν, cross Q a i := rfl
  rw [h, map_sum, splitIdem, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [juxtFirst_cross, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => (crossSum_mul_idem Q _ _).symm

/-- A dot of the right diagram: `x_b` with vertical strands on its left is
`x_{|ν|+b} 1_{ν,ν'}`. -/
theorem juxtSecond_dotSum (b : Fin (Multiset.card ν')) :
    juxtSecond Q ν ν' (dotSum Q b) = dotSum Q (posRight ν ν' b) * splitIdem Q ν ν' := by
  have h : dotSum Q b = ∑ j : Seq ν', dot Q b j := rfl
  rw [h, map_sum, splitIdem_eq_sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [juxtSecond_dot, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => (dotSum_mul_idem Q _ _).symm

/-- A crossing of the right diagram: `τ_b` with vertical strands on its left is
`τ_{|ν|+b} 1_{ν,ν'}`. -/
theorem juxtSecond_crossSum (b : Fin (Multiset.card ν' - 1)) :
    juxtSecond Q ν ν' (crossSum Q b) = crossSum Q (crossRight ν ν' b) * splitIdem Q ν ν' := by
  have h : crossSum Q b = ∑ j : Seq ν', cross Q b j := rfl
  rw [h, map_sum, splitIdem_eq_sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [juxtSecond_cross, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => (crossSum_mul_idem Q _ _).symm

/-- A crossing of the last `|ν'|` strands moves into a diagram with vertical strands on its
left. -/
theorem tau_mul_juxtSecond (b : ℕ) (y : KLRAlgebra Q ν') :
    tau Q (ν + ν') (Multiset.card ν + b) * juxtSecond Q ν ν' y =
      juxtSecond Q ν ν' (tau Q ν' b * y) := by
  by_cases hb : b < Multiset.card ν' - 1
  · have hb' : Multiset.card ν + b < Multiset.card (ν + ν') - 1 := by
      rw [Multiset.card_add]; omega
    rw [tau_of_lt Q hb, tau_of_lt Q hb', map_mul, juxtSecond_crossSum, mul_assoc,
      splitIdem_mul_juxtSecond]
    rfl
  · have hb' : ¬ Multiset.card ν + b < Multiset.card (ν + ν') - 1 := by
      rw [Multiset.card_add]; omega
    rw [tau_of_not_lt Q hb, tau_of_not_lt Q hb', zero_mul, zero_mul, map_zero]

/-- A product of crossings of the last `|ν'|` strands moves into a diagram with vertical strands
on its left. -/
theorem chain_mul_juxtSecond (b r : ℕ) (y : KLRAlgebra Q ν') :
    chain Q (ν + ν') (Multiset.card ν + b) r * juxtSecond Q ν ν' y =
      juxtSecond Q ν ν' (chain Q ν' b r * y) := by
  induction r generalizing b y with
  | zero => rw [chain_zero, chain_zero, one_mul, one_mul]
  | succ r ih =>
    rw [chain_succ, chain_succ, mul_assoc, mul_assoc, ← tau_mul_juxtSecond, ← ih (b + 1)]
    rfl

/-- The product `s 1_{ν,ν'}` of an element `s` of the subalgebra of the first `|ν|` strands of
`R(ν + ν')` lies in the image of `ι_{ν,ν'}`. -/
theorem exists_juxt_eq_mul_splitIdem {s : KLRAlgebra Q (ν + ν')}
    (hs : s ∈ strandSub Q (ν + ν') (Multiset.card ν)) :
    ∃ t : KLRAlgebra Q ν ⊗[k] KLRAlgebra Q ν', s * splitIdem Q ν ν' = juxt Q ν ν' t := by
  refine Algebra.adjoin_induction (p := fun s _ => ∃ t : KLRAlgebra Q ν ⊗[k] KLRAlgebra Q ν',
    s * splitIdem Q ν ν' = juxt Q ν ν' t) ?_ ?_ ?_ ?_ hs
  · rintro x ((⟨s, rfl⟩ | ⟨c, rfl⟩) | ⟨a, ha, rfl⟩)
    · by_cases h : ∃ (i : Seq ν) (j : Seq ν'), i.append j = s
      · obtain ⟨i, j, rfl⟩ := h
        exact ⟨idem Q i ⊗ₜ[k] idem Q j, by
          rw [juxt_idem_tmul_idem, ← juxt_idem_tmul_idem, juxt_mul_splitIdem]⟩
      · refine ⟨0, ?_⟩
        rw [map_zero, splitIdem, Finset.mul_sum]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_eq_zero fun j _ => idem_mul_idem_of_ne Q fun h' => h ⟨i, j, h'.symm⟩
    · rcases pos_cases c with ⟨a, rfl⟩ | ⟨b, rfl⟩
      · exact ⟨dotSum Q a ⊗ₜ[k] 1, by rw [juxt_tmul_one_eq_juxtFirst, juxtFirst_dotSum]⟩
      · exact ⟨1 ⊗ₜ[k] dotSum Q b, by rw [juxt_one_tmul_eq_juxtSecond, juxtSecond_dotSum]⟩
    · have ha' : a < Multiset.card ν - 1 := by
        have : a + 1 < Multiset.card ν := ha
        omega
      have ha'' : a < Multiset.card (ν + ν') - 1 := by
        rw [Multiset.card_add]; omega
      refine ⟨crossSum Q ⟨a, ha'⟩ ⊗ₜ[k] 1, ?_⟩
      rw [juxt_tmul_one_eq_juxtFirst, juxtFirst_crossSum, tau_of_lt Q ha'']
      rfl
  · intro r
    exact ⟨r • 1, by
      rw [map_smul, juxt_one, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]⟩
  · rintro x y _ _ ⟨t₁, h₁⟩ ⟨t₂, h₂⟩
    exact ⟨t₁ + t₂, by rw [add_mul, map_add, h₁, h₂]⟩
  · rintro x y _ _ ⟨t₁, h₁⟩ ⟨t₂, h₂⟩
    exact ⟨t₁ * t₂, by rw [mul_assoc, h₂, ← splitIdem_mul_juxt, ← mul_assoc, h₁, ← map_mul]⟩

end Juxt

section Words

variable {I : Type u} {k : Type v} [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k)

/-- The product `τ_a τ_{a+1} ⋯ τ_{a+r-1}` permutes the idempotents: it carries the strands
`a, …, a + r - 1` one step to the right and keeps the strands to the left of `a`. -/
theorem exists_chain_mul_idem {ν : Multiset I} (a r : ℕ) (h : a + r < Multiset.card ν) :
    ∃ g : Seq ν → Seq ν, (∀ i, chain Q ν a r * idem Q i = idem Q (g i) * chain Q ν a r) ∧
      (∀ i (b : Fin (Multiset.card ν)), b.1 < a → g i b = i b) ∧
      ∀ i (b b' : Fin (Multiset.card ν)), a ≤ b.1 → b.1 < a + r → b'.1 = b.1 + 1 →
        g i b' = i b := by
  induction r generalizing a with
  | zero =>
    refine ⟨id, fun i => ?_, fun i b _ => rfl, fun i b b' h1 h2 _ => ?_⟩
    · rw [chain_zero, one_mul, mul_one, id]
    · omega
  | succ r ih =>
    obtain ⟨g, hg1, hg2, hg3⟩ := ih (a + 1) (by omega)
    have ha : a < Multiset.card ν - 1 := by omega
    refine ⟨fun i => (g i).swap ⟨a, ha⟩, fun i => ?_, fun i b hb => ?_, fun i b b' h1 h2 h3 => ?_⟩
    · rw [chain_succ, mul_assoc, hg1, ← mul_assoc, tau_of_lt Q ha, crossSum_mul_idem_comm,
        mul_assoc]
    · have e1 : b ≠ lo ⟨a, ha⟩ := fun e => by
        have := congrArg Fin.val e
        simp only [lo_val] at this
        omega
      have e2 : b ≠ hi ⟨a, ha⟩ := fun e => by
        have := congrArg Fin.val e
        simp only [hi_val] at this
        omega
      rw [Seq.swap_apply_of_ne _ e1 e2]
      exact hg2 i b (by omega)
    · rcases h1.eq_or_lt with h4 | h4
      · have e1 : b' = hi ⟨a, ha⟩ := Fin.ext (by simp only [hi_val]; omega)
        have e2 : lo ⟨a, ha⟩ = b := Fin.ext (by simp only [lo_val]; omega)
        rw [e1, Seq.swap_apply_hi, e2]
        exact hg2 i b (by omega)
      · have e1 : b' ≠ lo ⟨a, ha⟩ := fun e => by
          have := congrArg Fin.val e
          simp only [lo_val] at this
          omega
        have e2 : b' ≠ hi ⟨a, ha⟩ := fun e => by
          have := congrArg Fin.val e
          simp only [hi_val] at this
          omega
        rw [Seq.swap_apply_of_ne _ e1 e2]
        exact hg3 i b b' (by omega) (by omega) h3

variable (ν ν' : Multiset I)

/-- An element `w` of `R(ν + ν')` that permutes the idempotents, `w 1_i = 1_{f i} w`, and is of
one of two kinds: either `w 1_{ν,ν'}` is a diagram of the last `|ν'|` strands with vertical
strands on its left and `f` keeps the first `|ν|` entries of each sequence, or `f` carries the
entry `|ν| - 1` of each sequence to a position `q` with `|ν| ≤ q < p`. The products of crossings
that span `R(ν + ν')` over the subalgebra of the first `|ν|` strands are of this form. -/
def IsTailWord (w : KLRAlgebra Q (ν + ν')) (p : ℕ) : Prop :=
  ((∃ b : KLRAlgebra Q ν', w * splitIdem Q ν ν' = juxtSecond Q ν ν' b) ∧
    ∃ f : Seq (ν + ν') → Seq (ν + ν'), (∀ i, w * idem Q i = idem Q (f i) * w) ∧
      ∀ i (a : Fin (Multiset.card (ν + ν'))), a.1 < Multiset.card ν → f i a = i a) ∨
  ∃ (f : Seq (ν + ν') → Seq (ν + ν')) (q₁ q : Fin (Multiset.card (ν + ν'))),
    q₁.1 + 1 = Multiset.card ν ∧ Multiset.card ν ≤ q.1 ∧ q.1 < p ∧
      (∀ i, w * idem Q i = idem Q (f i) * w) ∧ ∀ i, f i q = i q₁

variable {ν ν'}

/-- The unit is a diagram of the last `|ν'|` strands. -/
theorem isTailWord_one (p : ℕ) : IsTailWord Q ν ν' 1 p :=
  Or.inl ⟨⟨1, by rw [one_mul, juxtSecond_one]⟩, id, fun i => by rw [one_mul, mul_one, id],
    fun _ _ _ => rfl⟩

/-- The product `τ_a ⋯ τ_{p-1} w` is again of one of the two kinds, one position further. -/
theorem IsTailWord.chain_mul {w : KLRAlgebra Q (ν + ν')} {p : ℕ} (hw : IsTailWord Q ν ν' w p)
    {a r : ℕ} (har : a + r = p) (hνp : Multiset.card ν ≤ p) (hp : p < Multiset.card (ν + ν')) :
    IsTailWord Q ν ν' (chain Q (ν + ν') a r * w) (p + 1) := by
  obtain ⟨g, hg1, hg2, hg3⟩ := exists_chain_mul_idem Q (ν := ν + ν') a r (by omega)
  have hgf : ∀ (f : Seq (ν + ν') → Seq (ν + ν')), (∀ i, w * idem Q i = idem Q (f i) * w) →
      ∀ i, chain Q (ν + ν') a r * w * idem Q i =
        idem Q (g (f i)) * (chain Q (ν + ν') a r * w) := fun f hf i => by
    rw [mul_assoc, hf, ← mul_assoc, hg1, mul_assoc]
  rcases hw with ⟨⟨b, hb⟩, f, hf1, hf2⟩ | ⟨f, q₁, q, h1, h2, h3, hf1, hf2⟩
  · by_cases ha : Multiset.card ν ≤ a
    · refine Or.inl ⟨⟨chain Q ν' (a - Multiset.card ν) r * b, ?_⟩, fun i => g (f i), hgf f hf1,
        fun i c hc => ?_⟩
      · rw [mul_assoc, hb, ← chain_mul_juxtSecond, Nat.add_sub_cancel' ha]
      · rw [hg2 _ c (by omega)]
        exact hf2 i c hc
    · have hν : 0 < Multiset.card ν := by omega
      have hν' : Multiset.card ν < Multiset.card (ν + ν') := by omega
      refine Or.inr ⟨fun i => g (f i), ⟨Multiset.card ν - 1, by omega⟩, ⟨Multiset.card ν, hν'⟩,
        by simp only; omega, le_rfl, by simp only; omega, hgf f hf1, fun i => ?_⟩
      rw [hg3 (f i) ⟨Multiset.card ν - 1, by omega⟩ ⟨Multiset.card ν, hν'⟩ (by simp only; omega)
        (by simp only; omega) (by simp only; omega)]
      exact hf2 i _ (by simp only; omega)
  · by_cases ha : a ≤ q.1
    · refine Or.inr ⟨fun i => g (f i), q₁, ⟨q.1 + 1, by omega⟩, h1, by simp only; omega,
        by simp only; omega, hgf f hf1, fun i => ?_⟩
      rw [hg3 (f i) q ⟨q.1 + 1, by omega⟩ ha (by omega) rfl]
      exact hf2 i
    · refine Or.inr ⟨fun i => g (f i), q₁, q, h1, h2, by omega, hgf f hf1, fun i => ?_⟩
      rw [hg2 (f i) q (by omega)]
      exact hf2 i

/-- The subalgebra of the first `|ν| + d` strands of `R(ν + ν')` is spanned by the products
`w s` of a product `w` of crossings of one of the two kinds and an element `s` of the
subalgebra of the first `|ν|` strands. -/
theorem strandSub_le_span_isTailWord (d : ℕ) (hd : d ≤ Multiset.card ν') :
    Subalgebra.toSubmodule (strandSub Q (ν + ν') (Multiset.card ν + d)) ≤
      Submodule.span k {x | ∃ w, IsTailWord Q ν ν' w (Multiset.card ν + d) ∧
        ∃ s ∈ strandSub Q (ν + ν') (Multiset.card ν), x = w * s} := by
  induction d with
  | zero =>
    intro x hx
    exact Submodule.subset_span ⟨1, isTailWord_one Q _, x, hx, (one_mul x).symm⟩
  | succ d ih =>
    refine (strandSub_succ_le Q (Multiset.card ν + d)).trans (Submodule.span_le.2 ?_)
    rintro _ ⟨a, r, har, -, s, hs, rfl⟩
    refine mul_mem_of_forall_mem Q _ ?_ (ih (by omega) hs)
    rintro _ ⟨w, hw, s', hs', rfl⟩
    rw [← mul_assoc]
    exact Submodule.subset_span ⟨_, hw.chain_mul Q har (Nat.le_add_right _ _)
      (by rw [Multiset.card_add]; omega), s', hs', rfl⟩

end Words

section Module

variable {I : Type u} {k : Type v} [Field k] (Q : I → I → MvPolynomial (Fin 2) k)

/-- On a module over `R(ν' + n j)` in which no sequence ending in `j^(n+1)` occurs, an element
`w` that carries the entry `|ν'| - 1` of each sequence to one of the last `n` positions is
killed between two copies of `1_{ν',nj}`. -/
theorem splitIdem_smul_smul_eq_zero {ν' : Multiset I} {j : I} {n : ℕ} {M : Type w}
    [AddCommGroup M] [Module (KLRAlgebra Q (ν' + n • ({j} : Multiset I))) M]
    (hM : ∀ x : M, tailIdem Q (ν' + n • ({j} : Multiset I)) j (n + 1) • x = 0)
    {w : KLRAlgebra Q (ν' + n • ({j} : Multiset I))}
    {f : Seq (ν' + n • ({j} : Multiset I)) → Seq (ν' + n • ({j} : Multiset I))}
    {q₁ q : Fin (Multiset.card (ν' + n • ({j} : Multiset I)))}
    (h1 : q₁.1 + 1 = Multiset.card ν') (h2 : Multiset.card ν' ≤ q.1)
    (hf : ∀ i, w * idem Q i = idem Q (f i) * w) (hq : ∀ i, f i q = i q₁) {y : M}
    (hy : splitIdem Q ν' (n • ({j} : Multiset I)) • y = y) :
    splitIdem Q ν' (n • ({j} : Multiset I)) • w • y = 0 := by
  have hcard' : Multiset.card (n • ({j} : Multiset I)) = n := card_nsmul_singleton j n
  have hcard : Multiset.card (ν' + n • ({j} : Multiset I)) = Multiset.card ν' + n := by
    rw [Multiset.card_add, hcard']
  have key : ∀ (i : Seq ν') (j' : Seq (n • ({j} : Multiset I))),
      (splitIdem Q ν' (n • ({j} : Multiset I)) * (w * idem Q (i.append j'))) • y = 0 := by
    intro i j'
    by_cases hs : i.append j' q₁ = j
    · have h3 : idem Q (i.append j') * tailIdem Q (ν' + n • ({j} : Multiset I)) j (n + 1) =
          idem Q (i.append j') := by
        refine idem_mul_tailIdem Q ⟨by omega, fun a ha => ?_⟩
        rcases pos_cases a with ⟨a', rfl⟩ | ⟨b, rfl⟩
        · have : posLeft ν' (n • ({j} : Multiset I)) a' = q₁ := Fin.ext (by
            have := a'.2
            simp only [posLeft_val] at ha ⊢
            omega)
          rw [this, hs]
        · rw [Seq.append_posRight, Seq.apply_nsmul_singleton]
      rw [← h3, ← mul_assoc, ← mul_assoc, mul_smul, hM, smul_zero]
    · have h3 : splitIdem Q ν' (n • ({j} : Multiset I)) * idem Q (f (i.append j')) = 0 := by
        refine splitIdem_mul_idem_of_forall_ne Q fun i₂ j₂ h => hs ?_
        have hq' : q = posRight ν' (n • ({j} : Multiset I))
            ⟨q.1 - Multiset.card ν', by have := q.2; omega⟩ :=
          Fin.ext (by simp only [posRight_val]; omega)
        rw [← hq, ← h, hq', Seq.append_posRight, Seq.apply_nsmul_singleton]
      rw [hf, ← mul_assoc, h3, zero_mul, zero_smul]
  have h5 : y = ∑ i : Seq ν', ∑ j' : Seq (n • ({j} : Multiset I)), idem Q (i.append j') • y := by
    conv_lhs => rw [← hy, splitIdem]
    rw [Finset.sum_smul]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_smul
  rw [h5, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_eq_zero fun j' _ => ?_
  rw [← mul_smul, ← mul_smul, mul_assoc]
  exact key i j'

/-- On every module over `R(ν' + n j)` in which no sequence ending in `j^(n+1)` occurs, the
corner `1_{ν',nj} R(ν' + n j) 1_{ν',nj}` acts through the image of
`ι : R(ν') ⊗ R(n j) → R(ν' + n j)`: for each `r` there is `t`, which does not depend on the
module, such that `1_{ν',nj} r x = ι(t) x` for the `x` fixed by `1_{ν',nj}`. -/
theorem exists_juxt_smul_eq_of_tailIdem_smul (ν' : Multiset I) (j : I) (n : ℕ)
    (r : KLRAlgebra Q (ν' + n • ({j} : Multiset I))) :
    ∃ t : KLRAlgebra Q ν' ⊗[k] KLRAlgebra Q (n • ({j} : Multiset I)),
      ∀ (M : Type w) [AddCommGroup M] [Module (KLRAlgebra Q (ν' + n • ({j} : Multiset I))) M],
        (∀ x : M, tailIdem Q (ν' + n • ({j} : Multiset I)) j (n + 1) • x = 0) →
        ∀ x : M, splitIdem Q ν' (n • ({j} : Multiset I)) • x = x →
          splitIdem Q ν' (n • ({j} : Multiset I)) • r • x =
            juxt Q ν' (n • ({j} : Multiset I)) t • x := by
  have hcard' : Multiset.card (n • ({j} : Multiset I)) = n := card_nsmul_singleton j n
  have hcard : Multiset.card (ν' + n • ({j} : Multiset I)) = Multiset.card ν' + n := by
    rw [Multiset.card_add, hcard']
  have hr : r ∈ Submodule.span k {x | ∃ w,
      IsTailWord Q ν' (n • ({j} : Multiset I)) w (Multiset.card ν' + n) ∧
        ∃ s ∈ strandSub Q (ν' + n • ({j} : Multiset I)) (Multiset.card ν'), x = w * s} := by
    refine strandSub_le_span_isTailWord Q n hcard'.ge ?_
    rw [strandSub_eq_top Q hcard.le]
    exact Algebra.mem_top (R := k)
  induction hr using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, hw, s, hs, rfl⟩ := hx
    obtain ⟨ts, hts⟩ := exists_juxt_eq_mul_splitIdem Q hs
    rcases hw with ⟨⟨b, hb⟩, -⟩ | ⟨f, q₁, q, h1, h2, -, hf, hq⟩
    · refine ⟨(1 ⊗ₜ[k] b) * ts, fun M _ _ hM x hx => ?_⟩
      have h : splitIdem Q ν' (n • ({j} : Multiset I)) * (w * s) *
          splitIdem Q ν' (n • ({j} : Multiset I)) =
          juxt Q ν' (n • ({j} : Multiset I)) ((1 ⊗ₜ[k] b) * ts) := by
        calc splitIdem Q ν' (n • ({j} : Multiset I)) * (w * s) *
              splitIdem Q ν' (n • ({j} : Multiset I))
            = splitIdem Q ν' (n • ({j} : Multiset I)) *
              (w * (s * splitIdem Q ν' (n • ({j} : Multiset I)))) := by simp only [mul_assoc]
          _ = splitIdem Q ν' (n • ({j} : Multiset I)) * (w *
              (splitIdem Q ν' (n • ({j} : Multiset I)) * juxt Q ν' _ ts)) := by
            rw [hts, splitIdem_mul_juxt]
          _ = splitIdem Q ν' (n • ({j} : Multiset I)) *
              (w * splitIdem Q ν' (n • ({j} : Multiset I))) * juxt Q ν' _ ts := by
            simp only [mul_assoc]
          _ = juxtSecond Q ν' _ b * juxt Q ν' _ ts := by rw [hb, splitIdem_mul_juxtSecond]
          _ = _ := by rw [map_mul, juxt_one_tmul_eq_juxtSecond]
      rw [← h, mul_smul _ (splitIdem Q ν' (n • ({j} : Multiset I))) x, hx, ← mul_smul]
    · refine ⟨0, fun M _ _ hM x hx => ?_⟩
      have hsx : s • x = juxt Q ν' (n • ({j} : Multiset I)) ts • x := by
        rw [← hts, mul_smul, hx]
      rw [map_zero, zero_smul, mul_smul, hsx]
      exact splitIdem_smul_smul_eq_zero Q hM h1 h2 hf hq
        (by rw [← mul_smul, splitIdem_mul_juxt])
  | zero =>
    exact ⟨0, fun M _ _ hM x hx => by rw [zero_smul, smul_zero, map_zero, zero_smul]⟩
  | add x y _ _ hx hy =>
    obtain ⟨t₁, h₁⟩ := hx
    obtain ⟨t₂, h₂⟩ := hy
    exact ⟨t₁ + t₂, fun M _ _ hM z hz => by
      rw [add_smul, smul_add, h₁ M hM z hz, h₂ M hM z hz, map_add, add_smul]⟩
  | smul a x _ hx =>
    obtain ⟨t, ht⟩ := hx
    refine ⟨a • t, fun M _ _ hM z hz => ?_⟩
    calc splitIdem Q ν' (n • ({j} : Multiset I)) • (a • x) • z
        = (splitIdem Q ν' (n • ({j} : Multiset I)) * algebraMap k _ a) • x • z := by
          rw [Algebra.smul_def, mul_smul, mul_smul]
      _ = algebraMap k _ a • splitIdem Q ν' (n • ({j} : Multiset I)) • x • z := by
          rw [← Algebra.commutes, mul_smul]
      _ = algebraMap k _ a • juxt Q ν' (n • ({j} : Multiset I)) t • z := by rw [ht M hM z hz]
      _ = juxt Q ν' (n • ({j} : Multiset I)) (a • t) • z := by
          rw [map_smul, Algebra.smul_def, mul_smul]

end Module

section Graded

variable {I : Type u} {k : Type v} [Field k] (c : I → I → ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) [Fact (IsHomogeneous c Q)]

/-- On a graded module over `R(ν' + n j)` in which no sequence ending in `j^(n+1)` occurs, the
corner `1_{ν',nj} R(ν' + n j) 1_{ν',nj}` acts through the image of
`ι : R(ν') ⊗ R(n j) → R(ν' + n j)`: for each `r` there is `t`, which does not depend on the
module, such that `1_{ν',nj} r x = ι(t) x` for the `x` fixed by `1_{ν',nj}`. -/
theorem exists_juxt_smul_eq_of_tail (ν' : Multiset I) (j : I) (n : ℕ)
    (r : KLRAlgebra Q (ν' + n • ({j} : Multiset I))) :
    ∃ t : KLRAlgebra Q ν' ⊗[k] KLRAlgebra Q (n • ({j} : Multiset I)),
      ∀ L : GradedModuleCatB (grading c Q (ν' + n • ({j} : Multiset I))),
        (∀ x : L, tailIdem Q (ν' + n • ({j} : Multiset I)) j (n + 1) • x = 0) →
        ∀ x : L, splitIdem Q ν' (n • ({j} : Multiset I)) • x = x →
          splitIdem Q ν' (n • ({j} : Multiset I)) • (r • x) =
            juxt Q ν' (n • ({j} : Multiset I)) t • x := by
  obtain ⟨t, ht⟩ := exists_juxt_smul_eq_of_tailIdem_smul Q ν' j n r
  exact ⟨t, fun L hL x hx => ht L hL x hx⟩

end Graded

end KLRAlgebra
