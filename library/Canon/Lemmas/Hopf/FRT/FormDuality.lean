/-
Intertwiners between spaces of words and functions fixed by a matrix.
-/
import Canon.Lemmas.Hopf.FRT.FormPairing
import Canon.Lemmas.Hopf.FRT.Antipode

/-!
# Intertwiners and fixed functions of words

The cap bends the first letter of the target of a matrix between spaces of words to the first
letter of its source, and the cup bends it back. So a matrix that intertwines cup and cap
intertwines everything that `T` does as soon as it fixes the functions fixed by `T`, and a fixed
vector gives a fixed function whose pairing with a function is their contraction.

## Main results

* `BMW.Datum.intertwines_of_forall_fixedForms`.
* `BMW.Datum.eq_zero_of_forall_pairForm`: the pairing of fixed functions is nondegenerate, if every
  nonzero fixed function has a fixed vector at which it does not vanish.
-/

open Finset Matrix Bialgebra.FRT

universe u v w

namespace BMW.Datum

variable {k : Type u} [Field k] {ι : Type} [Fintype ι] [DecidableEq ι] (d : Datum k k ι)

/-- The first letter of the target bent to the source by the cap. -/
def bendCap {a b : ℕ} (g : Matrix (Fin (b + 1) → ι) (Fin a → ι) k) :
    Matrix (Fin b → ι) (Fin (a + 1) → ι) k :=
  Matrix.of fun I J => ∑ y, d.D (J 0) y * g (Fin.cons y I) (Fin.tail J)

/-- The first letter of the source bent to the target by the cup. -/
def bendCup {a b : ℕ} (g : Matrix (Fin b → ι) (Fin (a + 1) → ι) k) :
    Matrix (Fin (b + 1) → ι) (Fin a → ι) k :=
  Matrix.of fun I J => ∑ x, d.C (I 0) x * g (Fin.tail I) (Fin.cons x J)

/-- Bending back after bending. -/
theorem bendCup_bendCap {a b : ℕ} (g : Matrix (Fin (b + 1) → ι) (Fin a → ι) k) :
    d.bendCup (d.bendCap g) = g := by
  ext I J
  simp only [bendCup, bendCap, of_apply, Fin.cons_zero, Fin.tail_cons, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp [← Finset.sum_mul, d.snake_CD]

section Intertwiners

variable {B : Type v} [Ring B] [Algebra k B] {Y : Matrix ι ι B}

/-- Bending by an intertwined cap keeps the intertwiners. -/
theorem intertwines_bendCap (hD : Intertwines Y d.capWord) {a b : ℕ}
    {g : Matrix (Fin (b + 1) → ι) (Fin a → ι) k} (hg : Intertwines Y g) :
    Intertwines Y (d.bendCap g) := by
  have hD' : ∀ j y, algebraMap k B (d.D j y) = ∑ u, ∑ v, d.D u v • (Y u j * Y v y) := fun j y => by
    rw [show algebraMap k B (d.D j y) = ((Matrix.of d.D).map (algebraMap k B)) j y from rfl,
      ← (d.intertwines_capWord_iff).1 hD]
    simp only [Matrix.mul_apply, map_apply, of_apply, transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp [Algebra.smul_def, mul_assoc, Algebra.commutes]
  ext I J
  obtain ⟨⟨j, J'⟩, rfl⟩ := (Fin.consEquiv fun _ : Fin (a + 1) => ι).surjective J
  have e : ∀ v, ∑ y, ∑ K, g (Fin.cons y K) J' • (Y v y * wordMatrix Y b I K) =
      ∑ K, g (Fin.cons v I) K • wordMatrix Y a K J' := fun v => by
    have := congrFun (congrFun hg (Fin.cons v I)) J'
    simp only [Matrix.mul_apply, map_apply, sum_pi_succ, wordMatrix_cons,
      ← Algebra.commutes (g _ J'), ← Algebra.smul_def] at this
    exact this
  calc (wordMatrix Y b * (d.bendCap g).map (algebraMap k B)) I (Fin.cons j J')
      = ∑ y, ∑ K, g (Fin.cons y K) J' • (algebraMap k B (d.D j y) * wordMatrix Y b I K) := by
        simp only [Matrix.mul_apply, map_apply, bendCap, of_apply, Fin.cons_zero, Fin.tail_cons,
          map_sum, map_mul, Finset.mul_sum, Algebra.smul_def]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun K _ => ?_
        rw [← map_mul, ← Algebra.commutes, ← mul_assoc, ← map_mul, mul_comm]
    _ = ∑ u, ∑ v, d.D u v • (Y u j * ∑ y, ∑ K, g (Fin.cons y K) J' •
          (Y v y * wordMatrix Y b I K)) := by
        simp only [hD', Finset.sum_mul, Finset.mul_sum, Finset.smul_sum, smul_mul_assoc,
          mul_smul_comm, mul_assoc, ← Fintype.sum_prod_type']
        refine Fintype.sum_equiv ⟨fun t => (t.2.2.1, t.2.2.2, t.1, t.2.1),
          fun t => (t.2.2.1, t.2.2.2, t.1, t.2.1), fun _ => rfl, fun _ => rfl⟩ _ _ fun t => ?_
        exact smul_comm _ _ _
    _ = ((d.bendCap g).map (algebraMap k B) * wordMatrix Y (a + 1)) I (Fin.cons j J') := by
        simp only [e, Matrix.mul_apply, map_apply, bendCap, of_apply, sum_pi_succ, Fin.cons_zero,
          Fin.tail_cons, wordMatrix_cons, ← Algebra.smul_def, Finset.mul_sum, Finset.smul_sum,
          Finset.sum_smul, mul_smul_comm, smul_smul]
        exact Finset.sum_congr rfl fun u _ => Finset.sum_comm

/-- Bending back by an intertwined cup keeps the intertwiners. -/
theorem intertwines_bendCup (hC : Intertwines Y d.cupWord) {a b : ℕ}
    {g : Matrix (Fin b → ι) (Fin (a + 1) → ι) k} (hg : Intertwines Y g) :
    Intertwines Y (d.bendCup g) := by
  have hC' : ∀ i x, algebraMap k B (d.C i x) = ∑ u, ∑ v, d.C u v • (Y i u * Y x v) := fun i x => by
    rw [show algebraMap k B (d.C i x) = ((Matrix.of d.C).map (algebraMap k B)) i x from rfl,
      ← (d.intertwines_cupWord_iff).1 hC]
    simp only [Matrix.mul_apply, map_apply, of_apply, transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp [Algebra.smul_def, mul_assoc, Algebra.commutes]
  ext I J
  obtain ⟨⟨i, I'⟩, rfl⟩ := (Fin.consEquiv fun _ : Fin (b + 1) => ι).surjective I
  have e : ∀ v, ∑ x, ∑ K, g I' (Fin.cons x K) • (Y x v * wordMatrix Y a K J) =
      ∑ K, g K (Fin.cons v J) • wordMatrix Y b I' K := fun v => by
    have := congrFun (congrFun hg I') (Fin.cons v J)
    simp only [Matrix.mul_apply, map_apply, sum_pi_succ, wordMatrix_cons,
      ← Algebra.commutes (g _ (Fin.cons v J)), ← Algebra.smul_def] at this
    exact this.symm
  symm
  calc ((d.bendCup g).map (algebraMap k B) * wordMatrix Y a) (Fin.cons i I') J
      = ∑ x, ∑ K, g I' (Fin.cons x K) • (algebraMap k B (d.C i x) * wordMatrix Y a K J) := by
        simp only [Matrix.mul_apply, map_apply, bendCup, of_apply, Fin.cons_zero, Fin.tail_cons,
          map_sum, map_mul, Finset.sum_mul, Algebra.smul_def]
        rw [Finset.sum_comm]
        simp only [← map_mul, ← mul_assoc, mul_comm (d.C _ _)]
    _ = ∑ u, ∑ v, d.C u v • (Y i u * ∑ x, ∑ K, g I' (Fin.cons x K) •
          (Y x v * wordMatrix Y a K J)) := by
        simp only [hC', Finset.sum_mul, Finset.mul_sum, Finset.smul_sum, smul_mul_assoc,
          mul_smul_comm, mul_assoc, ← Fintype.sum_prod_type']
        refine Fintype.sum_equiv ⟨fun t => (t.2.2.1, t.2.2.2, t.1, t.2.1),
          fun t => (t.2.2.1, t.2.2.2, t.1, t.2.1), fun _ => rfl, fun _ => rfl⟩ _ _ fun t => ?_
        exact smul_comm _ _ _
    _ = (wordMatrix Y (b + 1) * (d.bendCup g).map (algebraMap k B)) (Fin.cons i I') J := by
        simp only [e, Matrix.mul_apply, map_apply, bendCup, of_apply, sum_pi_succ, Fin.cons_zero,
          Fin.tail_cons, wordMatrix_cons, ← Algebra.commutes, ← Algebra.smul_def, Finset.mul_sum,
          Finset.smul_sum, Finset.sum_smul, mul_smul_comm, smul_smul]
        exact Finset.sum_congr rfl fun u _ => Finset.sum_comm

end Intertwiners

/-- A matrix to the empty word as a function of words. -/
def rowForm {a : ℕ} (g : Matrix (Fin 0 → ι) (Fin a → ι) k) (w : List ι) : k :=
  ∑ J, if w = List.ofFn J then g Fin.elim0 J else 0

omit d in
/-- The values of the function of a matrix to the empty word. -/
theorem rowForm_ofFn {a : ℕ} (g : Matrix (Fin 0 → ι) (Fin a → ι) k) (I : Fin 0 → ι)
    (J : Fin a → ι) : rowForm g (List.ofFn J) = g I J := by
  simp [rowForm, List.ofFn_inj, Subsingleton.elim I Fin.elim0]

omit d in
/-- The intertwiners to the empty word are the fixed functions. -/
theorem intertwines_iff_rowForm_mem {H : Type w} [Ring H] [Algebra k H] {T : Matrix ι ι H}
    {a : ℕ} {g : Matrix (Fin 0 → ι) (Fin a → ι) k} :
    Intertwines T g ↔ IsFixedForm T a (rowForm g) := by
  have l : ∀ I J, (g.map (algebraMap k H) * wordMatrix T a) I J =
      formValue T (rowForm g) (List.ofFn J) := fun I J => by
    simp [formValue_ofFn, Matrix.mul_apply, Algebra.smul_def, rowForm_ofFn g I]
  have r : ∀ I J, (wordMatrix T 0 * g.map (algebraMap k H)) I J =
      algebraMap k H (rowForm g (List.ofFn J)) := fun I J => by
    simp [Matrix.mul_apply, rowForm_ofFn g I, Subsingleton.elim _ I]
  constructor
  · intro h w hw
    subst hw
    have := congrFun (congrFun h Fin.elim0) fun p => w[p]
    rw [l, r] at this
    simpa using this.symm
  · exact fun h => Matrix.ext fun I J => by rw [l, r, h _ List.length_ofFn]

omit d in
/-- The function of a matrix to the empty word is fixed. -/
theorem rowForm_mem_fixedForms {H : Type w} [Ring H] [Algebra k H] {T : Matrix ι ι H}
    {a : ℕ} {g : Matrix (Fin 0 → ι) (Fin a → ι) k} (hg : Intertwines T g) :
    rowForm g ∈ fixedForms T a :=
  ⟨intertwines_iff_rowForm_mem.1 hg, fun w hw => Finset.sum_eq_zero fun J _ =>
    if_neg fun e => hw (by rw [e, List.length_ofFn])⟩

section Duality

variable {H : Type w} [Ring H] [Algebra k H] {T : Matrix ι ι H} (hD : Intertwines T d.capWord)
include hD

/-- A matrix that intertwines cup and cap and fixes what `T` fixes intertwines what `T`
intertwines. -/
theorem intertwines_of_forall_fixedForms {B : Type v} [Ring B] [Algebra k B] {Y : Matrix ι ι B}
    (hYC : Intertwines Y d.cupWord)
    (hY : ∀ m, ∀ φ ∈ fixedForms (k := k) T m, IsFixedForm Y m φ) :
    ∀ (b a : ℕ) (g : Matrix (Fin b → ι) (Fin a → ι) k), Intertwines T g → Intertwines Y g
  | 0, a, g, hg => intertwines_iff_rowForm_mem.2 (hY a _ (rowForm_mem_fixedForms hg))
  | b + 1, a, g, hg => by
    rw [← d.bendCup_bendCap g]
    exact d.intertwines_bendCup hYC (intertwines_of_forall_fixedForms hYC hY b (a + 1) _
      (d.intertwines_bendCap hD hg))

omit hD

/-- All letters of the target bent to the source. -/
def bendAll : ∀ (b a : ℕ), Matrix (Fin b → ι) (Fin a → ι) k → List ι → k
  | 0, _, g => rowForm g
  | b + 1, a, g => bendAll b (a + 1) (d.bendCap g)

include hD

/-- The function of an intertwiner is fixed. -/
theorem bendAll_mem_fixedForms : ∀ (b a : ℕ) (g : Matrix (Fin b → ι) (Fin a → ι) k),
    Intertwines T g → d.bendAll b a g ∈ fixedForms T (a + b)
  | 0, a, g, hg => rowForm_mem_fixedForms hg
  | b + 1, a, g, hg => by
    rw [show a + (b + 1) = a + 1 + b by omega]
    exact bendAll_mem_fixedForms b (a + 1) _ (d.intertwines_bendCap hD hg)

omit hD

/-- The pairing with the function of a matrix is the contraction of the target. -/
theorem pairForm_bendAll : ∀ (b a : ℕ) (g : Matrix (Fin b → ι) (Fin a → ι) k) (φ : List ι → k)
    (J : Fin a → ι), d.pairForm b φ (fun z => d.bendAll b a g (z ++ List.ofFn J)) =
      ∑ I, φ (List.ofFn I) * g I J
  | 0, a, g, φ, J => by simp [pairForm, bendAll, rowForm_ofFn g Fin.elim0,
      Subsingleton.elim default Fin.elim0]
  | b + 1, a, g, φ, J => by
    simp only [pairForm, bendAll, List.append_assoc, List.singleton_append]
    have e : ∀ c, c :: List.ofFn J = List.ofFn (Fin.cons c J : Fin (a + 1) → ι) := fun c => by
      simp [List.ofFn_succ]
    simp only [e, pairForm_bendAll b (a + 1), bendCap, of_apply, Fin.cons_zero, Fin.tail_cons,
      sum_pi_succ (fun I : Fin (b + 1) → ι => φ (List.ofFn I) * g I J), Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [Finset.sum_comm]
    calc ∑ y, ∑ c, d.C x c * (φ (x :: List.ofFn I) * (d.D c y * g (Fin.cons y I) J))
        = ∑ y, (∑ c, d.C x c * d.D c y) * (φ (x :: List.ofFn I) * g (Fin.cons y I) J) := by
          simp only [Finset.sum_mul]
          exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun c _ => by ring
      _ = _ := by simp [d.snake_CD, List.ofFn_succ]

include hD

/-- **The pairing of fixed functions is nondegenerate**, if every nonzero fixed function has a
fixed vector at which it does not vanish. -/
theorem eq_zero_of_forall_pairForm {m : ℕ}
    (hvec : ∀ g : Matrix (Fin 0 → ι) (Fin m → ι) k, Intertwines T g → g ≠ 0 →
      ∃ v : Matrix (Fin m → ι) (Fin 0 → ι) k, Intertwines T v ∧ g * v ≠ 0)
    {ψ : List ι → k} (hψ : ψ ∈ fixedForms T m)
    (horth : ∀ φ ∈ fixedForms T m, d.pairForm m φ ψ = 0) : ψ = 0 := by
  let W := fixedForms (k := k) T m
  let P : W →ₗ[k] Module.Dual k W := (d.pairBilin m).compl₁₂ W.subtype W.subtype
  have hP : Function.Injective P := LinearMap.ker_eq_bot.1 (LinearMap.ker_eq_bot'.2 fun φ hφ => by
    by_contra hne
    let g : Matrix (Fin 0 → ι) (Fin m → ι) k := Matrix.of fun _ J => φ.1 (List.ofFn J)
    have hrow : rowForm g = φ.1 := funext fun w => by
      by_cases hw : w.length = m
      · subst hw
        simpa [g] using rowForm_ofFn g Fin.elim0 fun p => w[p]
      · rw [φ.2.2 w hw]
        exact Finset.sum_eq_zero fun J _ => if_neg fun e => hw (by rw [e, List.length_ofFn])
    obtain ⟨v, hv, hgv⟩ := hvec g (intertwines_iff_rowForm_mem.2 (hrow ▸ φ.2.1)) fun hg0 =>
      hne (Subtype.ext (funext fun w => by
        rw [← hrow, hg0, rowForm]
        simp))
    have hmem : d.bendAll m 0 v ∈ W := by simpa using d.bendAll_mem_fixedForms hD m 0 v hv
    refine hgv (Matrix.ext fun I J => ?_)
    have h0 : d.pairForm m φ.1 (d.bendAll m 0 v) = 0 :=
      LinearMap.congr_fun hφ ⟨_, hmem⟩
    rw [← d.pairForm_congr m (fun _ _ => rfl)
      (fun z _ => show d.bendAll m 0 v (z ++ List.ofFn J) = d.bendAll m 0 v z by simp),
      d.pairForm_bendAll] at h0
    simpa [Matrix.mul_apply, g] using h0)
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    Subspace.dual_finrank_eq.symm).1 hP
  have h : (⟨ψ, hψ⟩ : W) = 0 := (Module.forall_dual_apply_eq_zero_iff k _).1 fun l => by
    obtain ⟨φ, rfl⟩ := hsurj l
    exact horth φ.1 φ.2
  exact congrArg Subtype.val h

end Duality

end BMW.Datum
