/-
Paths of a quiver on several braided strands.
-/
import Canon.Lemmas.FurtherProofs.QuiverAzumaya.Cable
import Canon.Lemmas.FurtherProofs.QuiverAzumaya.StrandRow
import Canon.Lemmas.FurtherProofs.QuiverAzumaya.TwoPaths

/-!
# Paths on several strands

Several strands start at a basis vector to which no letter of the family leads back, and each does a
path. The rows of such paths span a space that is stable under the braidings and the letters on the
first strand. Hence the word in which all strands do the same path, ending with a last letter, has
its entries in the right ideal of the paths that end with this letter.

* `FurtherProofs.QuiverAzumaya.strandSpan`: the span of the rows.
* `FurtherProofs.QuiverAzumaya.lastIdeal`: the right ideal.
* `FurtherProofs.QuiverAzumaya.IsExchangeFamily.prod_cabled_mem`: parallel paths.
-/

noncomputable section

namespace FurtherProofs.QuiverAzumaya

open Matrix QuantumGroup QuantumGroup.QuiverFrobenius
open scoped Kronecker

variable {k : Type*} [Field k] {q : kˣ} {B : Type*} [Ring B] [Algebra k B] {V : Type*}
  [Fintype V] [DecidableEq V] {d : V → ℕ} {L O : Type*} [LinearOrder O]
  (P : L → Matrix (Σ v, Fin (d v)) (Σ v, Fin (d v)) B) (x : Σ v, Fin (d v))

variable (k) in
/-- The span of the rows of `n` strands that start at `x`, each of which does a path, the last
strand first. -/
def strandSpan : (n : ℕ) → Submodule k ((Fin n → Σ v, Fin (d v)) → B)
  | 0 => Submodule.span k {1}
  | n + 1 => ⨆ w, (strandSpan n).map (consRow k (pathRow P x w))

variable {P}

/-- A submodule that contains the rows with one more strand contains their span. -/
theorem strandSpan_le {n : ℕ} {S : Submodule k ((Fin (n + 1) → Σ v, Fin (d v)) → B)}
    (h : ∀ w, ∀ ρ ∈ strandSpan k P x n, consRow k (pathRow P x w) ρ ∈ S) :
    strandSpan k P x (n + 1) ≤ S :=
  iSup_le fun w => Submodule.map_le_iff_le_comap.2 (h w)

/-- The rows with one more strand are in their span. -/
theorem consRow_mem {n : ℕ} {ρ : (Fin n → Σ v, Fin (d v)) → B} (hρ : ρ ∈ strandSpan k P x n)
    (w : List L) : consRow k (pathRow P x w) ρ ∈ strandSpan k P x (n + 1) :=
  Submodule.mem_iSup_of_mem w (Submodule.mem_map_of_mem hρ)

variable (P) in
/-- The right ideal of the rows of the paths that end with the letter `c`. -/
def lastIdeal (c : L) : Submodule Bᵐᵒᵖ B :=
  Submodule.span _ {b | ∃ w y, b = pathRow P x (w ++ [c]) y}

variable (k P) in
/-- Strands at rest. -/
theorem single_mem_strandSpan (n : ℕ) :
    Pi.single (fun _ => x) 1 ∈ strandSpan k P x n := by
  induction n with
  | zero =>
    refine Submodule.mem_span_singleton.2 ⟨1, funext fun J => ?_⟩
    rw [Subsingleton.elim J fun _ => x]
    simp
  | succ n ih =>
    convert consRow_mem x ih []
    ext J
    simp only [consRow_apply, pathRow_nil, Pi.single_apply,
      ite_zero_mul_ite_zero, mul_one]
    refine if_congr ⟨fun e => by simp [e, Fin.tail_def], fun e => ?_⟩ rfl rfl
    rw [← Fin.cons_self_tail J, e.1, ← e.2]
    exact funext fun i => Fin.cases rfl (fun _ => rfl) i

variable {src tgt : L → V} {out inn : L → O} {κ : L → L → ℤ}

namespace IsExchangeFamily

variable [Finite L] (h : IsExchangeFamily q P src tgt out inn κ)
include h

/-- The span of the rows of `n` strands is stable under the braidings. -/
theorem vecMul_strandBraid_mem (hx : ∀ a, tgt a ≠ x.1) {n : ℕ} (s : Bool) (i : ℕ)
    {r : (Fin n → Σ v, Fin (d v)) → B} (hr : r ∈ strandSpan k P x n) :
    r ᵥ* strandBraid q B d n s i ∈ strandSpan k P x n := by
  induction n generalizing i with
  | zero => rwa [strandBraid, dif_neg (by omega), Matrix.vecMul_one]
  | succ n ih =>
    refine strandSpan_le x (S := (strandSpan k P x (n + 1)).comap
      ((strandBraid q B d (n + 1) s i).vecMulLinear.restrictScalars k)) (fun w ρ hρ => ?_) hr
    rcases i with _ | i
    · rcases n with _ | n
      · rw [strandBraid, dif_neg (by omega)]
        simpa using consRow_mem x hρ w
      refine strandSpan_le x (S := ((strandSpan k P x (n + 1 + 1)).comap ((strandBraid q B d
        (n + 1 + 1) s 0).vecMulLinear.restrictScalars k)).comap (consRow k (pathRow P x w)))
        (fun w' σ hσ => ?_) hρ
      let f : (Pairs d → B) →ₗ[k] (Fin (n + 1 + 1) → Σ v, Fin (d v)) → B :=
        { toFun := fun t J => σ (Fin.tail (Fin.tail J)) * t (J 0, J 1)
          map_add' := fun _ _ => funext fun _ => mul_add _ _ _
          map_smul' := fun _ _ => funext fun _ => mul_smul_comm _ _ _ }
      have hS : pathSpan k P x (w'.length + w.length) ≤ (strandSpan k P x (n + 1 + 1)).comap f := by
        refine Submodule.span_le.2 ?_
        rintro _ ⟨u', u, -, rfl⟩
        have e : consRow k (pathRow P x u) (consRow k (pathRow P x u') σ) = f (twoRow P x u' u) :=
          funext fun J => mul_assoc _ _ _
        exact Submodule.mem_comap.2 (e ▸ consRow_mem x (consRow_mem x hσ u') u)
      have e : consRow k (pathRow P x w) (consRow k (pathRow P x w') σ) ᵥ*
          strandBraid q B d (n + 1 + 1) s 0 = f (twoRow P x w' w ᵥ* braiding q B d s) :=
        funext fun J => consRow_consRow_vecMul_zero _ _ _ _ _
      change consRow k (pathRow P x w) (consRow k (pathRow P x w') σ) ᵥ*
        strandBraid q B d (n + 1 + 1) s 0 ∈ strandSpan k P x (n + 1 + 1)
      exact e ▸ hS ((h.stable_and_le x hx _).1 _ (twoRow_mem x le_rfl) s)
    · change consRow k (pathRow P x w) ρ ᵥ* strandBraid q B d (n + 1) s (i + 1) ∈
        strandSpan k P x (n + 1)
      rw [consRow_vecMul_succ]
      exact consRow_mem x (ih i hρ) w

/-- The span of the rows of strands is stable under the words of cabled letters. -/
theorem vecMul_cable_mem (hx : ∀ a, tgt a ≠ x.1) {n : ℕ} (a : L) (m : ℕ)
    {r : (Fin (n + 1) → Σ v, Fin (d v)) → B} (hr : r ∈ strandSpan k P x (n + 1)) :
    r ᵥ* cable (strandBraid q B d (n + 1) true) (SiteMatrix.single 0 (P a)) m ∈
      strandSpan k P x (n + 1) := by
  have hdown : ∀ m, ∀ r ∈ strandSpan k P x (n + 1),
      r ᵥ* down (strandBraid q B d (n + 1) true) m ∈ strandSpan k P x (n + 1) := by
    intro m
    induction m with
    | zero => exact fun r hr => by rwa [down, Matrix.vecMul_one]
    | succ m ih =>
      intro r hr
      rw [down, ← Matrix.vecMul_vecMul]
      exact ih _ (h.vecMul_strandBraid_mem x hx true m hr)
  induction m with
  | zero => rwa [cable, Matrix.vecMul_one]
  | succ m ih =>
    rw [cable, ← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul]
    refine strandSpan_le x (S := (strandSpan k P x (n + 1)).comap
      ((SiteMatrix.single 0 (P a)).vecMulLinear.restrictScalars k)) (fun w ρ hρ => ?_)
      (hdown m _ ih)
    change consRow k (pathRow P x w) ρ ᵥ* SiteMatrix.single 0 (P a) ∈ strandSpan k P x (n + 1)
    rw [consRow_vecMul_single, ← pathRow_append]
    exact consRow_mem x hρ _

/-- The right ideal of the rows of the paths that end with a last letter is stable under the rows of
strands. -/
theorem mul_mem_lastIdeal (hx : ∀ a, tgt a ≠ x.1) {c : L} (hc : ∀ a, κ a c = 0) {n : ℕ}
    {r : (Fin n → Σ v, Fin (d v)) → B} (hr : r ∈ strandSpan k P x n) (J : Fin n → Σ v, Fin (d v))
    {b : B} (hb : b ∈ lastIdeal P x c) : r J * b ∈ lastIdeal P x c := by
  have key : ∀ w z, ∀ b ∈ lastIdeal P x c, pathRow P x w z * b ∈ lastIdeal P x c := by
    intro w z b hb
    induction hb using Submodule.span_induction with
    | mem b hb =>
      obtain ⟨w', y, rfl⟩ := hb
      exact h.twoRow_mem_ideal x hx hc (K := lastIdeal P x c)
        (fun w y => Submodule.subset_span ⟨w, y, rfl⟩) w w' (y, z)
    | zero => simp
    | add b b' _ _ ih ih' => simpa [mul_add] using add_mem ih ih'
    | smul b' b _ ih => simpa [mul_assoc] using Submodule.smul_mem _ b' ih
  induction n generalizing b with
  | zero =>
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hr
    simpa using Submodule.smul_mem ((lastIdeal P x c).restrictScalars k) t hb
  | succ n ih =>
    refine strandSpan_le x (S := ((lastIdeal P x c).restrictScalars k).comap
      (LinearMap.mulRight k b ∘ₗ LinearMap.proj J)) (fun w ρ hρ => ?_) hr
    change ρ (Fin.tail J) * pathRow P x w (J 0) * b ∈ lastIdeal P x c
    rw [mul_assoc]
    exact ih hρ _ (key w _ b hb)

/-- **Finite generation.** The rows of parallel paths that end with a last letter are in the right
ideal of the rows of the paths that end with this letter. -/
theorem prod_cabled_mem (hx : ∀ a, tgt a ≠ x.1) {c : L} (hc : ∀ a, κ a c = 0) (n : ℕ) (p : List L)
    (J : Fin (n + 1) → Σ v, Fin (d v)) :
    ((p.map fun a => cabled q n (P a)).prod * cabled q n (P c)) (fun _ => x) J ∈
      lastIdeal P x c := by
  have hp : ∀ p : List L, ∀ r ∈ strandSpan k P x (n + 1),
      r ᵥ* (p.map fun a => cabled q n (P a)).prod ∈ strandSpan k P x (n + 1) := by
    intro p
    induction p with
    | nil => exact fun r hr => by simpa using hr
    | cons a p ih =>
      intro r hr
      rw [List.map_cons, List.prod_cons, ← Matrix.vecMul_vecMul]
      exact ih _ (h.vecMul_cable_mem x hx a _ hr)
  have hm : ∀ m, ∀ r ∈ strandSpan k P x (n + 1), ∀ J, (r ᵥ* cable (strandBraid q B d (n + 1) true)
      (SiteMatrix.single 0 (P c)) (m + 1)) J ∈ lastIdeal P x c := by
    intro m
    induction m with
    | zero =>
      intro r hr J
      refine strandSpan_le x (S := ((lastIdeal P x c).restrictScalars k).comap (LinearMap.proj J ∘ₗ
        (cable (strandBraid q B d (n + 1) true) (SiteMatrix.single 0 (P c))
          1).vecMulLinear.restrictScalars k)) (fun w ρ hρ => ?_) hr
      change (consRow k (pathRow P x w) ρ ᵥ* cable _ _ 1) J ∈ lastIdeal P x c
      rw [cable, cable, down, one_mul, one_mul, consRow_vecMul_single, ← pathRow_append]
      exact h.mul_mem_lastIdeal x hx hc hρ _ (Submodule.subset_span ⟨w, _, rfl⟩)
    | succ m ih =>
      intro r hr J
      rw [cable, ← Matrix.vecMul_vecMul, Matrix.vecMul_apply_eq_sum]
      exact sum_mem fun K _ => (lastIdeal P x c).smul_mem (.op _) (ih r hr K)
  have := hm n _ (hp p _ (single_mem_strandSpan k P x (n + 1))) J
  rwa [Matrix.vecMul_vecMul, Matrix.single_one_vecMul] at this

end IsExchangeFamily

end FurtherProofs.QuiverAzumaya

end
