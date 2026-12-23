import Canon.Lemmas.Algebra.QOscillatorChebyshev

/-!
# Sums over words at a root of unity

A function of the words of length `ℓ` in an ordered alphabet is multiplied by `p` when two
neighbouring letters in order are exchanged. If `p` is a root of unity of order `ℓ`, then its sum
over all words is the sum over the words with one letter only, since
`(x + y) ^ ℓ = x ^ ℓ + y ^ ℓ` when `y x = p x y`.

* `FurtherProofs.QuiverAzumaya.sum_eq_sum_const`: the sum.
-/

namespace FurtherProofs.QuiverAzumaya

section Multinomial

variable {k : Type*} [Field k] (p : k) (κ : Type*) [LinearOrder κ] (M : Type*) [AddCommGroup M]
  [Module k M]

/-- The functions of words that are multiplied by `p` when two neighbours in order are exchanged. -/
def wordFunctions : Submodule k (List κ → M) where
  carrier := {g | ∀ A C a b, a < b → g (A ++ b :: a :: C) = p • g (A ++ a :: b :: C)}
  add_mem' hg hh A C a b h := by
    rw [Pi.add_apply, Pi.add_apply, hg A C a b h, hh A C a b h, smul_add]
  zero_mem' _ _ _ _ _ := (smul_zero p).symm
  smul_mem' c g hg A C a b h := by
    rw [Pi.smul_apply, Pi.smul_apply, hg A C a b h, smul_comm]

variable {κ}

/-- A letter is put before a word. -/
def prepend (a : κ) : Module.End k (wordFunctions p κ M) :=
  (LinearMap.funLeft k M (List.cons a)).restrict fun _ hg A C => hg (a :: A) C

variable {p M}

/-- Letters that are put before a word commute up to `p`. -/
theorem prepend_mul {a b : κ} (h : a < b) :
    prepend p M a * prepend p M b = p • (prepend p M b * prepend p M a) :=
  LinearMap.ext fun g => Subtype.ext <| funext fun w => g.2 [] w a b h

/-- A sum of letters to the power `ℓ`. -/
theorem sum_prepend_pow {ℓ : ℕ} (hp : IsPrimitiveRoot p ℓ) (hℓ : 0 < ℓ) (s : Finset κ) :
    (∑ a ∈ s, prepend p M a) ^ ℓ = ∑ a ∈ s, prepend p M a ^ ℓ := by
  induction s using Finset.induction_on_min with
  | empty => simp [zero_pow hℓ.ne']
  | insert a s has ih =>
    have ha : a ∉ s := fun h => (has a h).false
    have h : prepend p M a * ∑ b ∈ s, prepend p M b = p • ((∑ b ∈ s, prepend p M b) *
        prepend p M a) := by
      rw [Finset.mul_sum, Finset.sum_mul, Finset.smul_sum]
      exact Finset.sum_congr rfl fun b hb => prepend_mul (has b hb)
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih, add_comm, add_comm (_ ^ ℓ)]
    exact QOscillator.add_pow_of_isPrimitiveRoot (B := Module.End k (wordFunctions p κ M)) h hp hℓ

/-- The power of a letter puts a word of one letter before a word. -/
theorem prepend_pow_apply (a : κ) (m : ℕ) (g : wordFunctions p κ M) (w : List κ) :
    ((prepend p M a ^ m) g).1 w = g.1 (List.replicate m a ++ w) := by
  induction m generalizing g with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ, Module.End.mul_apply, ih]
    rfl

/-- The power of the sum of all letters puts all words before a word. -/
theorem sum_prepend_pow_apply [Fintype κ] (m : ℕ) (g : wordFunctions p κ M) (w : List κ) :
    (((∑ a, prepend p M a) ^ m) g).1 w = ∑ I : Fin m → κ, g.1 (List.ofFn I ++ w) := by
  induction m generalizing g with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Module.End.mul_apply, ih, ← (Fin.consEquiv fun _ => κ).sum_comp,
      Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [LinearMap.sum_apply, Submodule.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [show Fin.consEquiv (fun _ => κ) (a, I) = Fin.cons a I from rfl, List.ofFn_cons]
    rfl

/-- **Vanishing `q`-multinomials**: the sum over all words is the sum over the words with one letter
only. -/
theorem sum_eq_sum_const [Fintype κ] {ℓ : ℕ} (hp : IsPrimitiveRoot p ℓ) (hℓ : 0 < ℓ)
    (f : (Fin ℓ → κ) → M)
    (hf : ∀ (I : Fin ℓ → κ) (i : ℕ) (hi : i + 1 < ℓ), I ⟨i, by omega⟩ < I ⟨i + 1, hi⟩ →
      f (I ∘ Equiv.swap ⟨i, by omega⟩ ⟨i + 1, hi⟩) = p • f I) :
    ∑ I, f I = ∑ a, f fun _ => a := by
  let g : wordFunctions p κ M := ⟨fun w => if h : w.length = ℓ then f fun i => w[i] else 0, by
    intro A C a b hab
    have hl : (A ++ b :: a :: C).length = (A ++ a :: b :: C).length := by simp
    change (if h : (A ++ b :: a :: C).length = ℓ then f fun i => (A ++ b :: a :: C)[i] else 0) =
      p • if h : (A ++ a :: b :: C).length = ℓ then f fun i => (A ++ a :: b :: C)[i] else 0
    by_cases h : (A ++ a :: b :: C).length = ℓ
    · have hA : A.length + 1 < ℓ := by
        rw [← h]
        simp
      have e := hf (fun i => (A ++ a :: b :: C)[i]) A.length hA (by simpa)
      rw [dif_pos h, dif_pos (hl.trans h), ← e]
      refine congrArg f (funext fun i => ?_)
      rw [Function.comp_apply, Equiv.swap_apply_def]
      simp only [Fin.getElem_fin, Fin.ext_iff]
      split_ifs with h1 h2
      · simp [h1]
      · simp [h2]
      · rcases Nat.lt_or_ge i A.length with h3 | h3
        · rw [List.getElem_append_left h3, List.getElem_append_left h3]
        · obtain ⟨j, hj⟩ : ∃ j, (i : ℕ) = A.length + (j + 2) := ⟨i - A.length - 2, by omega⟩
          simp [hj]
    · rw [dif_neg h, dif_neg fun e => h (hl.symm.trans e), smul_zero]⟩
  have h1 := congrArg (fun u => (u g).1 []) (sum_prepend_pow (M := M) (κ := κ) hp hℓ Finset.univ)
  simp only [sum_prepend_pow_apply, LinearMap.sum_apply, Submodule.coe_sum, Finset.sum_apply,
    prepend_pow_apply, List.append_nil] at h1
  refine (Finset.sum_congr rfl fun I _ => ?_).trans (h1.trans (Finset.sum_congr rfl fun a _ => ?_))
  · exact ((dif_pos List.length_ofFn).trans (congrArg f (funext fun i => List.getElem_ofFn _))).symm
  · exact (dif_pos List.length_replicate).trans
      (congrArg f (funext fun i => List.getElem_replicate _))

end Multinomial

end FurtherProofs.QuiverAzumaya
