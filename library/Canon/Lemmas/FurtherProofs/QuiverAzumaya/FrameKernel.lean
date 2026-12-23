/-
Common zeros of the nilpotent entries of a quantum matrix.
-/
import Canon.Lemmas.QuantumMatrix.Basic
import Mathlib.RingTheory.Ideal.Span
import Mathlib.Data.Prod.Lex

/-!
# Common zeros of nilpotent entries

Finitely many nilpotent elements of a ring that exchange in a triangular way have a common zero in
every non-zero subgroup of a module that they preserve.  So do the nilpotent entries of a quantum
matrix.
-/

namespace FurtherProofs.QuiverAzumaya

open QuantumGroup

variable {B M : Type*} [Ring B] [AddCommGroup M] [Module B M] {L : AddSubgroup M}

/-- **Nilpotent elements that exchange in a triangular way have a common zero.** -/
theorem exists_ne_zero_of_isNilpotent {ι : Type*} [Fintype ι] [LinearOrder ι] {e : ι → B}
    (hnil : ∀ i, IsNilpotent (e i))
    (hex : ∀ i j, i < j → e i * e j ∈ Ideal.span (e '' Set.Iio j)) (hL : L ≠ ⊥)
    (hst : ∀ i, ∀ m ∈ L, e i • m ∈ L) : ∃ m ∈ L, m ≠ 0 ∧ ∀ i, e i • m = 0 := by
  suffices h : ∀ s : Finset ι, IsLowerSet (s : Set ι) → ∃ m ∈ L, m ≠ 0 ∧ ∀ i ∈ s, e i • m = 0 by
    obtain ⟨m, hm, h0, h⟩ := h Finset.univ (by simpa using isLowerSet_univ)
    exact ⟨m, hm, h0, fun i => h i (Finset.mem_univ i)⟩
  intro s
  induction s using Finset.induction_on_max with
  | empty =>
    intro _
    obtain ⟨m, hm⟩ := L.bot_or_exists_ne_zero.resolve_left hL
    exact ⟨m, hm.1, hm.2, by simp⟩
  | insert a s ha ih =>
    intro hs
    have hlt : ∀ i < a, i ∈ s := fun i hi => by
      have := hs hi.le (Finset.mem_coe.2 (Finset.mem_insert_self a s))
      exact (Finset.mem_insert.1 this).resolve_left hi.ne
    obtain ⟨m, hm, h0, h⟩ := ih fun i j hij hi => hlt j (hij.trans_lt (ha i hi))
    have hpow : ∀ n, e a ^ n • m ∈ L ∧ ∀ i ∈ s, e i • e a ^ n • m = 0 := fun n => by
      induction n with
      | zero => simpa using ⟨hm, h⟩
      | succ n ihn =>
        rw [pow_succ', mul_smul]
        refine ⟨hst a _ ihn.1, fun i hi => ?_⟩
        have hker : Ideal.span (e '' Set.Iio a) ≤ LinearMap.ker
            (LinearMap.toSpanSingleton B M (e a ^ n • m)) := by
          rw [Ideal.span_le]
          rintro _ ⟨j, hj, rfl⟩
          exact ihn.2 j (hlt j hj)
        rw [← mul_smul]
        exact hker (hex i a (ha i hi))
    classical
    have hn : ∃ n, e a ^ n • m = 0 := by
      obtain ⟨n, hn⟩ := hnil a
      exact ⟨n, by rw [hn, zero_smul]⟩
    obtain ⟨n, hn'⟩ : ∃ n, Nat.find hn = n + 1 := Nat.exists_eq_succ_of_ne_zero fun h => h0 (by
      simpa [h] using Nat.find_spec hn)
    refine ⟨e a ^ n • m, (hpow n).1, Nat.find_min hn (by omega), fun i hi => ?_⟩
    rcases Finset.mem_insert.1 hi with rfl | hi
    · rw [← mul_smul, ← pow_succ', ← hn']
      exact Nat.find_spec hn
    · exact (hpow n).2 i hi

variable {k : Type*} [CommRing k] [Algebra k B] {q : kˣ} {N : ℕ} {X : Fin N → Fin N → B}

/-- **The nilpotent entries of a quantum matrix have a common zero.** -/
theorem exists_ne_zero_of_isQMatrix (h : IsQMatrix q X) {S : Set (Fin N × Fin N)}
    (hS : ∀ i j a b, i < j → a < b → (i, a) ∈ S → (j, b) ∈ S → (i, b) ∈ S)
    (hnil : ∀ u ∈ S, IsNilpotent (X u.1 u.2)) (hL : L ≠ ⊥)
    (hst : ∀ u ∈ S, ∀ m ∈ L, X u.1 u.2 • m ∈ L) :
    ∃ m ∈ L, m ≠ 0 ∧ ∀ u ∈ S, X u.1 u.2 • m = 0 := by
  classical
  let ι := {u : Fin N ×ₗ Fin N // ofLex u ∈ S}
  have : Fintype ι := Fintype.ofFinite ι
  let e : ι → B := fun u => X (ofLex u.1).1 (ofLex u.1).2
  have hex : ∀ u v : ι, u < v → e u * e v ∈ Ideal.span (e '' Set.Iio v) := by
    rintro ⟨⟨i, a⟩, hu⟩ ⟨⟨j, b⟩, hv⟩ huv
    have hmul : ∀ (c : B) (w : Fin N × Fin N) (hw : w ∈ S), toLex w < toLex (j, b) →
        c * X w.1 w.2 ∈ Ideal.span (e '' Set.Iio ⟨toLex (j, b), hv⟩) := fun c w hw hlt =>
      Ideal.mul_mem_left _ c (Ideal.subset_span ⟨⟨toLex w, hw⟩, hlt, rfl⟩)
    have hsmul : ∀ (r : k) {z : B}, z ∈ Ideal.span (e '' Set.Iio ⟨toLex (j, b), hv⟩) →
        r • z ∈ Ideal.span (e '' Set.Iio ⟨toLex (j, b), hv⟩) := fun r z hz => by
      rw [Algebra.smul_def]
      exact Ideal.mul_mem_left _ _ hz
    have hlt : toLex (i, a) < toLex (j, b) := huv
    change X i a * X j b ∈ _
    rcases Prod.Lex.toLex_lt_toLex.1 hlt with hij | ⟨hij, hab⟩
    · change i < j at hij
      rcases lt_trichotomy a b with hab | rfl | hab
      · rw [h.diag hij hab, h.anti hij hab]
        exact add_mem (hmul _ (i, a) hu hlt) (hsmul _ (hmul _ (i, b) (hS i j a b hij hab hu hv)
          (Prod.Lex.toLex_lt_toLex.2 (.inl hij))))
      · have e' : X i a * X j a = (↑q⁻¹ : k) • (X j a * X i a) := by
          rw [h.col hij, smul_smul, Units.inv_mul, one_smul]
        rw [e']
        exact hsmul _ (hmul _ (i, a) hu hlt)
      · rw [h.anti hij hab]
        exact hmul _ (i, a) hu hlt
    · change i = j at hij
      change a < b at hab
      subst hij
      have e' : X i a * X i b = (↑q⁻¹ : k) • (X i b * X i a) := by
        rw [h.row i hab, smul_smul, Units.inv_mul, one_smul]
      rw [e']
      exact hsmul _ (hmul _ (i, a) hu hlt)
  obtain ⟨m, hm, h0, hm'⟩ := exists_ne_zero_of_isNilpotent (e := e) (fun u => hnil _ u.2) hex hL
    fun u => hst _ u.2
  exact ⟨m, hm, h0, fun u hu => hm' ⟨toLex u, hu⟩⟩

end FurtherProofs.QuiverAzumaya
