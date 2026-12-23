/-
The elements `T_w (E_i)` for a word `w` in letters of finite type: positivity and degrees.
-/
import Canon.Lemmas.FurtherTheory.SymmetricPair.Letters
import Canon.Lemmas.QuantumGroup.RMatrix.QuasiCartan
import Canon.Lemmas.QuantumGroup.SymmetricPair.Coideal

/-!
# The elements `T_w (E_i)` of a parabolic subset of finite type

Let `C` be a Cartan datum, let `w` be a reduced word whose letters span a diagram of finite type,
and let `i` be an index that is not one of these letters.  No condition is put on `C` itself.

## Main results

* `FurtherTheory.SymmetricPair.braidImageE_map_mem_posSub`: `T_w (E_i)` lies in the positive part.
* `FurtherTheory.SymmetricPair.braidImageE_map_mem_gradedPart`: its degree is `w α_i`.
* `FurtherTheory.SymmetricPair.braidImageE_map_cons_mem_kerR`: the skew derivation `r_j` of the
  first letter `j` of `w` kills it.

## Implementation notes

The `T_w (E_j)` for letters `j` come from the quantum group of the letters, where they are known;
the ones for `i` follow by induction on the word.
-/

namespace FurtherTheory.SymmetricPair

open QuantumGroup Finsupp

section Kernel

variable {I : Type*} [DecidableEq I] {C : CartanDatum I} {k : Type*} [Field k] {q : kˣ}
  (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)

include hq

/-- The kernel of the evaluation of words in the `E_i` is the radical, for every Cartan datum. -/
theorem eval_E_eq_zero_iff_mem_radical (x : List I →₀ k) :
    Words.eval (Uq.E k q (RootDatum.rootLattice C)) x = 0 ↔ x ∈ Words.radical q C :=
  Uq.eval_E_eq_zero_iff hq (fun _ hx => (Words.eval_E_eq_zero_iff q _ _).2
    (Words.radical_le_serreSub q (RootDatum.rootLattice C) hq hx)) x

/-- The kernel of the skew derivation `r_i` in the positive part, as a subalgebra. -/
noncomputable def kerRAlg (i : I) : Subalgebra k (Uq k q (RootDatum.rootLattice C)) where
  __ := Uq.kerR q (RootDatum.rootLattice C) i
  mul_mem' := Uq.mul_mem_kerR hq (eval_E_eq_zero_iff_mem_radical hq) i
  algebraMap_mem' r := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ r (Uq.one_mem_kerR hq (eval_E_eq_zero_iff_mem_radical hq) i)

end Kernel

section Restrict

variable {I J : Type*} {C : CartanDatum I} {ι : J → I} (hι : Function.Injective ι) {k : Type*}
  [Field k] {q : kˣ}

/-- The map of quantum groups renames the letters of a word in the `E_j`. -/
theorem restrictHom_eval_E (x : List J →₀ k) :
    restrictHom hι k q (Words.eval (Uq.E k q (RootDatum.rootLattice (C.comap ι hι))) x) =
      Words.eval (Uq.E k q (RootDatum.rootLattice C)) (Words.mapLetters k ι x) := by
  rw [Words.map_eval]
  simp only [restrictHom_E]
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, hx, hy, map_add, map_add]
  | single w c => simp [Words.eval_single, Function.comp_def]

/-- The map of quantum groups preserves the positive part. -/
theorem restrictHom_mem_posSub {x : Uq k q (RootDatum.rootLattice (C.comap ι hι))}
    (hx : x ∈ Uq.posSub q (RootDatum.rootLattice (C.comap ι hι))) :
    restrictHom hι k q x ∈ Uq.posSub q (RootDatum.rootLattice C) := by
  obtain ⟨y, rfl⟩ := hx
  exact ⟨_, (restrictHom_eval_E hι y).symm⟩

/-- The map of quantum groups renames the degrees. -/
theorem restrictHom_mem_gradedPart {x : Uq k q (RootDatum.rootLattice (C.comap ι hι))}
    {μ : J →₀ ℤ} (hx : x ∈ Uq.gradedPart k q (RootDatum.rootLattice (C.comap ι hι)) μ) :
    restrictHom hι k q x ∈
      Uq.gradedPart k q (RootDatum.rootLattice C) (mapDomain ι μ) := by
  classical
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l, rfl, rfl⟩ := hx
    induction l with
    | nil =>
      simpa using SetLike.one_mem_graded (Uq.gradedPart k q (RootDatum.rootLattice C))
    | cons a l ih =>
      rw [List.map_cons, List.map_cons, List.prod_cons, List.sum_cons, map_mul, mapDomain_add]
      refine SetLike.mul_mem_graded ?_ ih
      rcases a with j | j | μ
      · simpa [Uq.generator, Uq.symbolDegree, mapDomain_single] using
          Uq.E_mem_gradedPart k q (RootDatum.rootLattice C) (ι j)
      · simpa [Uq.generator, Uq.symbolDegree, -single_neg, ← single_neg, mapDomain_single] using
          Uq.F_mem_gradedPart k q (RootDatum.rootLattice C) (ι j)
      · simpa [Uq.generator, Uq.symbolDegree] using
          Uq.K_mem_gradedPart k q (RootDatum.rootLattice C) (mapDomain ι μ)
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx

/-- The renaming of the letters commutes with the skew derivation `r_i`. -/
theorem derR_mapLetters [DecidableEq I] [DecidableEq J] (j : J) (x : List J →₀ k) :
    Words.derR q C (ι j) (Words.mapLetters k ι x) =
      Words.mapLetters k ι (Words.derR q (C.comap ι hι) j x) := by
  have hrev : ∀ y : List J →₀ k,
      Words.mapLetters k ι (Words.rev y) = Words.rev (Words.mapLetters k ι y) := fun y => by
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add y z hy hz => simp only [map_add, hy, hz]
    | single w c => simp
  rw [← Words.rev_rev (Words.mapLetters k ι x), ← hrev, Words.derR_rev,
    Words.derL_mapLetters q C hι, ← hrev, ← Words.derR_rev, Words.rev_rev]

/-- The map of quantum groups carries the kernel of `r_j` into that of `r_(ι j)`. -/
theorem restrictHom_mem_kerR [DecidableEq I] [DecidableEq J] (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    {j : J} {x : Uq k q (RootDatum.rootLattice (C.comap ι hι))}
    (hx : x ∈ Uq.kerR q (RootDatum.rootLattice (C.comap ι hι)) j) :
    restrictHom hι k q x ∈ Uq.kerR q (RootDatum.rootLattice C) (ι j) := by
  refine ⟨restrictHom_mem_posSub hι hx.1, ?_⟩
  obtain ⟨⟨y, rfl⟩, hy⟩ := hx
  rw [SetLike.mem_coe, LinearMap.mem_ker,
    Uq.derRU_eval hq (eval_E_eq_zero_iff_mem_radical hq)] at hy
  rw [SetLike.mem_coe, LinearMap.mem_ker, restrictHom_eval_E,
    Uq.derRU_eval hq (eval_E_eq_zero_iff_mem_radical hq), derR_mapLetters hι,
    ← restrictHom_eval_E, hy, map_zero]

end Restrict

section Positive

variable {I J : Type*} [DecidableEq I] {C : CartanDatum I} {k : Type*} [Field k] {q : kˣ}

/-- A subalgebra that contains `T_w (E_i)` and `T_w (E_j)` contains `T_w T_j (E_i)`. -/
theorem braidImageE_append_singleton_mem {S : Subalgebra k (Uq k q (RootDatum.rootLattice C))}
    {w : List I} {i j : I} (hij : i ≠ j) (hi : Uq.braidImageE k q C w i ∈ S)
    (hj : Uq.braidImageE k q C w j ∈ S) : Uq.braidImageE k q C (w ++ [j]) i ∈ S := by
  have hdp : ∀ n, dividedPowerB (q ^ C.d j) (Uq.braidImageE k q C w j) n ∈ S := fun n =>
    S.smul_mem (pow_mem hj n) _
  rw [braidImageE_append_singleton w hij]
  exact sum_mem fun s _ => S.smul_mem (mul_mem (mul_mem (hdp _) hi) (hdp _)) _

variable [Fintype J] [DecidableEq J] {ι : J → I} (hι : Function.Injective ι)
  (hC : (C.comap ι hι).IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) {i : I}
  (hi : i ∉ Set.range ι)

include hC hq hi

/-- `T_w (E_i)` lies in the positive part, for a reduced word `w` in letters of finite type and an
index `i` that is not one of them. -/
theorem braidImageE_map_mem_posSub {w : List J} (hw : (C.comap ι hι).IsReducedWord w) :
    Uq.braidImageE k q C (w.map ι) i ∈ Uq.posSub q (RootDatum.rootLattice C) := by
  rw [Uq.posSub_eq_posPart]
  induction w using List.reverseRecOn with
  | nil =>
    have h := Uq.E_mem_posSub (k := k) (q := q) (R := RootDatum.rootLattice C) i
    rw [Uq.posSub_eq_posPart] at h
    simpa [braidImageE_nil] using h
  | append_singleton w j ih =>
    have h := restrictHom_mem_posSub hι
      (Uq.braidImageE_mem_posSub_and_gradedPart (k := k) hC hq hw).1
    rw [Uq.posSub_eq_posPart, restrictHom_braidImageE] at h
    rw [List.map_append, List.map_singleton]
    exact braidImageE_append_singleton_mem (fun h => hi ⟨j, h.symm⟩)
      (ih (CartanDatum.IsReducedWord.of_append_left _ hw)) h

/-- The degree of `T_w (E_i)`. -/
theorem braidImageE_map_mem_gradedPart {w : List J} (hw : (C.comap ι hι).IsReducedWord w) :
    Uq.braidImageE k q C (w.map ι) i ∈ Uq.gradedPart k q (RootDatum.rootLattice C)
      (C.wordProd (w.map ι) (single i 1)) := by
  classical
  induction w using List.reverseRecOn with
  | nil =>
    simpa [braidImageE_nil] using Uq.E_mem_gradedPart k q (RootDatum.rootLattice C) i
  | append_singleton w j ih =>
    have hij : i ≠ ι j := fun h => hi ⟨j, h.symm⟩
    have h := restrictHom_mem_gradedPart hι
      (Uq.braidImageE_mem_posSub_and_gradedPart (k := k) hC hq hw).2
    rw [restrictHom_braidImageE, ← wordProd_map hι, mapDomain_single] at h
    have hdp : ∀ n, dividedPowerB (q ^ C.d (ι j)) (Uq.braidImageE k q C (w.map ι) (ι j)) n ∈
        Uq.gradedPart k q (RootDatum.rootLattice C)
          (n • C.wordProd (w.map ι) (single (ι j) 1)) := fun n =>
      Submodule.smul_mem _ _ (SetLike.pow_mem_graded n h)
    rw [List.map_append, List.map_singleton, braidImageE_append_singleton _ hij]
    refine sum_mem fun s hs => Submodule.smul_mem _ _ ?_
    have h1 := SetLike.mul_mem_graded (SetLike.mul_mem_graded (hdp ((-C.cartan (ι j) i).toNat - s))
      (ih (CartanDatum.IsReducedWord.of_append_left _ hw))) (hdp s)
    rwa [add_right_comm, ← add_smul,
      Nat.sub_add_cancel (Nat.lt_succ_iff.1 (Finset.mem_range.1 hs)),
      ← map_rootLatticeReflection_single_of_ne C _ hij, ← AddMonoidHom.comp_apply,
      ← CartanDatum.wordProd_append_singleton] at h1

/-- `T_w (E_i)` is killed by the skew derivation `r_j` of the first letter `j` of `w`. -/
theorem braidImageE_map_cons_mem_kerR {j : J} {w : List J}
    (hw : (C.comap ι hι).IsReducedWord (j :: w)) :
    Uq.braidImageE k q C ((j :: w).map ι) i ∈ Uq.kerR q (RootDatum.rootLattice C) (ι j) := by
  have hij : ∀ l, i ≠ ι l := fun l h => hi ⟨l, h.symm⟩
  change _ ∈ kerRAlg hq (ι j)
  induction w using List.reverseRecOn with
  | nil =>
    have h : Uq.braidImageE k q C [ι j] i = Uq.braidE k q C (ι j) i := by
      rw [braidImageE_eq_lift, wordSubst_apply]
      exact Uq.lift_braidSubst_symbolE hq (ι j) i
    rw [List.map_singleton, h, Uq.braidE, if_neg (hij j)]
    exact Submodule.smul_mem _ _ (Uq.stringE_mem_kerR hq
      (fun _ hx => (eval_E_eq_zero_iff_mem_radical hq _).2 hx) (hij j).symm _)
  | append_singleton w l ih =>
    have h := restrictHom_mem_kerR hι hq (Submodule.mem_inf.2 (Submodule.mem_inf.1
      (Uq.derRU_braidImageE_cons (k := k) hC hq hw)))
    rw [restrictHom_braidImageE] at h
    rw [← List.cons_append, List.map_append, List.map_singleton]
    exact braidImageE_append_singleton_mem (hij l)
      (ih (CartanDatum.IsReducedWord.of_append_left _ (u := j :: w) hw)) h

end Positive

end FurtherTheory.SymmetricPair
