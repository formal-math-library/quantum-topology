/-
The error part of a crossing as values of ordinary configurations.
-/
import Canon.Lemmas.LMOV.Configuration.Flip.Sublinks
import Canon.Lemmas.LMOV.Configuration.Ordinary

/-!
# Error parts are values of ordinary configurations

An element on the strands of a crossing is a combination of words on single strands.  Reading each
word in the configuration in which the classes of the crossing are one ordinary class turns the
functional of the crossing at the element, on all sublinks at once, into a combination of values,
whose cumulants are error terms.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main results

* `LMOV.Configuration.Config.exists_errorExpansion`.
-/

noncomputable section

namespace LMOV.Configuration.Config

open Congruence Cable HeckeAlgebraB

variable {C : Config} {i : ℕ} {v : List (ℕ × Bool)} {R : Type*} [CommRing R] {P : Setting R}
  {N : ℕ}

/-- The error part is linear in the weight. -/
theorem crossError_mul {S G : Finset ℕ} {m : ℕ} (h : offset (C.sizes P.n S) i + m ≤ N) (k w : R)
    (y : Hk P.s m) :
    C.crossError P N S G i v h (k * w) y = k * C.crossError P N S G i v h w y := by
  simp only [crossError, mul_assoc]

/-- The error part at a combination of words. -/
theorem crossError_wordsElt {S G : Finset ℕ} {m : ℕ} (h : offset (C.sizes P.n S) i + m ≤ N)
    (w : R) (L : List (R × List (ℕ × Bool))) :
    C.crossError P N S G i v h w (wordsElt P.s m L) =
      ∑ j : Fin L.length,
        L[j].1 * C.crossError P N S G i v h w (wordElt P.s m L[j].2) := by
  rw [show ∑ j : Fin L.length, L[j].1 * C.crossError P N S G i v h w (wordElt P.s m L[j].2) =
      (L.map fun rx => rx.1 * C.crossError P N S G i v h w (wordElt P.s m rx.2)).sum by
    rw [← List.ofFn_getElem_eq_map, List.sum_ofFn]; rfl]
  induction L with
  | nil => simp [wordsElt, crossError]
  | cons rx L ih =>
    rw [List.map_cons, List.sum_cons, ← ih]
    simp only [wordsElt, List.map_cons, List.sum_cons, crossError, map_add, map_smul, smul_eq_mul]
    ring

/-- **The error part as values of ordinary configurations.**  Multiplied by `e ^ 2`, the error part
of the crossing of the classes `a` and `b` at `y` is on the sublinks containing both the same
combination of values of configurations in which they are the ordinary class `a`. -/
theorem exists_errorExpansion (hC : C.IsValid) (hw : C.word = (i, true) :: v)
    (hN : C.strands P.n C.classes ≤ N) {a b : ℕ} (ha : C.lab i = a) (hb : C.lab (i + 1) = b)
    (hm : C.marked a = true ∨ C.marked b = true) {A₀ : Finset ℕ} (hA₀ : A₀ ⊆ C.classes)
    (ha₀ : a ∉ A₀) (hb₀ : b ∉ A₀) {m : ℕ}
    (hm' : C.parts P.n {a, b} i + C.parts P.n {a, b} (i + 1) = m) (y : Hk P.s m) :
    ∃ (l : ℕ) (r : Fin l → R) (V : Fin l → Finset ℕ → R),
      (∀ j, ∀ S ⊆ A₀, V j S = (C.withWord ((i, false) :: v)).value P N S) ∧
      (∀ S ⊆ A₀, ∀ h : offset (C.sizes P.n (insert a (insert b S))) i + m ≤ N,
        skeinE P.s P.n ^ 2 * C.crossError P N (insert a (insert b S))
            (C.restPositions {a, b}) i v h (C.weightProd P S) y =
          skeinE P.s P.n ^ 2 * ∑ j, r j * V j (insert a S)) ∧
      (∀ j, C.IsErrorTerm P N (C.markedCount A₀) (Cumulant.cumulant (V j) (insert a A₀))) ∧
      (y = 0 → l = 0) := by
  rcases Nat.eq_zero_or_pos P.n with hn | hn
  · refine ⟨0, fun j => 0, fun j => C.value P N, fun j => j.elim0, fun S _ h => ?_,
      fun j => j.elim0, fun _ => rfl⟩
    have he : skeinE P.s P.n = 0 := by simp [skeinE, hn]
    simp [he]
  rcases eq_or_ne y 0 with rfl | hy
  · refine ⟨0, fun j => 0, fun j => C.value P N, fun j => j.elim0, fun S _ h => ?_,
      fun j => j.elim0, fun _ => rfl⟩
    simp [crossError]
  obtain ⟨L, hL, rfl⟩ := exists_wordsElt_eq P.s y
  have hi := (isWordOn_cons.1 (hw ▸ hC.isWordOn)).1
  have hv := (isWordOn_cons.1 (hw ▸ hC.isWordOn)).2
  have hCm := hC.withWord_neg hw
  set T : Finset ℕ := {a, b} with hT
  have hil : i + 2 ≤ C.k := hi
  have hTi : ∀ p, i ≤ p → p < i + 2 → C.lab p ∈ T := fun p h₁ h₂ => by
    rcases show p = i ∨ p = i + 1 by omega with rfl | rfl <;> simp [hT, ha, hb]
  have hmp : offset (C.parts P.n T) i + m = offset (C.parts P.n T) (i + 2) := by
    rw [offset_succ, offset_succ, Nat.add_assoc, hm']
  have hnew : C.IsNewClass T a := fun _ _ _ => by simp [hT]
  have hsw : C.JoinsIn T [(i, false)] := fun l hl => by
    obtain rfl := List.mem_singleton.1 hl
    exact ⟨hi, hTi i le_rfl (by omega), hTi (i + 1) (by omega) (by omega)⟩
  have hTC : (T ∩ C.classes).Nonempty := ⟨a, Finset.mem_inter.2
    ⟨by simp [hT], ha ▸ C.lab_mem_classes (show i < C.k by omega)⟩⟩
  have hTm : (T ∩ C.markedClasses).Nonempty := by
    rcases hm with hm | hm
    · exact ⟨a, Finset.mem_inter.2 ⟨by simp [hT], Finset.mem_filter.2
        ⟨ha ▸ C.lab_mem_classes (show i < C.k by omega), hm⟩⟩⟩
    · exact ⟨b, Finset.mem_inter.2 ⟨by simp [hT], Finset.mem_filter.2
        ⟨hb ▸ C.lab_mem_classes hi, hm⟩⟩⟩
  let X : Fin L.length → Config := fun j => C.ordinary P.n T a
    (L[j].2.map fun z => (offset (C.parts P.n T) i + z.1, z.2)) [(i, false)] v
  have hdisj : ∀ {S : Finset ℕ}, S ⊆ A₀ → Disjoint S T := fun hS => by
    simp only [hT, Finset.disjoint_insert_right, Finset.disjoint_singleton_right]
    exact ⟨fun h => ha₀ (hS h), fun h => hb₀ (hS h)⟩
  have hjoin : ∀ j : Fin L.length, (C.ordinary P.n T a [] [(i, false)] v).JoinsIn {a}
      (L[j].2.map fun z => (offset (C.parts P.n T) i + z.1, z.2)) :=
    fun j => joinsIn_shift hil hTi hmp (hL _ (List.getElem_mem _))
  refine ⟨L.length, fun j => L[j].1, fun j => (X j).value P N, fun j S hS => ?_,
    fun S hS h => ?_, fun j => ?_, fun e => absurd e hy⟩
  · exact value_ordinary_of_notMem (C := C.withWord ((i, false) :: v)) P hsw hnew rfl hv (hjoin j)
      (fun h => ha₀ (hS h)) (hdisj hS) (C.strands_le_strands_classes.trans hN)
  · rw [crossError_wordsElt]
    congr 1
    refine Finset.sum_congr rfl fun j _ => congrArg _ ?_
    have hset : insert a S ∪ T = insert a (insert b S) := by ext d; simp [hT]
    have hset' : insert a S \ T = S := by
      ext d
      simp only [Finset.mem_sdiff, Finset.mem_insert, hT, Finset.mem_singleton]
      refine ⟨fun hd => hd.1.resolve_left fun e => hd.2 (Or.inl e), fun hd => ⟨Or.inr hd, ?_⟩⟩
      rintro (rfl | rfl)
      exacts [ha₀ (hS hd), hb₀ (hS hd)]
    show _ = (X j).value P N (insert a S)
    simp only [X]
    rw [value_ordinary_shift P hsw hnew hv hil hTi hmp (y := L[j].2) (hL _ (List.getElem_mem _))
      (Finset.mem_insert_self a S) (C.strands_le_strands_classes.trans hN), hset, hset',
      crossError, crossFamily_apply]
    simp only [mul_assoc]
    rfl
  · refine Submodule.subset_span ⟨X j, insert a A₀,
      isValid_ordinary (C := C) hCm hsw hnew (hjoin j), markedPositions_ordinary_lt hnew hTm,
      (strands_classes_ordinary hn hnew hTC).trans_le hN, ?_, ⟨a, Finset.mem_insert_self a A₀,
        if_pos rfl⟩, ?_, rfl⟩
    · rw [classes_ordinary hn hTC]
      refine Finset.insert_subset_insert a fun d hd => Finset.mem_sdiff.2 ⟨hA₀ hd, ?_⟩
      exact Finset.disjoint_left.1 (hdisj subset_rfl) hd
    · rw [markedCount]
      congr 1
      ext d
      simp only [Finset.mem_filter, Finset.mem_insert]
      show (d = a ∨ d ∈ A₀) ∧ (if d = a then false else C.marked d) = true ↔ _
      by_cases hd : d = a
      · simp [hd, ha₀]
      · simp [hd]

end LMOV.Configuration.Config
