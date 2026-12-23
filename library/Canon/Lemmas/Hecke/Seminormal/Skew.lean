/-
The seminormal matrices of the Hecke algebras on the first strands and on the last strands.
-/
import Canon.Lemmas.Hecke.Seminormal.Shift
import Canon.Lemmas.Young.StandardTake

/-!
# Seminormal matrices along the tower, and on the last strands

The Hecke algebra on `m + n` strands contains the Hecke algebra on the first `m` strands
(`HeckeAlgebraB.incl`) and the Hecke algebra on the last `n` strands (`HeckeAlgebraB.shift`).
In the seminormal matrices on standard tableaux with `m + n` cells:

* `HeckeAlgebraB.ContentRep.seminormalRep_incl_add`: the matrix of an element of the Hecke
  algebra on the first `m` strands vanishes between tableaux with different last `n` cells, and
  between tableaux with the same last cells it is the matrix of the element between the tableaux
  of the first `m` cells;
* `HeckeAlgebraB.ContentRep.seminormalRep_shift_apply`: the matrix of an element of the Hecke
  algebra on the last `n` strands vanishes between tableaux with different first `m` cells, and
  between tableaux with the same first cells it is a matrix entry of the seminormal
  representation attached to the content sequences of the last cells
  (`HeckeAlgebraB.ContentRep.skewEntry`), which depends only on the shape of the first cells
  (`HeckeAlgebraB.ContentRep.skewEntry_congr`).
-/

namespace HeckeAlgebraB

namespace ContentRep

open TensorRep YoungDiagram

variable {R : Type*} [CommRing R] {t : Rˣ} {m n : ℕ}

/-- **The seminormal representations along the tower, several steps.** The matrix of an element
of the Hecke algebra on `m` strands, seen in the Hecke algebra on `m + n` strands, vanishes
between tableaux with different last `n` cells, and between tableaux with the same last cells it
is the matrix of the element between the tableaux of the first `m` cells. -/
theorem seminormalRep_incl_add (ht : Admissible t) (n : ℕ)
    (x : HeckeAlgebraB R ((t : R) - 1) t m) (U V : Std (m + n)) :
    seminormalRep ht (m + n) (incl ((t : R) - 1) (t : R) (Nat.le_add_right m n) x) U V =
      if U.tailBox m = V.tailBox m then seminormalRep ht m x (U.take n) (V.take n) else 0 := by
  induction n with
  | zero =>
    have h1 : U.tailBox m = V.tailBox m := funext fun j => j.elim0
    have h2 : ∀ W : Std (m + 0), W.take 0 = W := fun W => Std.ext fun j => rfl
    rw [if_pos h1, h2, h2]
    exact congrArg (fun y => seminormalRep ht m y U V) (incl_refl_apply _ _ m x)
  | succ n ih =>
    have h1 : incl ((t : R) - 1) (t : R) (Nat.le_add_right m (n + 1)) x =
        incl ((t : R) - 1) (t : R) (Nat.le_succ (m + n))
          (incl ((t : R) - 1) (t : R) (Nat.le_add_right m n) x) :=
      (incl_incl _ _ _ _ x).symm
    have h2 : ∀ W : Std (m + (n + 1)), Std.take n (Std.trunc (m := m + n) W) = Std.take (n + 1) W :=
      fun W => Std.ext fun j => rfl
    have h3 : ∀ W W' : Std (m + (n + 1)), Std.tailBox m W = Std.tailBox m W' ↔
        W.box (Fin.last (m + n)) = W'.box (Fin.last (m + n)) ∧
          Std.tailBox m (Std.trunc (m := m + n) W) = Std.tailBox m (Std.trunc (m := m + n) W') := by
      intro W W'
      rw [funext_iff, Fin.forall_fin_succ', funext_iff, and_comm]
      rfl
    rw [h1]
    refine (seminormalRep_incl (m := m + n) ht _ U V).trans ?_
    rw [ih, h2, h2]
    by_cases h4 : Std.tailBox m U = Std.tailBox m V
    · rw [if_pos h4, if_pos ((h3 U V).1 h4).1, if_pos ((h3 U V).1 h4).2]
    · rw [if_neg h4]
      split_ifs with h5 h6
      · exact absurd ((h3 U V).2 ⟨h5, h6⟩) h4
      · rfl
      · rfl

section Tail

variable {S : Set (Fin (m + n) → ℤ)}

/-- The sequences `d` of length `n` such that the sequence `h` of length `m` followed by `d`
belongs to the set `S` of sequences of length `m + n`. -/
def tailSet (S : Set (Fin (m + n) → ℤ)) (h : Fin m → ℤ) : Set (Fin n → ℤ) :=
  {d | Fin.append h d ∈ S}

theorem posL_shiftIdx (i : Fin (n - 1)) :
    (posL (shiftIdx m i) : Fin (m + n)) = Fin.natAdd m (posL i) :=
  rfl

theorem posR_shiftIdx (i : Fin (n - 1)) :
    (posR (shiftIdx m i) : Fin (m + n)) = Fin.natAdd m (posR i) :=
  rfl

/-- Exchanging two values of the second part of a concatenated sequence. -/
theorem append_comp_swap (h : Fin m → ℤ) (d : Fin n → ℤ) (a b : Fin n) :
    Fin.append h (d ∘ Equiv.swap a b) =
      Fin.append h d ∘ Equiv.swap (Fin.natAdd m a) (Fin.natAdd m b) := by
  funext x
  induction x using Fin.addCases with
  | left j =>
    have h1 : ∀ c : Fin n, Fin.castAdd n j ≠ Fin.natAdd m c := by
      intro c hc
      rw [Fin.ext_iff] at hc
      simp only [Fin.val_castAdd, Fin.val_natAdd] at hc
      have := j.isLt
      omega
    rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne (h1 a) (h1 b), Fin.append_left,
      Fin.append_left]
  | right j =>
    rw [Function.comp_apply, (Fin.natAdd_injective n m).swap_apply, Fin.append_right,
      Fin.append_right, Function.comp_apply]

/-- The tails of the sequences of a content system with a given beginning form a content
system. -/
theorem IsContentSystem.tailSet (hS : IsContentSystem S) (h : Fin m → ℤ) :
    IsContentSystem (tailSet S h) where
  swapClosed i d hd h2 := by
    have h3 := hS.swapClosed (shiftIdx m i) (Fin.append h d) hd
      (by rw [posL_shiftIdx, posR_shiftIdx, Fin.append_right, Fin.append_right]; exact h2)
    rw [posL_shiftIdx, posR_shiftIdx, ← append_comp_swap] at h3
    exact h3
  succ_ne i d hd := by
    have h3 := hS.succ_ne (shiftIdx m i) (Fin.append h d) hd
    rwa [posL_shiftIdx, posR_shiftIdx, Fin.append_right, Fin.append_right] at h3
  succ_succ_ne i j hij d hd := by
    have h3 := hS.succ_succ_ne (shiftIdx m i) (shiftIdx m j)
      (by simp only [shiftIdx_val, hij]; omega) (Fin.append h d) hd
    rwa [posL_shiftIdx, posR_shiftIdx, Fin.append_right, Fin.append_right] at h3

/-- **The Hecke algebra on the last strands acts on the tails.** On the sequences that begin
with a fixed sequence `h` of length `m`, an element of the Hecke algebra on the last `n` strands
acts in the seminormal representation of a content system `S` as it does in the seminormal
representation of the content system of the tails. -/
theorem rep_shift_mapDomain (ht : Admissible t) (hS : IsContentSystem S) (h : Fin m → ℤ)
    (z : HeckeAlgebraB R ((t : R) - 1) t n) {x : (Fin n → ℤ) →₀ R}
    (hx : x ∈ Finsupp.supported R R (tailSet S h)) :
    rep ht hS (shift ((t : R) - 1) (t : R) m z) (Finsupp.mapDomain (Fin.append h) x) =
      Finsupp.mapDomain (Fin.append h) (rep ht (hS.tailSet h) z x) := by
  induction z using HeckeAlgebraB.induction_on generalizing x with
  | scalar r =>
    rw [AlgHom.commutes, AlgHom.commutes, AlgHom.commutes, Module.algebraMap_end_apply,
      Module.algebraMap_end_apply, Finsupp.mapDomain_smul]
  | gen i =>
    rw [shift_T, rep_T, rep_T]
    rw [Finsupp.supported_eq_span_single] at hx
    refine LinearMap.eqOn_span
      (f := (sop t S (posL (shiftIdx m i)) (posR (shiftIdx m i))).comp
        (Finsupp.lmapDomain R R (Fin.append h)))
      (g := (Finsupp.lmapDomain R R (Fin.append h)).comp
        (sop t (tailSet S h) (posL i) (posR i))) ?_ hx
    rintro _ ⟨d, hd, rfl⟩
    have hd' : Fin.append h d ∈ S := hd
    have e1 : ∀ d' : Fin n → ℤ, Finsupp.mapDomain (Fin.append h) (bas d' : (Fin n → ℤ) →₀ R) =
        bas (Fin.append h d') := fun d' => Finsupp.mapDomain_single
    change sop t S _ _ (Finsupp.mapDomain (Fin.append h) (bas d)) =
      Finsupp.mapDomain (Fin.append h) (sop t (tailSet S h) (posL i) (posR i) (bas d))
    rw [e1, sop_bas_of_mem t _ _ hd', sop_bas_of_mem t _ _ hd, Finsupp.mapDomain_add,
      Finsupp.mapDomain_smul, Finsupp.mapDomain_smul, e1, e1, posL_shiftIdx, posR_shiftIdx,
      Fin.append_right, Fin.append_right, append_comp_swap]
  | add a b ha hb =>
    rw [map_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, ha hx, hb hx,
      Finsupp.mapDomain_add]
  | mul a b ha hb =>
    rw [map_mul, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, hb hx,
      ha (rep_mem_supported ht (hS.tailSet h) b hx)]

end Tail

/-- The seminormal representation depends only on the set of sequences. -/
theorem rep_congr (ht : Admissible t) {S S' : Set (Fin m → ℤ)} (hS : IsContentSystem S)
    (hS' : IsContentSystem S') (h : S = S') : rep ht hS = rep ht hS' := by
  subst h
  rfl

/-- The tails of the content sequences of the standard tableaux with `m + n` cells that begin
with the content sequence of a standard tableau `P` with `m` cells depend only on the shape of
`P`. -/
theorem tailSet_stdContents_congr {P P' : Std m} (h : P.shape = P'.shape) :
    tailSet (stdContents (m + n)) P.content = tailSet (stdContents (m + n)) P'.content := by
  have key : ∀ {P P' : Std m}, P.shape = P'.shape → ∀ d : Fin n → ℤ,
      d ∈ tailSet (stdContents (m + n)) P.content →
        d ∈ tailSet (stdContents (m + n)) P'.content := by
    rintro P P' h d ⟨W, hW⟩
    have hW' : W.content = Fin.append P.content d := hW
    have h1 : Std.take n W = P := by
      refine Std.content_injective (funext fun j => ?_)
      rw [Std.take_content, hW', Fin.append_left]
    have h2 : Std.tailContent m W = d := by
      funext j
      rw [Std.tailContent, hW', Fin.append_right]
    refine ⟨W.replaceTake P' (by rw [h1, h]), ?_⟩
    rw [Std.content_replaceTake, h2]
  exact Set.ext fun d => ⟨key h d, key h.symm d⟩

/-- The entries of the matrices of the Hecke algebra on the last `n` strands: for a standard
tableau `P` with `m` cells and two sequences `d`, `d'` of length `n`, the coefficient of `d` in
the image of `d'` under an element of the Hecke algebra on `n` strands, in the seminormal
representation attached to the tails of the content sequences that begin with the content
sequence of `P`. -/
noncomputable def skewEntry (ht : Admissible t) (z : HeckeAlgebraB R ((t : R) - 1) t n)
    (P : Std m) (d d' : Fin n → ℤ) : R :=
  rep ht ((isContentSystem_stdContents (m + n)).tailSet P.content) z (bas d') d

/-- The entries of the matrices of the Hecke algebra on the last strands depend only on the
shape of the first cells. -/
theorem skewEntry_congr (ht : Admissible t) (z : HeckeAlgebraB R ((t : R) - 1) t n)
    {P P' : Std m} (h : P.shape = P'.shape) : skewEntry ht z P = skewEntry ht z P' := by
  funext d d'
  unfold skewEntry
  rw [rep_congr ht _ ((isContentSystem_stdContents (m + n)).tailSet P'.content)
    (tailSet_stdContents_congr (n := n) h)]

/-- **The seminormal matrices of the Hecke algebra on the last strands.** The matrix of an
element of the Hecke algebra on the last `n` strands vanishes between tableaux with different
first `m` cells; between tableaux with the same first cells it is given by the content
sequences of the last cells. -/
theorem seminormalRep_shift_apply (ht : Admissible t) (z : HeckeAlgebraB R ((t : R) - 1) t n)
    (U V : Std (m + n)) :
    seminormalRep ht (m + n) (shift ((t : R) - 1) (t : R) m z) U V =
      if U.take n = V.take n then
        skewEntry ht z (V.take n) (U.tailContent m) (V.tailContent m)
      else 0 := by
  have hV : V.tailContent m ∈ tailSet (stdContents (m + n)) (V.take n).content := by
    change Fin.append (V.take n).content (V.tailContent m) ∈ stdContents (m + n)
    rw [← Std.content_eq_append]
    exact content_mem_stdContents V
  have hx : (bas (V.tailContent m) : (Fin n → ℤ) →₀ R) ∈
      Finsupp.supported R R (tailSet (stdContents (m + n)) (V.take n).content) := by
    rw [Finsupp.supported_eq_span_single]
    exact Submodule.subset_span ⟨_, hV, rfl⟩
  have h1 : (bas V.content : (Fin (m + n) → ℤ) →₀ R) =
      Finsupp.mapDomain (Fin.append (V.take n).content) (bas (V.tailContent m)) := by
    rw [bas, bas, Finsupp.mapDomain_single, ← Std.content_eq_append]
  rw [seminormalRep_apply, h1, rep_shift_mapDomain ht _ _ z hx, Std.content_eq_append U]
  have hinj : Function.Injective (Fin.append (V.take n).content : (Fin n → ℤ) → _) := by
    intro d d' hdd
    funext j
    have := congrFun hdd (Fin.natAdd m j)
    rwa [Fin.append_right, Fin.append_right] at this
  by_cases hUV : U.take n = V.take n
  · rw [if_pos hUV, hUV, Finsupp.mapDomain_apply hinj]
    rfl
  · rw [if_neg hUV]
    refine Finsupp.mapDomain_of_notMem_range _ _ ?_
    rintro ⟨d, hd⟩
    refine hUV (Std.content_injective (funext fun j => ?_))
    have := congrFun hd (Fin.castAdd n j)
    rw [Fin.append_left, Fin.append_left] at this
    exact this.symm

/-- The matrix of an element of the Hecke algebra on the last strands vanishes between tableaux
with different first cells. -/
theorem seminormalRep_shift_apply_of_take_ne (ht : Admissible t)
    (z : HeckeAlgebraB R ((t : R) - 1) t n) {U V : Std (m + n)} (h : U.take n ≠ V.take n) :
    seminormalRep ht (m + n) (shift ((t : R) - 1) (t : R) m z) U V = 0 := by
  rw [seminormalRep_shift_apply, if_neg h]

end ContentRep

end HeckeAlgebraB
