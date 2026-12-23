/-
The seminormal operators of the Hecke algebra of type A on integer sequences.
-/
import Canon.Lemmas.Hecke.Seminormal.QNum
import Canon.Lemmas.Hecke.TensorRep

/-!
# The seminormal representation of the Hecke algebra on content sequences

Let `t` be an admissible unit of a commutative ring `R` (all quantum integers `[k]`, `k ≥ 1`, are
units). On the free module on integer sequences `f : P → ℤ` and for two positions `u`, `v` the
operator `HeckeAlgebraB.ContentRep.sop t S u v` sends a sequence `f` of the set `S` to

`(t ^ d / [d]) f + (1 - 1 / [d]) (f ∘ swap u v)`,  `d = f v - f u`,

where the second term is present only if `|d| ≥ 2`, and multiplies the sequences outside `S`
by `t`. If `S` is closed under the exchanges with `|d| ≥ 2` and the values of its sequences at
the positions involved are distinct, these operators satisfy the quadratic relation
`(T - t) (T + 1) = 0`, commute at disjoint pairs of positions, and satisfy the braid relation at
three positions.

For sequences of length `m` this gives, for every *content system* `S`
(`HeckeAlgebraB.ContentRep.IsContentSystem`: closed under the exchanges of neighbours whose
values differ by at least `2`, with `f (i + 1) ≠ f i` and `f (i + 2) ≠ f i`), a representation
`HeckeAlgebraB.ContentRep.rep` of the Hecke algebra `HeckeAlgebraB R (t - 1) t m` on the free
module on all sequences, which preserves the span of `S`. The content sequences of the standard
Young tableaux with `m` cells form such a system.

The Jucys–Murphy elements `HeckeAlgebraB.ContentRep.jm`, defined by `L₀ = 0` and
`L_{j+1} = t⁻¹ (T_j L_j T_j + T_j)`, act diagonally: `L_j f = [f j] f` for `f` in a content
system whose sequences start with `0`.
-/

namespace HeckeAlgebraB

namespace ContentRep

open TensorRep

section Operators

variable {R : Type*} [CommRing R] {P : Type*} [DecidableEq P]

/-- The set `S` of integer sequences is closed under the exchange of the values at `u` and `v`
for the sequences whose values there differ by at least `2`. -/
def SwapClosed (S : Set (P → ℤ)) (u v : P) : Prop :=
  ∀ f ∈ S, 2 ≤ |f v - f u| → f ∘ Equiv.swap u v ∈ S

theorem SwapClosed.mem_of_offC_ne_zero {S : Set (P → ℤ)} {u v : P} (h : SwapClosed S u v)
    (t : Rˣ) {f : P → ℤ} (hf : f ∈ S) (hne : offC t (f v - f u) ≠ 0) :
    f ∘ Equiv.swap u v ∈ S := by
  refine h f hf ?_
  by_contra hlt
  exact hne (offC_of_not_le t hlt)

open Classical in
/-- The seminormal operator for the positions `u`, `v` and the set `S` of sequences. -/
noncomputable def sop (t : Rˣ) (S : Set (P → ℤ)) (u v : P) :
    ((P → ℤ) →₀ R) →ₗ[R] ((P → ℤ) →₀ R) :=
  Finsupp.linearCombination R fun f : P → ℤ =>
    if f ∈ S then diagC t (f v - f u) • bas f + offC t (f v - f u) • bas (f ∘ Equiv.swap u v)
    else (t : R) • bas f

/-- The seminormal operator on a sequence of `S`. -/
theorem sop_bas_of_mem (t : Rˣ) {S : Set (P → ℤ)} (u v : P) {f : P → ℤ} (hf : f ∈ S) :
    sop t S u v (bas f) =
      diagC t (f v - f u) • bas f + offC t (f v - f u) • bas (f ∘ Equiv.swap u v) := by
  simp [sop, bas, hf]

/-- The seminormal operator on a sequence outside `S`. -/
theorem sop_bas_of_notMem (t : Rˣ) {S : Set (P → ℤ)} (u v : P) {f : P → ℤ} (hf : f ∉ S) :
    sop t S u v (bas f) = (t : R) • bas f := by
  simp [sop, bas, hf]

/-- The seminormal operator on a multiple `c f` of a sequence that lies in `S` unless
`c = 0`. -/
theorem smul_sop_bas (t : Rˣ) {S : Set (P → ℤ)} (u v : P) {f : P → ℤ} (c : R)
    (hc : c ≠ 0 → f ∈ S) :
    c • sop t S u v (bas f) =
      (c * diagC t (f v - f u)) • bas f +
        (c * offC t (f v - f u)) • bas (f ∘ Equiv.swap u v) := by
  by_cases h : c = 0
  · simp [h]
  · rw [sop_bas_of_mem t u v (hc h), smul_add, smul_smul, smul_smul]

/-- The quadratic relation of the seminormal operators. -/
theorem sop_quadratic {t : Rˣ} (ht : Admissible t) {S : Set (P → ℤ)} {u v : P}
    (hS : SwapClosed S u v) (hne : ∀ f ∈ S, f v ≠ f u) :
    sop t S u v ∘ₗ sop t S u v = ((t : R) - 1) • sop t S u v + (t : R) • LinearMap.id := by
  apply hom_ext_bas
  intro f
  by_cases hf : f ∈ S
  · have hd : f v - f u ≠ 0 := sub_ne_zero.2 (hne f hf)
    have e1 : (f ∘ Equiv.swap u v) v - (f ∘ Equiv.swap u v) u = -(f v - f u) := by simp
    have h2 := smul_sop_bas t u v (offC t (f v - f u))
      (fun h0 => hS.mem_of_offC_ne_zero t hf h0)
    simp only [LinearMap.comp_apply, sop_bas_of_mem t u v hf, map_add, map_smul,
      LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply]
    rw [h2, e1, comp_swap_swap]
    have F1 := ht.diagC_add_neg hd
    have F2 := ht.offC_mul_neg hd
    linear_combination (norm := module) F2 • bas f +
      (offC t (f v - f u) * F1) • bas (f ∘ Equiv.swap u v)
  · simp only [LinearMap.comp_apply, sop_bas_of_notMem t u v hf, map_smul, LinearMap.add_apply,
      LinearMap.smul_apply, LinearMap.id_apply]
    module

/-- Seminormal operators at two disjoint pairs of positions commute. -/
theorem sop_comm (t : Rˣ) {S : Set (P → ℤ)} {u v w x : P} (hwu : w ≠ u) (hwv : w ≠ v)
    (hxu : x ≠ u) (hxv : x ≠ v) (h1 : SwapClosed S u v) (h2 : SwapClosed S w x) :
    sop t S u v ∘ₗ sop t S w x = sop t S w x ∘ₗ sop t S u v := by
  apply hom_ext_bas
  intro f
  by_cases hf : f ∈ S
  · have g1 := smul_sop_bas t u v (f := f ∘ Equiv.swap w x) (offC t (f x - f w))
      (fun h0 => h2.mem_of_offC_ne_zero t hf h0)
    have g2 := smul_sop_bas t w x (f := f ∘ Equiv.swap u v) (offC t (f v - f u))
      (fun h0 => h1.mem_of_offC_ne_zero t hf h0)
    simp only [LinearMap.comp_apply, sop_bas_of_mem t u v hf, sop_bas_of_mem t w x hf, map_add,
      map_smul]
    rw [g1, g2]
    simp only [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hwu hwv,
      Equiv.swap_apply_of_ne_of_ne hxu hxv, Equiv.swap_apply_of_ne_of_ne hwu.symm hxu.symm,
      Equiv.swap_apply_of_ne_of_ne hwv.symm hxv.symm, comp_swap_comm f hwu hwv hxu hxv]
    module
  · simp only [LinearMap.comp_apply, sop_bas_of_notMem t u v hf, sop_bas_of_notMem t w x hf,
      map_smul]

/-- The seminormal operator at the first two of three distinct positions, on a multiple of a
sequence whose values at these positions are given. -/
theorem smul_sop_left_put (t : Rˣ) {S : Set (P → ℤ)} (f : P → ℤ) {u v : P} (huv : u ≠ v)
    (w : P) (x y z : ℤ) (c : R) (hc : c ≠ 0 → put f u v w x y z ∈ S) :
    c • sop t S u v (bas (put f u v w x y z)) =
      (c * diagC t (y - x)) • bas (put f u v w x y z) +
        (c * offC t (y - x)) • bas (put f u v w y x z) := by
  rw [smul_sop_bas t u v c hc, put_swap_left f huv]
  simp [put, huv.symm]

/-- The seminormal operator at the last two of three distinct positions, on a multiple of a
sequence whose values at these positions are given. -/
theorem smul_sop_right_put (t : Rˣ) {S : Set (P → ℤ)} (f : P → ℤ) {u v w : P} (huv : u ≠ v)
    (huw : u ≠ w) (hvw : v ≠ w) (x y z : ℤ) (c : R) (hc : c ≠ 0 → put f u v w x y z ∈ S) :
    c • sop t S v w (bas (put f u v w x y z)) =
      (c * diagC t (z - y)) • bas (put f u v w x y z) +
        (c * offC t (z - y)) • bas (put f u v w x z y) := by
  rw [smul_sop_bas t v w c hc, put_swap_right f huv huw hvw]
  simp [put, huv.symm, huw.symm, hvw.symm]

/-- If `c x` is in the span of `S` (that is, `x ∈ S` unless `c = 0`), then so is the multiple of
the sequence exchanged at the first two positions that the seminormal operator produces. -/
theorem SwapClosed.guard_left {S : Set (P → ℤ)} {u v : P} (h : SwapClosed S u v) (t : Rˣ)
    (f : P → ℤ) (huv : u ≠ v) (w : P) {x y z : ℤ} {c : R}
    (hc : c ≠ 0 → put f u v w x y z ∈ S) :
    c * offC t (y - x) ≠ 0 → put f u v w y x z ∈ S := by
  intro hne
  have hc0 : c ≠ 0 := fun h0 => hne (by rw [h0, zero_mul])
  have hoff : offC t (y - x) ≠ 0 := fun h0 => hne (by rw [h0, mul_zero])
  have := h.mem_of_offC_ne_zero t (hc hc0) (by simpa [put, huv.symm] using hoff)
  rwa [put_swap_left f huv] at this

/-- The same for the exchange at the last two positions. -/
theorem SwapClosed.guard_right {S : Set (P → ℤ)} {v w : P} (h : SwapClosed S v w) (t : Rˣ)
    (f : P → ℤ) {u : P} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) {x y z : ℤ} {c : R}
    (hc : c ≠ 0 → put f u v w x y z ∈ S) :
    c * offC t (z - y) ≠ 0 → put f u v w x z y ∈ S := by
  intro hne
  have hc0 : c ≠ 0 := fun h0 => hne (by rw [h0, zero_mul])
  have hoff : offC t (z - y) ≠ 0 := fun h0 => hne (by rw [h0, mul_zero])
  have := h.mem_of_offC_ne_zero t (hc hc0)
    (by simpa [put, huv.symm, huw.symm, hvw.symm] using hoff)
  rwa [put_swap_right f huv huw hvw] at this

omit [DecidableEq P] in
theorem guard_mul {S : Set (P → ℤ)} {g : P → ℤ} {c : R} (hc : c ≠ 0 → g ∈ S) (d : R) :
    c * d ≠ 0 → g ∈ S := fun hne => hc fun h0 => hne (by rw [h0, zero_mul])

/-- The braid relation of the seminormal operators at three distinct positions, for a set `S`
closed under the two exchanges whose sequences take distinct values at the three positions. -/
theorem sop_braid {t : Rˣ} (ht : Admissible t) {S : Set (P → ℤ)} {u v w : P} (huv : u ≠ v)
    (huw : u ≠ w) (hvw : v ≠ w) (h1 : SwapClosed S u v) (h2 : SwapClosed S v w)
    (hd : ∀ f ∈ S, f u ≠ f v ∧ f v ≠ f w ∧ f u ≠ f w) :
    sop t S u v ∘ₗ sop t S v w ∘ₗ sop t S u v =
      sop t S v w ∘ₗ sop t S u v ∘ₗ sop t S v w := by
  apply hom_ext_bas
  intro f
  by_cases hf : f ∈ S
  · obtain ⟨hab, hbc, hac⟩ := hd f hf
    have h0 : put f u v w (f u) (f v) (f w) ∈ S := by rw [put_self]; exact hf
    rw [← put_self f u v w]
    generalize f u = a at hab hbc hac h0
    generalize f v = b at hab hbc hac h0
    generalize f w = c at hab hbc hac h0
    -- guards
    have gabc : (1 : R) ≠ 0 → put f u v w a b c ∈ S := fun _ => h0
    have gbac := h1.guard_left t f huv w gabc
    have gacb := h2.guard_right t f huv huw hvw gabc
    have gbca := h2.guard_right t f huv huw hvw gbac
    have gcab := h1.guard_left t f huv w gacb
    -- first operator
    have L1 := smul_sop_left_put t f huv w a b c 1 gabc
    have R1 := smul_sop_right_put t f huv huw hvw a b c 1 gabc
    simp only [one_smul, one_mul] at L1 R1 gbac gacb gbca gcab
    -- second operator
    have L2 : sop t S v w (sop t S u v (bas (put f u v w a b c))) =
        (diagC t (b - a) * diagC t (c - b)) • bas (put f u v w a b c) +
          (diagC t (b - a) * offC t (c - b)) • bas (put f u v w a c b) +
        ((offC t (b - a) * diagC t (c - a)) • bas (put f u v w b a c) +
          (offC t (b - a) * offC t (c - a)) • bas (put f u v w b c a)) := by
      rw [L1, map_add, map_smul, map_smul,
        smul_sop_right_put t f huv huw hvw a b c (diagC t (b - a)) (fun _ => h0),
        smul_sop_right_put t f huv huw hvw b a c (offC t (b - a)) gbac]
    have R2 : sop t S u v (sop t S v w (bas (put f u v w a b c))) =
        (diagC t (c - b) * diagC t (b - a)) • bas (put f u v w a b c) +
          (diagC t (c - b) * offC t (b - a)) • bas (put f u v w b a c) +
        ((offC t (c - b) * diagC t (c - a)) • bas (put f u v w a c b) +
          (offC t (c - b) * offC t (c - a)) • bas (put f u v w c a b)) := by
      rw [R1, map_add, map_smul, map_smul,
        smul_sop_left_put t f huv w a b c (diagC t (c - b)) (fun _ => h0),
        smul_sop_left_put t f huv w a c b (offC t (c - b)) gacb]
    simp only [LinearMap.comp_apply]
    rw [L2, R2]
    -- third operator
    rw [map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul,
      smul_sop_left_put t f huv w a b c _ (fun _ => h0),
      smul_sop_left_put t f huv w a c b _
        (h2.guard_right t f huv huw hvw (c := diagC t (b - a)) (fun _ => h0)),
      smul_sop_left_put t f huv w b a c _ (guard_mul gbac _),
      smul_sop_left_put t f huv w b c a _ gbca]
    rw [map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul,
      smul_sop_right_put t f huv huw hvw a b c _ (fun _ => h0),
      smul_sop_right_put t f huv huw hvw b a c _
        (h1.guard_left t f huv w (c := diagC t (c - b)) (fun _ => h0)),
      smul_sop_right_put t f huv huw hvw a c b _ (guard_mul gacb _),
      smul_sop_right_put t f huv huw hvw c a b _ gcab]
    -- the identities between the coefficients
    have hx : b - a ≠ 0 := sub_ne_zero.2 (Ne.symm hab)
    have hy : c - b ≠ 0 := sub_ne_zero.2 (Ne.symm hbc)
    have hxy : (b - a) + (c - b) ≠ 0 := by
      have : (b - a) + (c - b) = c - a := by ring
      rw [this]; exact sub_ne_zero.2 (Ne.symm hac)
    have F1x := ht.diagC_add_neg hx
    have F1y := ht.diagC_add_neg hy
    have F2x := ht.offC_mul_neg hx
    have F2y := ht.offC_mul_neg hy
    have F3 := ht.diagC_braid hx hy hxy
    have e1 : -(b - a) = a - b := by ring
    have e2 : -(c - b) = b - c := by ring
    have e3 : (b - a) + (c - b) = c - a := by ring
    rw [e1] at F1x F2x
    rw [e2] at F1y F2y
    rw [e3] at F3
    linear_combination (norm := module)
      (diagC t (c - a) * F2x - diagC t (c - a) * F2y
        + (diagC t (b - a) - diagC t (c - b)) * F3) • bas (put f u v w a b c)
      + (offC t (b - a) * F3 + (offC t (b - a) * diagC t (c - a)) * F1x) •
          bas (put f u v w b a c)
      + (-(offC t (c - b)) * F3 - (offC t (c - b) * diagC t (c - a)) * F1y) •
          bas (put f u v w a c b)
  · simp only [LinearMap.comp_apply, sop_bas_of_notMem t u v hf, sop_bas_of_notMem t v w hf,
      map_smul]

end Operators

section Representation

variable {R : Type*} [CommRing R] {m : ℕ}

/-- A set `S` of integer sequences of length `m` is a content system when it is closed under
the exchange of two neighbouring values that differ by at least `2`, and in each of its
sequences the value at a position differs from the values at the next two positions. -/
structure IsContentSystem (S : Set (Fin m → ℤ)) : Prop where
  /-- Closure under the exchange of neighbouring values that differ by at least `2`. -/
  swapClosed : ∀ i : Fin (m - 1), SwapClosed S (posL i) (posR i)
  /-- Neighbouring values differ. -/
  succ_ne : ∀ i : Fin (m - 1), ∀ f ∈ S, f (posR i) ≠ f (posL i)
  /-- Values two positions apart differ. -/
  succ_succ_ne : ∀ i j : Fin (m - 1), j.val = i.val + 1 → ∀ f ∈ S, f (posR j) ≠ f (posL i)

variable {t : Rˣ} {S : Set (Fin m → ℤ)}

/-- The quadratic relation for the seminormal operator of a generator. -/
theorem gen_quadratic (ht : Admissible t) (hS : IsContentSystem S) (i : Fin (m - 1)) :
    (sop t S (posL i) (posR i) : Module.End R ((Fin m → ℤ) →₀ R)) * sop t S (posL i) (posR i) =
      ((t : R) - 1) • sop t S (posL i) (posR i) + algebraMap R _ (t : R) := by
  rw [Module.algebraMap_end_eq_smul_id, Module.End.mul_eq_comp]
  exact sop_quadratic ht (hS.swapClosed i) (hS.succ_ne i)

/-- The braid relation for the seminormal operators of two neighbouring generators. -/
theorem gen_braid (ht : Admissible t) (hS : IsContentSystem S) (i j : Fin (m - 1))
    (hij : j.val = Nat.succ i.val) :
    (sop t S (posL i) (posR i) : Module.End R ((Fin m → ℤ) →₀ R)) * sop t S (posL j) (posR j) *
        sop t S (posL i) (posR i) =
      sop t S (posL j) (posR j) * sop t S (posL i) (posR i) * sop t S (posL j) (posR j) := by
  have h1 : posL i ≠ posR i := by simp [posL, posR, Fin.ext_iff]
  have h2 : posL i ≠ posR j := by simp [posL, posR, Fin.ext_iff]; omega
  have h3 : posR i ≠ posR j := by simp [posR, Fin.ext_iff]; omega
  have h4 : posL j = posR i := by simp [posL, posR, Fin.ext_iff]; omega
  rw [Module.End.mul_eq_comp, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
    Module.End.mul_eq_comp, LinearMap.comp_assoc, LinearMap.comp_assoc]
  have hs := hS.swapClosed j
  rw [h4] at hs ⊢
  refine sop_braid ht h1 h2 h3 (hS.swapClosed i) hs fun f hf => ⟨?_, ?_, ?_⟩
  · exact (hS.succ_ne i f hf).symm
  · have := hS.succ_ne j f hf
    rw [h4] at this
    exact this.symm
  · exact (hS.succ_succ_ne i j hij f hf).symm

/-- The seminormal operators of two distant generators commute. -/
theorem gen_comm (t : Rˣ) (hS : IsContentSystem S) (i j : Fin (m - 1))
    (hij : i.val + 2 ≤ j.val) :
    (sop t S (posL i) (posR i) : Module.End R ((Fin m → ℤ) →₀ R)) * sop t S (posL j) (posR j) =
      sop t S (posL j) (posR j) * sop t S (posL i) (posR i) := by
  have h1 : posL j ≠ posL i := by simp [posL, Fin.ext_iff]; omega
  have h2 : posL j ≠ posR i := by simp [posL, posR, Fin.ext_iff]; omega
  have h3 : posR j ≠ posL i := by simp [posL, posR, Fin.ext_iff]; omega
  have h4 : posR j ≠ posR i := by simp [posR, Fin.ext_iff]; omega
  rw [Module.End.mul_eq_comp, Module.End.mul_eq_comp]
  exact sop_comm t h1 h2 h3 h4 (hS.swapClosed i) (hS.swapClosed j)

/-- The seminormal representation of the Hecke algebra with relation `(T - t) (T + 1) = 0`
attached to a content system `S`, on the free module on all integer sequences of length `m`:
the `i`-th generator acts by the seminormal operator at the positions `i`, `i + 1`. -/
noncomputable def rep (ht : Admissible t) (hS : IsContentSystem S) :
    HeckeAlgebraB R ((t : R) - 1) t m →ₐ[R] Module.End R ((Fin m → ℤ) →₀ R) :=
  lift ((t : R) - 1) (t : R) (fun i => sop t S (posL i) (posR i)) (gen_quadratic ht hS)
    (gen_braid ht hS) (gen_comm t hS)

/-- The seminormal representation sends a generator to its seminormal operator. -/
theorem rep_T (ht : Admissible t) (hS : IsContentSystem S) (i : Fin (m - 1)) :
    rep ht hS (T ((t : R) - 1) (t : R) i) = sop t S (posL i) (posR i) :=
  lift_T _ _ _ _ _ _ i

/-- The action of a generator on a sequence of the content system. -/
theorem rep_T_bas (ht : Admissible t) (hS : IsContentSystem S) (i : Fin (m - 1))
    {f : Fin m → ℤ} (hf : f ∈ S) :
    rep ht hS (T ((t : R) - 1) (t : R) i) (bas f) =
      diagC t (f (posR i) - f (posL i)) • bas f +
        offC t (f (posR i) - f (posL i)) • bas (f ∘ Equiv.swap (posL i) (posR i)) := by
  rw [rep_T, sop_bas_of_mem t _ _ hf]

/-- The span of a content system is preserved by the seminormal operators. -/
theorem sop_mem_supported (t : Rˣ) (hS : IsContentSystem S) (i : Fin (m - 1))
    {x : (Fin m → ℤ) →₀ R} (hx : x ∈ Finsupp.supported R R S) :
    sop t S (posL i) (posR i) x ∈ Finsupp.supported R R S := by
  rw [Finsupp.supported_eq_span_single] at hx ⊢
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨f, hf, rfl⟩ := hy
    change sop t S (posL i) (posR i) (bas f) ∈ _
    rw [sop_bas_of_mem t _ _ hf]
    refine Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨f, hf, rfl⟩)) ?_
    by_cases h0 : offC t (f (posR i) - f (posL i)) = 0
    · rw [h0, zero_smul]
      exact Submodule.zero_mem _
    · exact Submodule.smul_mem _ _ (Submodule.subset_span
        ⟨_, (hS.swapClosed i).mem_of_offC_ne_zero t hf h0, rfl⟩)
  | zero => simp
  | add y z _ _ hy hz =>
    rw [map_add]
    exact Submodule.add_mem _ hy hz
  | smul r y _ hy =>
    rw [map_smul]
    exact Submodule.smul_mem _ _ hy

/-- The span of a content system is preserved by the seminormal representation. -/
theorem rep_mem_supported (ht : Admissible t) (hS : IsContentSystem S)
    (a : HeckeAlgebraB R ((t : R) - 1) t m) {x : (Fin m → ℤ) →₀ R}
    (hx : x ∈ Finsupp.supported R R S) : rep ht hS a x ∈ Finsupp.supported R R S := by
  induction a using HeckeAlgebraB.induction_on generalizing x with
  | scalar r =>
    rw [AlgHom.commutes, Module.algebraMap_end_apply]
    exact Submodule.smul_mem _ _ hx
  | gen i =>
    rw [rep_T]
    exact sop_mem_supported t hS i hx
  | add a b ha hb =>
    rw [map_add, LinearMap.add_apply]
    exact Submodule.add_mem _ (ha hx) (hb hx)
  | mul a b ha hb =>
    rw [map_mul, Module.End.mul_apply]
    exact ha (hb hx)

/-- The generators of the Hecke algebra on `m` strands indexed by natural numbers; the value is
`0` for an index `j ≥ m - 1`. -/
def genN (a b : R) (m : ℕ) (j : ℕ) : HeckeAlgebraB R a b m :=
  if h : j < m - 1 then T a b ⟨j, h⟩ else 0

theorem genN_of_lt (a b : R) {j : ℕ} (h : j < m - 1) : genN a b m j = T a b ⟨j, h⟩ := by
  simp [genN, h]

/-- The Jucys–Murphy elements of the Hecke algebra with relation `(T - t) (T + 1) = 0`, in their
additive form: `L₀ = 0` and `L_{j+1} = t⁻¹ (T_j L_j T_j + T_j)`, where `T_j` is the generator
exchanging the strands `j` and `j + 1`, numbered from `0`. -/
noncomputable def jm (t : Rˣ) (m : ℕ) : ℕ → HeckeAlgebraB R ((t : R) - 1) t m
  | 0 => 0
  | j + 1 => ((t⁻¹ : Rˣ) : R) •
      (genN ((t : R) - 1) t m j * jm t m j * genN ((t : R) - 1) t m j +
        genN ((t : R) - 1) t m j)

@[simp]
theorem jm_zero (t : Rˣ) (m : ℕ) : jm (R := R) t m 0 = 0 := rfl

theorem jm_succ (t : Rˣ) (m j : ℕ) :
    jm (R := R) t m (j + 1) = ((t⁻¹ : Rˣ) : R) •
      (genN ((t : R) - 1) t m j * jm t m j * genN ((t : R) - 1) t m j +
        genN ((t : R) - 1) t m j) := rfl

/-- One step of the recursion of the Jucys–Murphy elements: if `L` multiplies every sequence
`g` of the content system by `[g i]`, then `t⁻¹ (T_i L T_i + T_i)` multiplies every sequence
`f` of the content system by `[f (i + 1)]`. -/
theorem rep_step_bas (ht : Admissible t) (hS : IsContentSystem S) (i : Fin (m - 1))
    (L : HeckeAlgebraB R ((t : R) - 1) t m)
    (hL : ∀ g ∈ S, rep ht hS L (bas g) = qnum t (g (posL i)) • bas g) {f : Fin m → ℤ}
    (hf : f ∈ S) :
    rep ht hS (((t⁻¹ : Rˣ) : R) •
        (T ((t : R) - 1) (t : R) i * L * T ((t : R) - 1) (t : R) i + T ((t : R) - 1) (t : R) i))
      (bas f) = qnum t (f (posR i)) • bas f := by
  have hd : f (posR i) - f (posL i) ≠ 0 := sub_ne_zero.2 (hS.succ_ne i f hf)
  have hmem : offC t (f (posR i) - f (posL i)) ≠ 0 → f ∘ Equiv.swap (posL i) (posR i) ∈ S :=
    fun hne => (hS.swapClosed i).mem_of_offC_ne_zero t hf hne
  have hT := rep_T_bas ht hS i hf
  have hJ' : offC t (f (posR i) - f (posL i)) •
        rep ht hS L (bas (f ∘ Equiv.swap (posL i) (posR i))) =
      (offC t (f (posR i) - f (posL i)) * qnum t (f (posR i))) •
        bas (f ∘ Equiv.swap (posL i) (posR i)) := by
    by_cases hb : offC t (f (posR i) - f (posL i)) = 0
    · simp [hb]
    · rw [hL _ (hmem hb), smul_smul]
      simp
  have hT' : (offC t (f (posR i) - f (posL i)) * qnum t (f (posR i))) •
        rep ht hS (T ((t : R) - 1) (t : R) i) (bas (f ∘ Equiv.swap (posL i) (posR i))) =
      (offC t (f (posR i) - f (posL i)) * qnum t (f (posR i)) *
          diagC t (-(f (posR i) - f (posL i)))) • bas (f ∘ Equiv.swap (posL i) (posR i)) +
        (offC t (f (posR i) - f (posL i)) * qnum t (f (posR i)) *
          offC t (-(f (posR i) - f (posL i)))) • bas f := by
    by_cases hb : offC t (f (posR i) - f (posL i)) = 0
    · simp [hb]
    · rw [rep_T_bas ht hS i (hmem hb), comp_swap_swap, smul_add, smul_smul, smul_smul]
      simp
  rw [map_smul, map_add, map_mul, map_mul, LinearMap.smul_apply, LinearMap.add_apply,
    Module.End.mul_apply, Module.End.mul_apply, hT, map_add, map_smul, map_smul, hL f hf, hJ',
    map_add, map_smul, map_smul, hT, map_smul, hT']
  have J1 := ht.diagC_mul_qnum_add hd
  have J2 := ht.diagC_sq_mul_qnum_add hd
  have F2 := ht.offC_mul_neg hd
  have hinv : ((t⁻¹ : Rˣ) : R) * (t : R) = 1 := by simp
  linear_combination (norm := module)
    (((t⁻¹ : Rˣ) : R) * J2 + (((t⁻¹ : Rˣ) : R) * qnum t (f (posR i))) * F2
      + qnum t (f (posR i)) * hinv) • bas f +
    ((((t⁻¹ : Rˣ) : R) * offC t (f (posR i) - f (posL i))) * J1) •
      bas (f ∘ Equiv.swap (posL i) (posR i))

/-- The Jucys–Murphy elements act diagonally in the seminormal representation of a content
system whose sequences start with `0`: `L_j` multiplies the sequence `f` by `[f j]`. -/
theorem rep_jm_bas (ht : Admissible t) (hS : IsContentSystem S)
    (h0 : ∀ f ∈ S, ∀ h : 0 < m, f ⟨0, h⟩ = 0) (j : ℕ) (hj : j < m) {f : Fin m → ℤ}
    (hf : f ∈ S) : rep ht hS (jm t m j) (bas f) = qnum t (f ⟨j, hj⟩) • bas f := by
  induction j generalizing f with
  | zero => simp [h0 f hf hj]
  | succ j ih =>
    have hj' : j < m - 1 := by omega
    rw [jm_succ, genN_of_lt _ _ hj']
    exact rep_step_bas ht hS ⟨j, hj'⟩ (jm t m j) (fun g hg => ih (by omega) hg) hf

end Representation

end ContentRep

end HeckeAlgebraB
