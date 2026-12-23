/-
The vectors obtained from a highest vector by lowering generators, sorted by content.
-/
import Canon.Lemmas.ConformalBlock.Integrable.LocallyNilpotent

/-!
# Vectors lowered from a highest vector

Let elements `e o`, `f o` of a Lie algebra satisfy the relations of Chevalley generators with the
matrix `A`, and let `v` be a vector of a representation which all `e o` kill and all coroots
`⁅e o, f o⁆` multiply by numbers.  A word in the `f o` applied to `v` has a content, the number of
times that each `f o` occurs, and the `e o`, `f o` and the coroots respect the contents.  If `f o`
acts nilpotently, the contents with non-zero vectors are stable under a reflection.

## Main definitions

* `LieAlgebra.IsChevalley`: the relations.
* `LieAlgebra.loweredSpace`: the span of the words of one content applied to `v`.
* `LieAlgebra.stabilizer`, `LieAlgebra.annihilator`: the subalgebras that preserve a subspace or
  kill a vector.

## Main results

* `LieAlgebra.raise_mem_loweredSpace`: an `e o` takes one `f o` away.
* `LieAlgebra.lieSpan_le_stabilizer`: the vectors lowered from `v` span an invariant subspace.
* `LieAlgebra.exists_loweredSpace_reflect`: the reflections of a content.
-/

noncomputable section

open Finset

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LieAlgebra

variable {k L I : Type*} [Field k] [LieRing L] [LieAlgebra k L]

variable (k) in
/-- The relations of Chevalley generators for the matrix `A`, with `⁅e o, f o⁆` for the coroots. -/
structure IsChevalley (A : I → I → ℤ) (e f : I → L) : Prop where
  diag : ∀ o, A o o = 2
  comm : ∀ o p, o ≠ p → ⁅e o, f p⁆ = 0
  lower : ∀ o p, ⁅⁅e o, f o⁆, f p⁆ = -((A o p : k) • f p)
  raise : ∀ o p, ⁅⁅e o, f o⁆, e p⁆ = (A o p : k) • e p

variable {V : Type*} [AddCommGroup V] [Module k V] (ρ : L →ₗ⁅k⁆ Module.End k V)

/-- Two elements of the Lie algebra commute up to their bracket. -/
theorem rep_apply_apply (x y : L) (w : V) : ρ x (ρ y w) = ρ y (ρ x w) + ρ ⁅x, y⁆ w := by
  rw [rep_lie_apply, add_sub_cancel]

/-- The elements of the Lie algebra that map a subspace to itself. -/
def stabilizer (S : Submodule k V) : LieSubalgebra k L where
  carrier := {x | ∀ w ∈ S, ρ x w ∈ S}
  zero_mem' w _ := by rw [map_zero]; exact zero_mem _
  add_mem' hx hy w hw := by rw [map_add]; exact add_mem (hx w hw) (hy w hw)
  smul_mem' r x hx w hw := by rw [map_smul]; exact S.smul_mem r (hx w hw)
  lie_mem' hx hy w hw := by
    rw [rep_lie_apply]; exact sub_mem (hx _ (hy w hw)) (hy _ (hx w hw))

/-- The elements of the Lie algebra that kill a vector. -/
def annihilator (w : V) : LieSubalgebra k L where
  __ := LinearMap.ker (LinearMap.applyₗ w ∘ₗ (ρ : L →ₗ[k] Module.End k V))
  lie_mem' {x y} (hx : ρ x w = 0) (hy : ρ y w = 0) := by
    change ρ ⁅x, y⁆ w = 0
    rw [rep_lie_apply, hx, hy, map_zero, map_zero, sub_zero]

variable [DecidableEq I]

/-- The words in the `f o` applied to `v`, with their contents. -/
inductive Lowered (f : I → L) (v : V) : (I → ℕ) → V → Prop
  | base : Lowered f v 0 v
  | lower {c w} (o : I) : Lowered f v c w → Lowered f v (c + Pi.single o 1) (ρ (f o) w)

/-- The span of the words of one content applied to `v`. -/
def loweredSpace (f : I → L) (v : V) (c : I → ℕ) : Submodule k V :=
  Submodule.span k {w | Lowered ρ f v c w}

variable {ρ} {A : I → I → ℤ} {e f : I → L} {v : V} {a : I → k}

/-- An `f o` adds itself to the content. -/
theorem lower_mem_loweredSpace {c : I → ℕ} {w : V} (o : I) (hw : w ∈ loweredSpace ρ f v c) :
    ρ (f o) w ∈ loweredSpace ρ f v (c + Pi.single o 1) := by
  induction hw using Submodule.span_induction with
  | mem w hw => exact Submodule.subset_span (Lowered.lower o hw)
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul r x _ hx => rw [map_smul]; exact Submodule.smul_mem _ r hx

/-- Powers of an `f o` add to the content. -/
theorem pow_lower_mem_loweredSpace {c : I → ℕ} {w : V} (o : I) (n : ℕ)
    (hw : w ∈ loweredSpace ρ f v c) :
    (ρ (f o) ^ n) w ∈ loweredSpace ρ f v (c + Pi.single o n) := by
  induction n with
  | zero => simpa using hw
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, Pi.single_add, ← add_assoc]
    exact lower_mem_loweredSpace o ih

/-- The vectors of content zero are the multiples of `v`. -/
theorem loweredSpace_zero_le : loweredSpace ρ f v 0 ≤ Submodule.span k {v} := by
  refine Submodule.span_mono fun w hw => ?_
  change Lowered ρ f v 0 w at hw
  generalize hc : (0 : I → ℕ) = c at hw
  cases hw with
  | base => rfl
  | lower o _ => simpa using congrFun hc o

variable [Fintype I]

/-- The value of the coroot `o` on the vectors of content `c`. -/
def contentWeight (A : I → I → ℤ) (a : I → k) (c : I → ℕ) (o : I) : k :=
  a o - ∑ p, A o p * c p

/-- Lowering changes the value of a coroot. -/
theorem contentWeight_add_single (c : I → ℕ) (o p : I) (n : ℕ) :
    contentWeight A a (c + Pi.single p n) o = contentWeight A a c o - A o p * n := by
  simp [contentWeight, mul_add, sum_add_distrib, Pi.single_apply, sub_sub]

section Relations

variable (hef : IsChevalley k A e f) (hv : ∀ o, ρ (e o) v = 0)
  (ha : ∀ o, ρ ⁅e o, f o⁆ v = a o • v)

include hef ha in
/-- The coroots multiply the vectors of one content. -/
theorem coroot_apply_loweredSpace {c : I → ℕ} {w : V} (hw : w ∈ loweredSpace ρ f v c) (o : I) :
    ρ ⁅e o, f o⁆ w = contentWeight A a c o • w := by
  induction hw using Submodule.span_induction with
  | mem w hw =>
    induction hw with
    | base => simpa [contentWeight] using ha o
    | @lower c w p _ ih =>
      rw [rep_apply_apply, ih, hef.lower, contentWeight_add_single, Nat.cast_one, mul_one,
        sub_smul]
      simp only [map_smul, map_neg, LinearMap.neg_apply, LinearMap.smul_apply, sub_eq_add_neg]
  | zero => rw [map_zero, smul_zero]
  | add x y _ _ hx hy => rw [map_add, hx, hy, smul_add]
  | smul r x _ hx => rw [map_smul, hx, smul_comm]

include hef hv ha in
/-- An `e o` takes one `f o` away, and kills the vectors whose content has none. -/
theorem raise_mem_loweredSpace {c : I → ℕ} {w : V} (hw : w ∈ loweredSpace ρ f v c) (o : I) :
    (c o = 0 → ρ (e o) w = 0) ∧
      ∀ c', c = c' + Pi.single o 1 → ρ (e o) w ∈ loweredSpace ρ f v c' := by
  induction hw using Submodule.span_induction with
  | mem w hw =>
    induction hw with
    | base =>
      exact ⟨fun _ => hv o, fun c' _ => by rw [hv]; exact zero_mem _⟩
    | @lower c w p hw ih =>
      rw [rep_apply_apply]
      rcases eq_or_ne o p with rfl | hop
      · refine ⟨fun h => by simp at h, fun c' h => ?_⟩
        obtain rfl : c = c' := add_right_cancel h
        refine add_mem ?_ ?_
        · by_cases hc : c o = 0
          · rw [ih.1 hc, map_zero]; exact zero_mem _
          · have hc' : c = (c - Pi.single o 1) + Pi.single o 1 := by
              refine funext fun q => ?_
              rcases eq_or_ne q o with rfl | hq
              · simp; omega
              · simp [hq]
            rw [hc']
            exact lower_mem_loweredSpace o (ih.2 _ hc')
        · rw [coroot_apply_loweredSpace hef ha (Submodule.subset_span hw)]
          exact Submodule.smul_mem _ _ (Submodule.subset_span hw)
      · rw [hef.comm o p hop, map_zero, LinearMap.zero_apply, add_zero]
        refine ⟨fun h => by rw [ih.1 (by simpa [hop] using h), map_zero], fun c' h => ?_⟩
        have hc'p : c' p = c p + 1 := by
          have := congrFun h p
          simpa [hop.symm] using this.symm
        have hc' : c' = (c' - Pi.single p 1) + Pi.single p 1 := by
          refine funext fun q => ?_
          rcases eq_or_ne q p with rfl | hq
          · simp; omega
          · simp [hq]
        rw [hc']
        refine lower_mem_loweredSpace p (ih.2 _ (add_right_cancel (b := Pi.single p 1) ?_))
        rw [h, add_right_comm, ← hc']
  | zero => exact ⟨fun _ => map_zero _, fun c' _ => by rw [map_zero]; exact zero_mem _⟩
  | add x y _ _ hx hy =>
    exact ⟨fun h => by rw [map_add, hx.1 h, hy.1 h, add_zero],
      fun c' h => by rw [map_add]; exact add_mem (hx.2 c' h) (hy.2 c' h)⟩
  | smul r x _ hx =>
    exact ⟨fun h => by rw [map_smul, hx.1 h, smul_zero],
      fun c' h => by rw [map_smul]; exact Submodule.smul_mem _ r (hx.2 c' h)⟩

include hef hv ha in
/-- The words in the `f o` applied to `v` span a space which the `e o` and `f o` and all that they
generate map to itself. -/
theorem lieSpan_le_stabilizer :
    LieSubalgebra.lieSpan k L (Set.range e ∪ Set.range f) ≤
      stabilizer ρ (⨆ c, loweredSpace ρ f v c) := by
  rw [LieSubalgebra.lieSpan_le]
  rintro _ (⟨o, rfl⟩ | ⟨o, rfl⟩) w hw
  · induction hw using Submodule.iSup_induction' with
    | mem c w hw =>
      have h := raise_mem_loweredSpace hef hv ha hw o
      by_cases hc : c o = 0
      · rw [h.1 hc]; exact zero_mem _
      · refine Submodule.mem_iSup_of_mem _ (h.2 (c - Pi.single o 1) (funext fun q => ?_))
        rcases eq_or_ne q o with rfl | hq
        · simp; omega
        · simp [hq]
    | zero => rw [map_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  · induction hw using Submodule.iSup_induction' with
    | mem c w hw => exact Submodule.mem_iSup_of_mem _ (lower_mem_loweredSpace o hw)
    | zero => rw [map_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy

include hef hv ha in
/-- A power of an `e o` which does not kill a vector takes that many `f o` away. -/
theorem exists_pow_raise_mem {c : I → ℕ} {w : V} (hw : w ∈ loweredSpace ρ f v c) (o : I) (n : ℕ)
    (hn : (ρ (e o) ^ n) w ≠ 0) :
    ∃ c', c = c' + Pi.single o n ∧ (ρ (e o) ^ n) w ∈ loweredSpace ρ f v c' := by
  induction n with
  | zero => exact ⟨c, by simp, by simpa using hw⟩
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply] at hn ⊢
    obtain ⟨c', rfl, hc'⟩ := ih fun h => hn (by rw [h, map_zero])
    have h1 := raise_mem_loweredSpace hef hv ha hc' o
    have hpos : c' o ≠ 0 := fun h => hn (h1.1 h)
    have h2 : c' = (c' - Pi.single o 1) + Pi.single o 1 := by
      refine funext fun q => ?_
      rcases eq_or_ne q o with rfl | hq
      · simp; omega
      · simp [hq]
    refine ⟨c' - Pi.single o 1, ?_, h1.2 _ h2⟩
    conv_lhs => rw [h2]
    rw [add_assoc, add_comm n 1, Pi.single_add]

variable [CharZero k]

include hef hv ha in
/-- **Reflections of a content**: where the coroot `o` has the value `-p`, as many as `p` of the
`f o` can be taken away. -/
theorem exists_loweredSpace_reflect {c : I → ℕ} (hc : loweredSpace ρ f v c ≠ ⊥) (o : I)
    (hnil : ∀ w, ∃ n, (ρ (f o) ^ n) w = 0) {p : ℕ} (hp : contentWeight A a c o = -p) :
    ∃ c', c = c' + Pi.single o p ∧ loweredSpace ρ f v c' ≠ ⊥ := by
  classical
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hc
  -- the last non-zero power of `f o` is a lowest vector
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (n := Nat.find (hnil w)) fun h => hw0 <| by
    simpa [h] using Nat.find_spec (hnil w)
  set u := (ρ (f o) ^ j) w with hu
  have hu0 : u ≠ 0 := Nat.find_min (hnil w) (by omega)
  have hfu : ρ (f o) u = 0 := by
    rw [hu, ← Module.End.mul_apply, ← pow_succ']
    simpa [hj] using Nat.find_spec (hnil w)
  have huc := pow_lower_mem_loweredSpace o j hw
  have hwt : ρ ⁅f o, e o⁆ u = ((p + 2 * j : ℕ) : k) • u := by
    rw [← lie_skew, map_neg, LinearMap.neg_apply, coroot_apply_loweredSpace hef ha huc o,
      contentWeight_add_single, hp, hef.diag, ← neg_smul]
    congr 1
    push_cast
    ring
  have hrel : ⁅⁅f o, e o⁆, e o⁆ = -((2 : k) • e o) := by
    rw [← lie_skew (f o), neg_lie, hef.raise, hef.diag]
    norm_num
  have hne : ∀ i ≤ p + 2 * j, (ρ (e o) ^ i) u ≠ 0 := by
    intro i
    induction i with
    | zero => exact fun _ => by simpa using hu0
    | succ i ih =>
      intro hi h
      have := lower_apply_pow_succ ρ hrel hfu hwt i
      rw [h, map_zero, eq_comm, smul_eq_zero, mul_eq_zero, sub_eq_zero] at this
      refine (this.resolve_right (ih (by omega))).elim (Nat.cast_add_one_ne_zero i) fun h => ?_
      have := Nat.cast_injective (R := k) h
      omega
  obtain ⟨c', hc', hmem⟩ := exists_pow_raise_mem hef hv ha huc o (p + j) (hne _ (by omega))
  refine ⟨c', add_right_cancel (b := Pi.single o j) ?_, fun h => hne (p + j) (by omega) ?_⟩
  · rw [hc', Pi.single_add, add_assoc]
  · rwa [h, Submodule.mem_bot] at hmem

end Relations

end LieAlgebra

end
