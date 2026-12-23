/-
The bidegrees of the maps between the grid complexes of a diagram and of its stabilization next
to an `X`, for the Alexander filtration with the components numbered.
-/
import Canon.Lemmas.Grid.StabilizationKindDegree
import Canon.Lemmas.Grid.StabilizationLabelledDegree
import Canon.Lemmas.Grid.StabilizationShapes

/-!
# Stabilization: the bidegrees of the filtered maps

Let `G'` arise from `G` by a stabilization next to an `X` (`Grid.Diagram.StabX`), with new column
`p`, and let `q` be the other column of the block of four cells around the inserted lattice
point.  The operators `Grid.Diagram.stabOp` sort the empty rectangles of `G'` by their
multiplicities `(o, xp, xq, e)` at the four cells of the block.  With the components of the two
links numbered compatibly, this file computes the bidegrees of the maps from which the filtered
quasi-isomorphisms of the stabilization are built.

## Main definitions

* `Grid.Diagram.ShiftsDegree`: an endomorphism of the free module on the generators `U^m x`
  carries every generator into generators whose Maslov grading is shifted by a given integer
  and whose Alexander multi-grading is at most that of the generator shifted by a given vector.

## Main results

* `Grid.Diagram.stabOp_shiftsDegree`: the shift of the operator of the multiplicities
  `(o, xp, xq, e)`.
* `Grid.Diagram.StabX.labelledDegree_insertPoint`,
  `Grid.Diagram.StabX.labelledDegree_removePoint`: the bidegrees of an included and of a
  projected generator.
* `Grid.Diagram.StabX.stabEmbed_single_mem_supported_of_blockTwo`,
  `Grid.Diagram.StabX.stabProj_signedCountOp_single_mem_supported_of_blockOne`: the maps of the
  associated graded complexes preserve the bidegree.
* `Grid.Diagram.StabX.sub_single_mem_supported_of_blockOne`,
  `Grid.Diagram.StabX.neg_single_mem_supported_of_blockTwo`: the corrections of the filtered
  maps keep the Maslov grading and strictly lower the Alexander multi-grading.
-/

namespace Grid

/-- A vector of rational numbers that is at most another one lowered at one index is strictly
smaller. -/
theorem lt_of_le_sub_single {ι : Type*} [DecidableEq ι] {x y : ι → ℚ} (i₀ : ι)
    (h : x ≤ y - Pi.single i₀ 1) : x < y :=
  lt_of_le_of_lt h (sub_lt_self y (Pi.single_pos.2 one_pos))

namespace Diagram

open MonomialGenerators

variable {n l : ℕ} {k : Type*} [CommRing k]

/-! ### Endomorphisms shifting the bidegree -/

section Shift

variable (G : Diagram n)

/-- An endomorphism of the free module on the generators `U^m x` shifts the bidegree by at most
`(a, b)`: it carries every generator into a combination of generators whose Maslov grading is
that of the generator plus `a`, and whose Alexander multi-grading is at most that of the
generator plus `b`. -/
def ShiftsDegree (φ : Module.End k ((Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k)) (a : ℤ)
    (b : G.Component → ℚ) : Prop :=
  ∀ g : Equiv.Perm (Fin n) × (Fin n → ℕ), φ (Finsupp.single g 1) ∈ Finsupp.supported k k
    {g' | (G.generatorDegree g').1 = (G.generatorDegree g).1 + a ∧
      (G.generatorDegree g').2 ≤ (G.generatorDegree g).2 + b}

variable {G} {φ ψ : Module.End k ((Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k)} {a a' : ℤ}
  {b b' : G.Component → ℚ}

/-- An endomorphism shifting the bidegree by at most `(a, b)` carries the combinations of
generators of Maslov grading `d` and Alexander multi-grading at most `s` into those of Maslov
grading `d + a` and Alexander multi-grading at most `s + b`. -/
theorem ShiftsDegree.apply_mem (hφ : G.ShiftsDegree φ a b) {d : ℤ} {s : G.Component → ℚ}
    {z : (Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k}
    (hz : z ∈ Finsupp.supported k k
      {g | (G.generatorDegree g).1 = d ∧ (G.generatorDegree g).2 ≤ s}) :
    φ z ∈ Finsupp.supported k k
      {g | (G.generatorDegree g).1 = d + a ∧ (G.generatorDegree g).2 ≤ s + b} := by
  refine map_mem_supported_of_forall_single φ (fun g hg => ?_) hz
  refine Finsupp.supported_mono (fun g' hg' => ?_) (hφ g)
  exact ⟨by rw [hg'.1, hg.1], hg'.2.trans (add_le_add hg.2 le_rfl)⟩

/-- The shifts of a composite add up. -/
theorem ShiftsDegree.comp (hφ : G.ShiftsDegree φ a b) (hψ : G.ShiftsDegree ψ a' b') :
    G.ShiftsDegree (ψ ∘ₗ φ) (a + a') (b + b') := fun g => by
  rw [LinearMap.comp_apply]
  refine Finsupp.supported_mono (fun g' hg' => ?_) (hψ.apply_mem (hφ g))
  exact ⟨by rw [hg'.1, add_assoc], hg'.2.trans (le_of_eq (add_assoc _ _ _))⟩

/-- The bound of the Alexander multi-grading may be weakened, and the shifts rewritten. -/
theorem ShiftsDegree.mono (hφ : G.ShiftsDegree φ a b) (ha : a = a') (hb : b ≤ b') :
    G.ShiftsDegree φ a' b' := fun g => by
  refine Finsupp.supported_mono (fun g' hg' => ?_) (hφ g)
  exact ⟨by rw [hg'.1, ha], hg'.2.trans (add_le_add le_rfl hb)⟩

/-- A sum of endomorphisms with a common shift has that shift. -/
theorem ShiftsDegree.sum {ι : Type*} (s : Finset ι)
    (f : ι → Module.End k ((Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k))
    (h : ∀ i ∈ s, G.ShiftsDegree (f i) a b) : G.ShiftsDegree (∑ i ∈ s, f i) a b := fun g => by
  rw [LinearMap.sum_apply]
  exact Submodule.sum_mem _ fun i hi => h i hi g

/-- The positive powers of an endomorphism that keeps the Maslov grading and does not raise the
Alexander multi-grading have the shift of the endomorphism. -/
theorem ShiftsDegree.pow_succ (hφ : G.ShiftsDegree φ 0 b) (hb : b ≤ 0) (i : ℕ) :
    G.ShiftsDegree (φ ^ (i + 1)) 0 b := by
  induction i with
  | zero => rwa [zero_add, pow_one]
  | succ i ih =>
    rw [_root_.pow_succ, Module.End.mul_eq_comp]
    exact (hφ.comp ih).mono (add_zero 0) (add_le_of_nonpos_right hb)

/-- The powers of an endomorphism that keeps the Maslov grading and does not raise the
Alexander multi-grading do the same. -/
theorem ShiftsDegree.pow (hφ : G.ShiftsDegree φ 0 b) (hb : b ≤ 0) (i : ℕ) :
    G.ShiftsDegree (φ ^ i) 0 0 := by
  cases i with
  | zero =>
    intro g
    rw [pow_zero, Module.End.one_apply]
    exact Finsupp.single_mem_supported k _ ⟨(add_zero _).symm, (add_zero _).ge⟩
  | succ i => exact (hφ.pow_succ hb i).mono rfl hb

end Shift

/-- The operator of the empty rectangles with the multiplicities `(o, xp, xq, e)` at the four
cells shifts the Maslov grading by `2 * o - 1` and the Alexander multi-grading by at most
`o - xp` at the component of `p` and `-xq` at the component of `q`; here the cell of `q` in the
row of the `O` of `p` is assumed to carry the `X` of `q`. -/
theorem stabOp_shiftsDegree (G : Diagram n) (S : EmptyRectB n → ℤˣ) {p q : Fin n} (hpq : p ≠ q)
    (hq : G.X q = G.O p) (o xp xq e : ℤ) :
    G.ShiftsDegree (G.stabOp k S p q (o, xp, xq, e)) (-1 + 2 * o)
      (Pi.single (G.comp p) ((o : ℚ) - xp) - Pi.single (G.comp q) (xq : ℚ)) := fun g => by
  refine Finsupp.supported_mono (fun g' hg' => ?_)
    (G.stabOp_single_mem_supported S hpq hq o xp xq e g)
  exact ⟨hg'.1.trans (by ring), hg'.2.trans (le_of_eq (add_sub_assoc _ _ _))⟩

/-- The bidegree, with the components numbered, of the generator at the end of an empty
rectangle that contains the `X` of the column `p`, no other `X`, and not the `O` of `p`. -/
theorem labelledDegree_tgt_of_chainCond (G : Diagram n) (e : G.Component ≃ Fin l)
    (r : EmptyRectB n) (m : Fin n → ℕ) {p : Fin n}
    (hc : G.ChainCond {p} (Pi.single p 1) r.rect.chain) :
    G.labelledDegree e (r.tgt, m + G.chainExponent r.rect.chain) +
      (1, Pi.single (e (G.comp p)) 1) = G.labelledDegree e (r.src, m) := by
  unfold labelledDegree
  rw [G.generatorDegree_tgt_sub r m]
  refine Prod.ext (by simp) (funext fun i => ?_)
  have hX : ∀ i', ((r.rect.chain (i', G.X i') : ℤ) : ℚ) = if i' = p then 1 else 0 := fun i' => by
    have : r.rect.chain (i', G.X i') = (Pi.single p 1 : Fin n → ℤ) i' := congrFun hc.1 i'
    rw [this, Pi.single_apply]
    split_ifs <;> simp
  have hp : (p ∈ G.columns (e.symm i)) ↔ i = e (G.comp p) := by
    simp [columns, Equiv.eq_symm_apply, eq_comm]
  simp only [Prod.snd_add, Pi.add_apply, hX, Finset.sum_ite_eq', hp, Pi.single_apply]
  split_ifs <;> ring

/-! ### The inclusion and the projection -/

section Stab

variable {G : Diagram n} {G' : Diagram (n + 1)} {j : Fin n} {p rO rX : Fin (n + 1)}

/-- The bidegree of an included generator, with the components numbered compatibly, given the
shift `δM` of the Maslov function and the shift `δA` of the Alexander function of the component
of the new column under the insertion of the new lattice point. -/
theorem StabX.labelledDegree_insertPoint (h : G.StabX G' j p rO rX) (δM : ℤ) (δA : ℚ)
    (hM : ∀ x, G'.maslov (insertPoint (G.X.symm j).succ j.succ x) = G.maslov x + δM)
    (hA : ∀ x i, G'.alexander (insertPoint (G.X.symm j).succ j.succ x) (G'.comp (p.succAbove i)) =
      G.alexander x (G.comp i) + if G.comp i = G.comp (G.O.symm j) then δA else 0)
    (e : G.Component ≃ Fin l) (e' : G'.Component ≃ Fin l)
    (hee' : ∀ i, e' (G'.comp (p.succAbove i)) = e (G.comp i))
    (x : Equiv.Perm (Fin n)) (m : Fin n → ℕ) :
    G'.labelledDegree e' (insertPoint (G.X.symm j).succ j.succ x,
        (Fin.insertNth p 0 m : Fin (n + 1) → ℕ)) =
      G.labelledDegree e (x, m) + (δM, Pi.single (e' (G'.comp p)) δA) := by
  have key := h.generatorDegree_insertPoint_of_comp δM δA hM hA
    (a := (G.generatorDegree (x, m)).2)
    (a' := fun c' => (G.generatorDegree (x, m)).2 (e.symm (e' c')))
    (fun i => by rw [hee', e.symm_apply_apply]) x m (G.generatorDegree (x, m)).1 rfl
  unfold labelledDegree
  rw [key]
  refine Prod.ext rfl (funext fun i => ?_)
  simp only [Prod.snd_add, Pi.add_apply, Pi.single_apply, e'.apply_symm_apply]
  congr 1
  exact if_congr e'.symm_apply_eq rfl rfl

/-- The bidegree of a projected generator, with the components numbered compatibly, given the
shift `δM` of the Maslov function and the shift `δA` of the Alexander function of the component
of the new column under the insertion of the new lattice point. -/
theorem StabX.labelledDegree_removePoint (h : G.StabX G' j p rO rX) (δM : ℤ) (δA : ℚ)
    (hM : ∀ x, G'.maslov (insertPoint (G.X.symm j).succ j.succ x) = G.maslov x + δM)
    (hA : ∀ x i, G'.alexander (insertPoint (G.X.symm j).succ j.succ x) (G'.comp (p.succAbove i)) =
      G.alexander x (G.comp i) + if G.comp i = G.comp (G.O.symm j) then δA else 0)
    (e : G.Component ≃ Fin l) (e' : G'.Component ≃ Fin l)
    (hee' : ∀ i, e' (G'.comp (p.succAbove i)) = e (G.comp i))
    (x' : Equiv.Perm (Fin (n + 1))) (hx' : x' (G.X.symm j).succ = j.succ)
    (m' : Fin (n + 1) → ℕ) :
    G.labelledDegree e (removePoint (G.X.symm j).succ j.succ x',
        fun i => m' (p.succAbove i) + if i = G.O.symm j then m' p else 0) +
      (δM, Pi.single (e' (G'.comp p)) δA) = G'.labelledDegree e' (x', m') := by
  rw [← h.labelledDegree_insertPoint δM δA hM hA e e' hee', insertPoint_removePoint _ _ x' hx']
  unfold labelledDegree generatorDegree
  refine Prod.ext ?_ (funext fun i => ?_)
  · simp only
    rw [Fin.sum_univ_succAbove _ p, Fin.sum_univ_succAbove _ p]
    simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, Nat.cast_zero, zero_add,
      Nat.cast_add, Finset.sum_add_distrib, Nat.cast_ite, Finset.sum_ite_eq', Finset.mem_univ,
      if_true]
    ring
  · obtain ⟨i₀, hi₀⟩ := h.exists_comp_succAbove_eq (e'.symm i)
    simp only
    rw [← hi₀, h.sum_columns_insertNth, h.sum_columns_proj]

/-- Second pattern: an included generator has the bidegree of the generator, with the
components numbered compatibly. -/
theorem StabX.labelledDegree_insertPoint_of_blockTwo (h : G.StabX G' j p rO rX)
    (hB : G'.BlockTwo p (G.X.symm j) j) (e : G.Component ≃ Fin l) (e' : G'.Component ≃ Fin l)
    (hee' : ∀ i, e' (G'.comp (p.succAbove i)) = e (G.comp i))
    (x : Equiv.Perm (Fin n)) (m : Fin n → ℕ) :
    G'.labelledDegree e' (insertPoint (G.X.symm j).succ j.succ x,
        (Fin.insertNth p 0 m : Fin (n + 1) → ℕ)) = G.labelledDegree e (x, m) := by
  rw [h.labelledDegree_insertPoint 0 0
    (fun x => by rw [h.maslov_insertPoint_of_blockTwo hB, add_zero])
    (fun x i => by rw [h.alexander_insertPoint_of_blockTwo hB, ite_self, add_zero]) e e' hee',
    Pi.single_zero]
  exact add_zero _

/-- Second pattern: the inclusion preserves the bidegrees, with the components numbered
compatibly. -/
theorem StabX.stabEmbed_single_mem_supported_of_blockTwo (h : G.StabX G' j p rO rX)
    (hB : G'.BlockTwo p (G.X.symm j) j) (e : G.Component ≃ Fin l) (e' : G'.Component ≃ Fin l)
    (hee' : ∀ i, e' (G'.comp (p.succAbove i)) = e (G.comp i))
    (g : Equiv.Perm (Fin n) × (Fin n → ℕ)) :
    stabEmbed k p (G.X.symm j) j (Finsupp.single g 1) ∈ Finsupp.supported k k
      {g' | G'.labelledDegree e' g' = G.labelledDegree e g} := by
  obtain ⟨x, m⟩ := g
  rw [stabEmbed_single]
  exact Finsupp.single_mem_supported k _
    (h.labelledDegree_insertPoint_of_blockTwo hB e e' hee' x m)

/-- First pattern: the projection raises the Maslov grading of a generator by one and its
Alexander grading at the component of the new column by one, with the components numbered
compatibly. -/
theorem StabX.stabProj_single_mem_supported_of_blockOne (h : G.StabX G' j p rO rX)
    (hB : G'.BlockOne p (G.X.symm j) j) (e : G.Component ≃ Fin l) (e' : G'.Component ≃ Fin l)
    (hee' : ∀ i, e' (G'.comp (p.succAbove i)) = e (G.comp i))
    (g' : Equiv.Perm (Fin (n + 1)) × (Fin (n + 1) → ℕ)) (t : k) :
    stabProj k p (G.X.symm j) j (G.O.symm j) (Finsupp.single g' t) ∈ Finsupp.supported k k
      {g | G.labelledDegree e g =
        G'.labelledDegree e' g' + (1, Pi.single (e' (G'.comp p)) 1)} := by
  by_cases hx : g'.1 (G.X.symm j).succ = j.succ
  · rw [stabProj_single_of_eq _ _ _ _ _ hx]
    refine Finsupp.single_mem_supported k _ ?_
    have key := h.labelledDegree_removePoint (-1) (-1)
      (fun x => by rw [h.maslov_insertPoint_of_blockOne hB, sub_eq_add_neg])
      (fun x i => by
        rw [h.alexander_insertPoint_of_blockOne hB, sub_eq_add_neg]
        split_ifs <;> simp) e e' hee' g'.1 hx g'.2
    show G.labelledDegree e _ = _
    rw [← key, add_assoc]
    refine (add_eq_left.2 ?_).symm
    refine Prod.ext (by simp) ?_
    simp only [Prod.snd_add, Prod.snd_zero]
    rw [← Pi.single_add]
    simp
  · rw [stabProj_single_of_ne _ _ _ _ _ hx]
    exact zero_mem _

/-- First pattern: the composite of the projection with the count of the empty rectangles that
contain the `X` of the new column, no other `X`, and not the `O` of the new column preserves
the bidegrees, with the components numbered compatibly. -/
theorem StabX.stabProj_signedCountOp_single_mem_supported_of_blockOne
    (h : G.StabX G' j p rO rX) (hB : G'.BlockOne p (G.X.symm j) j)
    (S' : EmptyRectB (n + 1) → ℤˣ) (e : G.Component ≃ Fin l) (e' : G'.Component ≃ Fin l)
    (hee' : ∀ i, e' (G'.comp (p.succAbove i)) = e (G.comp i))
    (g' : Equiv.Perm (Fin (n + 1)) × (Fin (n + 1) → ℕ)) :
    (stabProj k p (G.X.symm j) j (G.O.symm j) ∘ₗ G'.signedCountOp k S' {p} (Pi.single p 1))
        (Finsupp.single g' 1) ∈ Finsupp.supported k k
      {g | G.labelledDegree e g = G'.labelledDegree e' g'} := by
  rw [LinearMap.comp_apply, signedCountOp_single, map_sum]
  refine Submodule.sum_mem _ fun r hr => ?_
  have hsrc : r.src = g'.1 := (Finset.mem_filter.1 hr).2
  split_ifs with hc
  · refine Finsupp.supported_mono (fun g hg => ?_)
      (h.stabProj_single_mem_supported_of_blockOne hB e e' hee' _ _)
    have hg' : G.labelledDegree e g = _ := hg
    show G.labelledDegree e g = _
    rw [hg', G'.labelledDegree_tgt_of_chainCond e' r g'.2 hc, hsrc]
  · rw [map_zero]
    exact zero_mem _

/-- First pattern: the projection carries the combinations of generators whose Maslov grading
is one less than that of a generator `g'`, and whose Alexander multi-grading is at most that of
`g'` lowered by one at the component of the new column and by one at a further component, into
combinations of generators of the Maslov grading of `g'` and of strictly smaller Alexander
multi-grading, with the components numbered compatibly. -/
theorem StabX.stabProj_mem_supported_lt_of_blockOne (h : G.StabX G' j p rO rX)
    (hB : G'.BlockOne p (G.X.symm j) j) (e : G.Component ≃ Fin l) (e' : G'.Component ≃ Fin l)
    (hee' : ∀ i, e' (G'.comp (p.succAbove i)) = e (G.comp i))
    (g' : Equiv.Perm (Fin (n + 1)) × (Fin (n + 1) → ℕ)) (c₁ : G'.Component)
    {z : (Equiv.Perm (Fin (n + 1)) × (Fin (n + 1) → ℕ)) →₀ k}
    (hz : z ∈ Finsupp.supported k k
      {g₁ | (G'.generatorDegree g₁).1 = (G'.generatorDegree g').1 - 1 ∧
        (G'.generatorDegree g₁).2 ≤
          (G'.generatorDegree g').2 - Pi.single (G'.comp p) 1 - Pi.single c₁ 1}) :
    stabProj k p (G.X.symm j) j (G.O.symm j) z ∈ Finsupp.supported k k
      {g | (G.labelledDegree e g).1 = (G'.labelledDegree e' g').1 ∧
        (G.labelledDegree e g).2 < (G'.labelledDegree e' g').2} := by
  refine map_mem_supported_of_forall_single _ (fun g₁ hg₁ => ?_) hz
  refine Finsupp.supported_mono (fun g hg => ?_)
    (h.stabProj_single_mem_supported_of_blockOne hB e e' hee' g₁ 1)
  have hg' : G.labelledDegree e g = _ := hg
  obtain ⟨h1, h2⟩ := hg₁
  show (G.labelledDegree e g).1 = _ ∧ (G.labelledDegree e g).2 < _
  rw [hg']
  refine ⟨?_, lt_of_le_sub_single (e' c₁) fun i => ?_⟩
  · show (G'.generatorDegree g₁).1 + 1 = (G'.generatorDegree g').1
    rw [h1, sub_add_cancel]
  · have h3 := h2 (e'.symm i)
    have h4 : ∀ c : G'.Component, (Pi.single c (1 : ℚ) : G'.Component → ℚ) (e'.symm i) =
        (Pi.single (e' c) (1 : ℚ) : Fin l → ℚ) i := fun c => by
      simp only [Pi.single_apply]
      exact if_congr e'.symm_apply_eq rfl rfl
    simp only [Pi.sub_apply, h4] at h3
    simp only [labelledDegree, Prod.snd_add, Pi.add_apply, Pi.sub_apply]
    linarith

/-- First pattern: the difference of the filtered map of the stabilization and of its part on
the associated graded complexes keeps the Maslov grading and strictly lowers the Alexander
multi-grading, with the components numbered compatibly.  Here the filtered map is the
projection composed with the count of the rectangles through the `X` of the new column alone
among the four cells of the block, composed with a nonempty partial sum of the geometric series
of the composite `K` of the counts of the rectangles through the upper and through the lower
half of the block. -/
theorem StabX.sub_single_mem_supported_of_blockOne (h : G.StabX G' j p rO rX)
    (hB : G'.BlockOne p (G.X.symm j) j) (S' : EmptyRectB (n + 1) → ℤˣ)
    (e : G.Component ≃ Fin l) (e' : G'.Component ≃ Fin l)
    (hee' : ∀ i, e' (G'.comp (p.succAbove i)) = e (G.comp i)) {m : ℕ} (hm : m ≠ 0)
    (g' : Equiv.Perm (Fin (n + 1)) × (Fin (n + 1) → ℕ)) :
    (stabProj k p (G.X.symm j) j (G.O.symm j) ∘ₗ
          G'.stabOp k S' p (p.succAbove (G.X.symm j)) (0, 1, 0, 0) ∘ₗ
          ∑ i ∈ Finset.range m, (G'.stabOp k S' p (p.succAbove (G.X.symm j)) (0, 0, 1, 1) ∘ₗ
            G'.stabOp k S' p (p.succAbove (G.X.symm j)) (1, 1, 0, 0)) ^ i -
        stabProj k p (G.X.symm j) j (G.O.symm j) ∘ₗ G'.signedCountOp k S' {p} (Pi.single p 1))
        (Finsupp.single g' 1) ∈ Finsupp.supported k k
      {g | (G.labelledDegree e g).1 = (G'.labelledDegree e' g').1 ∧
        (G.labelledDegree e g).2 < (G'.labelledDegree e' g').2} := by
  have hpq : p ≠ p.succAbove (G.X.symm j) := (Fin.succAbove_ne p _).symm
  have hq : G'.X (p.succAbove (G.X.symm j)) = G'.O p := h.X_succAbove_symm.trans h.O_new.symm
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  rw [Finset.sum_range_succ', pow_zero, LinearMap.sub_apply, LinearMap.comp_apply,
    LinearMap.comp_apply, LinearMap.add_apply, map_add, map_add, Module.End.one_apply,
    LinearMap.comp_apply, add_sub_assoc]
  refine add_mem ?_ ?_
  · -- the positive powers of `K`
    have hLe := G'.stabOp_shiftsDegree (k := k) S' hpq hq 1 1 0 0
    have hRi := G'.stabOp_shiftsDegree (k := k) S' hpq hq 0 0 1 1
    have hP := G'.stabOp_shiftsDegree (k := k) S' hpq hq 0 1 0 0
    have hK : G'.ShiftsDegree (G'.stabOp k S' p (p.succAbove (G.X.symm j)) (0, 0, 1, 1) ∘ₗ
        G'.stabOp k S' p (p.succAbove (G.X.symm j)) (1, 1, 0, 0)) 0
          (-Pi.single (G'.comp (p.succAbove (G.X.symm j))) 1) :=
      (hLe.comp hRi).mono (by norm_num) (le_of_eq (by simp))
    have hnn : (0 : G'.Component → ℚ) ≤ Pi.single (G'.comp (p.succAbove (G.X.symm j))) 1 :=
      Pi.single_nonneg.2 zero_le_one
    have hneg : (-Pi.single (G'.comp (p.succAbove (G.X.symm j))) 1 : G'.Component → ℚ) ≤ 0 :=
      neg_nonpos.2 hnn
    have hsum := ShiftsDegree.sum (Finset.range m) _ fun i _ => hK.pow_succ hneg i
    have hall := (hsum.comp hP) g'
    rw [LinearMap.comp_apply] at hall
    refine h.stabProj_mem_supported_lt_of_blockOne hB e e' hee' g'
      (G'.comp (p.succAbove (G.X.symm j))) (Finsupp.supported_mono (fun g₁ hg₁ => ?_) hall)
    refine ⟨hg₁.1.trans (by ring), hg₁.2.trans (le_of_eq ?_)⟩
    have : (Pi.single (G'.comp p) (((0 : ℤ) : ℚ) - ((1 : ℤ) : ℚ)) : G'.Component → ℚ) =
        -Pi.single (G'.comp p) 1 := by
      rw [← Pi.single_neg]
      norm_num
    rw [this]
    simp only [Int.cast_zero, Pi.single_zero]
    ring
  · -- the rectangles through the `X` of the new column
    obtain ⟨x', m'⟩ := g'
    rw [G'.stabOp_single, signedCountOp_single, map_sum, map_sum, ← Finset.sum_sub_distrib]
    refine Submodule.sum_mem _ fun r hr => ?_
    have hsrc : r.src = x' := (Finset.mem_filter.1 hr).2
    by_cases hk : G'.kindOf p (p.succAbove (G.X.symm j)) r.rect.chain = (0, 1, 0, 0)
    · have hk' := hk
      simp only [kindOf, Prod.mk.injEq] at hk'
      obtain ⟨ho, hxp, hxq, he⟩ := hk'
      have hu : Function.update r.rect.chain (p, G'.O p) 0 = r.rect.chain :=
        Function.update_eq_self_iff.2 ho.symm
      rw [if_pos hk, hu]
      by_cases hc : G'.ChainCond {p} (Pi.single p 1) r.rect.chain
      · rw [if_pos hc, one_mul, sub_self]
        exact zero_mem _
      · rw [if_neg hc, map_zero, sub_zero]
        -- a further `X` in the rectangle
        have hex : ∃ i₁, i₁ ≠ p ∧ r.rect.chain (i₁, G'.X i₁) = 1 := by
          by_contra hno
          refine hc ⟨funext fun i => ?_, fun i hi => ?_⟩
          · rcases eq_or_ne i p with rfl | hi
            · rw [hxp, Pi.single_eq_same]
            · rw [Pi.single_eq_of_ne hi]
              rcases r.rect.chain_eq_zero_or_eq_one (i, G'.X i) with h0 | h1
              · exact h0
              · exact absurd ⟨i, hi, h1⟩ hno
          · rw [Finset.mem_singleton.1 hi, ho]
        obtain ⟨i₁, hi₁, hch⟩ := hex
        refine h.stabProj_mem_supported_lt_of_blockOne hB e e' hee' (x', m') (G'.comp i₁)
          (Finsupp.single_mem_supported k _ ?_)
        show (G'.generatorDegree (r.tgt, m' + G'.chainExponent r.rect.chain)).1 = _ ∧
          (G'.generatorDegree (r.tgt, m' + G'.chainExponent r.rect.chain)).2 ≤ _
        rw [G'.generatorDegree_tgt_sub r m', hsrc]
        refine ⟨rfl, fun comp => ?_⟩
        have hX := G'.single_add_single_le_sum_chain r.rect hi₁.symm comp
        rw [hxp, hch] at hX
        simp only [Pi.sub_apply]
        simp only [Int.cast_one] at hX
        linarith
    · rw [if_neg hk, map_zero, zero_sub]
      by_cases hc : G'.ChainCond {p} (Pi.single p 1) r.rect.chain
      · rw [if_pos hc]
        have hxp : r.rect.chain (p, G'.X p) = 1 := by
          have := congrFun hc.1 p
          simpa using this
        have hxq : r.rect.chain (p.succAbove (G.X.symm j), G'.O p) = 0 := by
          have := congrFun hc.1 (p.succAbove (G.X.symm j))
          simp only [hq, Pi.single_eq_of_ne hpq.symm] at this
          exact this
        have ho : r.rect.chain (p, G'.O p) = 0 := hc.2 p (Finset.mem_singleton_self p)
        have htgt : r.tgt (G.X.symm j).succ ≠ j.succ := fun ht => by
          have := (hB.isBlockDiagonals.emptyRect r).2.1 ht
          exact hk (by simp only [kindOf, Prod.mk.injEq]; exact ⟨ho, hxp, hxq, this.2.1⟩)
        rw [stabProj_single_of_ne _ _ _ _ _ htgt, neg_zero]
        exact zero_mem _
      · rw [if_neg hc, map_zero, neg_zero]
        exact zero_mem _

/-- Second pattern: the difference of the filtered map of the stabilization and of the
inclusion keeps the Maslov grading and strictly lowers the Alexander multi-grading, with the
components numbered compatibly.  Here the difference is minus the inclusion followed by the
count of the rectangles through the `X` of the new column alone among the four cells of the
block, a partial sum of the geometric series of the composite `K'` of the counts of the
rectangles through the lower and through the upper half of the block, and the count of the
rectangles through the `O` of the new column and the other `X` of the block. -/
theorem StabX.neg_single_mem_supported_of_blockTwo (h : G.StabX G' j p rO rX)
    (hB : G'.BlockTwo p (G.X.symm j) j) (S' : EmptyRectB (n + 1) → ℤˣ)
    (e : G.Component ≃ Fin l) (e' : G'.Component ≃ Fin l)
    (hee' : ∀ i, e' (G'.comp (p.succAbove i)) = e (G.comp i)) (m : ℕ)
    (g : Equiv.Perm (Fin n) × (Fin n → ℕ)) :
    (-(G'.stabOp k S' p (p.succAbove (G.X.symm j)) (1, 0, 1, 0) ∘ₗ
          (∑ i ∈ Finset.range m, (G'.stabOp k S' p (p.succAbove (G.X.symm j)) (1, 1, 0, 0) ∘ₗ
            G'.stabOp k S' p (p.succAbove (G.X.symm j)) (0, 0, 1, 1)) ^ i) ∘ₗ
          G'.stabOp k S' p (p.succAbove (G.X.symm j)) (0, 1, 0, 0) ∘ₗ
          stabEmbed k p (G.X.symm j) j)) (Finsupp.single g 1) ∈ Finsupp.supported k k
      {g' | (G'.labelledDegree e' g').1 = (G.labelledDegree e g).1 ∧
        (G'.labelledDegree e' g').2 < (G.labelledDegree e g).2} := by
  have hpq : p ≠ p.succAbove (G.X.symm j) := (Fin.succAbove_ne p _).symm
  have hq : G'.X (p.succAbove (G.X.symm j)) = G'.O p := h.X_succAbove_symm.trans h.O_new.symm
  have hLe := G'.stabOp_shiftsDegree (k := k) S' hpq hq 1 1 0 0
  have hRi := G'.stabOp_shiftsDegree (k := k) S' hpq hq 0 0 1 1
  have hP := G'.stabOp_shiftsDegree (k := k) S' hpq hq 0 1 0 0
  have hBo := G'.stabOp_shiftsDegree (k := k) S' hpq hq 1 0 1 0
  have hK : G'.ShiftsDegree (G'.stabOp k S' p (p.succAbove (G.X.symm j)) (1, 1, 0, 0) ∘ₗ
      G'.stabOp k S' p (p.succAbove (G.X.symm j)) (0, 0, 1, 1)) 0
        (-Pi.single (G'.comp (p.succAbove (G.X.symm j))) 1) :=
    (hRi.comp hLe).mono (by norm_num) (le_of_eq (by simp))
  have hnn : (0 : G'.Component → ℚ) ≤ Pi.single (G'.comp (p.succAbove (G.X.symm j))) 1 :=
    Pi.single_nonneg.2 zero_le_one
  have hneg : (-Pi.single (G'.comp (p.succAbove (G.X.symm j))) 1 : G'.Component → ℚ) ≤ 0 :=
    neg_nonpos.2 hnn
  have hsum := ShiftsDegree.sum (Finset.range m) _ fun i _ => hK.pow hneg i
  have hW : G'.ShiftsDegree (G'.stabOp k S' p (p.succAbove (G.X.symm j)) (1, 0, 1, 0) ∘ₗ
      (∑ i ∈ Finset.range m, (G'.stabOp k S' p (p.succAbove (G.X.symm j)) (1, 1, 0, 0) ∘ₗ
        G'.stabOp k S' p (p.succAbove (G.X.symm j)) (0, 0, 1, 1)) ^ i) ∘ₗ
      G'.stabOp k S' p (p.succAbove (G.X.symm j)) (0, 1, 0, 0)) 0
        (-Pi.single (G'.comp (p.succAbove (G.X.symm j))) 1) := by
    refine ((hP.comp hsum).comp hBo).mono (by norm_num) (le_of_eq ?_)
    have h1 : (Pi.single (G'.comp p) (((0 : ℤ) : ℚ) - ((1 : ℤ) : ℚ)) : G'.Component → ℚ) =
        -Pi.single (G'.comp p) 1 := by
      rw [← Pi.single_neg]
      norm_num
    rw [h1]
    simp only [Int.cast_zero, Int.cast_one, sub_zero, Pi.single_zero]
    ring
  obtain ⟨x, m₀⟩ := g
  have hall := hW (insertPoint (G.X.symm j).succ j.succ x,
    (Fin.insertNth p 0 m₀ : Fin (n + 1) → ℕ))
  rw [LinearMap.comp_apply, LinearMap.comp_apply] at hall
  rw [LinearMap.neg_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    stabEmbed_single]
  refine neg_mem (Finsupp.supported_mono (fun g' hg' => ?_) hall)
  obtain ⟨h1, h2⟩ := hg'
  show (G'.labelledDegree e' g').1 = _ ∧ (G'.labelledDegree e' g').2 < _
  rw [← h.labelledDegree_insertPoint_of_blockTwo hB e e' hee' x m₀]
  refine ⟨?_, lt_of_le_sub_single (e' (G'.comp (p.succAbove (G.X.symm j)))) fun i => ?_⟩
  · show (G'.generatorDegree g').1 = _
    rw [h1, add_zero]
    rfl
  · have h3 := h2 (e'.symm i)
    have h4 : (Pi.single (G'.comp (p.succAbove (G.X.symm j))) (1 : ℚ) : G'.Component → ℚ)
        (e'.symm i) =
          (Pi.single (e' (G'.comp (p.succAbove (G.X.symm j)))) (1 : ℚ) : Fin l → ℚ) i := by
      simp only [Pi.single_apply]
      exact if_congr e'.symm_apply_eq rfl rfl
    simp only [Pi.add_apply, Pi.neg_apply, h4] at h3
    simp only [labelledDegree, Pi.sub_apply]
    linarith

end Stab

end Diagram

end Grid
