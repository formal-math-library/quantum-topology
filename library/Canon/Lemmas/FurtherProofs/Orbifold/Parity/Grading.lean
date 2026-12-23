/-
The homology of slices is graded modulo four.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.HomologyMaps
import Canon.Lemmas.FurtherProofs.Orbifold.Parity.IndexModFour

/-!
# Degrees modulo four

The generators of a slice have degrees modulo four.  The differential lowers them by one, so its
homology is a sum of four parts.  The map of a bordism has a degree.

## Main definition

* `FurtherProofs.Orbifold.FloerSlice.part`: the elements of one degree.

## Main results

* `FurtherProofs.Orbifold.FloerSlice.indexDegree_eq_of_differential_ne_zero`: the differential.
* `FurtherProofs.Orbifold.Bordism.IsCount.exists_indexDegree`: **the numbers of a bordism**.
* `FurtherProofs.Orbifold.FloerSlice.disjoint_part`,
  `FurtherProofs.Orbifold.FloerSlice.iSup_part`: the homology is the sum of its parts.
* `FurtherProofs.Orbifold.Bordism.IsMap.exists_apply_mem_part`: **the map of a bordism**.
-/

open scoped Manifold ContDiff
open Set Function Manifold MeasureTheory Module

noncomputable section

namespace FurtherProofs.Orbifold

open GaugeAnalysis.CubePages SingularInstanton
open SingularCube (ofMatrix ofMatrix_apply)

/-- **The differential** lowers the degree modulo four. -/
theorem FloerSlice.indexDegree_eq_of_differential_ne_zero {N : FloerSlice}
    {δ : N.Generator → ZMod 4} (hδ : N.datum.IsIndexDegree δ) {s t : N.Generator}
    (h : N.differential s t ≠ 0) : δ s = δ t + 1 := by
  obtain ⟨S, -, hS⟩ := N.exists_isSmoothTerm_isClock t
  obtain ⟨ρ, hρ⟩ := (N.isCount.outgoing hS.isIndicator).exists
  have hst : s ≠ t := fun hst => h (hst ▸ N.differential_self s)
  obtain ⟨-, h1⟩ := hρ ρ ⟨by linarith, by linarith⟩ (ρ + 1) (lt_add_one ρ) s t
  rw [indicator_of_mem (s := {t}ᶜ) hst, indicator_of_notMem (s := {t}ᶜ) (not_not.2 rfl),
    Pi.one_apply, sub_zero, one_mul] at h1
  have h2 : N.datum.cylinder.HasIndexModFour N.datum.perturbation
      fun x => δ (x (.inl 0)) - δ (x (.inr 0)) := fun x A R C hA hb hC hx =>
    hδ (s := x (.inl 0)) (t := x (.inr 0)) hA hb hC (Sum.rec (Fin.forall_fin_one.2 (hx (.inl 0)))
      (Fin.forall_fin_one.2 (hx (.inr 0))))
  have h3 := h2.eq_of_number_ne_zero (P := N.datum.family Unit) (x := SliceDatum.limits s t)
    (f := fun (_ : Unit) A => N.datum.cylinder.clock (k := .inr 0) S ρ (ρ + 1) A - ρ)
    (by rintro (k | k) <;> exact N.isRegular) (N.datum.isAdapted_family Unit) (fun _ _ => .one)
    ((N.datum.cylinder.isCondition_clock (k := .inr 0) S (lt_add_one ρ) Unit).comp
      (f := fun p => p.2 - ρ) (contDiff_snd.sub contDiff_const)) (fun _ hz => hz) (h1.trans_ne h)
  rw [finrank_zero_of_subsingleton, finrank_self, Nat.cast_zero, add_zero, Nat.cast_one] at h3
  exact sub_eq_iff_eq_add'.1 h3

namespace Bordism

variable {ι κ : Type} [Fintype ι] [Fintype κ] {N : ι → FloerSlice} {N' : κ → FloerSlice}
  {X : Bordism N N'} {r : ι → ℕ} {r' : κ → ℕ} {c : Entries N N'}

/-- **The map of a bordism has a degree** modulo four. -/
theorem IsCount.exists_indexDegree (h : IsCount X r r' c) {δ : ∀ i, (N i).Generator → ZMod 4}
    {δ' : ∀ k, (N' k).Generator → ZMod 4} (hδ : ∀ i, (N i).datum.IsIndexDegree (δ i))
    (hδ' : ∀ k, (N' k).datum.IsIndexDegree (δ' k)) :
    ∃ s : ZMod 4, ∀ x y, c x y ≠ 0 → ∑ k, δ' k (y k) = ∑ i, δ i (x i) + s := by
  classical
  obtain ⟨-, -, m, P, o, -, -, hP, -, rfl⟩ := h
  have hN (e : ι ⊕ κ) : (slice N N' e).term.IsRegular := (Sum.elim N N' e).isRegular
  obtain ⟨s, hs⟩ := m.ends.exists_hasIndexModFour hN hP.isCylindrical.isAdapted
    (δ := Sum.rec δ δ') (Sum.rec hδ hδ')
  refine ⟨s, fun x y hxy => ?_⟩
  have h1 := hs.eq_of_number_ne_zero hN hP.isCylindrical.isAdapted hP.isCylindrical.isStraight
    hP.isCondition (fun z hz => hz.1) hxy
  rw [finrank_zero_of_subsingleton, Nat.cast_zero, add_zero] at h1
  replace h1 := (congrArg (s + ·) (Fintype.sum_sum_type _)).symm.trans h1
  have h2 : ¬ (0 : ℝ) < -1 := by norm_num
  simp only [endSign, Sum.elim_inl, Sum.elim_inr, one_pos, if_true, h2, if_false, limits,
    Finset.sum_neg_distrib] at h1
  linear_combination -h1

end Bordism

namespace FloerSlice

variable (N : FloerSlice) {K : FloerSlice} {δ : N.Generator → ZMod 4} {δ' : K.Generator → ZMod 4}

variable (δ) in
/-- The elements of the degree `i` of the homology: the classes of cycles of this degree. -/
def part (i : ZMod 4) : AddSubgroup N.homology :=
  ((Finsupp.supported ℤ ℤ (δ ⁻¹' {i})).toAddSubgroup.comap N.boundary.ker.subtype).map
    (classOf N.boundary)

variable {N}

theorem mem_part {i : ZMod 4} {x : N.homology} : x ∈ N.part δ i ↔
    ∃ z : N.boundary.ker, (∀ s, z.1 s ≠ 0 → δ s = i) ∧ classOf N.boundary z = x :=
  exists_congr fun z => and_congr_left fun _ => by
    show z.1 ∈ Finsupp.supported ℤ ℤ (δ ⁻¹' {i}) ↔ _
    rw [Finsupp.mem_supported]
    exact ⟨fun h s hs => h (Finsupp.mem_support_iff.2 hs), fun h s hs =>
      h s (Finsupp.mem_support_iff.1 hs)⟩

/-- The part of the degree `i` of a boundary. -/
private theorem filter_boundary (hδ : N.datum.IsIndexDegree δ) (c : N.Chain) (i : ZMod 4) :
    (N.boundary c).filter (δ · = i) = N.boundary (c.filter (δ · = i + 1)) := by
  classical
  have h1 (c : N.Chain) (t : N.Generator) : N.boundary c t = ∑ s, c s * N.differential s t :=
    ofMatrix_apply _ c t
  ext t
  rw [Finsupp.filter_apply, h1, h1]
  split_ifs with ht
  · refine Finset.sum_congr rfl fun s _ => ?_
    rcases eq_or_ne (N.differential s t) 0 with h | h
    · rw [h, mul_zero, mul_zero]
    · rw [Finsupp.filter_apply_pos _ _ (ht ▸ indexDegree_eq_of_differential_ne_zero hδ h)]
  · refine (Finset.sum_eq_zero fun s _ => ?_).symm
    rcases eq_or_ne (N.differential s t) 0 with h | h
    · rw [h, mul_zero]
    · rw [Finsupp.filter_apply_neg (δ · = i + 1) _ fun h2 => ht (add_right_cancel
        ((indexDegree_eq_of_differential_ne_zero hδ h).symm.trans h2)), zero_mul]

/-- The parts of different degrees are independent. -/
theorem disjoint_part (hδ : N.datum.IsIndexDegree δ) {i j : ZMod 4} (hij : i ≠ j) :
    Disjoint (N.part δ i) (N.part δ j) := by
  classical
  refine AddSubgroup.disjoint_def.2 fun {x} hi hj => ?_
  obtain ⟨z, hz, rfl⟩ := mem_part.1 hi
  obtain ⟨w, hw, h⟩ := mem_part.1 hj
  rw [← sub_eq_zero, ← map_sub, classOf_eq_zero_iff] at h
  obtain ⟨c, hc⟩ := h
  refine classOf_eq_zero_iff.2 ⟨-c.filter (δ · = i + 1), ?_⟩
  rw [map_neg, ← filter_boundary hδ, hc]
  ext s
  rw [Finsupp.neg_apply, Finsupp.filter_apply]
  split_ifs with hs
  · have h1 : w.1 s = 0 := of_not_not fun h1 => hij (hs.symm.trans (hw s h1))
    show -(w.1 s - z.1 s) = z.1 s
    rw [h1, zero_sub, neg_neg]
  · rw [neg_zero, of_not_not fun h1 => hs (hz s (Ne.symm h1))]

/-- **The homology** is the sum of the parts. -/
theorem iSup_part (hδ : N.datum.IsIndexDegree δ) : ⨆ i, N.part δ i = ⊤ := by
  classical
  refine eq_top_iff.2 fun x _ => ?_
  obtain ⟨z, rfl⟩ := classOf_surjective _ x
  let w (i : ZMod 4) : N.boundary.ker := ⟨z.1.filter (δ · = i), by
    have h1 := filter_boundary hδ z.1 (i - 1)
    rw [z.2, sub_add_cancel] at h1
    exact h1.symm.trans (Finsupp.filter_zero _)⟩
  have h1 : z = ∑ i, w i := by
    refine Subtype.ext (Finsupp.ext fun s => ?_)
    rw [AddSubmonoidClass.coe_finsetSum, Finsupp.finsetSum_apply]
    simp [w, Finsupp.filter_apply]
  rw [h1, map_sum]
  exact AddSubgroup.sum_mem _ fun i _ => AddSubgroup.mem_iSup_of_mem i (mem_part.2
    ⟨w i, fun s hs => of_not_not fun h2 => hs (Finsupp.filter_apply_neg _ _ h2), rfl⟩)

/-- A matrix with a degree. -/
theorem homologyMap_mem_part {A : Matrix N.Generator K.Generator ℤ}
    (hA : N.differential * A = A * K.differential) {k : ZMod 4}
    (h : ∀ s t, A s t ≠ 0 → δ' t = δ s + k) {i : ZMod 4} {x : N.homology} (hx : x ∈ N.part δ i) :
    homologyMap A x ∈ K.part δ' (i + k) := by
  obtain ⟨z, hz, rfl⟩ := mem_part.1 hx
  refine mem_part.2 ⟨_, fun t ht => ?_, (inducedHom_classOf (isChainHom_ofMatrix hA) z).symm⟩
  obtain ⟨s, -, hs⟩ :=
    Finset.exists_ne_zero_of_sum_ne_zero ((ofMatrix_apply A z.1 t).symm.trans_ne ht)
  rw [h s t (right_ne_zero_of_mul hs), hz s (left_ne_zero_of_mul hs)]

end FloerSlice

/-- **Bordisms** induce maps which have a degree modulo four. -/
theorem Bordism.IsMap.exists_apply_mem_part {N K : FloerSlice}
    {X : Bordism (fun _ : Unit => N) fun _ : Unit => K} {f : N.homology →+ K.homology}
    (h : X.IsMap f) {δ : N.Generator → ZMod 4} {δ' : K.Generator → ZMod 4}
    (hδ : N.datum.IsIndexDegree δ) (hδ' : K.datum.IsIndexDegree δ') :
    ∃ k, ∀ i, ∀ x ∈ N.part δ i, f x ∈ K.part δ' (i + k) := by
  obtain ⟨c, e, hc, rfl⟩ := h
  obtain ⟨k, hk⟩ := hc.exists_indexDegree (fun _ => hδ) fun _ => hδ'
  refine ⟨k, fun i x hx => AddSubgroup.zsmul_mem _
    (FloerSlice.homologyMap_mem_part hc.matrix_mul (fun s t hst => ?_) hx) _⟩
  have h1 := hk (fun _ => s) (fun _ => t) hst
  simpa using h1

end FurtherProofs.Orbifold
