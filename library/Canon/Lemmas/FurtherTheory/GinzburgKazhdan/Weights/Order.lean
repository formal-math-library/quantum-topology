/-
The dominant weights of a coset of the root lattice, numbered by increasing heights.
-/
import Canon.Lemmas.ClassicalLanglands.Schubert.Saturation
import Canon.Lemmas.RootDatum.HighestWeight.PositiveRoots
import Mathlib.Order.Interval.Finset.Defs

/-!
# The order of the dominant weights

Let `P` be a reduced root datum with a base `b`.  The dominant weights that differ from a given
weight by a sum of roots are numbered so that a weight comes after those that are lower by a sum
of simple roots.  The weights in the orbits of the dominant weights up to a given one form a finite
set, and its intersections with the lines in the directions of the roots are root strings.

## Main definitions

* `DominantCoset b c`: the dominant weights in the coset of `c`, with their linear order.
* `lowerWeights i`: the weights in the orbits of the dominant weights up to `i`.

## Main results

* `DominantCoset.le_of_sub_mem_corootCone`: the order refines dominance.
* `sub_zsmul_root_mem_lowerWeights_iff`: the root strings.
-/

noncomputable section

open RootPairing RootPairing.Base Set

namespace FurtherTheory.GinzburgKazhdan

/-- A type with a height that takes every value finitely often can be numbered by increasing
heights. -/
theorem exists_injective_nat_of_finite_fibres {L : Type*} (h : L → ℕ)
    (hfin : ∀ n, {i | h i = n}.Finite) :
    ∃ ν : L → ℕ, Function.Injective ν ∧ ∀ i j, h i < h j → ν i < ν j := by
  classical
  have hidx (n : ℕ) : ∃ f : L → ℕ, InjOn f {i | h i = n} ∧
      ∀ i ∈ {i | h i = n}, f i < (hfin n).toFinset.card := by
    let S := (hfin n).toFinset
    refine ⟨fun i ↦ if hi : i ∈ S then S.equivFin ⟨i, hi⟩ else 0, fun i hi j hj hij ↦ ?_,
      fun i hi ↦ ?_⟩
    · have hi' : i ∈ S := (hfin n).mem_toFinset.2 hi
      have hj' : j ∈ S := (hfin n).mem_toFinset.2 hj
      simp only [hi', hj', dif_pos] at hij
      exact congrArg Subtype.val (S.equivFin.injective (Fin.ext hij))
    · have hi' : i ∈ S := (hfin n).mem_toFinset.2 hi
      simp only [hi', dif_pos]
      exact Fin.is_lt _
  choose f hf hlt using hidx
  have hsum {m n : ℕ} (hmn : m ≤ n) : ∑ l ∈ Finset.range m, (hfin l).toFinset.card ≤
      ∑ l ∈ Finset.range n, (hfin l).toFinset.card :=
    Finset.sum_le_sum_of_subset (Finset.range_mono hmn)
  let ν : L → ℕ := fun i ↦ ∑ l ∈ Finset.range (h i), (hfin l).toFinset.card + f (h i) i
  have hν (i j) (hij : h i < h j) : ν i < ν j := by
    have h₁ := hlt (h i) i rfl
    have h₂ := hsum (Nat.succ_le_of_lt hij)
    rw [Finset.sum_range_succ] at h₂
    simp only [ν]
    omega
  refine ⟨ν, fun i j hij ↦ ?_, hν⟩
  rcases lt_trichotomy (h i) (h j) with hlt' | heq | hlt'
  · exact absurd hij (hν i j hlt').ne
  · refine hf (h i) rfl heq.symm ?_
    simp only [ν, heq] at hij
    rw [heq]
    omega
  · exact absurd hij (hν j i hlt').ne'

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {P : RootDatum ι X Y}

/-- The dominant weights that differ from `c` by a sum of roots. -/
def DominantCoset (b : P.Base) (c : X) : Type _ :=
  {x : X // b.flip.IsDominantCoweight x ∧ x - c ∈ P.rootSpan ℤ}

variable [Finite ι]

/-- A sum of roots that vanishes on the simple coroots is zero. -/
theorem eq_zero_of_mem_rootSpan (b : P.Base) {x : X} (hx : x ∈ P.rootSpan ℤ)
    (h : ∀ i ∈ b.support, P.coroot' i x = 0) : x = 0 := by
  have := Fintype.ofFinite ι
  have hall (i : ι) : P.coroot' i x = 0 := by
    have hi : P.coroot i ∈ Submodule.span ℤ (P.coroot '' b.support) := by
      rw [b.span_coroot_support]
      exact Submodule.subset_span ⟨i, rfl⟩
    have hle : Submodule.span ℤ (P.coroot '' b.support) ≤
        LinearMap.ker (P.toLinearMap x) := Submodule.span_le.2 (by
      rintro _ ⟨j, hj, rfl⟩
      exact h j hj)
    exact hle hi
  refine P.eq_zero_of_mem_rootSpan_of_rootForm_self_eq_zero hx ?_
  rw [P.rootForm_apply_apply]
  exact Finset.sum_eq_zero fun i _ ↦ by rw [hall i, zero_mul]

variable [P.IsReduced] (b : P.Base)

omit b in
/-- The dual of a reduced root datum is reduced. -/
theorem isReduced_flip : P.flip.IsReduced := by
  have : Module.IsReflexive ℤ Y := .of_isPerfPair P.flip.toLinearMap
  have : Module.IsReflexive ℤ X := .of_isPerfPair P.toLinearMap
  have : IsAddTorsionFree Y := .of_isTorsionFree ℤ Y
  infer_instance

/-- There is a height for which sums of simple roots are positive and which bounds the values of
the dominant weights on the simple coroots. -/
theorem exists_height : ∃ ρ : Y, (∀ v ∈ b.flip.corootCone, v ≠ 0 → 0 < P.toLinearMap v ρ) ∧
    ∀ x, b.flip.IsDominantCoweight x →
      0 ≤ P.toLinearMap x ρ ∧ ∀ i ∈ b.support, P.coroot' i x ≤ P.toLinearMap x ρ := by
  classical
  have := Fintype.ofFinite ι
  refine ⟨b.flip.twoRho, fun v hv hv0 ↦ ?_, fun x hx ↦ ?_⟩
  · obtain ⟨c, rfl⟩ := b.flip.mem_corootCone_iff.1 hv
    have hsum : P.toLinearMap (∑ i, c i • P.flip.coroot i) b.flip.twoRho = ∑ i, 2 * (c i : ℤ) := by
      rw [map_sum, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_nsmul, LinearMap.smul_apply]
      refine (congrArg (c i • ·) (b.toLinearMap_root_twoRho_flip i.2)).trans ?_
      simp [mul_comm]
    rw [hsum]
    refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ by positivity) fun h0 ↦ hv0 ?_
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ by positivity).1 h0.symm i
      (Finset.mem_univ i)
    rw [show c i = 0 by omega, zero_smul]
  · have hpos (j : ι) (hj : j ∈ Finset.univ.filter b.flip.IsPos) : 0 ≤ P.coroot' j x :=
      b.flip.root'_nonneg_of_isPos hx (Finset.mem_filter.1 hj).2
    have hsum : P.toLinearMap x b.flip.twoRho =
        ∑ j ∈ Finset.univ.filter b.flip.IsPos, P.coroot' j x := by
      rw [twoRho, map_sum]
      rfl
    rw [hsum]
    exact ⟨Finset.sum_nonneg hpos, fun i hi ↦ Finset.single_le_sum hpos
      (Finset.mem_filter.2 ⟨Finset.mem_univ i, b.flip.isPos_of_mem_support hi⟩)⟩

variable (c : X)

/-- The dominant weights of a coset can be numbered so that higher weights come later. -/
theorem exists_number : ∃ ν : DominantCoset b c → ℕ, Function.Injective ν ∧
    ∀ i j : DominantCoset b c, i ≠ j → j.1 - i.1 ∈ b.flip.corootCone → ν i < ν j := by
  obtain ⟨ρ, hρ, hdom⟩ := exists_height b
  obtain ⟨ν, hν, hlt⟩ := exists_injective_nat_of_finite_fibres
    (fun i : DominantCoset b c ↦ (P.toLinearMap i.1 ρ).toNat) fun n ↦ by
      have hbox : (pi univ fun _ : b.support ↦ Icc (0 : ℤ) n).Finite :=
        Finite.pi fun _ ↦ finite_Icc _ _
      refine Finite.of_finite_image (f := fun i (j : b.support) ↦ P.coroot' j i.1)
        (hbox.subset ?_) fun i hi j hj hij ↦ Subtype.ext (sub_eq_zero.1 ?_)
      · rintro _ ⟨i, rfl, rfl⟩
        exact fun j _ ↦ ⟨i.2.1 j j.2, ((hdom _ i.2.1).2 j j.2).trans (Int.self_le_toNat _)⟩
      · refine eq_zero_of_mem_rootSpan b ?_ fun l hl ↦ ?_
        · simpa using sub_mem i.2.2 j.2.2
        · rw [map_sub, sub_eq_zero]
          exact congrFun hij ⟨l, hl⟩
  refine ⟨ν, hν, fun i j hij h ↦ hlt i j ?_⟩
  have h₁ := hρ _ h (sub_ne_zero.2 fun h ↦ hij (Subtype.ext h.symm))
  have h₂ := (hdom _ i.2.1).1
  rw [map_sub, LinearMap.sub_apply] at h₁
  change (P.toLinearMap i.1 ρ).toNat < (P.toLinearMap j.1 ρ).toNat
  omega

/-- The number of a dominant weight. -/
def DominantCoset.number : DominantCoset b c → ℕ :=
  (exists_number b c).choose

/-- Different dominant weights have different numbers. -/
theorem DominantCoset.number_injective : Function.Injective (number b c) :=
  (exists_number b c).choose_spec.1

instance : LinearOrder (DominantCoset b c) :=
  LinearOrder.lift' (DominantCoset.number b c) (DominantCoset.number_injective b c)

instance : LocallyFiniteOrderBot (DominantCoset b c) :=
  LocallyFiniteOrderBot.ofIic _
    (fun i ↦ ((finite_Iic (DominantCoset.number b c i)).preimage
      (DominantCoset.number_injective b c).injOn).toFinset)
    fun i j ↦ by
      rw [Finite.mem_toFinset]
      rfl

variable {b c}

/-- A dominant weight comes after those that are lower by a sum of simple roots. -/
theorem DominantCoset.le_of_sub_mem_corootCone {i j : DominantCoset b c}
    (h : j.1 - i.1 ∈ b.flip.corootCone) : i ≤ j := by
  rcases eq_or_ne i j with rfl | hij
  · exact le_rfl
  · exact ((exists_number b c).choose_spec.2 i j hij h).le

/-- The weights in the orbits of the dominant weights up to `i`. -/
def lowerWeights (i : DominantCoset b c) : Set X :=
  {x | ∃ j ≤ i, ∃ w ∈ b.flip.coweightWeyl, w j.1 = x}

omit [Finite ι] [P.IsReduced] in
/-- The sums of simple roots are sums of roots. -/
theorem mem_rootSpan_of_mem_corootCone {v : X} (hv : v ∈ b.flip.corootCone) :
    v ∈ P.rootSpan ℤ := by
  induction hv using AddSubmonoid.closure_induction with
  | mem v h =>
    obtain ⟨j, -, rfl⟩ := h
    exact Submodule.subset_span ⟨j, rfl⟩
  | zero => exact zero_mem _
  | add u v _ _ hu hv => exact add_mem hu hv

/-- A weight with a dominant conjugate that is lower than `i` by a sum of simple roots lies in the
orbits up to `i`. -/
theorem mem_lowerWeights {i : DominantCoset b c} {x : X} {w : X ≃ₗ[ℤ] X}
    (hw : w ∈ b.flip.coweightWeyl) (hdom : b.flip.IsDominantCoweight (w x))
    (h : i.1 - w x ∈ b.flip.corootCone) : x ∈ lowerWeights i := by
  have hc : w x - c ∈ P.rootSpan ℤ := by
    simpa using sub_mem i.2.2 (mem_rootSpan_of_mem_corootCone h)
  exact ⟨⟨w x, hdom, hc⟩, DominantCoset.le_of_sub_mem_corootCone h, w⁻¹, inv_mem hw,
    w.symm_apply_apply x⟩

/-- The weights up to `i` are stable under the Weyl group. -/
theorem apply_mem_lowerWeights {i : DominantCoset b c} {x : X} (hx : x ∈ lowerWeights i)
    {w : X ≃ₗ[ℤ] X} (hw : w ∈ b.flip.coweightWeyl) : w x ∈ lowerWeights i := by
  obtain ⟨j, hj, v, hv, rfl⟩ := hx
  exact ⟨j, hj, w * v, mul_mem hw hv, rfl⟩

/-- A weight that is higher than `i` by a nonzero sum of simple roots does not lie in the orbits
up to `i`. -/
theorem notMem_lowerWeights {i : DominantCoset b c} {x : X} (h : x - i.1 ∈ b.flip.corootCone)
    (hx : x ≠ i.1) : x ∉ lowerWeights i := by
  have := isReduced_flip (P := P)
  rintro ⟨j, hj, w, hw, rfl⟩
  have hjw := b.flip.sub_apply_mem_corootCone j.2.1 hw
  have hij : i = j := le_antisymm (DominantCoset.le_of_sub_mem_corootCone
    (by simpa using add_mem hjw h)) hj
  subst hij
  refine hx (sub_eq_zero.1 (b.flip.eq_zero_of_mem_corootCone h ?_))
  rwa [neg_sub]

/-- The reflections in the roots lie in the group generated by those in the simple roots. -/
theorem reflection_mem_coweightWeyl (a : ι) : P.reflection a ∈ b.flip.coweightWeyl := by
  refine b.induction_reflect a (p := fun a ↦ P.reflection a ∈ b.flip.coweightWeyl)
    (fun i hi ↦ ?_) (fun i hi ↦ b.flip.coreflection_mem_coweightWeyl hi) fun i j hi hj ↦ ?_
  · rw [P.reflection_reflectionPerm]
    exact mul_mem (mul_mem hi hi) hi
  · rw [P.reflection_reflectionPerm]
    have := b.flip.coreflection_mem_coweightWeyl hj
    exact mul_mem (mul_mem this hi) this

variable (b) in
include b in
/-- A sum of roots that is a rational multiple of a root of a based root datum is an integral
multiple. -/
theorem exists_eq_zsmul_root (a : ι) {x : X} (hx : x ∈ P.rootSpan ℤ) {m n : ℤ} (hm : m ≠ 0)
    (h : m • x = n • P.root a) : ∃ q : ℤ, x = q • P.root a := by
  revert x n
  refine b.induction_reflect a (p := fun a ↦ ∀ {x : X}, x ∈ P.rootSpan ℤ → ∀ {n : ℤ},
    m • x = n • P.root a → ∃ q : ℤ, x = q • P.root a) (fun i hi x hx n h ↦ ?_)
    (fun i hi x hx n h ↦ ?_) fun i j hi hj x hx n h ↦ ?_
  · rw [P.root_reflectionPerm, P.reflection_apply_self, smul_neg, ← neg_smul] at h
    obtain ⟨q, hq⟩ := hi hx h
    exact ⟨-q, by rw [P.root_reflectionPerm, P.reflection_apply_self, hq]; module⟩
  · let B := b.toWeightBasisInt
    have hB : m • (⟨x, hx⟩ : P.rootSpan ℤ) = n • B ⟨i, hi⟩ := Subtype.ext (by
      simpa [B, b.coe_toWeightBasisInt_apply] using h)
    refine ⟨B.repr ⟨x, hx⟩ ⟨i, hi⟩, ?_⟩
    have hx' : (⟨x, hx⟩ : P.rootSpan ℤ) = B.repr ⟨x, hx⟩ ⟨i, hi⟩ • B ⟨i, hi⟩ := by
      refine B.repr.injective (Finsupp.ext fun j ↦ ?_)
      rcases eq_or_ne j ⟨i, hi⟩ with rfl | hj
      · simp
      · have := DFunLike.congr_fun (congrArg B.repr hB) j
        simp only [map_smul, Finsupp.smul_apply, B.repr_self, Finsupp.single_eq_of_ne hj,
          smul_eq_mul, mul_zero, mul_eq_zero] at this
        simp [this.resolve_left hm, Finsupp.single_eq_of_ne hj]
    simpa [B, b.coe_toWeightBasisInt_apply] using congrArg Subtype.val hx'
  · have hspan : P.reflection j x ∈ P.rootSpan ℤ := by
      rw [P.reflection_apply]
      exact sub_mem hx (Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))
    have h' := congrArg (P.reflection j) h
    rw [map_zsmul, map_zsmul, P.root_reflectionPerm, P.reflection_same] at h'
    obtain ⟨q, hq⟩ := hi hspan h'
    exact ⟨q, by rw [P.root_reflectionPerm, ← map_zsmul, ← hq, P.reflection_same]⟩

/-- **The weights on a line through `i` in the direction of a positive root that lie in the orbits
up to `i` form the root string from `i` to its reflection.** -/
theorem sub_zsmul_root_mem_lowerWeights_iff {i : DominantCoset b c} {a : ι} (ha : b.IsPos a)
    {n : ℤ} : i.1 - n • P.root a ∈ lowerWeights i ↔ 0 ≤ n ∧ n ≤ P.coroot' a i.1 := by
  have := isReduced_flip (P := P)
  have hcone {w : X ≃ₗ[ℤ] X} (hw : w ∈ b.flip.coweightWeyl) {m : ℤ} (hm : 0 ≤ m)
      (hpos : w (P.root a) ∈ b.flip.corootCone) :
      i.1 - w (i.1 - m • P.root a) ∈ b.flip.corootCone := by
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hm
    rw [map_sub, map_zsmul, sub_sub_eq_add_sub, add_sub_right_comm, natCast_zsmul]
    exact add_mem (b.flip.sub_apply_mem_corootCone i.2.1 hw) (nsmul_mem hpos m)
  have hcone_pos {j : ι} (hj : b.IsPos j) : P.root j ∈ b.flip.corootCone :=
    b.flip.coroot_mem_corootCone_of_isPos (b.flip_isPos hj)
  have hrefl : P.reflection a (i.1 - n • P.root a) =
      i.1 - (P.coroot' a i.1 - n) • P.root a := by
    rw [map_sub, map_zsmul, P.reflection_apply_self, P.reflection_apply]
    module
  have hup {m : ℤ} (hm : m < 0) : i.1 - m • P.root a ∉ lowerWeights i := by
    obtain ⟨m, rfl⟩ := Int.eq_negSucc_of_lt_zero hm
    refine notMem_lowerWeights ?_ fun h ↦ ?_
    · rw [sub_sub_cancel_left, ← neg_zsmul, Int.neg_negSucc, natCast_zsmul]
      exact nsmul_mem (hcone_pos ha) _
    · have : Module.IsReflexive ℤ X := .of_isPerfPair P.toLinearMap
      rw [sub_eq_self] at h
      exact P.ne_zero a ((smul_eq_zero.1 h).resolve_left (by omega))
  refine ⟨fun h ↦ ⟨le_of_not_gt fun h' ↦ hup h' h, le_of_not_gt fun h' ↦ hup (sub_neg.2 h') ?_⟩,
    fun ⟨h0, hn⟩ ↦ ?_⟩
  · rw [← hrefl]
    exact apply_mem_lowerWeights h (reflection_mem_coweightWeyl a)
  · obtain ⟨w, hw, hdom⟩ := b.flip.exists_isDominantCoweight_apply (i.1 - n • P.root a)
    refine mem_lowerWeights hw hdom ?_
    obtain ⟨σ, hσ⟩ := b.flip.exists_perm_of_mem_coweightWeyl hw
    have hwa : w (P.root a) = P.root (σ a) := (hσ a).1.symm
    by_cases hpos : b.IsPos (σ a)
    · exact hcone hw h0 (hwa ▸ hcone_pos hpos)
    · let := P.indexNeg
      have h := hcone (w := w * P.reflection a) (mul_mem hw (reflection_mem_coweightWeyl a))
        (sub_nonneg.2 hn) (by
          have h := hcone_pos ((IsPos.neg_iff_not b (σ a)).2 hpos)
          rwa [indexNeg_neg, P.root_reflectionPerm, P.reflection_apply_self, ← hwa, ← map_neg,
            ← P.reflection_apply_self] at h)
      rwa [LinearEquiv.mul_apply, ← hrefl, P.reflection_same] at h

end FurtherTheory.GinzburgKazhdan

end
