/-
Smooth vector fields along which given functions increase.
-/
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Vector fields along which given functions increase

Finitely many functions, each smooth on an open set and looked at on a closed subset of it, have a
common vector field along which all increase, as soon as at every point some vector does so for
the functions looked at there: the local constant fields are patched by a partition of unity.  A
cutoff confines the field to a given open set that holds the closed subsets.

## Main results

* `FloerTheory.AbsoluteGrading.exists_field_increasing`: the field.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Bundle

noncomputable section

namespace FloerTheory.AbsoluteGrading

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [CompactSpace M]

/-- The rate at which the function `f` grows along the tangent vector `v` at `x`. -/
def rate (f : M → ℝ) (x : M) (v : TangentSpace 𝓘(ℝ, E) x) : ℝ :=
  mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f x v

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [CompactSpace M] in
/-- The rate is linear in the vector. -/
theorem rate_smul_add (f : M → ℝ) (x : M) (v w : TangentSpace 𝓘(ℝ, E) x) (a b : ℝ) :
    rate f x (a • v + b • w) = a * rate f x v + b * rate f x w := by
  simp only [rate, map_add, map_smul]
  rfl

/-- **A field along which given functions increase.** -/
theorem exists_field_increasing {ι : Type*} [Finite ι] {O C : ι → Set M} {f : ι → M → ℝ}
    {N : Set M} (hO : ∀ i, IsOpen (O i)) (hC : ∀ i, IsClosed (C i)) (hCO : ∀ i, C i ⊆ O i)
    (hf : ∀ i, ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ (f i) (O i)) (hN : IsOpen N) (hCN : ∀ i, C i ⊆ N)
    (h : ∀ x, ∃ v : TangentSpace 𝓘(ℝ, E) x, ∀ i, x ∈ C i →
      0 < rate (f i) x v) :
    ∃ (V : (x : M) → TangentSpace 𝓘(ℝ, E) x) (L : Set M),
      ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E)).tangent ∞ (fun x => (⟨x, V x⟩ : TangentBundle 𝓘(ℝ, E) M)) ∧
      IsCompact L ∧ L ⊆ N ∧ (∀ x ∉ L, V x = 0) ∧
      ∀ i, ∀ x ∈ C i, 0 < rate (f i) x (V x) := by
  classical
  have : SigmaCompactSpace M := inferInstance
  let t : ∀ x : M, Set (TangentSpace 𝓘(ℝ, E) x) := fun x =>
    {v | ∀ i, x ∈ C i → 0 < rate (f i) x v}
  have ht : ∀ x, Convex ℝ (t x) := fun x v hv w hw a b ha hb hab i hi => by
    rw [rate_smul_add]
    rcases eq_or_lt_of_le ha with rfl | ha'
    · obtain rfl : b = 1 := by linarith
      simpa using hw i hi
    · exact add_pos_of_pos_of_nonneg (mul_pos ha' (hv i hi)) (mul_nonneg hb (hw i hi).le)
  obtain ⟨s, hs⟩ := exists_contMDiffSection_forall_mem_convex_of_local (n := (⊤ : ℕ∞))
      (I := 𝓘(ℝ, E)) (TangentSpace 𝓘(ℝ, E)) t ht fun x₀ => by
    obtain ⟨v, hv⟩ := h x₀
    set e := trivializationAt E (TangentSpace 𝓘(ℝ, E) : M → Type _) x₀
    have hx₀ : x₀ ∈ e.baseSet := mem_baseSet_trivializationAt _ _ _
    set w := e.continuousLinearMapAt ℝ x₀ v
    set sl : (y : M) → TangentSpace 𝓘(ℝ, E) y := fun y => e.symmL ℝ y w
    have hsl : ContMDiffOn 𝓘(ℝ, E) (𝓘(ℝ, E)).tangent ∞
        (fun y => (⟨y, sl y⟩ : TangentBundle 𝓘(ℝ, E) M)) e.baseSet :=
      (e.contMDiffOn_section_iff e.open_baseSet subset_rfl).2
        ((contMDiffOn_const (c := w)).congr fun y hy => by
          show (e ⟨y, e.symmL ℝ y w⟩).2 = w
          rw [← e.continuousLinearMapAt_apply_of_mem ℝ hy, e.continuousLinearMapAt_symmL hy])
    have hv0 : sl x₀ = v := e.symmL_continuousLinearMapAt hx₀ v
    have hev : ∀ i, ∀ᶠ y in 𝓝 x₀,
        y ∈ C i → 0 < rate (f i) y (sl y) := fun i => by
      by_cases hi : x₀ ∈ C i
      swap
      · filter_upwards [(hC i).isOpen_compl.mem_nhds hi] with y hy hy' using absurd hy' hy
      have hon : IsOpen (O i ∩ e.baseSet) := (hO i).inter e.open_baseSet
      set r : M → ℝ := fun y =>
        (tangentBundleModelSpaceHomeomorph 𝓘(ℝ)
          (tangentMapWithin 𝓘(ℝ, E) 𝓘(ℝ) (f i) (O i) ⟨y, sl y⟩)).2
      have hc : ContinuousOn r (O i ∩ e.baseSet) :=
        ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ)).continuous.comp_continuousOn
          ((hf i).continuousOn_tangentMapWithin (by simp) (hO i).uniqueMDiffOn)).comp
          (hsl.continuousOn.mono inter_subset_right) (fun y hy => hy.1) |>.snd
      have he : ∀ y ∈ O i, r y = rate (f i) y (sl y) := fun y hy => by
        simp only [r, rate, tangentMapWithin, mfderivWithin_of_isOpen (hO i) hy]
        rfl
      have hpos : 0 < r x₀ := by
        rw [he x₀ (hCO i hi), hv0]
        exact hv i hi
      filter_upwards [(hc.continuousAt (hon.mem_nhds ⟨hCO i hi, hx₀⟩)).eventually_mem
        (isOpen_Ioi.mem_nhds hpos), hon.mem_nhds ⟨hCO i hi, hx₀⟩] with y hy hy' _
      rw [← he y hy'.1]
      exact hy
    refine ⟨{y | ∀ i, y ∈ C i → 0 < rate (f i) y (sl y)} ∩ e.baseSet,
      inter_mem (eventually_all.2 hev) (e.open_baseSet.mem_nhds hx₀), sl,
      hsl.mono inter_subset_right, fun y hy => hy.1⟩
  -- confine the field
  have hCc : IsClosed (⋃ i, C i) := isClosed_iUnion_of_finite hC
  obtain ⟨ρ, hρ0, hρ1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed
    (n := (⊤ : ℕ∞)) 𝓘(ℝ, E) hN.isClosed_compl hCc
    (disjoint_left.2 fun x hx hx' => hx (iUnion_subset hCN hx'))
  refine ⟨fun x => ρ x • s x, closure {x | ρ x ≠ 0}, ρ.contMDiff.smul_section s.contMDiff,
    isClosed_closure.isCompact, fun x hx => by_contra fun hxN => ?_, fun x hx => ?_,
    fun i x hx => ?_⟩
  · obtain ⟨y, hy, hy'⟩ := mem_closure_iff_nhds.1 hx _ (hρ0.filter_mono (nhds_le_nhdsSet hxN))
    exact hy' hy
  · have : ρ x = 0 := by_contra fun h0 => hx (subset_closure h0)
    simp [this]
  · have h1 : ρ x = 1 := hρ1.self_of_nhdsSet x (mem_iUnion_of_mem i hx)
    simpa [rate, h1] using hs x i hx

end FloerTheory.AbsoluteGrading
