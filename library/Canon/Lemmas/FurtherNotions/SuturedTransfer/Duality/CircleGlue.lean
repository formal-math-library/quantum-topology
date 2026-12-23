/-
Maps to the circle from integer transition functions.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.PartitionOfUnity

/-!
# Maps to the circle from integer transition functions

Three open sets with locally constant integers on their common parts, which add up, carry a map to
the circle with real lifts on the three sets that differ by the integers.

## Main results

* `FurtherNotions.SuturedTransfer.exists_glue`: functions that agree fit together.
* `FurtherNotions.SuturedTransfer.exists_circle_of_transitions`: the map to the circle.
-/

open Set Filter Topology
open scoped Real

noncomputable section

namespace FurtherNotions.SuturedTransfer

variable {X : Type*} [TopologicalSpace X]

/-- Functions that agree on the common part of two open sets fit together. -/
theorem exists_glue {Y : Type*} [TopologicalSpace Y] {U V : Set X} (hU : IsOpen U) (hV : IsOpen V)
    {F G : X → Y} (hF : ContinuousOn F U) (hG : ContinuousOn G V)
    (h : ∀ q ∈ U, q ∈ V → F q = G q) :
    ∃ K : X → Y, ContinuousOn K (U ∪ V) ∧ (∀ q ∈ U, K q = F q) ∧ ∀ q ∈ V, K q = G q := by
  classical
  have h1 : ∀ q ∈ U, (if q ∈ U then F q else G q) = F q := fun q hq => if_pos hq
  have h2 : ∀ q ∈ V, (if q ∈ U then F q else G q) = G q := fun q hq => by
    split_ifs with hqU
    exacts [h q hqU hq, rfl]
  refine ⟨fun q => if q ∈ U then F q else G q, fun q hq => ContinuousAt.continuousWithinAt ?_,
    h1, h2⟩
  rcases hq with hq | hq
  · refine (hF.continuousAt (hU.mem_nhds hq)).congr ?_
    filter_upwards [hU.mem_nhds hq] with y hy using (h1 y hy).symm
  · refine (hG.continuousAt (hV.mem_nhds hq)).congr ?_
    filter_upwards [hV.mem_nhds hq] with y hy using (h2 y hy).symm

/-- A partition of unity on the union of finitely many open sets. -/
theorem exists_partition [RegularSpace X] [SecondCountableTopology X] {ι : Type*} [Fintype ι]
    {U : ι → Set X} (hU : ∀ i, IsOpen (U i)) :
    ∃ ρ : ι → X → ℝ, (∀ i, ContinuousOn (ρ i) (⋃ i, U i)) ∧ (∀ x ∈ ⋃ i, U i, ∑ i, ρ i x = 1) ∧
      ∀ i, ∀ x ∈ ⋃ i, U i, x ∉ U i → ∀ᶠ y in 𝓝 x, ρ i y = 0 := by
  classical
  set O := ⋃ i, U i
  have hO : IsOpen O := isOpen_iUnion hU
  obtain ⟨f, hf⟩ := PartitionOfUnity.exists_isSubordinate_of_locallyFinite (X := O)
    isClosed_univ (fun i => Subtype.val ⁻¹' U i) (fun i => (hU i).preimage continuous_subtype_val)
    (locallyFinite_of_finite _) fun x _ => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 x.2
      exact mem_iUnion.2 ⟨i, hi⟩
  have hval : ∀ i, ∀ x : O, (if h : (x : X) ∈ O then f i ⟨x, h⟩ else 0) = f i x := fun i x =>
    dif_pos x.2
  refine ⟨fun i x => if h : x ∈ O then f i ⟨x, h⟩ else 0, fun i => ?_, fun x hx => ?_,
    fun i x hx hxi => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact (f i).continuous.congr fun x => (hval i x).symm
  · rw [← f.sum_eq_one (mem_univ ⟨x, hx⟩), finsum_eq_sum_of_fintype]
    exact Finset.sum_congr rfl fun i _ => hval i ⟨x, hx⟩
  · have h1 : ∀ᶠ y in 𝓝 (⟨x, hx⟩ : O), f i y = 0 :=
      notMem_tsupport_iff_eventuallyEq.1 fun h => hxi (hf i h)
    have h2 := hO.isOpenEmbedding_subtypeVal.map_nhds_eq ⟨x, hx⟩
    show ∀ᶠ y in 𝓝 x, _
    rw [← h2, eventually_map]
    filter_upwards [h1] with y hy using (hval i y).trans hy

/-- **A map to the circle from integer transition functions** of three open sets. -/
theorem exists_circle_of_transitions [RegularSpace X] [SecondCountableTopology X]
    {U V W : Set X} (hU : IsOpen U) (hV : IsOpen V) (hW : IsOpen W) {n α β : X → ℤ}
    (hn : ∀ x ∈ U, x ∈ V → ∀ᶠ y in 𝓝 x, n y = n x) (hα : ∀ x ∈ U, x ∈ W → ∀ᶠ y in 𝓝 x, α y = α x)
    (hβ : ∀ x ∈ V, x ∈ W → ∀ᶠ y in 𝓝 x, β y = β x)
    (h : ∀ x ∈ U, x ∈ V → x ∈ W → n x = α x - β x) :
    ∃ (u : X → Circle) (f g : X → ℝ), ContinuousOn u (U ∪ V ∪ W) ∧ ContinuousOn f U ∧
      ContinuousOn g V ∧ (∀ x ∈ U, Circle.exp (2 * π * f x) = u x) ∧
      (∀ x ∈ V, Circle.exp (2 * π * g x) = u x) ∧ (∀ x ∈ U, x ∈ V → f x - g x = n x) ∧
      ∀ x ∉ W, n x = 0 → (x ∈ U → f x = 0) ∧ (x ∈ V → g x = 0) := by
  obtain ⟨ρ, hρ, hsum, hzero⟩ := exists_partition (U := ![U, V, W]) (by
    intro i
    fin_cases i
    exacts [hU, hV, hW])
  have hO : ⋃ i, (![U, V, W] : Fin 3 → Set X) i = U ∪ V ∪ W := by
    ext x
    simp [Fin.exists_fin_succ, or_assoc]
  rw [hO] at hρ hsum hzero
  have hOo : IsOpen (U ∪ V ∪ W) := (hU.union hV).union hW
  have key : ∀ (i : Fin 3) (k : X → ℤ), ∀ x ∈ U ∪ V ∪ W,
      (x ∈ (![U, V, W] : Fin 3 → Set X) i → ∀ᶠ y in 𝓝 x, k y = k x) →
        ContinuousAt (fun y => ρ i y * k y) x := fun i k x hx hk => by
    by_cases hi : x ∈ (![U, V, W] : Fin 3 → Set X) i
    · refine (((hρ i).continuousAt (hOo.mem_nhds hx)).mul_const (k x : ℝ)).congr ?_
      filter_upwards [hk hi] with y hy
      rw [hy]
    · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [hzero i x hx hi] with y hy
      rw [hy, zero_mul]
  have hfc : ∀ x ∈ U, ContinuousAt (fun y => ρ 1 y * n y + ρ 2 y * α y) x := fun x hx =>
    (key 1 n x (Or.inl (Or.inl hx)) (hn x hx)).add (key 2 α x (Or.inl (Or.inl hx)) (hα x hx))
  have hgc : ∀ x ∈ V, ContinuousAt (fun y => -(ρ 0 y * n y) + ρ 2 y * β y) x := fun x hx =>
    (key 0 n x (Or.inl (Or.inr hx)) fun h => hn x h hx).neg.add
      (key 2 β x (Or.inl (Or.inr hx)) (hβ x hx))
  have hkc : ∀ x ∈ W, ContinuousAt (fun y => -(ρ 0 y * α y) + -(ρ 1 y * β y)) x := fun x hx =>
    (key 0 α x (Or.inr hx) fun h => hα x h hx).neg.add
      (key 1 β x (Or.inr hx) fun h => hβ x h hx).neg
  have hsum' : ∀ x ∈ U ∪ V ∪ W, ρ 0 x + ρ 1 x + ρ 2 x = 1 := fun x hx => by
    rw [← hsum x hx, Fin.sum_univ_three]
  have h0 : ∀ (i : Fin 3), ∀ x ∈ U ∪ V ∪ W, x ∉ (![U, V, W] : Fin 3 → Set X) i → ρ i x = 0 :=
    fun i x hx hi => (hzero i x hx hi).self_of_nhds
  have hfg : ∀ x ∈ U, x ∈ V → ρ 1 x * n x + ρ 2 x * α x - (-(ρ 0 x * n x) + ρ 2 x * β x) = n x :=
    fun x hx hx' => by
      have hs := hsum' x (Or.inl (Or.inl hx))
      by_cases hw : x ∈ W
      · have hc : (n x : ℝ) = α x - β x := by exact_mod_cast h x hx hx' hw
        linear_combination (n x : ℝ) * hs - ρ 2 x * hc
      · have h2 := h0 2 x (Or.inl (Or.inl hx)) hw
        linear_combination (n x : ℝ) * hs + (α x - β x - n x) * h2
  have hfk : ∀ x ∈ U, x ∈ W →
      ρ 1 x * n x + ρ 2 x * α x - (-(ρ 0 x * α x) + -(ρ 1 x * β x)) = α x := fun x hx hw => by
    have hs := hsum' x (Or.inl (Or.inl hx))
    by_cases hx' : x ∈ V
    · have hc : (n x : ℝ) = α x - β x := by exact_mod_cast h x hx hx' hw
      linear_combination (α x : ℝ) * hs + ρ 1 x * hc
    · have h2 := h0 1 x (Or.inl (Or.inl hx)) hx'
      linear_combination (α x : ℝ) * hs + (n x + β x - α x) * h2
  have hgk : ∀ x ∈ V, x ∈ W →
      -(ρ 0 x * n x) + ρ 2 x * β x - (-(ρ 0 x * α x) + -(ρ 1 x * β x)) = β x := fun x hx hw => by
    have hs := hsum' x (Or.inr hw)
    by_cases hx' : x ∈ U
    · have hc : (n x : ℝ) = α x - β x := by exact_mod_cast h x hx' hx hw
      linear_combination (β x : ℝ) * hs - ρ 0 x * hc
    · have h2 := h0 0 x (Or.inr hw) hx'
      linear_combination (β x : ℝ) * hs + (-n x + α x - β x) * h2
  have hexp : ∀ {a b : ℝ} {m : ℤ}, a - b = m → Circle.exp (2 * π * a) = Circle.exp (2 * π * b) :=
    fun {a b m} e => by
      rw [← sub_add_cancel a b, e, mul_add, Circle.exp_add,
        Circle.exp_eq_one.2 ⟨m, mul_comm _ _⟩, one_mul]
  have hc : Continuous fun r : ℝ => Circle.exp (2 * π * r) := by fun_prop
  obtain ⟨u₁, hu₁, hu₁f, hu₁g⟩ := exists_glue hU hV
    (hc.comp_continuousOn fun x hx => (hfc x hx).continuousWithinAt)
    (hc.comp_continuousOn fun x hx => (hgc x hx).continuousWithinAt)
    fun x hx hx' => hexp (hfg x hx hx')
  obtain ⟨u, hu, huu₁, -⟩ := exists_glue (hU.union hV) hW hu₁
    (hc.comp_continuousOn fun x hx => (hkc x hx).continuousWithinAt) fun x hx hw => by
      rcases hx with hx | hx
      · exact (hu₁f x hx).trans (hexp (hfk x hx hw))
      · exact (hu₁g x hx).trans (hexp (hgk x hx hw))
  refine ⟨u, _, _, hu, fun x hx => (hfc x hx).continuousWithinAt,
    fun x hx => (hgc x hx).continuousWithinAt, fun x hx => ?_, fun x hx => ?_, hfg,
    fun x hw hnx => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · exact ((huu₁ x (Or.inl hx)).trans (hu₁f x hx)).symm
  · exact ((huu₁ x (Or.inr hx)).trans (hu₁g x hx)).symm
  · simp [hnx, h0 2 x (Or.inl (Or.inl hx)) hw]
  · simp [hnx, h0 2 x (Or.inl (Or.inr hx)) hw]

end FurtherNotions.SuturedTransfer
