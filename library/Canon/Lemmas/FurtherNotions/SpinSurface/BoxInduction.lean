/-
Induction over boxes for properties of bounded subsets of a finite-dimensional space.
-/
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Induction over boxes

A property of subsets of a finite-dimensional real space that passes to smaller sets and to the
union of two convex open sets, and that holds for a neighbourhood of every point, holds for every
bounded set.

## Main result

* `FurtherNotions.SpinSurface.of_isBounded_of_nhds`
-/

open Set Topology

namespace FurtherNotions.SpinSurface

/-- The open box with half side `R` about the origin in the directions of `s` and with half side
`δ` about `z` in the others is convex and open. -/
theorem isOpen_and_convex_box {ι : Type*} [Finite ι] (A : ι → Set ℝ) (hA : ∀ i, IsOpen (A i))
    (hA' : ∀ i, Convex ℝ (A i)) : IsOpen (univ.pi A) ∧ Convex ℝ (univ.pi A) :=
  ⟨isOpen_set_pi finite_univ fun i _ => hA i, convex_pi fun i _ => hA' i⟩

/-- The induction over boxes in coordinates: the property holds for every box about the
origin. -/
theorem box_of_nhds {ι : Type*} [Finite ι] {P : Set (ι → ℝ) → Prop}
    (hmono : ∀ {U V : Set (ι → ℝ)}, U ⊆ V → P V → P U)
    (hunion : ∀ {U V : Set (ι → ℝ)}, IsOpen U → IsOpen V → Convex ℝ U → Convex ℝ V → P U → P V →
      P (U ∪ V))
    (hloc : ∀ x, ∃ N ∈ 𝓝 x, P N) (R : ℝ) : P (univ.pi fun _ => Ioo (-R) R) := by
  classical
  cases nonempty_fintype ι
  -- boxes which are long in the directions of a finite set
  have key : ∀ (s : Finset ι) (z : ι → ℝ), ∃ δ > 0,
      P (univ.pi fun i => if i ∈ s then Ioo (-R) R else Ioo (z i - δ) (z i + δ)) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro z
      obtain ⟨N, hN, hPN⟩ := hloc z
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hN
      refine ⟨δ, hδ, hmono (fun x hx => hball ?_) hPN⟩
      refine (dist_pi_lt_iff hδ).2 fun i => ?_
      have := hx i trivial
      simp only [Finset.notMem_empty, if_false, mem_Ioo] at this
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [this.1, this.2]
    | insert k s hk ih =>
      intro z
      -- the box which is long in the direction `k` up to the height `c`
      let B : ℝ → ℝ → Set (ι → ℝ) := fun c δ => univ.pi fun i =>
        if i ∈ s then Ioo (-R) R else if i = k then Ioo (-R) (c + δ) else Ioo (z i - δ) (z i + δ)
      have hB : ∀ {c c' δ δ' : ℝ}, c + δ ≤ c' + δ' → δ ≤ δ' → B c δ ⊆ B c' δ' := by
        intro c c' δ δ' h h' x hx i _
        have := hx i trivial
        by_cases his : i ∈ s
        · simpa only [his, if_true] using this
        · by_cases hik : i = k
          · simp only [hik, hk, if_false, if_true, mem_Ioo] at this ⊢
            exact ⟨this.1, this.2.trans_le h⟩
          · simp only [his, hik, if_false, mem_Ioo] at this ⊢
            constructor <;> linarith [this.1, this.2]
      let S : Set ℝ := {c | ∃ δ > 0, P (B c δ)}
      have hS : S = univ := by
        refine IsClopen.eq_univ ⟨?_, ?_⟩ ?_
        · -- closed
          rw [← isOpen_compl_iff, Metric.isOpen_iff]
          intro c hc
          obtain ⟨δ, hδ, hP⟩ := ih (Function.update z k c)
          refine ⟨δ / 2, half_pos hδ, fun c' hc' hS' => hc ?_⟩
          obtain ⟨δ', hδ', hP'⟩ := hS'
          rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hc'
          set η := min (δ / 2) δ' with hη
          have hη0 : 0 < η := lt_min (half_pos hδ) hδ'
          have h1 : η ≤ δ / 2 := min_le_left _ _
          have h2 : η ≤ δ' := min_le_right _ _
          refine ⟨η, hη0, ?_⟩
          let U : Set (ι → ℝ) := univ.pi fun i => if i ∈ s then Ioo (-R) R else
            if i = k then Ioo (-R) (c' + η) else Ioo (z i - η) (z i + η)
          let V : Set (ι → ℝ) := univ.pi fun i => if i ∈ s then Ioo (-R) R else
            if i = k then Ioo (c - δ) (c + δ) else Ioo (z i - η) (z i + η)
          have hUo := isOpen_and_convex_box (fun i => if i ∈ s then Ioo (-R) R else
            if i = k then Ioo (-R) (c' + η) else Ioo (z i - η) (z i + η))
            (fun i => by split_ifs <;> exact isOpen_Ioo)
            (fun i => by split_ifs <;> exact convex_Ioo _ _)
          have hVo := isOpen_and_convex_box (fun i => if i ∈ s then Ioo (-R) R else
            if i = k then Ioo (c - δ) (c + δ) else Ioo (z i - η) (z i + η))
            (fun i => by split_ifs <;> exact isOpen_Ioo)
            (fun i => by split_ifs <;> exact convex_Ioo _ _)
          have hU : P U := hmono (hB (by linarith) h2) hP'
          have hV : P V := by
            refine hmono ?_ hP
            intro x hx i _
            have := hx i trivial
            by_cases his : i ∈ s
            · simpa only [his, if_true] using this
            · by_cases hik : i = k
              · subst hik
                simpa only [his, if_false, if_true, Function.update_self] using this
              · simp only [his, hik, if_false, mem_Ioo, ne_eq, not_false_eq_true,
                  Function.update_of_ne] at this ⊢
                constructor <;> linarith [this.1, this.2]
          refine hmono (fun x hx => ?_) (hunion hUo.1 hVo.1 hUo.2 hVo.2 hU hV)
          have hxk := hx k trivial
          simp only [hk, if_false, if_true, mem_Ioo] at hxk
          by_cases hxc : x k < c' + η
          · left
            intro i _
            have := hx i trivial
            by_cases hik : i = k
            · subst hik
              simp only [hk, if_false, if_true, mem_Ioo]
              exact ⟨hxk.1, hxc⟩
            · simpa only [hik, if_false] using this
          · right
            intro i _
            have := hx i trivial
            by_cases hik : i = k
            · subst hik
              simp only [hk, if_false, if_true, mem_Ioo]
              constructor <;> linarith [hxk.2]
            · simpa only [hik, if_false] using this
        · -- open
          rw [Metric.isOpen_iff]
          rintro c ⟨δ, hδ, hP⟩
          refine ⟨δ / 2, half_pos hδ, fun c' hc' => ⟨δ / 2, half_pos hδ, hmono (hB ?_ ?_) hP⟩⟩
          · rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hc'
            linarith [hc'.2]
          · linarith
        · -- low boxes are empty
          obtain ⟨N, -, hN⟩ := hloc z
          refine ⟨-R - 1, 1, one_pos, hmono (fun x hx => ?_) hN⟩
          have := hx k trivial
          simp only [hk, if_false, if_true, mem_Ioo] at this
          linarith [this.1, this.2]
      obtain ⟨δ, hδ, hP⟩ : R ∈ S := hS ▸ mem_univ R
      refine ⟨δ, hδ, hmono ?_ hP⟩
      intro x hx i _
      have := hx i trivial
      by_cases his : i ∈ s
      · simpa only [his, Finset.mem_insert, or_true, if_true] using this
      · by_cases hik : i = k
        · subst hik
          simp only [his, Finset.mem_insert, true_or, if_true, if_false, mem_Ioo] at this ⊢
          exact ⟨this.1, by linarith [this.2]⟩
        · simpa only [his, hik, Finset.mem_insert, or_self, if_false] using this
  obtain ⟨δ, -, hP⟩ := key Finset.univ 0
  simpa using hP

/-- **Induction over boxes.**  A property of subsets of a finite-dimensional real space which
passes to smaller sets and to the union of two convex open sets, and which holds for a
neighbourhood of every point, holds for every bounded set. -/
theorem of_isBounded_of_nhds {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {P : Set V → Prop} (hmono : ∀ {U W : Set V}, U ⊆ W → P W → P U)
    (hunion : ∀ {U W : Set V}, IsOpen U → IsOpen W → Convex ℝ U → Convex ℝ W → P U → P W →
      P (U ∪ W))
    (hloc : ∀ x, ∃ N ∈ 𝓝 x, P N) {B : Set V} (hB : Bornology.IsBounded B) : P B := by
  let e : V ≃L[ℝ] (Fin (Module.finrank ℝ V) → ℝ) := ContinuousLinearEquiv.ofFinrankEq (by simp)
  obtain ⟨R, hR⟩ := ((e.lipschitz.isBounded_image hB)).subset_ball 0
  have h := box_of_nhds (P := fun U => P (e ⁻¹' U)) (fun hUV hV => hmono (preimage_mono hUV) hV)
    (fun hU hW hUc hWc hPU hPW => by
      rw [preimage_union]
      exact hunion (hU.preimage e.continuous) (hW.preimage e.continuous)
        (hUc.linear_preimage e.toLinearMap) (hWc.linear_preimage e.toLinearMap) hPU hPW)
    (fun x => by
      obtain ⟨N, hN, hPN⟩ := hloc (e.symm x)
      refine ⟨e.symm ⁻¹' N, e.symm.continuous.continuousAt.preimage_mem_nhds hN, ?_⟩
      rwa [← preimage_comp, show (e.symm : _ → V) ∘ e = id from funext e.symm_apply_apply,
        preimage_id]) R
  refine hmono ?_ h
  intro x hx i _
  have h1 := hR (mem_image_of_mem e hx)
  rw [mem_ball_zero_iff] at h1
  have h2 := (norm_le_pi_norm (e x) i).trans_lt h1
  rwa [Real.norm_eq_abs, abs_lt] at h2

end FurtherNotions.SpinSurface
