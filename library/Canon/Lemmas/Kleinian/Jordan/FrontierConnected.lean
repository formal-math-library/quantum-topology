/-
The frontier of an injective open image of the half-plane is connected.
-/
import Canon.Lemmas.Kleinian.Uniformisation.Unique.SphereMaps
import Canon.Lemmas.Topology.SuperlevelComponent

/-!
# The frontier of an image of the half-plane

An open injective continuous image of the upper half-plane has as frontier the set of limits at
the ends of the half-plane: the intersection of the closures of the images of the collars outside
growing rectangles.  These are connected, so the frontier is connected.

## Main results

* `Kleinian.Jordan.isPreconnected_frontier_image`: the frontier is preconnected.
-/

open Set Filter Topology Complex Kleinian.Uniformisation
open scoped OnePoint

noncomputable section

namespace Kleinian.Jordan

/-- The half-plane outside the rectangle of size `n`. -/
def collar (n : ℕ) : Set ℂ :=
  {z | 0 < z.im ∧ (z.im < 1 / (n + 1) ∨ (n + 1 : ℝ) < |z.re| ∨ (n + 1 : ℝ) < z.im)}

/-- A collar is connected: a strip and three half-strips meeting it and each other. -/
theorem isPreconnected_collar (n : ℕ) : IsPreconnected (collar n) := by
  set R : ℝ := (n : ℝ) + 1
  have hR : (0 : ℝ) < R := by positivity
  set A : Set ℂ := {z | 0 < z.im} ∩ {z | z.im < 1 / R}
  set B : Set ℂ := {z | 0 < z.im} ∩ {z | R < z.re}
  set B' : Set ℂ := {z | 0 < z.im} ∩ {z | z.re < -R}
  set C : Set ℂ := {z | 0 < z.im} ∩ {z | R < z.im}
  have hH := convex_halfSpace_im_gt (0 : ℝ)
  have hA : IsPreconnected A := (hH.inter (convex_halfSpace_im_lt _)).isPreconnected
  have hB : IsPreconnected B := (hH.inter (convex_halfSpace_re_gt _)).isPreconnected
  have hB' : IsPreconnected B' := (hH.inter (convex_halfSpace_re_lt _)).isPreconnected
  have hC : IsPreconnected C := (hH.inter (convex_halfSpace_im_gt _)).isPreconnected
  have e : collar n = (A ∪ B) ∪ B' ∪ C := by
    ext z
    simp only [collar, A, B, B', C, R, mem_ofPred_eq, mem_union, mem_inter_iff, lt_abs,
      lt_neg (b := z.re)]
    tauto
  rw [e]
  have h1 : (0 : ℝ) < 1 / R / 2 := by positivity
  refine IsPreconnected.union' ⟨⟨R + 1, R + 1⟩, Or.inl (Or.inr ?_), ?_⟩
    (IsPreconnected.union' ⟨⟨-R - 1, 1 / R / 2⟩, Or.inl ?_, ?_⟩
      (IsPreconnected.union' ⟨⟨R + 1, 1 / R / 2⟩, ?_, ?_⟩ hA hB) hB') hC
  all_goals
    simp only [A, B, B', C, mem_inter_iff, mem_ofPred_eq]
    constructor <;> linarith

/-- A point outside a collar lies in a compact subset of the half-plane. -/
theorem exists_isCompact_compl_collar (n : ℕ) :
    ∃ K : Set (OnePoint ℂ), IsCompact K ∧ K ⊆ upperSphere ∧
      upperSphere \ K ⊆ (↑) '' collar n := by
  refine ⟨(↑) '' (Icc (-(n + 1) : ℝ) (n + 1) ×ℂ Icc (1 / (n + 1) : ℝ) (n + 1)),
    (isCompact_Icc.reProdIm isCompact_Icc).image OnePoint.continuous_coe, ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact coe_mem_upperSphere.2 ((by positivity : (0 : ℝ) < 1 / (n + 1)).trans_le
      (mem_reProdIm.1 hz).2.1)
  · rintro x ⟨hx, hxK⟩
    induction x using OnePoint.rec with
    | infty => exact absurd hx infty_notMem_upperSphere
    | coe z =>
      refine ⟨z, ⟨coe_mem_upperSphere.1 hx, ?_⟩, rfl⟩
      by_contra! h
      exact hxK ⟨z, mem_reProdIm.2 ⟨abs_le.1 h.2.1, h.1, h.2.2⟩, rfl⟩

/-- Collars shrink. -/
theorem antitone_collar : Antitone collar := by
  rintro m n hmn z ⟨hz, h⟩
  have h' : (m : ℝ) + 1 ≤ n + 1 := by exact_mod_cast Nat.add_le_add_right hmn 1
  exact ⟨hz, h.imp (fun h => h.trans_le (one_div_le_one_div_of_le (by positivity) h'))
    (Or.imp h'.trans_lt h'.trans_lt)⟩

/-- **The frontier is preconnected.** -/
theorem isPreconnected_frontier_image {φ : OnePoint ℂ → OnePoint ℂ}
    (hc : ContinuousOn φ upperSphere) (hi : InjOn φ upperSphere)
    (ho : ∀ V ⊆ upperSphere, IsOpen V → IsOpen (φ '' V)) :
    IsPreconnected (frontier (φ '' upperSphere)) := by
  set S : ℕ → Set (OnePoint ℂ) := fun n => (↑) '' collar n
  have hSu : ∀ n, S n ⊆ upperSphere := by
    rintro n _ ⟨z, hz, rfl⟩
    exact coe_mem_upperSphere.2 hz.1
  have e : frontier (φ '' upperSphere) = ⋂ n, closure (φ '' S n) := by
    ext x
    rw [(ho _ Subset.rfl isOpen_upperSphere).frontier_eq, mem_iInter]
    constructor
    · rintro ⟨hcl, hx⟩ n
      obtain ⟨K, hK, hKu, hsub⟩ := exists_isCompact_compl_collar n
      have hcl' : x ∈ closure (φ '' K) ∪ closure (φ '' (upperSphere \ K)) := by
        rw [← closure_union, ← image_union, union_sdiff_cancel hKu]
        exact hcl
      rcases hcl' with h | h
      · rw [(hK.image_of_continuousOn (hc.mono hKu)).isClosed.closure_eq] at h
        exact absurd (image_mono hKu h) hx
      · exact closure_mono (image_mono hsub) h
    · intro h
      refine ⟨closure_mono (image_mono (hSu 0)) (h 0), ?_⟩
      rintro ⟨v, hv, rfl⟩
      induction v using OnePoint.rec with
      | infty => exact infty_notMem_upperSphere hv
      | coe z =>
        -- a neighbourhood of `z` misses a collar
        have hz : 0 < z.im := coe_mem_upperSphere.1 hv
        obtain ⟨n, hn⟩ := exists_nat_gt (2 / z.im + |z.re| + z.im + 1)
        have h2 : 0 < 2 / z.im := by positivity
        have hzn : 2 / z.im < (n : ℝ) + 1 := by linarith [abs_nonneg z.re]
        rw [div_lt_iff₀ hz] at hzn
        set V : Set ℂ := {w | z.im / 2 < w.im ∧ w.im < z.im + 1 ∧ |w.re - z.re| < 1}
        have hV : IsOpen V := (isOpen_lt continuous_const continuous_im).inter
          ((isOpen_lt continuous_im continuous_const).inter
            (isOpen_lt (continuous_re.sub continuous_const).abs continuous_const))
        have hVu : ((↑) '' V : Set (OnePoint ℂ)) ⊆ upperSphere := by
          rintro _ ⟨w, hw, rfl⟩
          exact coe_mem_upperSphere.2 ((half_pos hz).trans hw.1)
        have hVS : ∀ w ∈ V, w ∉ collar n := by
          rintro w ⟨hw1, hw2, hw3⟩ ⟨-, h | h | h⟩
          · rw [lt_div_iff₀ (by positivity)] at h
            nlinarith [mul_lt_mul_of_pos_right hw1 (by positivity : (0 : ℝ) < n + 1)]
          · linarith [abs_sub_abs_le_abs_sub w.re z.re]
          · linarith [abs_nonneg z.re]
        obtain ⟨_, ⟨_, ⟨w, hwV, rfl⟩, he⟩, ⟨_, ⟨w', hw', rfl⟩, rfl⟩⟩ :=
          mem_closure_iff.1 (h n) _ (ho _ hVu (OnePoint.isOpenMap_coe _ hV))
            ⟨_, ⟨z, ⟨by linarith, by linarith, by simp⟩, rfl⟩, rfl⟩
        exact hVS w hwV (OnePoint.coe_injective
          (hi (hVu ⟨w, hwV, rfl⟩) (hSu n ⟨w', hw', rfl⟩) he) ▸ hw')
  rw [e]
  refine isPreconnected_iInter_of_directed ?_ (fun _ => isClosed_closure) fun n =>
    (((isPreconnected_collar n).image _ OnePoint.continuous_coe.continuousOn).image φ
      (hc.mono (hSu n))).closure
  exact Antitone.directed_ge fun m n hmn =>
    closure_mono (image_mono (image_mono (antitone_collar hmn)))

end Kleinian.Jordan

end
