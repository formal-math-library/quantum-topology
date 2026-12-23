/-
The angle of a cell at the puncture.
-/
import Canon.Lemmas.FloerTheory.BorderedNice.CellGeometry
import Canon.Lemmas.RiemannSurface.CayleyDisc
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# The chord of a cell

Where a cell reaches the puncture it is the sector between the two ends of its chord.  So near the
point over the puncture the angle in the chart at the puncture stays between the directions of
these ends and takes both of them on the circle.

## Main results

* `FloerTheory.BorderedNice.Cell.exists_chord_angle`: the angle.
-/

open Set Filter Metric HeegaardFloer BorderedFloer Canon.Models
open scoped Real Topology

noncomputable section

namespace FloerTheory.BorderedNice.Cell

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z} {x y : H.Generator}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {n : H.Surface → ℤ} (C : Cell H x y ρs n)
include C

/-- **The angle at the puncture.**  Near the point over the puncture of a cell with the sector of
the chord `c` the angle stays between those of the ends of `c` and takes both on the circle. -/
theorem exists_chord_angle {c : Fin (4 * k) × Fin (4 * k)} (hc : c.1 < c.2) {r : ℝ}
    (hr : r ∈ Ioo (0 : ℝ) 1)
    (hsec : C.param '' ball 0 1 ∩ H.endChart.symm '' ball 0 r =
      (fun q : ℝ × ℝ => H.endChart.symm ((q.1 : ℂ) * circlePoint q.2)) ''
        Ioo 0 r ×ˢ Ioo (H.angle c.2) (H.angle c.1))
    {q₀ : CayleyDisc.Surface} (hq₀ : C.param (CayleyDisc.val q₀) = H.puncture) :
    ∃ U ∈ 𝓝 q₀, ∃ θ : CayleyDisc.Surface → ℝ, ContinuousOn θ (U \ {q₀}) ∧
      (∀ q ∈ U \ {q₀}, C.param (CayleyDisc.val q) ∈ H.endChart.source ∧
        H.endChart (C.param (CayleyDisc.val q)) =
          (‖H.endChart (C.param (CayleyDisc.val q))‖ : ℂ) * Complex.exp ((θ q : ℂ) * Complex.I) ∧
        θ q ∈ Icc (H.angle c.2) (H.angle c.1)) ∧
      ∀ U' ∈ 𝓝 q₀, ∀ a, a = c.1 ∨ a = c.2 →
        ∃ q ∈ (U' ∩ U) \ {q₀}, ‖CayleyDisc.val q‖ = 1 ∧ θ q = H.angle a := by
  obtain ⟨hsrc, hctr, htgt, -, -⟩ := H.endChart_spec
  set e := H.endChart
  set A := H.angle c.2
  set B := H.angle c.1
  have hAB : A < B := H.angle_spec.1 hc
  have hwid : B < A + 2 * π := by linarith [(H.angle_spec.2 c.1).2, (H.angle_spec.2 c.2).1]
  set w : CayleyDisc.Surface → H.Surface := fun q => C.param (CayleyDisc.val q)
  have hwm : ∀ q : CayleyDisc.Surface, CayleyDisc.val q ∈ closedBall (0 : ℂ) 1 := fun q =>
    mem_closedBall_zero_iff.2 (CayleyDisc.norm_val_le q)
  have hwc : Continuous w := C.continuousOn.comp_continuous CayleyDisc.continuous_val hwm
  have hwi : Function.Injective w := fun p q h =>
    CayleyDisc.val_injective (C.injOn (hwm p) (hwm q) h)
  set O := e.symm '' ball 0 r
  have hsub : ball (0 : ℂ) r ⊆ e.target := htgt ▸ ball_subset_ball hr.2.le
  have hO : IsOpen O := e.symm.isOpen_image_of_subset_source isOpen_ball hsub
  have hOe : ∀ b ∈ O, b ∈ e.source ∧ e b ∈ ball (0 : ℂ) r := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨e.map_target (hsub hz), by rw [e.right_inv (hsub hz)]; exact hz⟩
  have hpO : H.puncture ∈ O :=
    ⟨0, mem_ball_self hr.1, by rw [← hctr, e.left_inv hsrc]⟩
  -- the values lie in the closed sector
  have key : ∀ q ∈ w ⁻¹' O, q ≠ q₀ → ∃ ρ φ : ℝ, 0 < ρ ∧ φ ∈ Icc A B ∧
      e (w q) = (ρ : ℂ) * circlePoint φ := fun q hq hne => by
    obtain ⟨hs, -⟩ := hOe _ hq
    have hcl : w q ∈ closure (C.param '' ball 0 1 ∩ O) := by
      have hc' : w q ∈ closure (C.param '' ball 0 1) :=
        C.closure_disc ▸ mem_image_of_mem _ (hwm q)
      exact inter_comm O (C.param '' ball 0 1) ▸ hO.inter_closure ⟨hq, hc'⟩
    rw [hsec] at hcl
    have hmem := (e.continuousAt hs).continuousWithinAt.mem_closure_image hcl
    have hS : IsClosed ((fun q : ℝ × ℝ => (q.1 : ℂ) * circlePoint q.2) '' Icc 0 r ×ˢ Icc A B) :=
      ((isCompact_Icc.prod isCompact_Icc).image (by unfold circlePoint; fun_prop)).isClosed
    obtain ⟨⟨ρ, φ⟩, ⟨hρ, hφ⟩, he⟩ := closure_minimal (t :=
        (fun q : ℝ × ℝ => (q.1 : ℂ) * circlePoint q.2) '' Icc 0 r ×ˢ Icc A B) (by
      rintro _ ⟨_, ⟨⟨ρ, φ⟩, ⟨hρ, hφ⟩, rfl⟩, rfl⟩
      have hb : (ρ : ℂ) * circlePoint φ ∈ e.target := hsub (by
        simpa [norm_circlePoint, abs_of_pos hρ.1] using hρ.2)
      exact ⟨(ρ, φ), ⟨Ioo_subset_Icc_self hρ, Ioo_subset_Icc_self hφ⟩, (e.right_inv hb).symm⟩)
      hS hmem
    refine ⟨ρ, φ, lt_of_le_of_ne hρ.1 fun h => hne (hwi ?_), hφ, he.symm⟩
    simp only [← h, Complex.ofReal_zero, zero_mul] at he
    rw [← e.left_inv hs, ← he, show w q₀ = H.puncture from hq₀, ← hctr, e.left_inv hsrc]
  have hw0 : w q₀ ∈ O := by rw [show w q₀ = H.puncture from hq₀]; exact hpO
  set mid := (A + B) / 2
  set θ : CayleyDisc.Surface → ℝ := fun q => mid + (e (w q) * circlePoint (-mid)).arg
  have hval : ∀ (q : CayleyDisc.Surface) (ρ φ : ℝ), 0 < ρ → φ ∈ Icc A B → e (w q) = (ρ : ℂ) * circlePoint φ →
      θ q = φ ∧ (e (w q) * circlePoint (-mid)).arg < π ∧ ‖e (w q)‖ = ρ := fun q ρ φ hρ hφ he => by
    have h : e (w q) * circlePoint (-mid) = (ρ : ℂ) *
        (Complex.cos ((φ - mid : ℝ) : ℂ) + Complex.sin ((φ - mid : ℝ) : ℂ) * Complex.I) := by
      rw [he, ← Complex.exp_mul_I, mul_assoc, circlePoint, circlePoint, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    have hlo : -π < φ - mid := by simp only [mid]; linarith [hφ.1]
    have hhi : φ - mid < π := by simp only [mid]; linarith [hφ.2]
    have ha := Complex.arg_mul_cos_add_sin_mul_I hρ (θ := φ - mid) ⟨hlo, hhi.le⟩
    rw [← h] at ha
    refine ⟨?_, ha.trans_lt hhi, ?_⟩
    · show mid + (e (w q) * circlePoint (-mid)).arg = φ
      rw [ha, add_sub_cancel]
    · simp [he, norm_circlePoint, abs_of_pos hρ]
  refine ⟨w ⁻¹' O, hwc.continuousAt.preimage_mem_nhds (hO.mem_nhds hw0), θ, ?_, ?_, ?_⟩
  · intro q ⟨hq, hne⟩
    obtain ⟨ρ, φ, hρ, hφ, he⟩ := key q hq hne
    have hne0 : e (w q) * circlePoint (-mid) ≠ 0 := by
      rw [he]
      exact mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.2 hρ.ne') (Complex.exp_ne_zero _))
        (Complex.exp_ne_zero _)
    refine (continuousAt_const.add (ContinuousAt.comp (g := Complex.arg)
      (f := fun q => e (w q) * circlePoint (-mid)) (Complex.continuousAt_arg
        (Complex.mem_slitPlane_iff_arg.2 ⟨(hval q ρ φ hρ hφ he).2.1.ne, hne0⟩))
        (((e.continuousAt (hOe _ hq).1).comp hwc.continuousAt).mul
          continuousAt_const))).continuousWithinAt
  · intro q ⟨hq, hne⟩
    obtain ⟨ρ, φ, hρ, hφ, he⟩ := key q hq hne
    obtain ⟨h1, -, h3⟩ := hval q ρ φ hρ hφ he
    refine ⟨(hOe _ hq).1, ?_, h1 ▸ hφ⟩
    rw [h1]
    show e (w q) = _
    rw [h3, he, circlePoint]
  · intro U' hU' a ha
    set α := H.angle a
    have hα : α ∈ Icc A B ∧ α ∉ Ioo A B := by
      rcases ha with rfl | rfl
      exacts [⟨right_mem_Icc.2 hAB.le, fun h => lt_irrefl _ h.2⟩,
        ⟨left_mem_Icc.2 hAB.le, fun h => lt_irrefl _ h.1⟩]
    set K := w '' (interior (U' ∩ w ⁻¹' O))ᶜ
    have hK : IsClosed K := (isOpen_interior.isClosed_compl.isCompact.image hwc).isClosed
    have hpK : H.puncture ∉ K := by
      rintro ⟨q, hq, he⟩
      refine hq ?_
      rw [hwi (he.trans hq₀.symm)]
      exact mem_interior_iff_mem_nhds.2
        (inter_mem hU' (hwc.continuousAt.preimage_mem_nhds (hO.mem_nhds hw0)))
    have hlim : Tendsto (fun ρ : ℝ => e.symm ((ρ : ℂ) * circlePoint α)) (𝓝 0) (𝓝 H.puncture) := by
      have h0 : (0 : ℂ) ∈ e.target := hsub (mem_ball_self hr.1)
      have h1 : Tendsto (fun ρ : ℝ => (ρ : ℂ) * circlePoint α) (𝓝 0) (𝓝 0) := by
        simpa using ((Complex.continuous_ofReal.tendsto 0).mul_const (circlePoint α))
      have h2 := (e.continuousAt_symm h0).tendsto.comp h1
      rwa [show e.symm 0 = H.puncture by rw [← hctr, e.left_inv hsrc]] at h2
    obtain ⟨ρ, hρK, hρ0, hρr⟩ := Filter.nonempty_of_mem (f := 𝓝[>] (0 : ℝ))
      (inter_mem (nhdsWithin_le_nhds (hlim (hK.isOpen_compl.mem_nhds hpK))) (Ioo_mem_nhdsGT hr.1))
    set z : ℂ := (ρ : ℂ) * circlePoint α
    have hz : z ∈ ball (0 : ℂ) r := by
      simpa [z, norm_circlePoint, abs_of_pos hρ0] using hρr
    have hcl : e.symm z ∈ closure (C.param '' ball 0 1) := by
      have h1 : α ∈ closure (Ioo A B) := by rw [closure_Ioo hAB.ne]; exact hα.1
      have hcont : ContinuousAt (fun φ : ℝ => e.symm ((ρ : ℂ) * circlePoint φ)) α :=
        ContinuousAt.comp (g := e.symm) (e.continuousAt_symm (hsub hz))
          (by unfold circlePoint; fun_prop)
      refine closure_mono ?_ (hcont.continuousWithinAt.mem_closure_image h1)
      rintro _ ⟨φ, hφ, rfl⟩
      exact (hsec.ge (show e.symm ((ρ : ℂ) * circlePoint φ) ∈ _ from
        ⟨(ρ, φ), ⟨⟨hρ0, hρr⟩, hφ⟩, rfl⟩)).1
    have hnd : e.symm z ∉ C.param '' ball 0 1 := fun h => by
      obtain ⟨⟨ρ', φ⟩, ⟨hρ', hφ⟩, he⟩ := hsec.le (show e.symm z ∈ _ from ⟨h, mem_image_of_mem _ hz⟩)
      have he' : (ρ' : ℂ) * circlePoint φ = z := e.symm.injOn (hsub (by
        simpa [norm_circlePoint, abs_of_pos hρ'.1] using hρ'.2)) (hsub hz) he
      have hρρ : ρ' = ρ := by
        simpa [z, norm_circlePoint, abs_of_pos hρ'.1, abs_of_pos hρ0] using congrArg norm he'
      subst hρρ
      exact hα.2 (circlePoint_injOn hwid (Ioo_subset_Icc_self hφ) hα.1
        (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hρ0.ne') he') ▸ hφ)
    obtain ⟨ζ, hζ, hζe⟩ := C.closure_disc ▸ hcl
    have hζ1 : ‖ζ‖ = 1 := le_antisymm (mem_closedBall_zero_iff.1 hζ)
      (le_of_not_gt fun h => hnd ⟨ζ, mem_ball_zero_iff.2 h, hζe⟩)
    set q : CayleyDisc.Surface := ⟨ζ, hζ⟩
    have hwq : w q = e.symm z := hζe
    have hq : q ∈ U' ∩ w ⁻¹' O := interior_subset (not_not.1 fun h => hρK ⟨q, h, hwq⟩)
    have heq : e (w q) = (ρ : ℂ) * circlePoint α := by rw [hwq, e.right_inv (hsub hz)]
    refine ⟨q, ⟨hq, fun h => ?_⟩, hζ1, (hval q ρ α hρ0 hα.1 heq).1⟩
    rw [mem_singleton_iff] at h
    rw [h, show w q₀ = H.puncture from hq₀, hctr] at heq
    exact mul_ne_zero (Complex.ofReal_ne_zero.2 hρ0.ne') (Complex.exp_ne_zero _) heq.symm

end FloerTheory.BorderedNice.Cell
