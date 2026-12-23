import Canon.Knot.Basic
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Skein.Homotopy.DenseArc
import Canon.Lemmas.Skein.Homotopy.RelationLoop

/-!
# A knot through an arc

A short embedded arc whose points off the middle lie in a path-connected open set of a
three-manifold is closed up in that set: the loop is made smooth and embedded without leaving
the set and without moving the middle of the arc.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.exists_knot_through_arc`: the knot.
-/

noncomputable section

open Set Function Filter Skein.Homotopy FurtherProofs.DInvariant.Skein.Homotopy

open scoped Manifold ContDiff Topology Real

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]

/-- A short arc which, off its middle, runs in a path-connected open set closes up to a knot
which, off the parameter zero, runs there. -/
theorem exists_knot_through_arc {G : Set M} (hG : IsOpen G) (hGc : IsPathConnected G)
    {c : ℝ → M} {a : ℝ} (ha : 0 < a) (hsm : ∀ t ∈ Ioo (-a) a, ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) ∞ c t)
    (himm : ∀ t ∈ Ioo (-a) a, Injective (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) c t))
    (hinj : InjOn c (Ioo (-a) a)) (hmem : ∀ t ∈ Ioo (-a) a, t ≠ 0 → c t ∈ G) :
    ∃ K : Knot.Link (𝓡 3) M 1,
      (∀ᶠ t in 𝓝 (0 : ℝ), K 0 t = c t) ∧ ∀ t, 0 < |t| → |t| ≤ π → K 0 t ∈ G := by
  obtain ⟨η, hη, hηa, hηπ⟩ : ∃ η, 0 < η ∧ 2 * π * η < a ∧ η < 1 / 4 :=
    ⟨min (a / (4 * π)) (1 / 8), lt_min (div_pos ha (by positivity)) (by norm_num), by
      have h := mul_le_mul_of_nonneg_left (min_le_left (a / (4 * π)) (1 / 8 : ℝ))
        (show 0 ≤ 2 * π by positivity)
      have e : 2 * π * (a / (4 * π)) = a / 2 := by field_simp; ring
      linarith, (min_le_right _ _).trans_lt (by norm_num)⟩
  have hmap : ∀ {s : ℝ}, |s| ≤ η → 2 * π * s ∈ Ioo (-a) a := fun {s} hs => by
    have h : |2 * π * s| ≤ 2 * π * η := by
      rw [abs_mul, abs_of_pos Real.two_pi_pos]
      exact mul_le_mul_of_nonneg_left hs Real.two_pi_pos.le
    exact abs_lt.1 (h.trans_lt hηa)
  have hclamp : ∀ s, |max (-η) (min η s)| ≤ η := fun s => abs_le.2
    ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  let α : C(ℝ, M) := ⟨fun s => c (2 * π * max (-η) (min η s)),
    continuous_iff_continuousAt.2 fun s => ContinuousAt.comp (g := c)
      (hsm _ (hmap (hclamp s))).continuousAt (Continuous.continuousAt (by fun_prop))⟩
  have hα : ∀ s, |s| ≤ η → α s = c (2 * π * s) := fun s hs => by
    show c _ = c _
    rw [min_eq_right (abs_le.1 hs).2, max_eq_right (abs_le.1 hs).1]
  have hαG : ∀ s, |s| ≤ η → s ≠ 0 → α s ∈ G := fun s hs h0 => by
    rw [hα s hs]
    exact hmem _ (hmap hs) (mul_ne_zero Real.two_pi_pos.ne' h0)
  have hjoin := hGc.joinedIn (α η) (hαG η (abs_of_pos hη).le hη.ne') (α (-η))
    (hαG (-η) (by rw [abs_neg, abs_of_pos hη]) (neg_ne_zero.2 hη.ne'))
  obtain ⟨d, k, -, -, hdk, hkα, hkζ, -⟩ :=
    exists_loop_through_arc α hη (by linarith) hjoin.somePath
  have hk : ∀ s, loopCurve d s = k s := hdk
  have hkc : ∀ s, |s| ≤ η → loopCurve d s = c (2 * π * s) := fun s hs => by
    rw [hk, hkα s (abs_le.1 hs), hα s hs]
  -- the part of the loop to be kept in the open set
  set C : Set Circle := (fun s : ℝ => Circle.exp (2 * π * s)) '' Icc (η / 2) (1 - η / 2)
  have hC : IsCompact C := isCompact_Icc.image (by fun_prop)
  have hdC : MapsTo d C G := by
    rintro _ ⟨s, hs, rfl⟩
    show loopCurve d s ∈ G
    rcases le_or_gt s η with h | h
    · have hs' : |s| ≤ η := abs_le.2 ⟨by linarith [hs.1], h⟩
      rw [hk, hkα s (abs_le.1 hs')]
      exact hαG s hs' (by linarith [hs.1])
    rcases le_or_gt s (1 - η) with h' | h'
    · rw [hk]
      obtain ⟨u, hu⟩ := hkζ s ⟨h.le, h'⟩
      exact hu ▸ hjoin.somePath_mem u
    · have hs' : |s - 1| ≤ η := abs_le.2 ⟨by linarith, by linarith [hs.2]⟩
      rw [← sub_add_cancel s 1, loopCurve_add_one, hk, hkα _ (abs_le.1 hs')]
      exact hαG _ hs' (by linarith [hs.2])
  have hcurve : ∀ s ∈ Ioo (-η) η, loopCurve d =ᶠ[𝓝 s] c ∘ fun s => 2 * π * s := fun s hs =>
    eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hs) fun u hu =>
      hkc u (abs_lt.2 hu).le
  have hscale : ∀ s, MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => 2 * π * s) s := fun s =>
    (differentiableAt_id.const_mul (2 * π)).mdifferentiableAt
  have hdscale : ∀ s, HasDerivAt (fun s : ℝ => 2 * π * s) (2 * π) s := fun s => by
    simpa using (hasDerivAt_id s).const_mul (2 * π)
  obtain ⟨κ, hκ, ⟨hκsm, hκper, hκimm, hκinj, -⟩, hκeq, -⟩ :=
    exists_knot_mem_of_isOpen_of_arc (I := 𝓡 3) (by simp) d
      (fun _ => BoundarylessManifold.isInteriorPoint)
      (ContinuousMap.isOpen_setOfPred_mapsTo hC hG) hdC (n := 0) (fun j => Fin.elim0 j)
      (fun j => j.elim0) (a := -η) (a' := -(η / 2)) (b' := η / 2) (b := η) (by linarith)
      (by linarith)
      (fun s hs => ((hsm _ (hmap (abs_lt.2 hs).le)).comp s
        (contDiff_const.mul contDiff_id).contMDiff.contMDiffAt).congr_of_eventuallyEq
          (hcurve s hs))
      (fun s hs => by
        rw [(hcurve s hs).mfderiv_eq, mfderiv_comp s
          ((hsm _ (hmap (abs_lt.2 hs).le)).mdifferentiableAt (by simp)) (hscale s)]
        refine (himm _ (hmap (abs_lt.2 hs).le)).comp fun (u : ℝ) (v : ℝ) huv => ?_
        rw [mfderiv_eq_fderiv, (hdscale s).hasFDerivAt.fderiv] at huv
        have huv' : u • (2 * π) = v • (2 * π) := huv
        exact smul_left_injective ℝ Real.two_pi_pos.ne' huv')
      (fun s hs u hu h => by
        rw [hkc s (abs_lt.2 hs).le, hkc u (abs_lt.2 hu).le] at h
        exact mul_left_cancel₀ Real.two_pi_pos.ne'
          (hinj (hmap (abs_lt.2 hs).le) (hmap (abs_lt.2 hu).le) h))
      (fun j => j.elim0)
  let K : Knot.Link (𝓡 3) M 1 :=
    { toFun := fun _ t => loopCurve κ (t / (2 * π))
      contMDiff' := fun _ => (hκsm 0).comp (contDiff_id.div_const _).contMDiff
      periodic' := fun _ t => by
        show loopCurve κ ((t + 2 * π) / (2 * π)) = _
        rw [add_div, div_self Real.two_pi_pos.ne', loopCurve_add_one]
      mfderiv_ne_zero' := fun _ t h => by
        have hinv : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => t / (2 * π)) t :=
          (differentiableAt_id.div_const _).mdifferentiableAt
        have h1 := mfderiv_comp t ((hκsm 0).mdifferentiableAt (by simp)) hinv
        rw [show mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (loopCurve κ ∘ fun t : ℝ => t / (2 * π)) t = 0 from h] at h1
        have h2 := DFunLike.congr_fun h1 (1 : ℝ)
        rw [mfderiv_eq_fderiv] at h2
        have h3 : fderiv ℝ (fun t : ℝ => t / (2 * π)) t 1 = 1 / (2 * π) := by
          rw [fderiv_apply_one_eq_deriv, deriv_div_const, deriv_id'']
        have h4 : (1 : ℝ) / (2 * π) = 0 := hκimm 0 _ <| by
          rw [← h3]
          exact h2.symm.trans (map_zero (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (loopCurve κ) (t / (2 * π)))).symm
        exact absurd h4 (by positivity)
      injective' := fun i j s t h => by
        obtain ⟨-, n, hn⟩ := hκinj 0 0 _ _ h
        refine ⟨Subsingleton.elim i j, -n, ?_⟩
        field_simp at hn
        push_cast
        linarith }
  refine ⟨K, ?_, fun t ht0 ht => ?_⟩
  · filter_upwards [Ioo_mem_nhds (show -(π * η) < (0 : ℝ) by nlinarith [Real.pi_pos])
      (show (0 : ℝ) < π * η by positivity)] with t ht
    show loopCurve κ (t / (2 * π)) = c t
    have hs : |t / (2 * π)| ≤ η / 2 := by
      rw [abs_div, abs_of_pos Real.two_pi_pos, div_le_iff₀ Real.two_pi_pos]
      rw [show η / 2 * (2 * π) = π * η by ring]
      exact (abs_lt.2 ht).le
    rw [hκeq _ (abs_le.1 hs), hkc _ (by linarith), mul_div_cancel₀ _ Real.two_pi_pos.ne']
  · show loopCurve κ (t / (2 * π)) ∈ G
    set s := t / (2 * π)
    have hs0 : s ≠ 0 := div_ne_zero (abs_pos.1 ht0) Real.two_pi_pos.ne'
    have hs : |s| ≤ 1 / 2 := by
      rw [abs_div, abs_of_pos Real.two_pi_pos, div_le_iff₀ Real.two_pi_pos]
      linarith
    by_cases hmid : |s| ≤ η / 2
    · rw [hκeq s (abs_le.1 hmid), hkc s (by linarith)]
      exact hmem _ (hmap (by linarith)) (mul_ne_zero Real.two_pi_pos.ne' hs0)
    rw [not_le, lt_abs] at hmid
    rcases hmid with h | h
    · exact hκ ⟨s, ⟨h.le, by linarith [(abs_le.1 hs).2]⟩, rfl⟩
    · rw [← loopCurve_add_one]
      exact hκ ⟨s + 1, ⟨by linarith [(abs_le.1 hs).1], by linarith⟩, rfl⟩

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite
