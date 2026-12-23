/-
Upward arcs across a strip which is embedded in a surface are isotopic.
-/
import Canon.Lemmas.FurtherTheorems.QuantumTraceNaturality.StripStraighten
import Canon.Lemmas.FurtherTheorems.SLnInjective.BadArcs.RiseMap
import Canon.Lemmas.QuantumTrace.SLn.Classical.CornerArcValue

/-!
# Upward arcs across an embedded strip

A strip `[0, 1] × ℝ` is embedded in a surface.  Its two edges may lie on one component of the
boundary.  So the thickened strip is mapped to the thickened surface with the heights over the two
edges in disjoint intervals, in one of the two orders.  Then arcs across the strip with the same
order of the heights of their ends are isotopic in the surface, since all arcs are in the strip.

## Main results

* `FurtherTheorems.SLnInjective.isRise_of_isStrip`: the two edges go to different heights.
* `FurtherTheorems.SLnInjective.isotopic_riseWeb_of_isStrip`: arcs across the strip are isotopic.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace FurtherTheorems.SLnInjective

open Skein SLnTriangle RiseArcs QuantumTraceNaturality FurtherTheory.CornerGeneration

variable {B S : Type*} [TopologicalSpace B] [ChartedSpace (EuclideanHalfSpace 2) B]
  [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] {X Y : B → ℝ} {P : ℝ × ℝ → B}
  {e : B → S} {σ : ℝ}

/-- Two points of one edge of the strip lie on one wall. -/
theorem connectedComponentIn_eq_of_isStrip (h : IsStrip ∅ X Y P) {x y : B}
    (hx : x ∈ (𝓡∂ 2).boundary B) (he : X x = X y) :
    connectedComponentIn ((𝓡∂ 2).boundary B) x = connectedComponentIn ((𝓡∂ 2).boundary B) y := by
  have hreg : ∀ t : ℝ, (X x, t) ∈ stripRegion ∅ := fun t => ⟨(h.mem_region x).1, fun _ => by simp⟩
  have hc : ContinuousOn (fun t : ℝ => P (X x, t)) univ :=
    h.contMDiffOn_point.continuousOn.comp (by fun_prop) fun t _ => hreg t
  refine connectedComponentIn_eq ((isPreconnected_univ.image _ hc).subset_connectedComponentIn
    ⟨Y x, mem_univ _, h.point_coord x⟩ ?_ ⟨Y y, mem_univ _, by simp only [he, h.point_coord]⟩)
  rintro _ ⟨t, -, rfl⟩
  rw [h.boundary_iff, h.fst_point _ (hreg t), ← h.boundary_iff]
  exact hx

/-- Points of different edges of the strip lie on different walls. -/
theorem fst_eq_of_connectedComponentIn_eq (h : IsStrip ∅ X Y P) {x y : B}
    (hx : x ∈ (𝓡∂ 2).boundary B) (hy : y ∈ (𝓡∂ 2).boundary B)
    (he : connectedComponentIn ((𝓡∂ 2).boundary B) x =
      connectedComponentIn ((𝓡∂ 2).boundary B) y) : X x = X y :=
  isPreconnected_connectedComponentIn.constant_of_mapsTo (T := ({0, 1} : Set ℝ))
    (toFinite _).isDiscrete h.contMDiff_fst.continuous.continuousOn
    (fun z hz => (h.boundary_iff z).1 (connectedComponentIn_subset _ _ hz))
    (mem_connectedComponentIn hx) (he ▸ mem_connectedComponentIn hy)

/-- **The strip with its two edges at different heights.** -/
theorem isRise_of_isStrip (h : IsStrip ∅ X Y P) (he : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ e)
    (hinj : Injective e) (hb : ∀ z, e z ∈ (𝓡∂ 2).boundary S ↔ z ∈ (𝓡∂ 2).boundary B)
    (hσ : Real.pi ≤ |σ|) : IsRise e fun z => σ * X z where
  isLocalDiffeomorph := he
  injective := hinj
  mem_boundary_iff := hb
  contMDiff := contMDiff_const.mul h.contMDiff_fst
  separated x hx y hy _ hxy := by
    have h2 : X x = X y := by
      by_contra hne
      have h3 : |X x - X y| = 1 := by
        rcases (h.boundary_iff _).1 hx with e1 | e1 <;> rcases (h.boundary_iff _).1 hy with e2 | e2
        exacts [absurd (e1.trans e2.symm) hne, by rw [e1, e2]; norm_num, by rw [e1, e2]; norm_num,
          absurd (e1.trans e2.symm) hne]
      rw [← mul_sub, abs_mul, h3, mul_one] at hxy
      exact hxy.not_ge hσ
    exact ⟨connectedComponentIn_eq_of_isStrip h hx h2, by rw [h2]⟩

/-- An arc of the surface that runs in the strip is an arc of the strip. -/
theorem isArcs_of_comp [IsManifold (𝓡∂ 2) ∞ B] [IsManifold (𝓡∂ 2) ∞ S]
    (he : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ e)
    (hb : ∀ z, e z ∈ (𝓡∂ 2).boundary S ↔ z ∈ (𝓡∂ 2).boundary B) {b : ℝ → B} {c : ℝ → S}
    (hbc : ContinuousOn b (Icc 0 1)) (hc : IsArcs (𝓡∂ 2) fun _ : Fin 1 => c)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, e (b t) = c t) : IsArcs (𝓡∂ 2) fun _ : Fin 1 => b := by
  have hsm : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ b (Icc 0 1) :=
    contMDiffOn_of_comp he.contMDiff (fun z => ((he z).bijective_mfderiv (by simp)).1) hbc
      ((hc.contMDiffOn 0).congr h)
  refine ⟨fun _ => hsm, fun _ t ht h0 => hc.velocity_ne_zero 0 t ht ?_, fun _ t ht t' ht' hbt =>
    hc.injOn 0 ht ht' (by rw [← h t ht, ← h t' ht', hbt]), fun _ t ht => ?_⟩
  · rw [← mfderivWithin_congr (f := c) (f₁ := e ∘ b) h (h t ht),
      mfderiv_comp_mfderivWithin t (he.contMDiff.mdifferentiableAt (by simp))
        ((hsm t ht).mdifferentiableWithinAt (by simp))
        (uniqueDiffOn_Icc_zero_one t ht).uniqueMDiffWithinAt, h0, ContinuousLinearMap.comp_zero]
    rfl
  · rw [← hc.mem_boundary_iff 0 t ht, ← h t ht, hb]

/-- The heights of a single arc only have to be different at ends on one wall. -/
theorem isSeparated_single {c : ℝ → S} {η : ℝ → ℝ} (hη : ContDiffOn ℝ ∞ η (Icc 0 1))
    (hne : connectedComponentIn ((𝓡∂ 2).boundary S) (c 0) =
      connectedComponentIn ((𝓡∂ 2).boundary S) (c 1) → η 0 ≠ η 1) :
    IsSeparated (𝓡∂ 2) (fun _ : Fin 1 => c) (fun _ => η) fun _ _ => False := by
  refine ⟨fun _ => hη, fun j j' hj => absurd (Subsingleton.elim j j') hj, fun _ _ => False.elim,
    fun ⟨i, x⟩ ⟨j, y⟩ hpq hpq' => ?_⟩
  obtain rfl := Subsingleton.elim i j
  cases x <;> cases y
  exacts [absurd rfl hpq, hne hpq', (hne hpq'.symm).symm, absurd rfl hpq]

section Isotopy

variable [IsManifold (𝓡∂ 2) ∞ B] [IsManifold (𝓡∂ 2) ∞ S] {n : ℕ} (h : IsStrip ∅ X Y P)
  (he : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ e) (hinj : Injective e)
  (hb : ∀ z, e z ∈ (𝓡∂ 2).boundary S ↔ z ∈ (𝓡∂ 2).boundary B)
include h he hinj hb

/-- An upward arc of the surface that runs in the strip is isotopic to the image of an arc of the
strip. -/
theorem exists_isotopic_pushWeb (hσ : Real.pi ≤ |σ|) {b : ℝ → B} {c : ℝ → S} {η : ℝ → ℝ}
    (hbc : ContinuousOn b (Icc 0 1)) (hc : IsArcs (𝓡∂ 2) fun _ : Fin 1 => c)
    (hbe : ∀ t ∈ Icc (0 : ℝ) 1, e (b t) = c t) (hx : X (b 0) ≠ X (b 1))
    (hs : IsSeparated (𝓡∂ 2) (fun _ : Fin 1 => c) (fun _ => η) fun _ _ => False)
    (hη : η 0 < η 1 ↔ σ * X (b 0) < σ * X (b 1)) (s : Fin 1 → Bool → Fin n) :
    ∃ V : FramedWeb (𝓡∂ 2) B n,
      V.IsSimpleArc {z | X z = X (b 0)} {z | X z = X (b 1)} (s 0 false) (s 0 true) ∧
      (riseWeb hc hs s).Isotopic ((isRise_of_isStrip h he hinj hb hσ).isPushMap.pushWeb V) := by
  have hbA := isArcs_of_comp he hb hbc hc hbe
  have hσ0 : σ ≠ 0 := fun h0 => by
    rw [h0, abs_zero] at hσ
    exact absurd Real.pi_pos hσ.not_gt
  have hbd : ∀ x : Bool, b (endTime x) ∈ (𝓡∂ 2).boundary B := fun x =>
    (hbA.mem_boundary_iff 0 _ (endTime_mem_Icc x)).2 (by cases x <;> simp [endTime])
  have hs₀ : IsSeparated (𝓡∂ 2) (fun _ : Fin 1 => b) (fun _ _ => 0) fun _ _ => False :=
    isSeparated_single contDiffOn_const fun h1 =>
      absurd (fst_eq_of_connectedComponentIn_eq h (hbd false) (hbd true) h1) hx
  have hne : σ * X (b 0) ≠ σ * X (b 1) := fun h1 => hx (mul_left_cancel₀ hσ0 h1)
  have hs' : IsSeparated (𝓡∂ 2) (fun _ : Fin 1 => c) (fun _ t => Real.arctan 0 + σ * X (b t))
      fun _ _ => False :=
    isSeparated_single (contDiffOn_const.add (contDiffOn_const.mul
      (contMDiffOn_iff_contDiffOn.1 (h.contMDiff_fst.comp_contMDiffOn (hbA.contMDiffOn 0)))))
      fun _ => by simpa using hne
  refine ⟨_, isSimpleArc_riseWeb hbA hs₀ s rfl rfl, ?_⟩
  rw [(isRise_of_isStrip h he hinj hb hσ).pushWeb_riseWeb hbA hc (fun _ => hbe) hs₀ hs']
  refine isotopic_riseWeb hc hs hs' (fun ⟨i, x⟩ ⟨j, y⟩ hpq => ?_) s
  rw [add_lt_add_iff_left]
  obtain rfl := Subsingleton.elim i j
  cases x <;> cases y
  · simp
  · exact hη
  · rcases lt_or_gt_of_ne (hs.end_ne (i, false) (i, true) (by simp) hpq.symm) with h1 | h1
    exacts [iff_of_false (lt_asymm h1) (lt_asymm (hη.1 h1)),
      iff_of_true h1 ((lt_or_gt_of_ne hne).resolve_left fun h2 => lt_asymm h1 (hη.2 h2))]
  · simp

/-- **Arcs across an embedded strip are isotopic** in the surface, if they go in one direction and
the heights of their ends are in the same order. -/
theorem isotopic_riseWeb_of_isStrip {b b' : ℝ → B} {c c' : ℝ → S} {η η' : ℝ → ℝ}
    (hbc : ContinuousOn b (Icc 0 1)) (hbc' : ContinuousOn b' (Icc 0 1))
    (hc : IsArcs (𝓡∂ 2) fun _ : Fin 1 => c) (hc' : IsArcs (𝓡∂ 2) fun _ : Fin 1 => c')
    (hbe : ∀ t ∈ Icc (0 : ℝ) 1, e (b t) = c t) (hbe' : ∀ t ∈ Icc (0 : ℝ) 1, e (b' t) = c' t)
    (h0 : X (b 0) = X (b' 0)) (h1 : X (b 1) = X (b' 1)) (hx : X (b 0) ≠ X (b 1))
    (hs : IsSeparated (𝓡∂ 2) (fun _ : Fin 1 => c) (fun _ => η) fun _ _ => False)
    (hs' : IsSeparated (𝓡∂ 2) (fun _ : Fin 1 => c') (fun _ => η') fun _ _ => False)
    (hη : η 0 < η 1 ↔ η' 0 < η' 1) (s : Fin 1 → Bool → Fin n) :
    (riseWeb hc hs s).Isotopic (riseWeb hc' hs' s) := by
  have hbd : ∀ x : Bool, X (b (endTime x)) = 0 ∨ X (b (endTime x)) = 1 := fun x => by
    rw [← h.boundary_iff, ← hb, hbe _ (endTime_mem_Icc x),
      hc.mem_boundary_iff 0 _ (endTime_mem_Icc x)]
    cases x <;> simp [endTime]
  obtain ⟨σ, hσ, hσ'⟩ : ∃ σ : ℝ, Real.pi ≤ |σ| ∧ (η 0 < η 1 ↔ σ * X (b 0) < σ * X (b 1)) := by
    have hpi := Real.pi_pos
    by_cases hlt : (η 0 < η 1 ↔ X (b 0) < X (b 1))
    · exact ⟨Real.pi, le_abs_self _, by rw [hlt, mul_lt_mul_iff_right₀ hpi]⟩
    · refine ⟨-Real.pi, by rw [abs_neg]; exact le_abs_self _, ?_⟩
      rw [mul_lt_mul_left_of_neg (neg_neg_of_pos hpi)]
      rcases lt_or_gt_of_ne hx with h2 | h2
      · exact iff_of_false (fun h3 => hlt (iff_of_true h3 h2)) (lt_asymm h2)
      · exact iff_of_true (by_contra fun h3 => hlt (iff_of_false h3 (lt_asymm h2))) h2
  obtain ⟨V, hV, hVi⟩ := exists_isotopic_pushWeb h he hinj hb hσ hbc hc hbe hx hs hσ' s
  obtain ⟨V', hV', hVi'⟩ := exists_isotopic_pushWeb h he hinj hb hσ hbc' hc' hbe' (h0 ▸ h1 ▸ hx) hs'
    (h0 ▸ h1 ▸ hη.symm.trans hσ') s
  rw [← h0, ← h1] at hV'
  refine .trans _ _ _ hVi (.trans _ _ _ (IsPushMap.pushWeb_isotopic _ ?_) (.symm _ _ hVi'))
  have e1 := isotopic_of_isSimpleArc (V := V) (V' := V') (s := s 0 false) (t := s 0 true) h
    isClosed_empty convex_univ (disjoint_empty _)
  have e2 := isotopic_of_isSimpleArc_back (V := V) (V' := V') (s := s 0 false) (t := s 0 true) h
    isClosed_empty convex_univ (disjoint_empty _)
  simp only [mem_univ, and_true] at e1 e2
  have hb0 : X (b 0) = 0 ∨ X (b 0) = 1 := hbd false
  have hb1 : X (b 1) = 0 ∨ X (b 1) = 1 := hbd true
  rcases hb0 with a | a <;> rcases hb1 with a' | a' <;> rw [a, a'] at hV hV'
  exacts [absurd (a.trans a'.symm) hx, e1 hV hV', e2 hV hV', absurd (a.trans a'.symm) hx]

end Isotopy

end FurtherTheorems.SLnInjective
