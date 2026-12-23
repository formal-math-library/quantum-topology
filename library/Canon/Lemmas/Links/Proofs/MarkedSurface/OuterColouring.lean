/-
The two versions of the checkerboard colouring with a white outer region agree for plane diagrams.
-/
import Canon.Lemmas.Diagram.PlaneCrossings
import Canon.Lemmas.MarkedSurface.WindingParity
import Canon.Lemmas.StatementNotions.StateSurfaceGuts.PlaneBox
import Canon.Published.LinkDiagram.OuterColouring

/-!
# Checkerboard colourings with a white outer region

`MarkedSurface.IsOuterColouring` colours the complement of any subset `K` of the complex plane by
`0` and `1`, and `Published.LinkDiagram.IsOuterColouring` paints the regions of a plane diagram
black and white.  If `K` is the union of the curves of a plane diagram, both say the same; the
black points are the points off the curves with the colour `1`.

## Main results

* `Published.Links.OuterColouring.isOuterColouring`: the colourings with values in `ZMod 2`.
* `Published.Links.OuterColouring.isOuterColouring_indicator`: the sets of black points.
* `Published.Links.OuterColouring.exists_sides`: the two sides of a diagram at a simple point.
-/

noncomputable section

open Diagram Filter Set Topology
open scoped ContDiff

namespace Published.Links.OuterColouring

variable {n : ℕ} (D : PlaneDiagram n)

/-- Near a point that is no crossing the complement of a diagram consists of two connected pieces,
one on each side of the curve. -/
theorem exists_sides {i : Fin n} {t : ℝ} (h : D i t ∉ D.crossings) :
    ∃ S T : Set (EuclideanSpace ℝ (Fin 2)), IsPreconnected S ∧ IsPreconnected T ∧
      S ⊆ (⋃ j, range (D j))ᶜ ∧ T ⊆ (⋃ j, range (D j))ᶜ ∧
      S ∪ T ∪ (⋃ j, range (D j)) ∈ 𝓝 (D i t) ∧
      ∀ᶠ s in 𝓝[>] (0 : ℝ), D i t + s • !₂[-deriv (D i) t 1, deriv (D i) t 0] ∈ S ∧
        D i t - s • !₂[-deriv (D i) t 1, deriv (D i) t 0] ∈ T := by
  set d := deriv (D i) t
  set ν : EuclideanSpace ℝ (Fin 2) := !₂[-d 1, d 0]
  set Φ : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := fun w => D i (t + w.1) + w.2 • ν
  have hΦ : ContDiff ℝ ∞ Φ :=
    ((D.contDiff i).comp (contDiff_const.add contDiff_fst)).add (contDiff_snd.smul contDiff_const)
  have hΦ0 : Φ 0 = D i t := by simp [Φ]
  let L : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight d + (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight ν
  have hL : Function.Injective L := by
    refine (injective_iff_map_eq_zero L).2 fun w hw => ?_
    have h0 : w.1 * d 0 - w.2 * d 1 = 0 := by simpa [L, ν, sub_eq_add_neg] using congrArg (· 0) hw
    have h1 : w.1 * d 1 + w.2 * d 0 = 0 := by simpa [L, ν] using congrArg (· 1) hw
    have h2 : d 0 ^ 2 + d 1 ^ 2 ≠ 0 := fun h => D.deriv_ne_zero i t (by
      obtain ⟨h3, h4⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 h
      ext j
      fin_cases j <;> [exact pow_eq_zero_iff two_ne_zero |>.1 h3;
        exact pow_eq_zero_iff two_ne_zero |>.1 h4])
    refine Prod.ext ((mul_eq_zero.1 ?_).resolve_right h2) ((mul_eq_zero.1 ?_).resolve_right h2)
    · linear_combination d 0 * h0 + d 1 * h1
    · linear_combination d 0 * h1 - d 1 * h0
  let A : (ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (LinearEquiv.ofInjectiveOfFinrankEq L.toLinearMap hL (by simp)).toContinuousLinearEquiv
  have hAL : (A : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)) = L := ContinuousLinearMap.ext fun w => rfl
  have hA : HasStrictFDerivAt Φ (A : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)) 0 := by
    refine hΦ.contDiffAt.hasStrictFDerivAt' ?_ (by simp)
    have hD : HasDerivAt (D i) d (t + (0 : ℝ × ℝ).1) := by
      simpa [d] using ((D.contDiff i).differentiable (by simp) t).hasDerivAt
    exact ((hD.hasFDerivAt.comp (0 : ℝ × ℝ) (hasFDerivAt_fst.const_add t)).add
      (hasFDerivAt_snd.smul_const ν)).congr_fderiv (by rw [hAL]; ext <;> simp [L])
  set e := hA.toOpenPartialHomeomorph Φ
  have he : ∀ᶠ w in 𝓝 (0 : ℝ × ℝ), w ∈ e.source :=
    e.open_source.mem_nhds hA.mem_toOpenPartialHomeomorph_source
  -- in the coordinates the diagram is the first axis
  have hax : ∀ᶠ w in 𝓝 (0 : ℝ × ℝ), Φ w ∈ (⋃ j, range (D j)) ↔ w.2 = 0 := by
    have hpar := StatementNotions.StateSurfaceGuts.eventually_param D (y := D i t)
      (P := fun j u => j = i ∧ ∃ k : ℤ, (u + k * (2 * Real.pi) - t, (0 : ℝ)) ∈ e.source) ?_ ?_
    · filter_upwards [he, hΦ.continuous.continuousAt.eventually (hΦ0.symm ▸ hpar)] with w hw hw'
      refine ⟨fun hK => ?_, fun h0 => mem_iUnion.2 ⟨i, t + w.1, by simp [Φ, h0]⟩⟩
      obtain ⟨j, u, hu⟩ := mem_iUnion.1 hK
      obtain ⟨rfl, k, hk⟩ := hw' j u hu
      refine congrArg Prod.snd (e.injOn hw hk ?_)
      change Φ w = Φ _
      simp only [← hu, Φ, zero_smul, add_zero, add_sub_cancel]
      exact ((D.periodic j).int_mul k u).symm
    · rintro j k u ⟨rfl, m, hm⟩
      refine ⟨rfl, k + m, ?_⟩
      push_cast
      rwa [add_mul, ← add_assoc]
    · intro j u hu
      obtain ⟨rfl, k, hk⟩ : SameParam j i u t := by
        by_contra hne
        exact h ⟨j, i, u, t, hu, rfl, hne⟩
      have h0 : Tendsto (fun v : ℝ => (v + ((-k : ℤ) : ℝ) * (2 * Real.pi) - t, (0 : ℝ))) (𝓝 u)
          (𝓝 0) :=
        Continuous.tendsto' (by fun_prop) _ _ (Prod.ext (by push_cast; simp; linarith) rfl)
      filter_upwards [h0.eventually he] with v hv using ⟨rfl, -k, hv⟩
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hax
  have hc : ∀ {s}, ContinuousOn Φ s := hΦ.continuous.continuousOn
  refine ⟨Φ '' (Metric.ball 0 r ∩ {w | 0 < w.2}), Φ '' (Metric.ball 0 r ∩ {w | w.2 < 0}),
    (((convex_ball _ _).inter (convex_halfSpace_gt (f := Prod.snd)
      (LinearMap.snd ℝ ℝ ℝ).isLinear 0)).isPreconnected.image _ hc),
    (((convex_ball _ _).inter (convex_halfSpace_lt (f := Prod.snd)
      (LinearMap.snd ℝ ℝ ℝ).isLinear 0)).isPreconnected.image _ hc), ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨w, ⟨hw, hw0⟩, rfl⟩ hK
    exact hw0.ne' ((hball w hw).1 hK)
  · rintro _ ⟨w, ⟨hw, hw0⟩, rfl⟩ hK
    exact hw0.ne ((hball w hw).1 hK)
  · rw [← hΦ0, ← hA.map_nhds_eq_of_equiv, mem_map]
    filter_upwards [Metric.ball_mem_nhds 0 hr] with w hw
    rcases lt_trichotomy w.2 0 with h0 | h0 | h0
    · exact .inl (.inr ⟨w, ⟨hw, h0⟩, rfl⟩)
    · exact .inr ((hball w hw).2 h0)
    · exact .inl (.inl ⟨w, ⟨hw, h0⟩, rfl⟩)
  · filter_upwards [Ioo_mem_nhdsGT hr] with s hs
    have hmem : ∀ {v : ℝ}, |v| = s → ((0 : ℝ), v) ∈ Metric.ball (0 : ℝ × ℝ) r := fun hv => by
      simpa [Prod.norm_def, hv, hs.1.le] using hs.2
    exact ⟨⟨(0, s), ⟨hmem (abs_of_pos hs.1), hs.1⟩, by simp [Φ]⟩,
      ⟨(0, -s), ⟨hmem (by rw [abs_neg, abs_of_pos hs.1]), neg_lt_zero.2 hs.1⟩,
        by simp [Φ, sub_eq_add_neg]⟩⟩

/-- Near every parameter there are parameters of points that are no crossings. -/
theorem frequently_notMem_crossings (i : Fin n) (t : ℝ) :
    ∃ᶠ u in 𝓝 t, D i u ∉ D.crossings := by
  have hd := ((D.contDiff i).differentiable (by simp) t).hasDerivAt
  have h : ∀ᶠ u in 𝓝[≠] t, ∀ p ∈ D.crossings, D i u ≠ p :=
    (eventually_all_finite D.finite_crossings).2 fun p _ => hd.eventually_ne (D.deriv_ne_zero i t)
  exact (h.frequently.filter_mono nhdsWithin_le_nhds).mono fun u hu hc => hu _ hc rfl

/-- The union of the curves of a diagram is compact. -/
theorem isCompact_iUnion_range : IsCompact (⋃ i, range (D i)) := by
  refine isCompact_iUnion fun i => ?_
  rw [← (D.periodic i).image_Icc Real.two_pi_pos 0]
  exact isCompact_Icc.image (D.contDiff i).continuous

/-- `MarkedSurface.IsOuterColouring` and `Published.LinkDiagram.IsOuterColouring` are the same
notion for the complement of a plane diagram `D`: a function `χ` with values in `ZMod 2` is an outer
colouring of the complement of the curves, seen in the complex plane, if and only if the points off
the curves with the value `1` are the black points of an outer colouring of `D`. -/
theorem isOuterColouring (χ : ℂ → ZMod 2) :
    MarkedSurface.IsOuterColouring
        (Complex.orthonormalBasisOneI.repr ⁻¹' ⋃ i, range (D i)) χ ↔
      LinkDiagram.IsOuterColouring D
        {p | p ∉ (⋃ i, range (D i)) ∧ χ (Complex.orthonormalBasisOneI.repr.symm p) = 1} := by
  set κ := Complex.orthonormalBasisOneI.repr
  set K := ⋃ i, range (D i)
  set B := {p | p ∉ K ∧ χ (κ.symm p) = 1}
  have hK : IsCompact K := isCompact_iUnion_range D
  have hB : ∀ {p}, p ∈ Kᶜ → (p ∈ B ↔ χ (κ.symm p) = 1) := fun hp => and_iff_right hp
  have hpre : ∀ {p}, κ.symm p ∈ κ ⁻¹' K ↔ p ∈ K := fun {p} => by
    rw [mem_preimage, κ.apply_symm_apply]
  have hDK : ∀ i t, D i t ∈ K := fun i t => mem_iUnion.2 ⟨i, t, rfl⟩
  have hval : ∀ {a b : ZMod 2}, (a = 1 ↔ b = 1) ↔ a = b := by decide
  have hne : ∀ {a b : ZMod 2}, (a = 1 ↔ b ≠ 1) ↔ a ≠ b := by decide
  have hzero : ∀ {a : ZMod 2}, a ≠ 1 ↔ a = 0 := by decide
  constructor
  · rintro ⟨hχ, h0⟩
    have hconst : ∀ {S : Set (EuclideanSpace ℝ (Fin 2))}, IsPreconnected S → S ⊆ Kᶜ →
        ∀ p ∈ S, ∀ q ∈ S, χ (κ.symm p) = χ (κ.symm q) := fun {S} hS hSK p hp q hq =>
      hχ.eq_of_isPreconnected (P := κ.symm '' S) (hS.image _ κ.symm.continuous.continuousOn)
        (subset_univ _) (by rintro _ ⟨x, hx, rfl⟩; exact hpre.not.2 (hSK hx)) ⟨p, hp, rfl⟩
          ⟨q, hq, rfl⟩
    refine ⟨fun i t h => h.1 (hDK i t), fun p q hq => ?_, fun i t h => ?_, ?_⟩
    · have hp : p ∈ Kᶜ := by
        by_contra hp
        rw [connectedComponentIn_eq_empty hp] at hq
        exact hq
      have hC := connectedComponentIn_subset Kᶜ p
      rw [hB (hC hq), hB hp, hconst isPreconnected_connectedComponentIn hC q hq p
        (mem_connectedComponentIn hp)]
    · obtain ⟨S, T, hS, hT, hSK, hTK, hST, hs⟩ := exists_sides D h
      obtain ⟨w, hw, w', hw', hwK, hwK', hww'⟩ := hχ.2 (κ.symm (D i t)) (mem_univ _)
        (hpre.2 (hDK i t)) (κ ⁻¹' (S ∪ T ∪ K))
        (κ.continuous.continuousAt.preimage_mem_nhds (by simpa using hST))
      have hd : ∀ p ∈ S, ∀ q ∈ T, χ (κ.symm p) ≠ χ (κ.symm q) := fun p hp q hq he => by
        have : ∀ x ∈ κ ⁻¹' (S ∪ T ∪ K), x ∉ κ ⁻¹' K → χ x = χ (κ.symm p) := by
          rintro x ((hx | hx) | hx) hxK
          · simpa using hconst hS hSK _ hx _ hp
          · simpa [he] using hconst hT hTK _ hx _ hq
          · exact absurd hx hxK
        exact hww' ((this w hw hwK).trans (this w' hw' hwK').symm)
      filter_upwards [hs] with s hs
      rw [hB (hSK hs.1), hB (hTK hs.2)]
      exact hne.2 (hd _ hs.1 _ hs.2)
    · rw [← Metric.cobounded_eq_cocompact] at h0
      refine (κ.lipschitz.isBounded_image (s := {z | χ z = 0}ᶜ)
        (Bornology.isBounded_compl_iff.2 h0)).subset fun p hp => ⟨κ.symm p, ?_, by simp⟩
      exact fun h0 => zero_ne_one (h0.symm.trans hp.2)
  · intro h
    refine ⟨⟨fun z _ hz => ?_, fun a _ ha V hV => ?_⟩, ?_⟩
    · have hC := connectedComponentIn_subset Kᶜ (κ z)
      have hn : ∀ᶠ w in 𝓝 z, κ w ∈ connectedComponentIn Kᶜ (κ z) :=
        κ.continuous.continuousAt.eventually_mem
          (hK.isClosed.isOpen_compl.connectedComponentIn.mem_nhds (mem_connectedComponentIn hz))
      filter_upwards [hn] with w hw
      have := h.region _ _ hw
      rwa [hB (hC hw), hB hz, hval, κ.symm_apply_apply, κ.symm_apply_apply] at this
    · obtain ⟨i, t, hit⟩ := mem_iUnion.1 ha
      have hV' : ∀ᶠ u in 𝓝 t, V ∈ 𝓝 (κ.symm (D i u)) :=
        (κ.symm.continuous.comp (D.contDiff i).continuous).continuousAt.eventually
          (eventually_mem_nhds_iff.2 (by simpa [hit] using hV))
      obtain ⟨u, hu, huV⟩ := ((frequently_notMem_crossings D i t).and_eventually hV').exists
      obtain ⟨S, T, -, -, hSK, hTK, -, hs⟩ := exists_sides D hu
      set ν : EuclideanSpace ℝ (Fin 2) := !₂[-deriv (D i) u 1, deriv (D i) u 0]
      have hlim : ∀ f : ℝ → EuclideanSpace ℝ (Fin 2), Continuous f → f 0 = D i u →
          ∀ᶠ s in 𝓝[>] (0 : ℝ), κ.symm (f s) ∈ V := fun f hf h0 =>
        nhdsWithin_le_nhds ((κ.symm.continuous.comp hf).tendsto' 0 _ (congrArg κ.symm h0) huV)
      have h1 := hlim (fun s => D i u + s • ν) (by fun_prop) (by simp)
      have h2 := hlim (fun s => D i u - s • ν) (by fun_prop) (by simp)
      obtain ⟨s, ⟨hs, hside⟩, h1, h2⟩ := ((hs.and (h.sides i u hu)).and (h1.and h2)).exists
      rw [hB (hSK hs.1), hB (hTK hs.2), hne] at hside
      exact ⟨_, h1, _, h2, hpre.not.2 (hSK hs.1), hpre.not.2 (hTK hs.2), hside⟩
    · rw [← Metric.cobounded_eq_cocompact]
      filter_upwards [Bornology.isBounded_def.1
        (κ.antilipschitz.isBounded_preimage (hK.isBounded.union h.outer))] with z hz
      refine hzero.1 fun h1 => hz (or_iff_not_imp_left.2 fun hzK => ⟨hzK, ?_⟩)
      rwa [κ.symm_apply_apply]

/-- The same statement for a set of black points: `Published.LinkDiagram.IsOuterColouring` holds for
`black` if and only if `black` misses the curves and its indicator function satisfies
`MarkedSurface.IsOuterColouring` for the complement of the curves. -/
theorem isOuterColouring_indicator (black : Set (EuclideanSpace ℝ (Fin 2))) :
    LinkDiagram.IsOuterColouring D black ↔ (∀ i t, D i t ∉ black) ∧
      MarkedSurface.IsOuterColouring (Complex.orthonormalBasisOneI.repr ⁻¹' ⋃ i, range (D i))
        ((Complex.orthonormalBasisOneI.repr ⁻¹' black).indicator 1) := by
  rw [isOuterColouring]
  have h : (∀ i t, D i t ∉ black) → {p | p ∉ (⋃ i, range (D i)) ∧
      (Complex.orthonormalBasisOneI.repr ⁻¹' black).indicator (1 : ℂ → ZMod 2)
        (Complex.orthonormalBasisOneI.repr.symm p) = 1} = black := fun h => by
    classical
    ext p
    rw [mem_ofPred_eq, indicator_apply, mem_preimage, LinearIsometryEquiv.apply_symm_apply]
    refine ⟨fun hp => by_contra fun hb => zero_ne_one ((if_neg hb).symm.trans hp.2), fun hb =>
      ⟨fun hp => ?_, if_pos hb⟩⟩
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hp
    exact h i t hb
  exact ⟨fun hD => ⟨hD.disjoint, (h hD.disjoint).symm ▸ hD⟩, fun hD => h hD.1 ▸ hD.2⟩

end Published.Links.OuterColouring
