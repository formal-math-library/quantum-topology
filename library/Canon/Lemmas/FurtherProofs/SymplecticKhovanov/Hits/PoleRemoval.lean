/-
The removal of a pole of a holomorphic disc near the exceptional set of a blow-down.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Hits.Convergence
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Hits.PoleDisc
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Hits.Quotients

/-!
# Removal of a pole

A holomorphic disc with one pole near the exceptional set of a blow-down comes from a disc without
pole that crosses this set: the value at the pole is subtracted from the second coordinate of the
blow-down, with a cut-off.

## Main definitions

* `SeidelSmith.BlowDown.removal`: the coordinates of the new disc.

## Main results

* `SeidelSmith.TendstoOff.tendsto_of_change`: convergence of discs that are changed near a point.
* `SeidelSmith.BlowDown.IsChart.exists_removal`: the disc without pole.
-/

open scoped Manifold ContDiff Topology unitInterval
open Set Filter Metric HeegaardFloer FloerAnalysis SymplecticKhovanov

noncomputable section

namespace SeidelSmith

variable {X : Type*} [TopologicalSpace X] {u : ℕ → C(closedBall (0 : ℂ) 1, X)}
  {v : C(closedBall (0 : ℂ) 1, X)}

/-- The points at a distance at least `r` from a point of the strip form a closed part of the
disc, together with the two ends. -/
theorem exists_isClosed_outside (t : ℝ × I) {r : ℝ} (hr : 0 < r) :
    ∃ C : Set (closedBall (0 : ℂ) 1), IsClosed C ∧ StripPath.stripPoint t ∉ C ∧
      (∀ z ∈ C, z = StripPath.bottomPoint ∨ z = StripPath.topPoint ∨ ∃ p : ℝ × I,
        r ≤ StripRep.distFrom ((t.2 : ℝ), t.1) ((p.2 : ℝ), p.1) ∧ StripPath.stripPoint p = z) ∧
      ∀ z ∉ C, ∃ p : ℝ × I, StripRep.distFrom ((t.2 : ℝ), t.1) ((p.2 : ℝ), p.1) ≤ r ∧
        StripPath.stripPoint p = z := by
  set d : ℝ × I → ℝ := fun p => StripRep.distFrom ((t.2 : ℝ), t.1) ((p.2 : ℝ), p.1) with hd
  have hdc : Continuous d := (continuous_distFrom _).comp (by fun_prop)
  set T := |t.1| + r with hT
  have hfar : ∀ p : ℝ × I, T ≤ |p.1| → r ≤ d p := fun p hp => by
    have h1 := abs_sub_le_distFrom ((t.2 : ℝ), t.1) ((p.2 : ℝ), p.1)
    have h2 := abs_sub_abs_le_abs_sub p.1 t.1
    linarith
  have ht0 : d t = 0 := by simp [hd, StripRep.distFrom]
  refine ⟨insert StripPath.bottomPoint (StripPath.stripPoint '' (Iic (-T) ×ˢ univ)) ∪
    (insert StripPath.topPoint (StripPath.stripPoint '' (Ici T ×ˢ univ)) ∪
      StripPath.stripPoint '' ((Icc (-T) T ×ˢ univ) ∩ {p | r ≤ d p})),
    (StripPath.isClosed_below _).union ((StripPath.isClosed_above _).union
      (((isCompact_Icc.prod isCompact_univ).inter_right (isClosed_le continuous_const
        hdc)).image StripPath.stripPoint.continuous).isClosed), ?_, ?_, fun z hz => ?_⟩
  · rintro ((h | ⟨p, hp, h⟩) | (h | ⟨p, hp, h⟩) | ⟨p, hp, h⟩)
    · exact StripPath.stripPoint_ne_bottomPoint t h
    · obtain rfl := StripPath.stripPoint_injective h
      have h1 := hfar p ((le_neg_of_le_neg hp.1).trans (neg_le_abs _))
      linarith
    · exact StripPath.stripPoint_ne_topPoint t h
    · obtain rfl := StripPath.stripPoint_injective h
      have h1 := hfar p (hp.1.trans (le_abs_self _))
      linarith
    · obtain rfl := StripPath.stripPoint_injective h
      have h1 : r ≤ d p := hp.2
      linarith
  · rintro z ((rfl | ⟨p, hp, rfl⟩) | (rfl | ⟨p, hp, rfl⟩) | ⟨p, hp, rfl⟩)
    · exact .inl rfl
    · exact .inr (.inr ⟨p, hfar p ((le_neg_of_le_neg hp.1).trans (neg_le_abs _)), rfl⟩)
    · exact .inr (.inl rfl)
    · exact .inr (.inr ⟨p, hfar p (hp.1.trans (le_abs_self _)), rfl⟩)
    · exact .inr (.inr ⟨p, hp.2, rfl⟩)
  · rcases StripPath.eq_or_mem_range z with rfl | rfl | ⟨p, rfl⟩
    · exact absurd (.inl (mem_insert _ _)) hz
    · exact absurd (.inr (.inl (mem_insert _ _))) hz
    · refine ⟨p, ?_, rfl⟩
      by_contra hp
      have hp' : r ≤ d p := (not_le.1 hp).le
      refine hz ?_
      rcases le_total p.1 (-T) with h1 | h1
      · exact .inl (.inr ⟨p, ⟨h1, mem_univ _⟩, rfl⟩)
      rcases le_total T p.1 with h2 | h2
      · exact .inr (.inl (.inr ⟨p, ⟨h2, mem_univ _⟩, rfl⟩))
      · exact .inr (.inr ⟨p, ⟨⟨⟨h1, h2⟩, mem_univ _⟩, hp'⟩, rfl⟩)

/-- Discs that are changed near a point map a compact set to an open set if, off the point, the old
discs do so, and near the point the new ones. -/
theorem eventually_mapsTo_of_change {t : ℝ × I} {w : ℕ → C(closedBall (0 : ℂ) 1, X)} {r : ℝ}
    (hr : 0 < r) (hout : ∀ᶠ n in atTop, w n StripPath.bottomPoint = u n StripPath.bottomPoint ∧
      w n StripPath.topPoint = u n StripPath.topPoint ∧ ∀ q ∈ strip,
        r ≤ StripRep.distFrom ((t.2 : ℝ), t.1) q → stripForm (w n) q = stripForm (u n) q)
    {K : Set (closedBall (0 : ℂ) 1)} (hK : IsCompact K) {U : Set X}
    (h : ∀ L ⊆ K, IsCompact L → StripPath.stripPoint t ∉ L → ∀ᶠ n in atTop, MapsTo (u n) L U)
    (hin : ∀ S : Set (ℝ × I), IsCompact S → (∀ p ∈ S, StripPath.stripPoint p ∈ K ∧
      StripRep.distFrom ((t.2 : ℝ), t.1) ((p.2 : ℝ), p.1) ≤ r) →
        ∀ᶠ n in atTop, ∀ p ∈ S, w n (StripPath.stripPoint p) ∈ U) :
    ∀ᶠ n in atTop, MapsTo (w n) K U := by
  obtain ⟨C, hC, htC, hCe, hCc⟩ := exists_isClosed_outside t hr
  set S : Set (ℝ × I) := {p | StripRep.distFrom ((t.2 : ℝ), t.1) ((p.2 : ℝ), p.1) ≤ r} ∩
    StripPath.stripPoint ⁻¹' K with hS
  have hval : ∀ (w : C(closedBall (0 : ℂ) 1, X)) (p : ℝ × I),
      w (StripPath.stripPoint p) = stripForm w ((p.2 : ℝ), p.1) := fun w p =>
    StripPath.stripArc_eq_stripForm w _ _
  have hSc : IsCompact S := by
    refine (isCompact_Icc.prod isCompact_univ).of_isClosed_subset (s := Icc (t.1 - r) (t.1 + r) ×ˢ
      (univ : Set I)) ((isClosed_le ((continuous_distFrom _).comp (by fun_prop))
        continuous_const).inter (hK.isClosed.preimage StripPath.stripPoint.continuous))
          fun p hp => ?_
    have h1 := abs_le.1 ((abs_sub_le_distFrom ((t.2 : ℝ), t.1) ((p.2 : ℝ), p.1)).trans hp.1)
    exact ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, mem_univ _⟩
  filter_upwards [hout, h _ inter_subset_left (hK.inter_right hC) fun hb => htC hb.2,
    hin S hSc fun p hp => ⟨hp.2, hp.1⟩] with n hn h2 h3 z hz
  by_cases hzC : z ∈ C
  · have h4 := h2 ⟨hz, hzC⟩
    rcases hCe z hzC with rfl | rfl | ⟨p, hp, rfl⟩
    · rwa [hn.1]
    · rwa [hn.2.1]
    · rwa [hval, hn.2.2 _ ⟨p.2.2, mem_univ _⟩ hp, ← hval]
  · obtain ⟨p, hp, rfl⟩ := hCc z hzC
    exact h3 p ⟨hp, hz⟩

/-- **Convergence of changed discs.**  Discs that converge off a point converge when they are
changed near this point to discs that converge there. -/
theorem TendstoOff.tendsto_of_change {t : ℝ × I} (h : TendstoOff u v (StripPath.stripPoint t))
    {w : ℕ → C(closedBall (0 : ℂ) 1, X)} {r : ℝ} (hr : 0 < r)
    (hout : ∀ᶠ n in atTop, w n StripPath.bottomPoint = u n StripPath.bottomPoint ∧
      w n StripPath.topPoint = u n StripPath.topPoint ∧ ∀ q ∈ strip,
        r ≤ StripRep.distFrom ((t.2 : ℝ), t.1) q → stripForm (w n) q = stripForm (u n) q)
    (hin : ∀ S ⊆ strip, IsCompact S → (∀ q ∈ S, StripRep.distFrom ((t.2 : ℝ), t.1) q ≤ r) →
      ∀ U : Set X, IsOpen U → (∀ q ∈ S, stripForm v q ∈ U) →
        ∀ᶠ n in atTop, ∀ q ∈ S, stripForm (w n) q ∈ U) : Tendsto w atTop (𝓝 v) := by
  have hval : ∀ (w : C(closedBall (0 : ℂ) 1, X)) (p : ℝ × I),
      w (StripPath.stripPoint p) = stripForm w ((p.2 : ℝ), p.1) := fun w p =>
    StripPath.stripArc_eq_stripForm w _ _
  refine ContinuousMap.tendsto_nhds_compactOpen.2 fun K hK U hU hKU =>
    eventually_mapsTo_of_change hr hout hK (fun L hL hLc hb =>
      h.eventually_mapsTo hLc hb hU (hKU.mono_left hL)) fun S hS hSK => ?_
  refine (hin ((fun p : ℝ × I => ((p.2 : ℝ), p.1)) '' S)
    (by rintro _ ⟨p, -, rfl⟩; exact ⟨p.2.2, mem_univ _⟩) (hS.image (by fun_prop))
    (by rintro _ ⟨p, hp, rfl⟩; exact (hSK p hp).2) U hU (by
      rintro _ ⟨p, hp, rfl⟩
      rw [← hval]
      exact hKU (hSK p hp).1)).mono fun n hn p hp => ?_
  rw [hval]
  exact hn _ ⟨p, hp, rfl⟩

/-- Discs that converge do so off a point when they are changed near this point to discs that
converge off the point. -/
theorem tendstoOff_of_change {t : ℝ × I} (h : Tendsto u atTop (𝓝 v))
    {w : ℕ → C(closedBall (0 : ℂ) 1, X)} {r : ℝ} (hr : 0 < r)
    (hout : ∀ᶠ n in atTop, w n StripPath.bottomPoint = u n StripPath.bottomPoint ∧
      w n StripPath.topPoint = u n StripPath.topPoint ∧ ∀ q ∈ strip,
        r ≤ StripRep.distFrom ((t.2 : ℝ), t.1) q → stripForm (w n) q = stripForm (u n) q)
    (hin : ∀ S ⊆ strip, IsCompact S → (∀ q ∈ S, q ≠ ((t.2 : ℝ), t.1) ∧
      StripRep.distFrom ((t.2 : ℝ), t.1) q ≤ r) → ∀ U : Set X, IsOpen U →
        (∀ q ∈ S, stripForm v q ∈ U) → ∀ᶠ n in atTop, ∀ q ∈ S, stripForm (w n) q ∈ U) :
    TendstoOff w v (StripPath.stripPoint t) := by
  have hval : ∀ (w : C(closedBall (0 : ℂ) 1, X)) (p : ℝ × I),
      w (StripPath.stripPoint p) = stripForm w ((p.2 : ℝ), p.1) := fun w p =>
    StripPath.stripArc_eq_stripForm w _ _
  refine fun K₀ hK₀ hb => ContinuousMap.tendsto_nhds_compactOpen.2 fun K hK U hU hKU => ?_
  have hK' := hK.image continuous_subtype_val
  have hKU' : MapsTo v (Subtype.val '' K) U := by
    rintro _ ⟨z, hz, rfl⟩
    exact hKU hz
  refine (eventually_mapsTo_of_change hr hout hK' (fun L hL hLc _ =>
    h.eventually (ContinuousMap.eventually_mapsTo hLc hU (hKU'.mono_left hL)))
      fun S hS hSK => ?_).mono fun n hn z hz => hn ⟨z, hz, rfl⟩
  refine (hin ((fun p : ℝ × I => ((p.2 : ℝ), p.1)) '' S)
    (by rintro _ ⟨p, -, rfl⟩; exact ⟨p.2.2, mem_univ _⟩) (hS.image (by fun_prop)) (by
      rintro _ ⟨p, hp, rfl⟩
      refine ⟨fun h1 => hb ?_, (hSK p hp).2⟩
      obtain ⟨z, hz, hzp⟩ := (hSK p hp).1
      obtain rfl : p = t := Prod.ext (congrArg Prod.snd h1) (Subtype.ext (congrArg Prod.fst h1))
      exact hzp ▸ z.2) U hU (by
      rintro _ ⟨p, hp, rfl⟩
      rw [← hval]
      exact hKU' (hSK p hp).1)).mono fun n hn p hp => ?_
  rw [hval]
  exact hn _ ⟨p, hp, rfl⟩

namespace BlowDown

variable {d : ℕ} [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {O : Set X} {f : X → ℂ} {e : X}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] (B : BlowDown J O f e F)

/-- Along a holomorphic disc the coordinates of the blow-down are holomorphic. -/
theorem differentiableAt_planeForm (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J)
    {u : C(closedBall (0 : ℂ) 1, X)} (hu : IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) J u) {z : ℂ}
    (hz : z.re ∈ Ioo (0 : ℝ) 1) (ht : z.re ∈ B.times)
    (hs : stripForm u (Complex.equivRealProdCLM z) ∈ B.source) :
    DifferentiableAt ℂ (planeForm B.toFun (stripForm u)) z := by
  set q := Complex.equivRealProdCLM z with hq
  have hqo : q ∈ openStrip := ⟨hz, mem_univ _⟩
  obtain ⟨h1, h2⟩ := B.toFun_equation ((StripDisc.contMDiffOn_stripForm hu.1).contMDiffAt
    (isOpen_openStrip.mem_nhds hqo) |>.mdifferentiableAt (by simp)) ht hs
  rw [GLUB.flat_equation_of_isHolomorphicDisk hJ.1 hu hz, map_zero] at h2
  have h3 : HasFDerivAt (planeForm B.toFun (stripForm u))
      ((fderiv ℝ (fun q => B.toFun (stripForm u q)) q).comp
        (Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ)) z :=
    h1.hasFDerivAt.comp z Complex.equivRealProdCLM.hasFDerivAt
  refine differentiableAt_complex_iff_differentiableAt_real.2 ⟨h3.differentiableAt, ?_⟩
  rw [h3.fderiv]
  have h4 := eq_neg_of_add_eq_zero_left h2
  simp [h4, smul_smul]

/-- The coordinates with the slope of the map `u` of the strip after its pole at `a` is removed: the
value of the second coordinate at `a` is subtracted from it, with the cut-off. -/
def removal (c : ℝ × ℝ) (r : ℝ) (u : ℝ × ℝ → X) (a : ℂ) (q : ℝ × ℝ) : F :=
  B.toFun (u q) + (dslope (B.snd ∘ planeForm B.toFun u) a (Complex.equivRealProdCLM.symm q) /
    dslope (B.fst ∘ planeForm B.toFun u) a (Complex.equivRealProdCLM.symm q) +
      (1 - poleCut c r q) * B.snd (planeForm B.toFun u a) / B.fst (B.toFun (u q)) -
        B.snd (B.toFun (u q))) • B.vector

variable {B} {Θ : OpenPartialHomeomorph X F} {Tα Tβ : Set X} {x y : X} {c : ℝ × ℝ} {r : ℝ}

/-- **Removal of a pole.** -/
theorem IsChart.exists_removal (hΘ : B.IsChart Θ) (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J)
    {u : C(closedBall (0 : ℂ) 1, X)} (hu : IsDiscBetween Tα Tβ J x y u) (hr : 0 < r)
    (hint : ∀ q, StripRep.distFrom c q ≤ 3 * r → q.1 ∈ Ioo (0 : ℝ) 1)
    (htimes : ∀ q, StripRep.distFrom c q ≤ 3 * r → q.1 ∈ B.times)
    (hsrc : ∀ q, StripRep.distFrom c q ≤ 3 * r → stripForm u q ∈ B.source) {a : ℂ}
    (ha : StripRep.distFrom c (Complex.equivRealProdCLM a) < r)
    (hzero : ∀ q, StripRep.distFrom c q ≤ 3 * r →
      (B.fst (B.toFun (stripForm u q)) = 0 ↔ q = Complex.equivRealProdCLM a))
    (hd : deriv (B.fst ∘ planeForm B.toFun (stripForm u)) a ≠ 0)
    (ht : B.snd (planeForm B.toFun (stripForm u) a) ≠ 0)
    (htarget : ∀ q, StripRep.distFrom c q ≤ 3 * r → B.removal c r (stripForm u) a q ∈ Θ.target) :
    ∃ w : C(closedBall (0 : ℂ) 1, X), IsWhitneyDisk Tα Tβ x y w ∧
      (∀ q ∈ HeegaardFloer.strip, 2 * r ≤ StripRep.distFrom c q → stripForm w q = stripForm u q) ∧
      (∀ q, StripRep.distFrom c q < 3 * r → stripForm w q = Θ.symm (B.removal c r (stripForm u) a q)
        ∧ ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ (stripForm w) q) ∧
      B.IsPoleChange Θ c r (poleCut c r) (B.snd (planeForm B.toFun (stripForm u) a)) (stripForm w)
        (stripForm u) := by
  set y : ℝ × ℝ → F := B.removal c r (stripForm u) a with hy
  set t := B.snd (planeForm B.toFun (stripForm u) a) with htdef
  -- the new map in the coordinates of the blow-down
  have hnew : ∀ q, StripRep.distFrom c q ≤ 3 * r → Θ.symm (y q) ∈ Θ.source ∧
      B.toFun (stripForm u q) = B.toFun (Θ.symm (y q)) + (poleCut c r q * t) • B.vector := by
    intro q hq
    have hx := Θ.map_target (htarget q hq)
    refine ⟨hx, ?_⟩
    set z := Complex.equivRealProdCLM.symm q with hz
    have hzq : Complex.equivRealProdCLM z = q := Complex.equivRealProdCLM.apply_symm_apply q
    set α := B.fst ∘ planeForm B.toFun (stripForm u) with hα
    set β := B.snd ∘ planeForm B.toFun (stripForm u) with hβ
    have hαz : α z = B.fst (B.toFun (stripForm u q)) := by simp [hα, planeForm, hzq]
    have hβz : β z = B.snd (B.toFun (stripForm u q)) := by simp [hβ, planeForm, hzq]
    have hαa : α a = 0 := (hzero _ (ha.le.trans (by linarith))).2 rfl
    obtain ⟨C, hC⟩ : ∃ C, C = dslope β a z / dslope α a z +
      (1 - poleCut c r q) * t / B.fst (B.toFun (stripForm u q)) := ⟨_, rfl⟩
    have hyq : y q = B.toFun (stripForm u q) + (C - β z) • B.vector := by
      rw [hy, removal, hC, hβz]
    have e1 := (hΘ.apply_eq _ hx).symm.trans ((Θ.right_inv (htarget q hq)).trans hyq)
    have e2 := congrArg B.fst e1
    have e3 := congrArg B.snd e1
    simp only [map_add, map_smul, B.fst_vector, B.snd_vector, smul_eq_mul, mul_zero, add_zero,
      mul_one, add_sub_cancel, ← hαz, ← hβz] at e2 e3
    have e4 : α z * C = β z - poleCut c r q * t := by
      by_cases h0 : z = a
      · rw [h0, hαa, zero_mul, ← hzq, h0, poleCut_eq_one hr ha.le]
        simp [hβ, htdef]
      · have h1 : α z ≠ 0 := fun h => h0 (by
          rw [hz, (hzero q hq).1 (hαz ▸ h), ContinuousLinearEquiv.symm_apply_apply])
        rw [hC, dslope_of_ne _ h0, dslope_of_ne _ h0, slope_def_field, slope_def_field, hαa, ← hαz,
          show β a = t from rfl]
        have h2 : z - a ≠ 0 := sub_ne_zero.2 h0
        field_simp
        ring
    have e5 := B.snd_eq _ (hΘ.subset hx)
    rw [e2, e3, e4] at e5
    rw [e3, e5] at e1
    rw [eq_sub_of_add_eq e1]
    module
  have hna : ∀ q, r ≤ StripRep.distFrom c q → StripRep.distFrom c q ≤ 3 * r →
      B.fst (B.toFun (stripForm u q)) ≠ 0 := fun q hq hq' h0 => by
    rw [(hzero q hq').1 h0] at hq
    linarith
  have hsame : ∀ q, 2 * r ≤ StripRep.distFrom c q → StripRep.distFrom c q ≤ 3 * r →
      Θ.symm (y q) = stripForm u q := fun q hq hq' => by
    obtain ⟨h1, h2⟩ := hnew q hq'
    have h0 := hna q (by linarith) hq'
    rw [poleCut_eq_zero hr hq, Complex.ofReal_zero, zero_mul, zero_smul, add_zero] at h2
    rw [← B.inverse_toFun _ (hsrc q hq') (.inl h0), h2,
      B.inverse_toFun _ (B.finite_subset (hΘ.subset h1)) (.inl (h2 ▸ h0))]
  -- the new coordinates are smooth
  set a₀ := Complex.equivRealProdCLM.symm c with ha₀
  have hdist : ∀ z : ℂ, StripRep.distFrom c (Complex.equivRealProdCLM z) = dist z a₀ := fun z => by
    rw [distFrom_eq_dist, ContinuousLinearEquiv.symm_apply_apply]
  have hhol : ∀ L : F →L[ℂ] ℂ, DiffContOnCl ℂ (L ∘ planeForm B.toFun (stripForm u))
      (ball a₀ (3 * r)) := fun L => DifferentiableOn.diffContOnCl fun z hz => by
    rw [closure_ball a₀ (by linarith), mem_closedBall, ← hdist] at hz
    exact (L.differentiableAt.comp z (B.differentiableAt_planeForm hJ hu.isHolomorphicDisk
      (hint _ hz) (htimes _ hz) (hsrc _ hz))).differentiableWithinAt
  have hratio := diffContOnCl_div_dslope (by linarith) (hhol B.fst) (hhol B.snd) (a := a)
    (mem_ball.2 (by rw [← hdist]; linarith)) (fun z hz => by
      rw [mem_closedBall, ← hdist] at hz
      exact (hzero _ hz).trans Complex.equivRealProdCLM.injective.eq_iff) hd
  have hys : ∀ q, StripRep.distFrom c q < 3 * r → ContDiffAt ℝ ∞ y q := fun q hq => by
    have h1 : ContDiffAt ℝ ∞ (fun q => B.toFun (stripForm u q)) q :=
      ((B.contMDiffOn_toFun.contMDiffAt (B.isOpen_source.mem_nhds (hsrc q hq.le))).comp q
        ((StripDisc.contMDiffOn_stripForm hu.isHolomorphicDisk.1).contMDiffAt
          (isOpen_openStrip.mem_nhds ⟨hint q hq.le, mem_univ _⟩))).contDiffAt
    have h2 : ContDiffAt ℝ ∞ (fun q => dslope (B.snd ∘ planeForm B.toFun (stripForm u)) a
        (Complex.equivRealProdCLM.symm q) / dslope (B.fst ∘ planeForm B.toFun (stripForm u)) a
          (Complex.equivRealProdCLM.symm q)) q :=
      ((hratio.differentiableOn.contDiffOn isOpen_ball).contDiffAt (isOpen_ball.mem_nhds
        (mem_ball.2 (by rwa [← distFrom_eq_dist]))) |>.restrict_scalars ℝ).comp q
          Complex.equivRealProdCLM.symm.contDiff.contDiffAt
    have h3 : ContDiffAt ℝ ∞ (fun q => (1 - (poleCut c r q : ℂ)) * t /
        B.fst (B.toFun (stripForm u q))) q := by
      rcases lt_or_ge (StripRep.distFrom c q) r with hqr | hqr
      · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
        filter_upwards [(continuous_distFrom c).continuousAt.eventually_lt continuousAt_const hqr]
          with q' hq'
        simp [poleCut_eq_one hr hq'.le]
      · simp only [div_eq_mul_inv]
        exact ((contDiffAt_const.sub (Complex.ofRealCLM.contDiff.contDiffAt.comp q
          (contDiff_poleCut c r).contDiffAt)).mul contDiffAt_const).mul
            (((B.fst.restrictScalars ℝ).contDiff.contDiffAt.comp q h1).inv (hna q hqr hq.le))
    exact h1.add (((h2.add h3).sub ((B.snd.restrictScalars ℝ).contDiff.contDiffAt.comp q h1)).smul
      contDiffAt_const)
  have hsm : ∀ q, StripRep.distFrom c q < 3 * r →
      ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ (fun q => Θ.symm (y q)) q := fun q hq =>
    (hΘ.contMDiffOn_symm.contMDiffAt (Θ.open_target.mem_nhds (htarget q hq.le))).comp q
      (hys q hq).contMDiffAt
  obtain ⟨w, hw, hout, hin⟩ := exists_whitneyDisk_of_change hu.left_mem hu.right_mem
    hu.isWhitneyDisk hr hint (g := fun q => Θ.symm (y q)) (fun q hq => (hsm q hq).continuousAt)
    fun q hq hq' => hsame q hq hq'.le
  have hform : ∀ q, StripRep.distFrom c q ≤ 3 * r → stripForm w q = Θ.symm (y q) := fun q hq => by
    rcases hq.lt_or_eq with hq' | hq'
    · exact hin q hq'
    · have h2 : 2 * r ≤ StripRep.distFrom c q := by linarith
      rw [hsame q h2 hq, hout q ⟨Ioo_subset_Icc_self (hint q hq), mem_univ _⟩ h2]
  refine ⟨w, hw, hout, fun q hq => ⟨hin q hq, ?_⟩, {
    isChart := hΘ
    radius_pos := hr
    interior := hint
    mem_times := htimes
    contDiff := contDiff_poleCut c r
    eq_one := fun q => poleCut_eq_one hr
    eq_zero := fun q => poleCut_eq_zero hr
    eq_outside := fun q hq hq' => (hout q hq hq').symm
    mem_chart := fun q hq => by
      rw [hform q hq]
      exact (hnew q hq).1
    mem_source := hsrc
    toFun_eq := fun q hq => by
      rw [hform q hq]
      exact (hnew q hq).2
    fst_ne_zero := fun q hq hq' => ?_
    ne_zero := ht }⟩
  · refine (hsm q hq).congr_of_eventuallyEq ?_
    filter_upwards [(continuous_distFrom c).continuousAt.eventually_lt continuousAt_const hq]
      with q' hq' using hin q' hq'
  · have h1 := hna q hq hq'
    rw [(hnew q hq').2, map_add, map_smul, B.fst_vector, smul_zero, add_zero] at h1
    rwa [hform q hq']

end BlowDown

end SeidelSmith
