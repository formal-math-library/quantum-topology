/-
Pushes of the surface in the box of the finger.
-/
import Canon.Lemmas.Port.Manifold.Supported.Diffeomorph
import Canon.Lemmas.FurtherProofs.RationalSurgery.HeegaardFloer.SmallTranslateTriple.BandPush
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.ProductFingerRegion

/-!
# The push of the finger

The open strip over the span of a finger is a plane in the coordinate of the span and the tangent
of the height, and there the finger is a graph over the foot.  A translation of the plane along
the span by the height of this graph, cut off far along the span by a slow bump, has increasing
first coordinate.  So it is a diffeomorphism with compact support that keeps the orientation, and
the surface has one that agrees with it and moves nothing off the box.

## Main results

* `KnotFloer.SurgeryFormula.exists_fingerDiffeomorph`: the diffeomorphism.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function FloerAnalysis FurtherProofs.RationalSurgery.FloerAnalysis
  FloerAnalysis.Surgery HeegaardFloer
open FloerAnalysis.Isotopy (IsBand IsPositiveAt bandDeriv)

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open _root_.KnotFloer.SurgeryFormula

/-- A smooth map of the line that is the identity far out and increasing is bijective. -/
theorem bijective_of_deriv_pos {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hd : ∀ x, 0 < deriv f x)
    {C : ℝ} (hC : ∀ x, C ≤ |x| → f x = x) : Bijective f := by
  refine ⟨(strictMono_of_deriv_pos hd).injective, Continuous.surjective hf.continuous ?_ ?_⟩
  · refine tendsto_id.congr' ?_
    filter_upwards [eventually_ge_atTop C] with x hx
    exact (hC x (hx.trans (le_abs_self x))).symm
  · refine tendsto_id.congr' ?_
    filter_upwards [eventually_le_atBot (-C)] with x hx
    exact (hC x ((le_neg.2 hx).trans (neg_le_abs x))).symm

/-- **A slow bump**: of compact support, one at a point and of slope below any positive bound. -/
theorem exists_slowBump (a : ℝ) {d : ℝ} (hd : 0 < d) :
    ∃ β : ℝ → ℝ, ContDiff ℝ ∞ β ∧ β a = 1 ∧ (∀ x, |deriv β x| < d) ∧
      ∃ C, ∀ x, C ≤ |x| → β x = 0 := by
  set f : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  obtain ⟨L, hL⟩ := f.hasCompactSupport.deriv.exists_bound_of_continuous
    (f.contDiff.continuous_deriv (n := ∞) (by simp))
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0)
  set R := L / d + 1 with hR
  have hR0 : 0 < R := by positivity
  refine ⟨fun x => f ((x - a) / R), f.contDiff.comp ((contDiff_id.sub contDiff_const).div_const R),
    f.one_of_mem_closedBall (by simp [f]), fun x => ?_, |a| + 2 * R, fun x hx => ?_⟩
  · have h : HasDerivAt (fun y => f ((y - a) / R)) (deriv f ((x - a) / R) * (1 / R)) x :=
      HasDerivAt.comp (h₂ := f) x ((f.contDiff.differentiable (n := ∞) (by simp)) _).hasDerivAt
        (((hasDerivAt_id x).sub_const a).div_const R)
    rw [h.deriv, abs_mul, abs_div, abs_one, abs_of_pos hR0, mul_one_div, div_lt_iff₀ hR0]
    have := hL ((x - a) / R)
    rw [Real.norm_eq_abs] at this
    refine this.trans_lt ?_
    rw [hR, mul_add, mul_div_cancel₀ _ hd.ne']
    linarith
  · refine f.zero_of_le_dist ?_
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hR0, le_div_iff₀ hR0]
    show 2 * R ≤ |x - a|
    linarith [abs_sub_abs_le_abs_sub x a]

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

/-- **The diffeomorphism of the finger**: in a positive band along a curve, one that keeps the
orientation, moves nothing off the box and carries the segment across at the foot to the finger. -/
theorem exists_fingerDiffeomorph {G : ℝ × ℝ → S} (hG : IsBand G) (hpos : IsPositiveAt G 0)
    {a₀ δ₀ ν : ℝ} {q : ℕ} (i : ℤ) (hq : 0 < q) (hδ : 0 < δ₀) (hδ1 : δ₀ ≤ 1) (hν : 0 < ν)
    (hν' : ν < 1 / 8) :
    ∃ e : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S,
      (∀ x, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e x : ℂ →L[ℝ] ℂ).det) ∧
      (∀ x, x ∉ G '' fingerBox a₀ δ₀ q i ν → e x = x) ∧
      ∀ u : ℝ, |u| < 1 →
        e (G (windowParam a₀ δ₀ q i (-(1 / 8) - ν), u)) = G (fingerEdge a₀ δ₀ q i ν u, u) := by
  have := SmoothEmbedding.isManifold_real S
  obtain ⟨h01, h12, h23, h34, hlen⟩ := fingerSpan_order (a₀ := a₀) (i := i) hq hδ hδ1 hν hν'
  obtain ⟨hout, hmem, -⟩ := fingerEdge_spec (a₀ := a₀) (i := i) hq hδ hδ1 hν hν'
  obtain ⟨⟨hMs, hM⟩, hN⟩ := fingerChart_spec (a₀ := a₀) (δ₀ := δ₀) (q := q) (i := i) (ν := ν)
    (by linarith)
  have hq1 : 2 * π / q ≤ 2 * π := div_le_self Real.two_pi_pos.le (by exact_mod_cast hq)
  set lo := windowParam a₀ δ₀ q i (-(1 / 8) - ν / 2)
  set hi := windowParam a₀ δ₀ q (i + 1) (-(1 / 24))
  set A := windowParam a₀ δ₀ q i (-(1 / 8) - ν)
  set T := fingerTip a₀ δ₀ q i
  set g := fingerEdge a₀ δ₀ q i ν
  set M := fingerChart a₀ δ₀ q i ν
  set N := fingerScale a₀ δ₀ q i ν
  have hπ := Real.pi_pos
  have hAI : A ∈ Ioo lo hi := ⟨h01, by linarith⟩
  have hTI : T ∈ Ioo lo hi := ⟨by linarith, h34⟩
  have hgI : ∀ u, g u ∈ Ioo lo hi := fun u => ⟨h01.trans_le (hmem u).1, (hmem u).2.trans_lt h34⟩
  have hanti : ∀ {x y}, x ∈ Ioo lo hi → y ∈ Ioo lo hi → x ≤ y → N y ≤ N x :=
    fun {x y} hx hy hxy => by
      rcases hxy.eq_or_lt with rfl | h
      exacts [le_rfl, ((hN x hx).2.2.2 y hy h).le]
  -- the coordinates of the plane
  set U : ℝ → ℝ := fun v => 1 / 2 + Real.arctan v / π with hUdef
  set V : ℝ → ℝ := fun u => Real.tan (π * (u - 1 / 2)) with hVdef
  have hUs : ContDiff ℝ ∞ U := contDiff_const.add (Real.contDiff_arctan.div_const π)
  have hU : ∀ v, U v ∈ Ioo (0 : ℝ) 1 ∧ V (U v) = v ∧ (1 ≤ |v| → U v ∉ Ioo (1 / 4 : ℝ) (3 / 4)) ∧
      (|v| < 1 → U v ∈ Ioo (1 / 4 : ℝ) (3 / 4)) := fun v => by
    have h1 := Real.neg_pi_div_two_lt_arctan v
    have h2 := Real.arctan_lt_pi_div_two v
    simp only [hUdef, hVdef, mem_Ioo]
    refine ⟨⟨?_, ?_⟩, ?_, fun hv h => ?_, fun hv => ?_⟩
    · have : -(1 / 2) < Real.arctan v / π := by rw [lt_div_iff₀ hπ]; linarith
      linarith
    · have : Real.arctan v / π < 1 / 2 := by rw [div_lt_iff₀ hπ]; linarith
      linarith
    · rw [add_sub_cancel_left, mul_div_cancel₀ _ hπ.ne', Real.tan_arctan]
    · rcases le_abs.1 hv with h' | h'
      · have h3 := Real.arctan_strictMono.monotone h'
        rw [Real.arctan_one] at h3
        have : Real.arctan v / π < 1 / 4 := by linarith [h.2]
        rw [div_lt_iff₀ hπ] at this
        linarith
      · have h3 := Real.arctan_strictMono.monotone (le_neg.1 h')
        rw [Real.arctan_neg, Real.arctan_one] at h3
        have : -(1 / 4) < Real.arctan v / π := by linarith [h.1]
        rw [lt_div_iff₀ hπ] at this
        linarith
    · obtain ⟨h3, h4⟩ := abs_lt.1 hv
      have h5 := Real.arctan_strictMono h3
      have h6 := Real.arctan_strictMono h4
      rw [Real.arctan_neg, Real.arctan_one] at h5
      rw [Real.arctan_one] at h6
      constructor
      · have : -(1 / 4) < Real.arctan v / π := by rw [lt_div_iff₀ hπ]; linarith
        linarith
      · have : Real.arctan v / π < 1 / 4 := by rw [div_lt_iff₀ hπ]; linarith
        linarith
  have hV : ∀ u ∈ Ioo (0 : ℝ) 1, U (V u) = u := fun u hu => by
    simp only [hUdef, hVdef]
    rw [Real.arctan_tan (by nlinarith [hu.1]) (by nlinarith [hu.2]), mul_div_cancel_left₀ _ hπ.ne']
    ring
  set Q : ℝ × ℝ → ℝ × ℝ := fun m => (M m.1, U m.2) with hQdef
  have hQs : ContDiff ℝ ∞ Q := (hMs.comp contDiff_fst).prodMk (hUs.comp contDiff_snd)
  have hQ1 : ∀ m, |(Q m).2| < 1 := fun m => by
    obtain ⟨h1, h2⟩ := (hU m.2).1
    exact abs_lt.2 ⟨by simp only [Q]; linarith, by simp only [Q]; linarith⟩
  set ψ : ℝ × ℝ → S := G ∘ Q
  have hψl : IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ ψ := fun m => by
    refine IsLocalDiffeomorphAt.comp 𝓘(ℝ, ℂ) S (g := G) (f := Q)
      (Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞) (by simp)
        BoundarylessManifold.isInteriorPoint (Eventually.of_forall fun y => hQs.contMDiff y) ?_)
      (hG.isLocalDiffeomorphAt (Q m) (hQ1 m))
    obtain ⟨a, ha, hMd⟩ := (hM m.1).2.2
    have hUd : HasDerivAt U (1 / (1 + m.2 ^ 2) / π) m.2 :=
      ((Real.hasDerivAt_arctan m.2).div_const π).const_add _
    have hd : HasFDerivAt Q ((a • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        ((1 / (1 + m.2 ^ 2) / π) • ContinuousLinearMap.snd ℝ ℝ ℝ)) m :=
      (HasDerivAt.comp_hasFDerivAt (h₂ := M) (x := m) hMd hasFDerivAt_fst).prodMk
        (HasDerivAt.comp_hasFDerivAt (h₂ := U) (x := m) hUd hasFDerivAt_snd)
    have hb : (0 : ℝ) < 1 / (1 + m.2 ^ 2) / π := by positivity
    rw [mfderiv_eq_fderiv, hd.fderiv]
    refine ⟨fun x y h => ?_, fun y => ⟨(y.1 / a, y.2 / (1 / (1 + m.2 ^ 2) / π)), ?_⟩⟩
    · obtain ⟨e1, e2⟩ := Prod.mk.injEq _ _ _ _ ▸
        (show (a * x.1, (1 / (1 + m.2 ^ 2) / π) * x.2) =
          (a * y.1, (1 / (1 + m.2 ^ 2) / π) * y.2) from h)
      exact Prod.ext (mul_left_cancel₀ ha.ne e1) (mul_left_cancel₀ hb.ne' e2)
    · exact Prod.ext (mul_div_cancel₀ y.1 ha.ne) (mul_div_cancel₀ y.2 hb.ne')
  have hψi : Injective ψ := fun m m' h => by
    have := hG.eq_of_abs_lt (hQ1 m) (hQ1 m') h (abs_lt.2
      ⟨by simp only [Q]; linarith [(hM m.1).1.1, (hM m'.1).1.2],
        by simp only [Q]; linarith [(hM m.1).1.2, (hM m'.1).1.1]⟩)
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 this
    exact Prod.ext (by simpa [Q, (hM _).2.1] using congrArg N e1)
      (by simpa [Q, (hU _).2.1] using congrArg V e2)
  have hψs : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ ψ := hG.contMDiff.comp hQs.contMDiff
  have hψo : Topology.IsOpenEmbedding ψ :=
    .of_continuous_injective_isOpenMap hψs.continuous hψi hψl.isOpenMap
  -- the cut off translation
  set D : ℝ → ℝ := fun v => N (g (U v)) - N A with hDdef
  have hgs : ContDiff ℝ ∞ g :=
    contDiff_const.add (contDiff_const.mul (cosineHump_spec (1 / 4) (1 / 2)).1)
  have hNgs : ∀ u, ContDiffAt ℝ ∞ (fun u => N (g u)) u := fun u =>
    ((hN _ (hgI u)).2.1).comp u hgs.contDiffAt
  have hDs : ContDiff ℝ ∞ D := contDiff_iff_contDiffAt.2 fun v =>
    ((hNgs (U v)).comp v hUs.contDiffAt).sub contDiffAt_const
  have hD0 : ∀ v, 1 ≤ |v| → D v = 0 := fun v hv => by
    obtain ⟨hI, -, hn, -⟩ := hU v
    simp only [hDdef]
    rw [hout (U v) (abs_lt.2 ⟨by linarith [hI.1], hI.2⟩) (hn hv), sub_self]
  set c := N A - N T + 1 with hc
  have hc0 : 0 < c := by linarith [hanti hAI hTI (by linarith : A ≤ T)]
  have hDc : ∀ u, |N (g u) - N A| ≤ c := fun u => abs_le.2
    ⟨by linarith [hanti (hgI u) hTI (hmem u).2],
      by linarith [hanti hAI (hgI u) (hmem u).1]⟩
  obtain ⟨β, hβs, hβA, hβd, C, hβC⟩ := exists_slowBump (N A) (d := 1 / c) (by positivity)
  have hslope : ∀ u x, 0 < 1 + (N (g u) - N A) * deriv β x := fun u x => by
    have h1 : |(N (g u) - N A) * deriv β x| < 1 := by
      rw [abs_mul]
      calc _ ≤ c * |deriv β x| := mul_le_mul_of_nonneg_right (hDc u) (abs_nonneg _)
        _ < c * (1 / c) := mul_lt_mul_of_pos_left (hβd x) hc0
        _ = 1 := mul_one_div_cancel hc0.ne'
    linarith [(abs_lt.1 h1).1]
  have hline : ∀ v x, HasDerivAt (fun x => x + D v * β x) (1 + D v * deriv β x) x := fun v x =>
    (hasDerivAt_id x).add (((hβs.differentiable (by simp)) x).hasDerivAt.const_mul _)
  set g' : ℝ → ℝ × ℝ → ℝ × ℝ := fun _ m => (m.1 + D m.2 * β m.1, m.2) with hg'
  have hg's : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => g' p.1 p.2 :=
    ((contDiff_fst.comp contDiff_snd).add ((hDs.comp (contDiff_snd.comp contDiff_snd)).mul
      (hβs.comp (contDiff_fst.comp contDiff_snd)))).prodMk (contDiff_snd.comp contDiff_snd)
  have hbij : ∀ s, Bijective (g' s) := fun s => by
    have hb : ∀ v, Bijective fun x => x + D v * β x := fun v =>
      bijective_of_deriv_pos (contDiff_id.add (contDiff_const.mul hβs))
        (fun x => by rw [(hline v x).deriv]; exact hslope _ x)
        (fun x hx => by rw [hβC x hx, mul_zero, add_zero])
    refine ⟨fun m m' h => ?_, fun m => ?_⟩
    · obtain ⟨e1, e2⟩ := Prod.mk.injEq _ _ _ _ ▸ h
      rw [e2] at e1
      exact Prod.ext ((hb m'.2).1 e1) e2
    · obtain ⟨x, hx⟩ := (hb m.2).2 m.1
      exact ⟨(x, m.2), Prod.ext hx rfl⟩
  have hg'd : ∀ s m, Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (g' s) m) := fun s m => by
    have hgd : ContDiff ℝ ∞ (g' s) := hg's.comp ((contDiff_const (c := s)).prodMk contDiff_id)
    have hd := ((hgd.differentiable (by simp)) m).hasFDerivAt
    rw [mfderiv_eq_fderiv]
    set L := fderiv ℝ (g' s) m
    have h1 : (L (1, 0)) = (1 + D m.2 * deriv β m.1, 0) :=
      (hd.comp_hasDerivAt_of_eq m.1 ((hasDerivAt_id m.1).prodMk (hasDerivAt_const m.1 m.2))
        rfl).unique ((hline m.2 m.1).prodMk (hasDerivAt_const m.1 m.2))
    have h2 : ∀ w, (L w).2 = w.2 := fun w => by
      have := ((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := g' s m)).comp m hd).unique
        (hasFDerivAt_snd (p := m))
      exact DFunLike.congr_fun this w
    have hinj : Injective L := (injective_iff_map_eq_zero _).2 fun w hw => by
      have e2 : w.2 = 0 := by rw [← h2 w, hw]; rfl
      have e1 : L w = w.1 • (1 + D m.2 * deriv β m.1, (0 : ℝ)) := by
        conv_lhs => rw [show w = w.1 • ((1 : ℝ), (0 : ℝ)) from Prod.ext (by simp) (by simp [e2])]
        rw [map_smul, h1]
      rw [e1] at hw
      have := congrArg Prod.fst hw
      simp only [Prod.smul_fst, smul_eq_mul, Prod.fst_zero] at this
      exact Prod.ext ((mul_eq_zero.1 this).resolve_right (hslope _ _).ne') e2
    exact ⟨hinj, (LinearMap.injective_iff_surjective (f := L.toLinearMap)).1 hinj⟩
  obtain ⟨Φ, -, hΦ, -, hΦC⟩ := Port.exists_diffeomorph_extend (I := 𝓘(ℝ, ℂ)) (J := 𝓘(ℝ, ℝ × ℝ))
    (P := ℝ) hψo hψs
    (fun m => ((hψl m).mfderivToContinuousLinearEquiv (by simp)).bijective) (g := g')
    (by
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
      exact hg's.contMDiff)
    hbij hg'd (C := Icc (-|C|) |C| ×ˢ Icc (-1 : ℝ) 1) (isCompact_Icc.prod isCompact_Icc)
    (fun s m hm => by
      rcases not_and_or.1 hm with h | h
      · simp only [hg', hβC m.1 ((le_abs_self C).trans (le_of_lt (not_le.1 fun hle =>
          h (abs_le.1 hle)))), mul_zero, add_zero]
      · simp only [hg', hD0 m.2 (le_of_lt (not_le.1 fun hle => h (abs_le.1 hle))), zero_mul,
          add_zero])
  refine ⟨Φ 0, fun x => ?_, fun x hx => ?_, fun u hu => ?_⟩
  rotate_left
  · by_cases hm : x ∈ range ψ
    · obtain ⟨m, rfl⟩ := hm
      rw [hΦ]
      have h1 : 1 ≤ |m.2| := le_of_not_gt fun h =>
        hx ⟨Q m, ⟨(hM m.1).1, (hU m.2).2.2.2 h⟩, rfl⟩
      simp only [hg', hD0 m.2 h1, zero_mul, add_zero]
    · exact hΦC 0 x fun h => hm (image_subset_range _ _ h)
  · by_cases h : u ∈ Ioo (0 : ℝ) 1
    · have e : G (A, u) = ψ (N A, V u) := by simp [ψ, Q, (hN A hAI).1, hV u h]
      rw [e, hΦ]
      simp only [hg', hDdef, hβA, mul_one, ψ, comp_apply, Q, hV u h, add_sub_cancel,
        (hN _ (hgI u)).1]
    · rw [hout u hu fun hb => h ⟨by linarith [hb.1], by linarith [hb.2]⟩]
      refine hΦC 0 _ fun hmem => h ?_
      obtain ⟨m, -, hm⟩ := hmem
      have := hG.injective (Q m) (A, u) (hQ1 m) hu hm
      rw [show u = U m.2 from this.1.symm]
      exact (hU m.2).1
  -- the orientation
  have harea : ∀ p : ℝ × ℝ, |p.2| < 1 →
      0 < signedArea (bandDeriv G p (1, 0)) (bandDeriv G p (0, 1)) := fun p hp => by
    have h := hG.bandArea_pos hpos hp
    have e : fderiv ℝ (fun r => chartAt ℂ (G p) (G r)) p = bandDeriv G p := by
      rw [bandDeriv, (hG.contMDiff.mdifferentiableAt (by simp)).mfderiv]
      simp [mfld_simps, Function.comp_def]
      rfl
    rwa [HS.bandArea, e] at h
  by_cases hx : x ∈ ψ '' (Icc (-|C|) |C| ×ˢ Icc (-1 : ℝ) 1)
  swap
  · have hev : (Φ 0 : S → S) =ᶠ[𝓝 x] id := by
      filter_upwards
        [((isCompact_Icc.prod isCompact_Icc).image hψo.continuous).isClosed.isOpen_compl
        |>.mem_nhds hx] with y hy
      exact hΦC 0 y hy
    rw [hev.mfderiv_eq, mfderiv_id]
    show 0 < (ContinuousLinearMap.id ℝ ℂ).det
    simp [ContinuousLinearMap.det]
  obtain ⟨m, -, rfl⟩ := hx
  set p := Q m
  have hp : p ∈ Ioo lo hi ×ˢ Ioo (0 : ℝ) 1 := ⟨(hM m.1).1, (hU m.2).1⟩
  set h : ℝ × ℝ → ℝ × ℝ := fun r => (M (N r.1 + (N (g r.2) - N A) * β (N r.1)), r.2) with hh
  have hhd : DifferentiableAt ℝ h p := by
    have h1 : DifferentiableAt ℝ (fun r : ℝ × ℝ => N r.1) p :=
      (((hN p.1 hp.1).2.1).differentiableAt (by simp)).comp p differentiableAt_fst
    have h2 : DifferentiableAt ℝ (fun r : ℝ × ℝ => N (g r.2)) p :=
      ((hNgs p.2).differentiableAt (by simp)).comp p differentiableAt_snd
    exact (((hMs.differentiable (by simp)) _).comp p (h1.add ((h2.sub_const _).mul
      (((hβs.differentiable (by simp)) _).comp p h1)))).prodMk differentiableAt_snd
  have hev : (Φ 0 : S → S) ∘ G =ᶠ[𝓝 p] G ∘ h := by
    filter_upwards [(isOpen_Ioo.prod isOpen_Ioo).mem_nhds hp] with r hr
    have e : G r = ψ (N r.1, V r.2) := by simp [ψ, Q, (hN r.1 hr.1).1, hV r.2 hr.2]
    rw [comp_apply, e, hΦ]
    show G (M (N r.1 + (N (g (U (V r.2))) - N A) * β (N r.1)), U (V r.2)) = G (h r)
    rw [hV r.2 hr.2]
  obtain ⟨a, ha, hMd⟩ := (hM (N p.1 + (N (g p.2) - N A) * β (N p.1))).2.2
  obtain ⟨d, hd, hNd⟩ := (hN p.1 hp.1).2.2.1
  set W := fderiv ℝ h p
  have hW : HasFDerivAt h W p := hhd.hasFDerivAt
  have hW1 : W (1, 0) = (a * ((1 + (N (g p.2) - N A) * deriv β (N p.1)) * d), 0) := by
    refine (hW.comp_hasDerivAt_of_eq p.1 ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))
      rfl).unique (HasDerivAt.prodMk ?_ (hasDerivAt_const p.1 p.2))
    have h2 : HasDerivAt (fun y => N y + (N (g p.2) - N A) * β (N y))
        ((1 + (N (g p.2) - N A) * deriv β (N p.1)) * d) p.1 :=
      (hNd.add ((HasDerivAt.comp (h₂ := β) p.1
        ((hβs.differentiable (by simp)) _).hasDerivAt hNd).const_mul _)).congr_deriv (by ring)
    exact HasDerivAt.comp (h₂ := M) p.1 hMd h2
  have hW2 : (W (0, 1)).2 = 1 := by
    have := ((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := h p)).comp p hW).unique
      (hasFDerivAt_snd (p := p))
    exact DFunLike.congr_fun this (0, 1)
  have hc' := mfderiv_comp p ((Φ 0).contMDiff.mdifferentiableAt (by simp))
    (hG.contMDiff.mdifferentiableAt (x := p) (by simp))
  rw [hev.mfderiv_eq, mfderiv_comp p (hG.contMDiff.mdifferentiableAt (by simp))
    hW.hasMFDerivAt.mdifferentiableAt, hW.hasMFDerivAt.mfderiv] at hc'
  set Dp : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Φ 0) (G p)
  have happ : ∀ w : ℝ × ℝ, Dp (bandDeriv G p w) = bandDeriv G (h p) (W w) := fun w =>
    (DFunLike.congr_fun hc' w).symm
  show 0 < Dp.det
  have hA := congrArg₂ signedArea (happ (1, 0)) (happ (0, 1))
  rw [SmallTranslate.signedArea_map_eq_det,
    Isotopy.signedArea_map (bandDeriv G (h p)) (W (1, 0)) (W (0, 1)), hW1, hW2] at hA
  simp only [mul_one, zero_mul, sub_zero] at hA
  have hp2 : |p.2| < 1 := abs_lt.2 ⟨by linarith [hp.2.1], hp.2.2⟩
  refine (pos_iff_pos_of_mul_pos ?_).2 (harea p hp2)
  rw [hA]
  refine mul_pos ?_ (harea (h p) hp2)
  exact mul_pos_of_neg_of_neg ha (mul_neg_of_pos_of_neg (hslope _ _) hd)

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
