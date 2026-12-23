/-
Existence of handle charts.
-/
import Canon.Lemmas.Kirby.TraceBoundaryPoints
import Canon.Lemmas.Lasagna.TwoHandle.ChartExists.Bidisc
import Canon.Lemmas.Lasagna.TwoHandle.ChartExists.Germ
import Canon.Lemmas.Lasagna.TwoHandle.ChartExists.Straighten
import Canon.Lemmas.Lasagna.TwoHandle.HandleChart
import Canon.Lemmas.Lasagna.TwoHandle.InnerBall

/-!
# Existence of handle charts

Every 2-handlebody has a handle chart.  Outside the unit disc it is the radial product; inside it
is the map of the handle after the inverse of a map which is the germ of the handle at the
attaching torus and fades to the identity.  Its flat discs are then graphs of smooth functions in
the handle, as close as wished to the constant ones.

## Main results

* `Lasagna.IsHandleMaps.exists_handleChart_comp`, `Lasagna.IsHandleMaps.exists_handleChart`:
  charts with discs near the constant ones.
* `Lasagna.IsHandleMaps.exists_handleChart_isCoreProfile`: their discs are parallel cores.
-/

open Set Metric Function Filter
open scoped Manifold ContDiff Topology InnerProductSpace

noncomputable section

namespace Lasagna.IsHandleMaps

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {T : Knot.Tube L} {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {o : Manifold.Orientation (𝓡∂ 4) W}
  {g : EuclideanSpace ℝ (Fin 4) → W} {η : Fin m → ℂ × ℂ → W}

/-- The map of a handle is a local diffeomorphism at the points of the open bidisc. -/
theorem isLocalDiffeomorphAt_handle (h : IsHandleMaps o T g η) (i : Fin m) {q : ℂ × ℂ}
    (h1 : ‖q.1‖ < 1) (h2 : ‖q.2‖ < 1) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ (η i) q := by
  set D : Set (ℂ × ℂ) := closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1
  have hnd : ∀ y : ℂ × ℂ, ‖y.1‖ < 1 → ‖y.2‖ < 1 →
      D ∈ 𝓝 y ∧ Kirby.IsLocalDiffeomorphWithinAt (𝓡∂ 4) (η i) D y := fun y hy1 hy2 =>
    ⟨prod_mem_nhds
        (mem_of_superset (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hy1)) ball_subset_closedBall)
        (mem_of_superset (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hy2)) ball_subset_closedBall),
      (h.eventually_handle_diffeo i hy2).self_of_nhds
        ⟨mem_closedBall_zero_iff.2 hy1.le, mem_closedBall_zero_iff.2 hy2.le⟩⟩
  have hs : ∀ᶠ y in 𝓝 q, ContMDiffAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ (η i) y := by
    filter_upwards [(continuous_fst.norm.continuousAt.eventually_lt continuousAt_const h1 :
        ∀ᶠ y : ℂ × ℂ in 𝓝 q, ‖y.1‖ < 1),
      (continuous_snd.norm.continuousAt.eventually_lt continuousAt_const h2 :
        ∀ᶠ y : ℂ × ℂ in 𝓝 q, ‖y.2‖ < 1)] with y hy1 hy2
      using (hnd y hy1 hy2).2.1.contMDiffAt (hnd y hy1 hy2).1
  obtain ⟨hn, -, A, hA, hAb⟩ := hnd q h1 h2
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint hs ?_
  rw [(hA.hasMFDerivAt hn).mfderiv]
  exact hAb

/-- An interior point is in the open ball, on an open attaching region or in an open handle. -/
theorem interior_cases (h : IsHandleMaps o T g η) {x : W} (hx : (𝓡∂ 4).IsInteriorPoint x) :
    (∃ p : EuclideanSpace ℝ (Fin 4), ‖p‖ < 1 ∧ g p = x) ∨
      (∃ (i : Fin m) (t : ℝ) (b : ℂ), ‖b‖ < 1 ∧ g (T i (t, b)) = x) ∨
      ∃ (i : Fin m) (q : ℂ × ℂ), ‖q.1‖ ≤ 1 ∧ ‖q.2‖ < 1 ∧ η i q = x := by
  obtain ⟨φ, hg, hη, -⟩ := h
  have hnot : x ∉ φ '' Kirby.Trace.surgeredSphere (Kirby.attachingMap T) := fun hxs => by
    have hb : x ∈ (𝓡∂ 4).boundary W := by
      have := Kirby.image_surgeredSphere_subset_closure_boundary T φ hxs
      rw [TopManifold.boundary_eq_modelBoundary] at this
      exact ((𝓡∂ 4).isClosed_boundary (n := ∞) (by simp)).closure_subset this
    rw [← ModelWithCorners.compl_interior] at hb
    exact hb hx
  rcases Kirby.Trace.exists_ball_or_handle (Kirby.attachingMap T) (φ.symm x) with
    ⟨p, hp⟩ | ⟨i, q, hq⟩
  · have hgp : g p = x := by rw [hg p, hp, Homeomorph.apply_symm_apply]
    rcases (mem_closedBall_zero_iff.1 p.2).lt_or_eq with hlt | heq
    · exact Or.inl ⟨p, hlt, hgp⟩
    · by_cases hext : (⟨p, mem_sphere_zero_iff_norm.2 heq⟩ :
          sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈ T.exterior
      · exact absurd ⟨_, Or.inl ⟨_, (Kirby.exterior_attachingMap T).symm ▸ hext, rfl⟩,
          (hg p).symm.trans hgp⟩ hnot
      · rw [Knot.Tube.exterior, mem_compl_iff, not_not] at hext
        obtain ⟨i, ⟨t, b⟩, ⟨-, hb⟩, e⟩ := mem_iUnion.1 hext
        exact Or.inr (Or.inl ⟨i, t, b, mem_ball_zero_iff.1 hb,
          (congrArg g (congrArg Subtype.val e)).trans hgp⟩)
  · have hηq : η i ((q.1 : ℂ), (q.2 : ℂ)) = x := by rw [hη, hq, Homeomorph.apply_symm_apply]
    rcases (mem_closedBall_zero_iff.1 q.2.2).lt_or_eq with hlt | heq
    · exact Or.inr (Or.inr ⟨i, _, mem_closedBall_zero_iff.1 q.1.2, hlt, hηq⟩)
    · exact absurd ⟨_, Or.inr (mem_iUnion.2 ⟨i, q, heq, rfl⟩), (hη i q).symm.trans hηq⟩ hnot

/-- **Handle charts exist**, with flat discs as near as wished to the constant ones of the
handles: each is the graph of a smooth function which is constant on the rim.  In its handle the
chart is the map of the handle after a homeomorphism of the closed bidisc, which fixes the attaching
region and, off the corner, a neighbourhood of the free side. -/
theorem exists_handleChart_comp (h : IsHandleMaps o T g η) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (H : HandleChart o g η T)
      (B : Fin m → closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1 ≃ₜ
        closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1) (z : Fin m → ℂ → ℂ → ℂ),
      (∀ i q, ‖(q.2 : ℂ)‖ < 1 → H i (q.1, q.2) = η i ((B i q).1, (B i q).2)) ∧
      (∀ i q, ‖(q.1 : ℂ)‖ = 1 ∨ ‖(q.1 : ℂ)‖ ≤ ‖(q.2 : ℂ)‖ → B i q = q) ∧
      ∀ (i : Fin m) (p : ℂ), ‖p‖ < 1 →
        ContDiff ℝ ∞ (z i p) ∧ (∀ w, ‖w‖ = 1 → z i p w = p) ∧
        (∀ w, ‖z i p w‖ < 1 ∧ ‖z i p w - p‖ < δ ∧ ‖z i p w - p‖ < (1 - ‖p‖) ^ 2 / 4) ∧
        (fun w => H i (w, p)) '' closedBall (0 : ℂ) 1 =
          (fun w => η i (w, z i p w)) '' closedBall (0 : ℂ) 1 := by
  classical
  obtain ⟨V, Lg, hVo, hLg, hmemV, hinv, hseam⟩ := h.exists_seamInverse
  have hgerm : ∀ i, _ := fun i => h.exists_radialGerm i hVo hLg hmemV hinv hseam
  choose Ω M hΩ hM htΩ hfixM hcross hrel using hgerm
  have hfade : ∀ i, _ := fun i => exists_fadeToId (N := fun q => M i q - q) (hΩ i)
    ((hM i).sub contDiffOn_id) (htΩ i) (fun a b ha hb => by simp [hfixM i a b ha hb])
    (fun a b ha hb => by
      have hd : DifferentiableAt ℝ (M i) (a, b) :=
        ((hM i).contDiffAt ((hΩ i).mem_nhds (htΩ i a b ha hb))).differentiableAt (by simp)
      rw [fderiv_fun_sub hd differentiableAt_fun_id, fderiv_fun_id]
      simp only [sub_apply, ContinuousLinearMap.id_apply, Prod.fst_sub, inner_sub_right,
        real_inner_self_eq_norm_sq, ha, one_pow]
      linarith [hcross i a b ha hb]) hδ
  choose G hoff hGM hinjG hinj₂ hG using hfade
  have hfixG : ∀ i (a b : ℂ), ‖a‖ = 1 → ‖b‖ < 1 → G i (a, b) = (a, b) := fun i a b ha hb => by
    rw [(hGM i a b ha hb).self_of_nhds, hfixM i a b ha hb]
    simp
  have hstr : ∀ i, _ := fun i =>
    exists_straighten (fun q hq h => hoff i q hq ((min_le_left _ _).trans h)) (hfixG i) (hinjG i)
      (hinj₂ i) (hG i)
  choose S z hS hSG hz using hstr
  have hbi : ∀ i, _ := fun i => exists_bidiscHomeomorph (S := S i) (hoff i)
    (fun q hq => (hG i q.1 q.2 hq).2.2.2.2.1)
    (fun q hq => ⟨(hS i q hq).1, (hS i q hq).2.1, (hS i q hq).2.2.1.contMDiffAt.continuousAt,
      (hS i q hq).2.2.2.1, (hS i q hq).2.2.2.2.2⟩) (hSG i)
  choose B hB hBfix using hbi
  set Θ : Fin m → ℂ × ℂ → W := fun i q =>
    if ‖q.1‖ < 1 then η i (S i q) else g (radialTube T i q) with hΘ
  have hout : ∀ i (q : ℂ × ℂ), 1 ≤ ‖q.1‖ → Θ i q = g (radialTube T i q) := fun i q hq =>
    if_neg (not_lt.2 hq)
  have hSD : ∀ i (q : ℂ × ℂ), ‖q.1‖ ≤ 1 → ‖q.2‖ < 1 →
      S i q ∈ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1 := fun i q h1 h2 =>
    ⟨mem_closedBall_zero_iff.2 ((hS i q h2).2.2.2.1.2 h1),
      mem_closedBall_zero_iff.2 (hS i q h2).1.le⟩
  have hinn : ∀ i (q : ℂ × ℂ), ‖q.1‖ ≤ 1 → ‖q.2‖ < 1 → Θ i q = η i (S i q) := by
    intro i q h1 h2
    rcases h1.lt_or_eq with hlt | heq
    · exact if_pos hlt
    · rw [hout i q heq.ge, (hS i q h2).2.2.2.2.2 heq]
      obtain ⟨w, u⟩ := q
      rw [radialTube_of_norm_eq_one T i heq]
      exact (h.ball_eq_handle_iff (mem_sphere_zero_iff_norm.1 (T i (Complex.arg w, u)).2).le
        ⟨mem_closedBall_zero_iff.2 h1, mem_closedBall_zero_iff.2 h2.le⟩).2 ⟨heq, rfl⟩
  have hrad : ∀ i (q : ℂ × ℂ), 1 ≤ ‖q.1‖ → ‖q.1‖ < 2 →
      q ∈ radialDomain ∧ ‖radialTube T i q‖ ≤ 1 := fun i q h1 h2 =>
    ⟨⟨fun h0 => by rw [h0, norm_zero] at h1; linarith, h2⟩,
      by rw [norm_radialTube T i h2.le]; linarith⟩
  have hdiffeo : ∀ i, ∀ q ∈ handleDomain,
      IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ (Θ i) q := by
    rintro i ⟨w, u⟩ ⟨hw, hu⟩
    rw [mem_ball_zero_iff] at hw hu
    rcases lt_trichotomy ‖w‖ 1 with h1 | h1 | h1
    · obtain ⟨hu', -, hSd, -, hlt, -⟩ := hS i (w, u) hu
      refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq (IsLocalDiffeomorphAt.comp
        (hf := hSd) (hg := h.isLocalDiffeomorphAt_handle i (hlt.2 h1) hu')) ?_
      filter_upwards [continuous_fst.norm.continuousAt.eventually_lt continuousAt_const
        (show ‖((w, u) : ℂ × ℂ).1‖ < 1 from h1)] with y hy
      exact (if_pos hy).symm
    · -- across the attaching region
      obtain ⟨hx₀V, Φ, hΦx, hΦ⟩ := hseam i (Complex.arg w) u hu
      set q₀ : ℂ × ℂ := (w, u)
      set R := radialTube T i
      have hRq : R q₀ = T i (Complex.arg w, u) := radialTube_of_norm_eq_one T i h1 u
      have hdom : q₀ ∈ radialDomain := (hrad i q₀ h1.ge (by linarith)).1
      have hΦR : Φ (g (R q₀)) = R q₀ := by
        rw [← hΦ (by rwa [hRq])]
        exact hinv _ (by rw [hRq]; exact sphere_subset_closedBall (T i (Complex.arg w, u)).2)
          (by rwa [hRq])
      have htgt : R q₀ ∈ Φ.target := hΦR ▸ Φ.map_source (by rwa [hRq])
      refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq (IsLocalDiffeomorphAt.comp
        (g := Φ.symm) (hf := isLocalDiffeomorphAt_radialTube (T := T) i hdom)
        (hg := ⟨Φ.symm, htgt, fun _ _ => rfl⟩)) ?_
      obtain ⟨O₁, hO₁, hO₁eq⟩ := (continuousOn_iff'.1 (h.continuousOn_handle i)) (Φ.source ∩ V)
        (Φ.open_source.inter hVo)
      obtain ⟨O₂, hO₂, hO₂eq⟩ := (continuousOn_iff'.1 h.continuousOn_ball) (Φ.source ∩ V)
        (Φ.open_source.inter hVo)
      have hq₀D : q₀ ∈ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1 :=
        ⟨mem_closedBall_zero_iff.2 h1.le, mem_closedBall_zero_iff.2 hu.le⟩
      have hgη : g (R q₀) = η i q₀ := by
        have h' := (hinn i q₀ h1.le hu).symm.trans (hout i q₀ h1.ge)
        rw [(hS i q₀ hu).2.2.2.2.2 h1] at h'
        exact h'.symm
      have hq₀O : q₀ ∈ O₁ := ((Set.ext_iff.1 hO₁eq q₀).1 ⟨by
        show η i q₀ ∈ Φ.source ∩ V
        rw [← hgη, hRq]; exact ⟨hΦx, hx₀V⟩, hq₀D⟩).1
      have hp₀O : R q₀ ∈ O₂ := ((Set.ext_iff.1 hO₂eq (R q₀)).1 ⟨by
        show g (R q₀) ∈ Φ.source ∩ V
        rw [hRq]; exact ⟨hΦx, hx₀V⟩,
        by rw [hRq]; exact sphere_subset_closedBall (T i (Complex.arg w, u)).2⟩).1
      have hSc : ContinuousAt (S i) q₀ := (hS i q₀ hu).2.2.1.contMDiffAt.continuousAt
      have hS₀ : S i q₀ = q₀ := (hS i q₀ hu).2.2.2.2.2 h1
      filter_upwards [isOpen_radialDomain.mem_nhds hdom,
        (continuous_snd.norm.continuousAt.eventually_lt continuousAt_const
          (show ‖q₀.2‖ < 1 from hu) : ∀ᶠ y : ℂ × ℂ in 𝓝 q₀, ‖y.2‖ < 1),
        hSc.preimage_mem_nhds (hS₀.symm ▸ hO₁.mem_nhds hq₀O),
        hSc.preimage_mem_nhds (hS₀.symm ▸ (show Ω i ∈ 𝓝 q₀ from
          (hΩ i).mem_nhds (htΩ i w u h1 hu))),
        hSc.tendsto.eventually (hS₀.symm ▸ (show ∀ᶠ q in 𝓝 q₀, G i q = q + (M i q - q) from
          hGM i w u h1 hu)),
        (contDiffAt_radialTube hdom).continuousAt.preimage_mem_nhds (hO₂.mem_nhds hp₀O)]
        with y hyR hy2 hyO₁ hyΩ hyG hyO₂
      show Φ.symm (R y) = Θ i y
      rcases lt_or_ge ‖y.1‖ 1 with hy1 | hy1
      · rw [hinn i y hy1.le hy2]
        obtain ⟨-, hGy, -⟩ := hS i y hy2
        have hmem := ((Set.ext_iff.1 hO₁eq (S i y)).2 ⟨hyO₁, hSD i y hy1.le hy2⟩).1
        obtain ⟨-, -, hL⟩ := hrel i (S i y) hyΩ ((hS i y hy2).2.2.2.1.2 hy1.le)
        have hMy : M i (S i y) = y := by
          have : G i (S i y) = S i y + (M i (S i y) - S i y) := hyG
          rw [hGy, add_sub_cancel] at this
          exact this.symm
        rw [hMy] at hL
        show Φ.symm (radialTube T i y) = _
        rw [← hL, hΦ hmem.1]
        exact Φ.left_inv hmem.1
      · rw [hout i y hy1]
        have hyB : R y ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
          mem_closedBall_zero_iff.2 (hrad i y hy1 hyR.2).2
        have hmem := ((Set.ext_iff.1 hO₂eq (R y)).2 ⟨hyO₂, hyB⟩).1
        conv_lhs => rw [← hinv _ hyB hmem.2, hΦ hmem.1]
        exact Φ.left_inv hmem.1
    · refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq (IsLocalDiffeomorphAt.comp
        (hf := isLocalDiffeomorphAt_radialTube (T := T) i (hrad i (w, u) h1.le hw).1)
        (hg := h.isLocalDiffeomorphAt_ball (by
          rw [norm_radialTube T i (q := (w, u)) hw.le]; show 2 - ‖w‖ < 1; linarith))) ?_
      filter_upwards [continuousAt_const.eventually_lt continuous_fst.norm.continuousAt
        (show 1 < ‖((w, u) : ℂ × ℂ).1‖ from h1)] with y hy
      exact (hout i y hy.le).symm
  have hnot : ∀ i (w u : ℂ), ‖w‖ ≤ 1 → ‖u‖ < 1 →
      Θ i (w, u) ∉ g '' ball (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
    rintro i w u h1 h2 ⟨p, hp, e⟩
    rw [mem_ball_zero_iff] at hp
    rw [hinn i (w, u) h1 h2] at e
    obtain ⟨-, hpe⟩ := (h.ball_eq_handle_iff hp.le (hSD i (w, u) h1 h2)).1 e
    exact hp.ne (hpe ▸ mem_sphere_zero_iff_norm.1 (T i _).2)
  have hinj : ∀ i j, ∀ q ∈ handleDomain, ∀ q' ∈ handleDomain,
      Θ i q = Θ j q' → i = j ∧ q = q' := by
    rintro i j q ⟨hq1, hq2⟩ q' ⟨hq1', hq2'⟩ e
    rw [mem_ball_zero_iff] at hq1 hq2 hq1' hq2'
    rcases lt_or_ge ‖q.1‖ 1 with h1 | h1 <;> rcases lt_or_ge ‖q'.1‖ 1 with h1' | h1'
    · rw [hinn i q h1.le hq2, hinn j q' h1'.le hq2'] at e
      obtain ⟨rfl, e'⟩ := (h.handle_eq_handle_iff (hSD i q h1.le hq2) (hSD j q' h1'.le hq2')).1 e
      exact ⟨rfl, by rw [← (hS i q hq2).2.1, e', (hS i q' hq2').2.1]⟩
    · rw [hinn i q h1.le hq2, hout j q' h1'] at e
      exact absurd e.symm (h.ball_ne_handle (hrad j q' h1' hq1').2 (hSD i q h1.le hq2)
        ((hS i q hq2).2.2.2.2.1.2 h1))
    · rw [hout i q h1, hinn j q' h1'.le hq2'] at e
      exact absurd e (h.ball_ne_handle (hrad i q h1 hq1).2 (hSD j q' h1'.le hq2')
        ((hS j q' hq2').2.2.2.2.1.2 h1'))
    · rw [hout i q h1, hout j q' h1'] at e
      exact (radialTube_eq_iff T i (hrad i q h1 hq1).1 (hrad j q' h1' hq1').1).1
        (h.injOn_ball (mem_closedBall_zero_iff.2 (hrad i q h1 hq1).2)
          (mem_closedBall_zero_iff.2 (hrad j q' h1' hq1').2) e)
  have hint : ∀ i, ∀ q ∈ handleDomain, (𝓡∂ 4).IsInteriorPoint (Θ i q) := by
    rintro i q ⟨hq1, hq2⟩
    rw [mem_ball_zero_iff] at hq1 hq2
    rcases le_or_gt ‖q.1‖ 1 with h1 | h1
    · rw [hinn i q h1 hq2]
      exact h.isInteriorPoint_handle i ((hS i q hq2).2.2.2.1.2 h1) (hS i q hq2).1
    · rw [hout i q h1.le]
      have hd := h.isLocalDiffeomorphAt_ball (p := radialTube T i q)
        (by rw [norm_radialTube T i hq1.le]; linarith)
      refine (hd.contMDiffAt.mdifferentiableAt (by simp)).isInteriorPoint_of_surjective_mfderiv ?_
        BoundarylessManifold.isInteriorPoint
      rw [← hd.mfderivToContinuousLinearEquiv_coe (by simp)]
      exact (hd.mfderivToContinuousLinearEquiv (by simp)).surjective
  let H : HandleChart o g η T :=
    { toFun := Θ
      isLocalDiffeomorphAt' := hdiffeo
      injective' := hinj
      isInteriorPoint' := hint
      eq_radial' := fun i w u h1 _ _ => hout i (w, u) h1
      mem_handle' := fun i w u h1 h2 =>
        ⟨S i (w, u), hSD i (w, u) h1 h2, (hinn i (w, u) h1 h2).symm⟩
      notMem_ball' := hnot
      exists_of_isInteriorPoint' := fun x hx => by
        rcases h.interior_cases hx with ⟨p, hp, rfl⟩ | ⟨i, t, b, hb, rfl⟩ | ⟨i, q, h1, h2, rfl⟩
        · exact Or.inl ⟨p, mem_ball_zero_iff.2 hp, rfl⟩
        · refine Or.inr ⟨i, ((Circle.exp t : ℂ), b), ⟨mem_ball_zero_iff.2
            (by rw [(Circle.exp t).norm_coe]; norm_num), mem_ball_zero_iff.2 hb⟩, ?_⟩
          rw [hout i _ (Circle.exp t).norm_coe.ge, radialTube_of_norm_eq_one T i
            (Circle.exp t).norm_coe, T.apply_arg_exp]
        · obtain ⟨hG2, hSGq⟩ := hSG i q h2
          have hG1 : ‖(G i q).1‖ ≤ 1 := (hS i _ hG2).2.2.2.1.1 (by rwa [hSGq])
          exact Or.inr ⟨i, G i q, ⟨mem_ball_zero_iff.2 (by linarith), mem_ball_zero_iff.2 hG2⟩,
            by rw [hinn i _ hG1 hG2, hSGq]⟩ }
  refine ⟨H, B, z, fun i q hq => ?_, hBfix, fun i p hp => ?_⟩
  · exact (hinn i (q.1, q.2) (mem_closedBall_zero_iff.1 q.1.2) hq).trans
      (congrArg (η i) (hB i q hq).symm)
  obtain ⟨hz1, hz2, hz3, hz4⟩ := hz i p hp
  refine ⟨hz1, hz2, hz3, ?_⟩
  rw [Set.image_congr (g := fun w => η i (S i (w, p))) fun w hw =>
    hinn i (w, p) (mem_closedBall_zero_iff.1 hw) hp]
  have := congrArg (fun s => η i '' s) hz4
  simpa only [image_image] using this

/-- Handle charts exist with flat discs as near as wished to the constant ones of the handles. -/
theorem exists_handleChart (h : IsHandleMaps o T g η) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (H : HandleChart o g η T) (z : Fin m → ℂ → ℂ → ℂ), ∀ (i : Fin m) (p : ℂ), ‖p‖ < 1 →
      ContDiff ℝ ∞ (z i p) ∧ (∀ w, ‖w‖ = 1 → z i p w = p) ∧
      (∀ w, ‖z i p w‖ < 1 ∧ ‖z i p w - p‖ < δ ∧ ‖z i p w - p‖ < (1 - ‖p‖) ^ 2 / 4) ∧
      (fun w => H i (w, p)) '' closedBall (0 : ℂ) 1 =
        (fun w => η i (w, z i p w)) '' closedBall (0 : ℂ) 1 :=
  let ⟨H, _, z, _, _, hz⟩ := h.exists_handleChart_comp hδ
  ⟨H, z, hz⟩

/-- A 2-handlebody has a handle chart. -/
theorem nonempty_handleChart (h : IsHandleMaps o T g η) : Nonempty (HandleChart o g η T) :=
  let ⟨H, _⟩ := h.exists_handleChart one_pos
  ⟨H⟩

/-- For any multiplicities a 2-handlebody has a chart whose flat discs through the coordinates of
the strands are parallel cores. -/
theorem exists_handleChart_isCoreProfile (h : IsHandleMaps o T g η)
    {k : (Fin m → ℕ) × (Fin m → ℕ)} {δ : ℝ} (hδ : IsSeparating k δ) :
    ∃ (H : HandleChart o g η T) (z : Strand k → ℂ → ℂ), IsCoreProfile k z ∧ ∀ a : Strand k,
      (fun w => H a.1 (w, a.point)) '' closedBall (0 : ℂ) 1 =
        (fun w => η a.1 (w, z a w)) '' closedBall (0 : ℂ) 1 := by
  obtain ⟨H, z, hz⟩ := h.exists_handleChart hδ.1
  have hp : ∀ a : Strand k, ‖a.point‖ < 1 := fun a => by linarith [hδ.2.1 a, hδ.1]
  refine ⟨H, fun a => z a.1 a.point, ⟨δ, hδ, fun a => ?_, fun a w hw => ?_, fun a w _ => ?_⟩,
    fun a => (hz a.1 _ (hp a)).2.2.2⟩
  · exact ⟨(hz a.1 _ (hp a)).1.continuous.continuousOn, (hz a.1 _ (hp a)).1.contDiffOn⟩
  · exact (hz a.1 _ (hp a)).2.1 w (mem_sphere_zero_iff_norm.1 hw)
  · exact ((hz a.1 _ (hp a)).2.2.1 w).2.1

end Lasagna.IsHandleMaps

end
