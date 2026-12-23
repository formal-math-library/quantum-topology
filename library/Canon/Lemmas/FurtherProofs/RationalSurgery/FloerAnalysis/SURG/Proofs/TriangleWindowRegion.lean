/-
The small triangle in a window of coordinates.
-/
import Canon.Lemmas.FloerAnalysis.HS.Proofs.TranslateRegion
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.TriangleStrands

/-!
# The triangle in a window

Let `G` be positive coordinates on a window of angles and heights and let a strand of a curve
family cross the axis in them.  A graph that increases through zero at `θ`, keeps its sign up to
the strand and is flat where it meets it bounds with the axis and the strand a region of a small
translate.  Nothing is asked of the graph outside the window, so it may be a wave in a sheared
band or the squeezed diagonal of the torus.

## Main results

* `FloerAnalysis.Surgery.exists_windowRegion_wedge`, `exists_windowRegion`: the region.
-/

noncomputable section

open Set Metric Filter Topology Function Complex HeegaardFloer HeegaardFloer.ClassMaslov
open HeegaardFloer.CurveFamily Manifold Manifold3 FloerAnalysis.HS
open scoped Manifold ContDiff Real

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Surgery

open _root_.FloerAnalysis
open FurtherProofs.RationalSurgery

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  [PreconnectedSpace S] {d : ℕ}

/-- **The triangle in a window is a wedge.**  It lies over `[L, R]` between the axis and the graph,
and its vertices are the crossing, `(θ, 0)` and a common point of the graph and the strand. -/
theorem exists_windowRegion_wedge {G : ℝ × ℝ → S} {lo hi L R ρ : ℝ}
    (hloc : ∀ p ∈ Ioo lo hi ×ˢ Ioo (-ρ) ρ, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ G p)
    (hinj : InjOn G (Ioo lo hi ×ˢ Ioo (-ρ) ρ))
    (hpos : ∀ p ∈ Ioo lo hi ×ˢ Ioo (-ρ) ρ, 0 < bandArea G (G p) p)
    (hlo : lo < L) (hhi : R < hi) {a : Fin d → Circle → S} (ha : IsCurveFamily a) {k : Fin d}
    {s₀ η r Ls : ℝ} {σ : ℝ → ℝ} (hσ : IsStrand G a k s₀ η r Ls σ) (hrρ : r < ρ)
    (hwin : Icc (s₀ - η) (s₀ + η) ⊆ Icc L R) {θ : ℝ} (hθ : θ ∈ Icc L R) (hside : η < |s₀ - θ|)
    {h : ℝ → ℝ} (hh : ContDiff ℝ 1 h) (h0 : h θ = 0) (hslope : 0 < deriv h θ)
    (hsign : ∀ s ∈ Icc L R, s ≠ θ → 0 < (s - θ) * h s) (hsmall : ∀ s ∈ Icc L R, |h s| < r)
    (hflat : ∀ s, |s - s₀| < η → |deriv h s| * Ls < 1) {β γ : Circle → S}
    (hβrun : ∀ s ∈ Icc L R, RunsAlong G β (s, 0) (1, 0))
    (hγrun : ∀ s ∈ Icc L R, RunsAlong G γ (s, h s) (1, deriv h s))
    (hβonly : ∀ p ∈ Icc L R ×ˢ Ioo (-r) r, G p ∈ range β → p.2 = 0)
    (hγonly : ∀ p ∈ Icc L R ×ˢ Ioo (-r) r, G p ∈ range γ → p.2 = h p.1)
    {p₁ : ℝ × ℝ} (hp₁ : |p₁.1 - s₀| < η) (hp₁' : |p₁.2| < r) (hp₁a : G p₁ ∈ range (a k))
    (hp₁γ : G p₁ ∈ range γ) :
    ∃ (E : Set S) (Φ : S → ℂ) (Ψ : ℂ → S) (φ : OpenPartialHomeomorph S ℂ),
      IsTranslateRegion (circleSet a) (a k) β γ (G '' wedge θ p₁.1 σ h) E Φ Ψ φ ∧
      G '' wedge θ p₁.1 σ h ⊆ G '' {p | p.1 ∈ Icc L R ∧ |p.2| ≤ |h p.1| ∧ |p.2| < r} ∧
      Ψ (-I) = G (s₀, 0) ∧ Ψ I = G p₁ ∧ Ψ (-1) = G (θ, 0) := by
  set W : Set (ℝ × ℝ) := Ioo lo hi ×ˢ Ioo (-ρ) ρ with hW
  have hr := hσ.height_pos
  set J : Set ℝ := Ioo (-r) r with hJ
  set B : Set (ℝ × ℝ) := Ioo (s₀ - η) (s₀ + η) ×ˢ J
  have hbox : ∀ {p : ℝ × ℝ}, |p.1 - s₀| < η → |p.2| < r → p ∈ B := fun {p} h1 h2 =>
    ⟨⟨by linarith [(abs_lt.1 h1).1], by linarith [(abs_lt.1 h1).2]⟩, abs_lt.1 h2⟩
  have hBI : B ⊆ Icc L R ×ˢ J := fun p hp => ⟨hwin (Ioo_subset_Icc_self hp.1), hp.2⟩
  have hIW : Icc L R ×ˢ J ⊆ W := fun p hp =>
    ⟨⟨hlo.trans_le hp.1.1, hp.1.2.trans_lt hhi⟩, by linarith [hp.2.1], by linarith [hp.2.2]⟩
  have hBW : B ⊆ W := hBI.trans hIW
  have hp₁B : p₁ ∈ B := hbox hp₁ hp₁'
  have hp₁2 : p₁.2 = h p₁.1 := hγonly p₁ (hBI hp₁B) hp₁γ
  have hp₁1 : p₁.1 = σ p₁.2 := hσ.only p₁ hp₁ hp₁' (mem_iUnion.2 ⟨k, hp₁a⟩)
  set s₁ := p₁.1 with hs₁
  have hseg : ∀ t ∈ J, ∀ p ∈ Icc (0 : ℝ) 1, θ + p * (σ t - θ) ∈ Icc L R := fun t ht p hp => by
    have hσt : σ t ∈ Icc L R := hwin ⟨by linarith [(abs_lt.1 (hσ.near t ht)).1],
      by linarith [(abs_lt.1 (hσ.near t ht)).2]⟩
    exact (convex_Icc L R).add_smul_sub_mem hθ hσt hp
  have hside' : ∀ t ∈ J, 0 < (s₁ - θ) * (σ t - θ) := fun t ht => by
    have h1 := abs_lt.1 (hσ.near t ht)
    have h2 := abs_lt.1 hp₁
    rcases le_or_gt θ s₀ with hle | hgt
    · rw [abs_of_nonneg (sub_nonneg.2 hle)] at hside
      exact mul_pos (by linarith) (by linarith)
    · rw [abs_of_neg (sub_neg.2 hgt)] at hside
      exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
  have hD : IsShapeData θ s₁ σ h J :=
    { convex := convex_Ioo _ _
      zero_mem := ⟨by linarith, hr⟩
      top_mem := abs_lt.1 (hp₁2 ▸ hp₁')
      zero := h0
      corner := by rw [← hp₁2]; exact hp₁1.symm
      diff_strand := hσ.differentiableAt
      side := hside'
      diff_graph := fun t _ p _ => (hh.differentiable one_ne_zero) _
      pos := fun t ht p hp => by
        have hd := hside' t ht
        have hne : σ t - θ ≠ 0 := fun e => by simp [e] at hd
        have hs := hsign _ (hseg t ht p ⟨hp.1.le, hp.2⟩) (by simpa using mul_ne_zero hp.1.ne' hne)
        rw [add_sub_cancel_left] at hs
        by_contra hneg
        nlinarith [mul_pos hd hs, mul_nonneg (mul_nonneg hp.1.le (sq_nonneg (σ t - θ)))
          (neg_nonneg.2 (not_lt.1 hneg))]
      height_mem := fun t ht p hp => abs_lt.1 (hsmall _ (hseg t ht p hp))
      flat := fun t ht => by
        rw [abs_mul]
        exact (mul_le_mul_of_nonneg_left (hσ.deriv_le t ht) (abs_nonneg _)).trans_lt
          (hflat _ (hσ.near t ht)) }
  have hwedge : ∀ p ∈ wedge θ s₁ σ h, p.1 ∈ Icc L R ∧ p.2 ∈ J ∧ |p.2| ≤ |h p.1| := fun p hp => by
    obtain ⟨t, ht, p', hp', e, hp2, hle⟩ := hD.exists_of_mem_wedge hp
    exact ⟨e ▸ hseg t ht p' hp', hp2, hle⟩
  have hsubI : wedge θ s₁ σ h ⊆ Icc L R ×ˢ J := fun p hp => ⟨(hwedge p hp).1, (hwedge p hp).2.1⟩
  have hG1 : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) 1 G W := fun p hp =>
    ((hloc p hp).contMDiffAt.of_le (by simp)).contMDiffWithinAt
  have hBo : IsOpen (G '' B) := by
    refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨Φ₀, hp₀, hev⟩ := hloc p (hBW hp)
    have hev' : G =ᶠ[𝓝 p] Φ₀ := Filter.eventually_of_mem (Φ₀.open_source.mem_nhds hp₀) hev
    rw [hev hp₀]
    refine Filter.mem_of_superset ((Φ₀.open_source.inter (isOpen_Ioo.prod isOpen_Ioo)).mem_nhds
      ⟨hp₀, hp⟩ |> fun hm => Φ₀.toOpenPartialHomeomorph.image_mem_nhds hp₀ hm) ?_
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨q, hq.2, hev hq.1⟩
  set V := G '' B
  obtain ⟨Φ, Ψ, pos, hR, hc, hmaps, hΨ, hx, hv, hy, hright, hupper, hlower⟩ :=
    exists_wedgeRegion (isOpen_Ioo.prod isOpen_Ioo) hG1 hinj hpos hD (hsubI.trans hIW)
      (A := range (a k) ∩ V) (B := range β ∪ range γ)
      (fun p hp hpA => by
        obtain ⟨q, hq, hqp⟩ := hpA.2
        obtain rfl := hinj (hBW hq) (hIW (hsubI hp)) hqp
        exact hσ.only q (abs_lt.2 ⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩) (abs_lt.2 hq.2)
          (mem_iUnion.2 ⟨k, hpA.1⟩))
      fun p hp hpB => hpB.imp (hβonly p (hsubI hp)) (hγonly p (hsubI hp))
  -- the short side
  set E : Set S := Ψ '' (closedBall 0 1 ∩ {z : ℂ | ‖z‖ = 1 ∧ 0 ≤ z.re})
  have hEpos : ∀ q ∈ E, ∃ p ∈ wedge θ s₁ σ h, G p = q ∧ p.2 ∈ J ∧ p.1 = σ p.2 := by
    rintro _ ⟨z, ⟨hz, hz1, hre⟩, rfl⟩
    exact ⟨pos z, hmaps hz, (hΨ z hz).symm, hright z hz1 hre⟩
  have hEA : E ⊆ range (a k) ∩ V := fun q hq => by
    obtain ⟨p, -, rfl, ht, e⟩ := hEpos q hq
    have hmem := hσ.mem _ ht
    rw [← e] at hmem
    exact ⟨hmem, p, hbox (e ▸ hσ.near _ ht) (abs_lt.2 ht), rfl⟩
  -- a chart and the directions
  obtain ⟨L₂, hL₂, hL₂'⟩ : ∃ L₂, lo < L₂ ∧ L₂ < L := exists_between hlo
  obtain ⟨R₂, hR₂, hR₂'⟩ : ∃ R₂, R < R₂ ∧ R₂ < hi := exists_between hhi
  obtain ⟨r₂, hr₂, hr₂'⟩ : ∃ r₂, r < r₂ ∧ r₂ < ρ := exists_between hrρ
  have hKW : Icc L₂ R₂ ×ˢ Icc (-r₂) r₂ ⊆ W := fun p hp =>
    ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, by linarith [hp.2.1], by linarith [hp.2.2]⟩
  have hLR : L ≤ R := hθ.1.trans hθ.2
  obtain ⟨φ, hφ, hsrc⟩ := Isotopy.exists_chart_of_injOn (G := G)
    (K := Icc L₂ R₂ ×ˢ Icc (-r₂) r₂) (isCompact_Icc.prod isCompact_Icc)
    ((convex_Icc _ _).prod (convex_Icc _ _))
    ⟨(L, 0), by rw [interior_prod_eq, interior_Icc, interior_Icc]; constructor <;> constructor <;>
      linarith⟩
    (hG1.continuousOn.mono hKW) (hinj.mono hKW)
  rw [interior_prod_eq, interior_Icc, interior_Icc] at hsrc
  have hPO : Icc L R ×ˢ Icc (-r) r ⊆ Ioo L₂ R₂ ×ˢ Ioo (-r₂) r₂ := fun p hp =>
    ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, by linarith [hp.2.1], by linarith [hp.2.2]⟩
  have hsubP : wedge θ s₁ σ h ⊆ Icc L R ×ˢ Icc (-r) r := fun p hp =>
    ⟨(hsubI hp).1, Ioo_subset_Icc_self (hsubI hp).2⟩
  have hdir := exists_wedgeDirections hφ (isOpen_Ioo.prod isOpen_Ioo) hPO
    (isCompact_Icc.prod isCompact_Icc) ((convex_Icc _ _).prod (convex_Icc _ _))
    (hG1.mono (Subset.trans (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self) hKW))
    (mapsTo_iff_image_subset.2 hsrc) (fun p hp => hpos p (hKW ((hPO.trans
      (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)) hp)))
    hD hsubP hc hmaps hΨ hv hy hright hupper hlower hσ.deriv_continuousOn
    hh.continuous_deriv_one.continuousOn hslope (α := a k) (β := β) (γ := γ)
    (fun p _ hp e => by
      obtain ⟨u, hu⟩ := hσ.mem _ hp
      obtain ⟨q, μ, hμ, hq, hq0, hev⟩ := hσ.velocity _ hp u hu
      have ep : ((σ p.2, p.2) : ℝ × ℝ) = p := Prod.ext e.symm rfl
      exact ⟨u, by rw [← ep]; exact hu, q, μ, hμ, by simpa using hq, hq0.trans ep, hev⟩)
    (fun p hp hp0 => by
      have := hβrun p.1 (hwedge p hp).1
      rwa [show (p.1, (0 : ℝ)) = p from Prod.ext rfl hp0.symm] at this)
    fun p hp hph => by
      have := hγrun p.1 (hwedge p hp).1
      rwa [show (p.1, h p.1) = p from Prod.ext rfl hph.symm] at this
  refine ⟨E, Φ, Ψ, φ,
    ⟨{ hR with side_right := fun q hq hqE => hR.side_right q hq (hEA hqE) }, ?_,
      fun q hq => ?_, ?_, ?_, hφ, ?_, hdir⟩,
    ?_, ?_, ?_, ?_⟩
  · exact (((isCompact_closedBall (0 : ℂ) 1).inter_right
      ((isClosed_eq continuous_norm continuous_const).inter
        (isClosed_le continuous_const Complex.continuous_re)))).image_of_continuousOn
      (hR.inv_continuousOn.mono inter_subset_left)
  · obtain ⟨p, hp, rfl, -⟩ := hEpos q hq
    exact ⟨(hEA hq).1, mem_image_of_mem G hp⟩
  · exact mem_image_of_mem Ψ ⟨by simp, by simp, by simp⟩
  · have hclosed : IsClosed (circleSet a) :=
      isClosed_iUnion_of_finite fun j => (isCompact_range (ha.continuous j)).isClosed
    have hVo : IsOpen (V \ ⋃ j ∈ ({k}ᶜ : Set (Fin d)), range (a j)) :=
      hBo.sdiff ((toFinite _).isClosed_biUnion fun j _ =>
        (isCompact_range (ha.continuous j)).isClosed)
    have hK : IsClosed (G '' wedge θ s₁ σ h) := (hR.image_eq ▸
      (isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn hR.inv_continuousOn).isClosed
    rw [show (circleSet a ∩ G '' wedge θ s₁ σ h) \ E =
      (circleSet a ∩ G '' wedge θ s₁ σ h) ∩ (V \ ⋃ j ∈ ({k}ᶜ : Set (Fin d)), range (a j))ᶜ from ?_]
    · exact (hclosed.inter hK).inter hVo.isClosed_compl
    ext q
    refine ⟨fun ⟨hq, hqE⟩ => ⟨hq, fun ⟨hqV, hqo⟩ => hqE ?_⟩, fun ⟨hq, hqV⟩ => ⟨hq, fun hqE => ?_⟩⟩
    · obtain ⟨j, hj⟩ := mem_iUnion.1 hq.1
      obtain rfl : j = k := by
        by_contra hjk
        exact hqo (mem_biUnion (show j ∈ ({k}ᶜ : Set (Fin d)) from hjk) hj)
      obtain ⟨h1, h2⟩ := hR.side_right q hq.2 ⟨hj, hqV⟩
      exact ⟨Φ q, ⟨hR.mapsTo hq.2, h1, h2⟩, hR.left_inv q hq.2⟩
    · refine hqV ⟨(hEA hqE).2, fun hqo => ?_⟩
      obtain ⟨j, hjk, hj⟩ := mem_iUnion₂.1 hqo
      exact disjoint_left.1 (ha.disjoint (show j ≠ k from hjk)) hj (hEA hqE).1
  · rintro _ ⟨p, hp, rfl⟩
    exact hsrc ⟨p, hPO (hsubP hp), rfl⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact ⟨p, ⟨(hwedge p hp).1, (hwedge p hp).2.2, abs_lt.2 (hwedge p hp).2.1⟩, rfl⟩
  · rw [hΨ _ (by simp), hx, hσ.zero]
  · rw [hΨ _ (by simp), hv, ← hp₁2]
  · rw [hΨ _ (by simp), hy]

/-- **The triangle in a window.**  It lies over `[L, R]` between the axis and the graph, and its
vertices are the crossing, `(θ, 0)` and a common point of the graph and the strand. -/
theorem exists_windowRegion {G : ℝ × ℝ → S} {lo hi L R ρ : ℝ}
    (hloc : ∀ p ∈ Ioo lo hi ×ˢ Ioo (-ρ) ρ, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ G p)
    (hinj : InjOn G (Ioo lo hi ×ˢ Ioo (-ρ) ρ))
    (hpos : ∀ p ∈ Ioo lo hi ×ˢ Ioo (-ρ) ρ, 0 < bandArea G (G p) p)
    (hlo : lo < L) (hhi : R < hi) {a : Fin d → Circle → S} (ha : IsCurveFamily a) {k : Fin d}
    {s₀ η r Ls : ℝ} {σ : ℝ → ℝ} (hσ : IsStrand G a k s₀ η r Ls σ) (hrρ : r < ρ)
    (hwin : Icc (s₀ - η) (s₀ + η) ⊆ Icc L R) {θ : ℝ} (hθ : θ ∈ Icc L R) (hside : η < |s₀ - θ|)
    {h : ℝ → ℝ} (hh : ContDiff ℝ 1 h) (h0 : h θ = 0) (hslope : 0 < deriv h θ)
    (hsign : ∀ s ∈ Icc L R, s ≠ θ → 0 < (s - θ) * h s) (hsmall : ∀ s ∈ Icc L R, |h s| < r)
    (hflat : ∀ s, |s - s₀| < η → |deriv h s| * Ls < 1) {β γ : Circle → S}
    (hβrun : ∀ s ∈ Icc L R, RunsAlong G β (s, 0) (1, 0))
    (hγrun : ∀ s ∈ Icc L R, RunsAlong G γ (s, h s) (1, deriv h s))
    (hβonly : ∀ p ∈ Icc L R ×ˢ Ioo (-r) r, G p ∈ range β → p.2 = 0)
    (hγonly : ∀ p ∈ Icc L R ×ˢ Ioo (-r) r, G p ∈ range γ → p.2 = h p.1)
    {p₁ : ℝ × ℝ} (hp₁ : |p₁.1 - s₀| < η) (hp₁' : |p₁.2| < r) (hp₁a : G p₁ ∈ range (a k))
    (hp₁γ : G p₁ ∈ range γ) :
    ∃ (K E : Set S) (Φ : S → ℂ) (Ψ : ℂ → S) (φ : OpenPartialHomeomorph S ℂ),
      IsTranslateRegion (circleSet a) (a k) β γ K E Φ Ψ φ ∧
      K ⊆ G '' {p | p.1 ∈ Icc L R ∧ |p.2| ≤ |h p.1| ∧ |p.2| < r} ∧
      Ψ (-I) = G (s₀, 0) ∧ Ψ I = G p₁ ∧ Ψ (-1) = G (θ, 0) := by
  obtain ⟨E, Φ, Ψ, φ, h⟩ := exists_windowRegion_wedge hloc hinj hpos hlo hhi ha hσ hrρ hwin hθ
    hside hh h0 hslope hsign hsmall hflat hβrun hγrun hβonly hγonly hp₁ hp₁' hp₁a hp₁γ
  exact ⟨_, E, Φ, Ψ, φ, h⟩

end FurtherProofs.RationalSurgery.FloerAnalysis.Surgery

end
