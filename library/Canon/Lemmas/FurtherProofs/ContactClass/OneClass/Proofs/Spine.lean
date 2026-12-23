/-
The skeleton of a page as a Legendrian bouquet.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.Proofs.CommonPoint
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.Proofs.CutPage
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.Proofs.ReachingBook
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.Proofs.SkeletonDual
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.RadialCharts

/-!
# Legendrian spines of open books

An open book with strips has an adapted contact form for which the skeleton of a page consists of
Legendrian loops at a given point.  Near this point they are rays of a radial chart.

## Main definitions

* `FurtherProofs.ContactClass.IsSpine`: the loops and their properties.

## Main results

* `FurtherProofs.ContactClass.IsStripBook.exists_isSpine`: they exist.
-/

open Set Function Filter Topology ContactClass Manifold3 GaugeAnalysis.ContactExistence
open FarFloer.Contact
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {w : M} {n d : ℕ} {L : Knot.Link (𝓡 3) M n}
  {T : Knot.Tube L} {π : M → ℂ} {δ : ℝ} {F : Fin d → ℝ × ℝ → M}

/-- The form `α` is adapted to an open book with strips `F`, and the loops `K` at `w` are Legendrian
for it and make up the skeleton of a page.  Other Legendrian loops at `w` are moved off them, and
half twists lead from the book to every other book that has them among its Legendrian dual loops. -/
structure IsSpine (o : Manifold.Orientation (𝓡 3) M) (T : Knot.Tube L) (π : M → ℂ) (δ : ℝ)
    (F : Fin d → ℝ × ℝ → M) (w : M) (α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ)
    (K : Fin d → ℝ → M) : Prop where
  /-- The form is a contact form. -/
  isContactForm : IsContactForm o α
  /-- It is adapted to the open book. -/
  isAdapted : IsSupportingOpenBook.IsAdapted o L π α
  /-- The loops meet in one point only. -/
  isBouquet : IsBouquet w K
  /-- They are Legendrian. -/
  isLegendrianCurve : ∀ k, IsLegendrianCurve α (K k)
  /-- Other Legendrian curves are moved off the loops, if they meet them near `w` in `w` only. -/
  exists_isContactIsotopy : ∀ {m : ℕ} {γ : Fin m → ℝ → M}, (∀ l, IsLegendrianCurve α (γ l)) →
    (∀ᶠ x in 𝓝 w, (∃ k, ∃ u ∈ Icc (0 : ℝ) 1, K k u = x) → (∃ l, ∃ v ∈ Icc (0 : ℝ) 1, γ l v = x) →
      x = w) → ∃ Φ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, IsContactIsotopy α Φ ∧ (∀ᶠ x in 𝓝 w, ∀ t, Φ t x = x) ∧
        ∀ k, ∀ u ∈ Icc (0 : ℝ) 1, ∀ l, ∀ v ∈ Icc (0 : ℝ) 1, K k u = Φ 1 (γ l v) → K k u = w
  /-- Half twists lead to other books. -/
  reachesLoops : ∀ {n' d' : ℕ} {L' : Knot.Link (𝓡 3) M n'} {T' : Knot.Tube L'} {π' : M → ℂ} {δ' : ℝ}
    {F' : Fin d' → ℝ × ℝ → M} {g : Fin d' → ℝ → M} {i : Fin d → Fin d'} {ρ : Fin d → ℝ → ℝ},
    0 < d' → IsLegendrianBook o T' π' δ' F' w g α → Injective i →
    (∀ k, ContDiff ℝ ∞ (ρ k) ∧ (∀ u, 0 < deriv (ρ k) u) ∧ ρ k 0 = 0 ∧ ρ k 1 = 1) →
    (∀ k, ∀ u ∈ Icc (0 : ℝ) 1, g (i k) u = K k (ρ k u)) → ReachesLoops o T π δ F w π' g

/-- **The skeleton of a page** makes up a Legendrian spine, whose loops are rays of a radial chart
at the point. -/
theorem IsStripBook.exists_isSpine (hB : IsStripBook o T π δ F) (hL : ∀ x ∈ L.carrier, π x = 0)
    (hw : w ∈ openPage L π) (hwF : ∀ i, w ∉ F i '' (Icc 0 1 ×ˢ Icc (-1) 1)) :
    ∃ (α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) (C : ℝ) (Θ : ℝ × ℂ → M)
      (K : Fin d → ℝ → M) (a : Fin d × Bool → ℂ), IsSpine o T π δ F w α K ∧ IsRadialChart α w C Θ ∧
        IsStar K (fun z => Θ (0, z)) a := by
  obtain ⟨Q, b, hQ⟩ := hB.exists_isPageCut
  obtain ⟨T₁, H, P, _, _, _, _, _, _, j, e, Y, _, _, _, _, B, lam, φ, h, he, ⟨p₀, hp₀, hp₀B⟩, hskel,
    c, hc, hFB⟩ := exists_isBookPage_of_isPageCut hB.isOpenBook hB.pos hB.preservesOrientation
      hB.apply_tube hB.isStripSystem hQ hw hwF
  have : Nonempty P := ⟨p₀⟩
  obtain ⟨α, C, hα, hα', hpos, hrot, hW⟩ := h.exists_isSlabChart
  obtain ⟨K, hK, hKB⟩ := exists_isDualLoops_skeleton h he hB ⟨p₀, hp₀, hp₀B⟩ hc.1 hFB
  -- the slab chart with the seam `-1`
  have hW' := h.isSlabChart_turn hW (c := 0) (by norm_num)
  rw [show (⇑(H 0) : M → M) = id from funext h.turn_zero, Manifold.pullback_id'] at hW'
  have hpt : ∀ p, φ p ∈ B.skeleton → (j p ∉ (T₁.scale (1 / 2) (by norm_num)).closedTube ∧
      |seamAngle (-1) (π (j p))| < 1 / 4) ∧ seamAngle (-1) (π (j p)) = 0 ∧
        pageCoord π (fun t => H t) j φ (-1) (j p) = φ p := fun p hp => by
    have h1 : j p ∉ (T₁.scale (1 / 2) (by norm_num)).closedTube := fun h1 => hskel p hp
      (iUnion_mono (fun _ => image_mono (prod_mono_right Metric.ball_subset_closedBall))
        (T₁.closedTube_scale_subset_openTube _ (by norm_num [abs_of_pos]) h1))
    have h2 := notMem_binding h1
    have h3 : seamAngle (-1) (π (j p)) = 0 := by simp [angle_page h h2, seamAngle]
    exact ⟨⟨h1, by rw [h3]; norm_num⟩, h3, pageCoord_page h h2⟩
  have hKpt : ∀ i u, (K i u ∉ (T₁.scale (1 / 2) (by norm_num)).closedTube ∧
      |seamAngle (-1) (π (K i u))| < 1 / 4) ∧ seamAngle (-1) (π (K i u)) = 0 ∧
        pageCoord π (fun t => H t) j φ (-1) (K i u) = B.loop i (u - 1 / 2) := fun i u => by
    obtain ⟨p, hp, hpB⟩ := hKB i u
    rw [← hp, ← hpB]
    exact hpt p (hpB ▸ B.loop_mem_skeleton i _)
  have hwpt := hpt p₀ (hp₀B ▸ (B.mem_skeleton_iff he).2 (.inl rfl))
  rw [hp₀] at hwpt
  obtain ⟨Θ, hΘ, hΘB⟩ := IsBookPage.exists_isRadialChart hα h hW' hp₀ hp₀B hwpt.1.1
  -- the loops are Legendrian
  have hleg : ∀ i, IsLegendrianCurve α (K i) := fun i => ⟨hK.contMDiff i, fun u => by
    have hn := hW'.isOpen.mem_nhds (hKpt i u).1
    have hKu := (hK.contMDiff i u).mdifferentiableAt (by simp)
    have hτ := (hW'.contMDiffOn_fst.contMDiffAt hn).mdifferentiableAt (by simp)
    have hq := (hW'.contMDiffOn_snd.contMDiffAt hn).mdifferentiableAt (by simp)
    have h1 : (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun x => seamAngle (-1) (π x)) (K i u)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (K i) u (1 : ℝ))) = 0 := by
      refine (mfderiv_comp_apply u hτ hKu (1 : ℝ)).symm.trans ?_
      rw [show (fun x => seamAngle (-1) (π x)) ∘ K i = fun _ => 0 from
        funext fun u => (hKpt i u).2.1, mfderiv_const]
      rfl
    rw [hW'.apply_eq _ (hKpt i u).1, h1, mul_zero, zero_add]
    exact (congrArg (fun v => lam _ ![v]) (mfderiv_comp_apply u hq hKu (1 : ℝ))).symm.trans
      (h.isLiouville.apply_mfderiv_eq_zero (hq.comp u hKu) (hW'.height_pos _ (hKpt i u).1).le
        (mem_univ u) (PerfectSpace.univ_preperfect u (mem_univ u)) fun _ ⟨t, _, ht⟩ =>
          ht ▸ mem_of_eq_of_mem (hKpt i t).2.2 (B.loop_mem_skeleton i _)),
    hK.mfderiv_ne_zero i⟩
  refine ⟨α, C, Θ, K, endRay e, ⟨hα, hα', hK.isBouquet, hleg, fun {m γ} hγ hγw => ?_,
    fun {n' d' L' T' π' δ' F' g i ρ} hd' hB' hi hρ hgK => ?_⟩, hΘ, ?_⟩
  · obtain ⟨Φ, hΦ, hΦw, hΦA⟩ := hW'.exists_isContactIsotopy_skeleton h.isLiouville hα
      (A := ⋃ i, K i '' Icc 0 1)
      (isCompact_iUnion fun i => isCompact_Icc.image (hK.contMDiff i).continuous) (fun x hx => by
        obtain ⟨i, u, -, rfl⟩ := mem_iUnion.1 hx
        exact (hKpt i u).1) (c := 0) (fun x hx => by
        obtain ⟨i, u, -, rfl⟩ := mem_iUnion.1 hx
        exact ⟨(hKpt i u).2.1, mem_of_eq_of_mem (hKpt i u).2.2 (B.loop_mem_skeleton i _)⟩) hγ
      isCompact_Icc (hγw.mono fun x hx hxA => hx (by simpa using hxA))
    exact ⟨Φ, hΦ, hΦw, fun k u hu l v hv h1 =>
      h1.trans (hΦA l v hv (h1 ▸ mem_iUnion.2 ⟨k, u, hu, rfl⟩))⟩
  · refine hB'.reachesLoops hd' h he hα hα' hpos hrot hW hskel ⟨p₀, hp₀, hp₀B⟩ hB hL hw hwF
      (fun i s hs p hp => ?_) hK hKB hi hρ hgK
    obtain ⟨x, hx, hxB, -⟩ := hFB i s hs 0 (by norm_num) p hp
    exact mem_iUnion.2 ⟨i, _, ⟨hx, by simp⟩, hxB.symm⟩
  · have h0 : Tendsto (fun z : ℂ => ((0 : ℝ), z)) (𝓝 0) (𝓝 0) :=
      (continuous_const.prodMk continuous_id).tendsto' _ _ rfl
    have hsm : ∀ᶠ z : ℂ in 𝓝 0, ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 3) ∞ (fun z => Θ (0, z)) z :=
      (h0.eventually hΘ.contMDiffAt).mono fun z hz =>
        hz.comp z (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffAt
    have hΘw : Tendsto (fun z : ℂ => Θ (0, z)) (𝓝 0) (𝓝 w) := by
      have h1 := hsm.self_of_nhds.continuousAt.tendsto
      rwa [show Θ (0, 0) = w from hΘ.apply_zero] at h1
    refine ⟨hsm, ?_, injective_endRay he, fun p => norm_endRay p, fun i => ?_⟩
    · have h1 : HasFDerivAt (fun z : ℂ => ((0 : ℝ), z)) (ContinuousLinearMap.inr ℝ ℝ ℂ) 0 :=
        (ContinuousLinearMap.inr ℝ ℝ ℂ).hasFDerivAt
      have h2 := hΘ.isLocalDiffeomorphAt hα
      have h3 := HasMFDerivAt.comp (g := Θ) (0 : ℂ) (h2.mdifferentiableAt (by simp)).hasMFDerivAt
        h1.hasMFDerivAt
      exact fun v v' hv => (Prod.mk.inj ((h2.mfderivToContinuousLinearEquiv (by simp)).injective
        ((DFunLike.congr_fun h3.mfderiv v).symm.trans (hv.trans
          (DFunLike.congr_fun h3.mfderiv v'))))).2
    · have hray : ∀ b, Tendsto (fun u : ℝ => (u : ℂ) * endRay e (i, b)) (𝓝 0) (𝓝 0) := fun b =>
        Continuous.tendsto' (by fun_prop) _ _ (by simp)
      have hx : ∀ b, ∀ᶠ u : ℝ in 𝓝 0, ∀ x, (x ∉ (T₁.scale (1 / 2) (by norm_num)).closedTube ∧
          |seamAngle (-1) (π x)| < 1 / 4) ∧ seamAngle (-1) (π x) = 0 ∧
            pageCoord π (fun t => H t) j φ (-1) x = B.disc (u * endRay e (i, b)) →
              x = Θ (0, u * endRay e (i, b)) := fun b => by
        filter_upwards [(hray b).eventually (h0.eventually hΘB), (hray b).eventually
          (hΘw.eventually (hW'.isOpen.mem_nhds hwpt.1))] with u h1 h2 x hx
        exact hW'.injOn hx.1 h2 (Prod.ext (hx.2.1.trans h1.1.symm) (hx.2.2.trans h1.2.symm))
      filter_upwards [hx false, hx true, Metric.ball_mem_nhds (0 : ℝ) (show (0 : ℝ) < 1 / 4 by
        norm_num)] with u h1 h2 h3
      have h4 := B.loop_sub_half i (u := u) (by simpa using h3)
      exact ⟨h1 _ ⟨(hKpt i u).1, (hKpt i u).2.1, (hKpt i u).2.2.trans h4.1⟩,
        h2 _ ⟨(hKpt i _).1, (hKpt i _).2.1, (hKpt i _).2.2.trans h4.2⟩⟩

end FurtherProofs.ContactClass
