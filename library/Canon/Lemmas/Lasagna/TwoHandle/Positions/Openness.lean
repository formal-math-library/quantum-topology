/-
Transversality to fixed cocores is open in the time of an isotopy.
-/
import Canon.Lemmas.Lasagna.TwoHandle.Exists.Interior
import Canon.Lemmas.Lasagna.TwoHandle.Fold.Generic
import Canon.Lemmas.Lasagna.TwoHandle.Isotopy
import Canon.Lemmas.Lasagna.TwoHandle.Positions.SmallBalls

/-!
# Openness of transversality

Read in a patch, the stages of an isotopy near a given one have first coordinates depending
smoothly on time and parameter, and surjectivity of their differentials is open.  The stages
sweep out a compact set of interior points, so transversality to fixed cocores is open in time.

## Main results

* `Lasagna.Filling.exists_stage`: the stages of an isotopy are fillings.
* `Lasagna.HandleChart.eventually_isTransverse`: openness.
-/

open scoped Manifold ContDiff Topology
open Metric Set Function Filter

noncomputable section

namespace Lasagna

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {T : Knot.Tube L} {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] [T2Space W] {o : Manifold.Orientation (𝓡∂ 4) W}
  {ι : Type} [Finite ι] {Ls : ι → SphereLink}

/-- The stage at the time `u` of an isotopy which fixes the boundary is a filling. -/
theorem Filling.exists_stage (F : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) Ls)
    {ψ : ℝ → W ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ W}
    (hψ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 4)) (𝓡∂ 4) ∞ fun q : ℝ × W => ψ q.1 q.2)
    (h0 : ∀ x, ψ 0 x = x) (hb : ∀ u, ∀ x ∈ (𝓡∂ 4).boundary W, ψ u x = x) (u : ℝ) :
    ∃ F' : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) Ls,
      (∀ j, ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
        ψ u ((F.ball j).toFun p) = (F'.ball j).toFun p) ∧
      ψ u '' F.surface.carrier = F'.surface.carrier ∧
      Prod.map (tangentMap (𝓡∂ 4) (𝓡∂ 4) (ψ u)) (tangentMap (𝓡∂ 4) (𝓡∂ 4) (ψ u)) ''
        F.surface.frames = F'.surface.frames ∧
      tangentMap (𝓡∂ 4) (𝓡∂ 4) (ψ u) '' F.surface.normal = F'.surface.normal := by
  obtain ⟨F', ⟨-, -, -, h1, h2, h3, h4⟩, -⟩ := F.exists_isIsotopyTo
    (ψ := fun t => ψ (t * u))
    (hψ.comp (((contDiff_id.mul contDiff_const).contMDiff.comp contMDiff_fst).prodMk
      contMDiff_snd)) (fun x => by simp only [zero_mul, h0]) fun t x hx => hb _ x hx
  exact ⟨F', by simpa only [one_mul] using h1, by simpa only [one_mul] using h2,
    by simpa only [one_mul] using h3, by simpa only [one_mul] using h4⟩

namespace HandleChart

variable {g : EuclideanSpace ℝ (Fin 4) → W} {η : Fin m → ℂ × ℂ → W} {H : HandleChart o g η T}

omit [T2Space W] in
/-- A plane which is the chart image of one whose first coordinate is everything spans the
tangent space together with the plane of a disc `w = const`. -/
theorem span_sup_eq_top_of_surjective {i : Fin m} {x : ℂ × ℂ} (hx : x ∈ handleDomain)
    {v₁ v₂ : EuclideanSpace ℝ (Fin 4)} {M : ℝ × ℝ →L[ℝ] ℂ × ℂ}
    (hspan : Submodule.span ℝ ({v₁, v₂} : Set (EuclideanSpace ℝ (Fin 4))) =
      Submodule.span ℝ (range fun v : ℝ × ℝ =>
        ((H.push i x (M v)).snd : EuclideanSpace ℝ (Fin 4))))
    (hM : Surjective fun v => (M v).1) :
    Submodule.span ℝ ({v₁, v₂} : Set (EuclideanSpace ℝ (Fin 4))) ⊔
      Submodule.span ℝ (range fun v : ℂ =>
        ((H.push i x (0, v)).snd : EuclideanSpace ℝ (Fin 4))) = ⊤ := by
  rw [hspan, Submodule.eq_top_iff']
  intro y
  obtain ⟨q, rfl⟩ := (H.bijective_mfderiv i hx).2 y
  obtain ⟨v, hv⟩ := hM q.1
  refine Submodule.mem_sup.2 ⟨_, Submodule.subset_span ⟨v, rfl⟩, _,
    Submodule.subset_span ⟨q.2 - (M v).2, rfl⟩, ?_⟩
  refine (map_add (mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) (H i) x) (M v) (0, q.2 - (M v).2)).symm.trans ?_
  exact congrArg _ (Prod.ext (by simpa using hv) (by simp))

omit [T2Space W] in
/-- The differential of a diffeomorphism on a pushed vector, read through the chart. -/
theorem mfderiv_push_of_comp (φ : W ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ W) {i : Fin m} {f G : ℝ × ℝ → ℂ × ℂ}
    {p : ℝ × ℝ} (hf : DifferentiableAt ℝ f p) (hG : DifferentiableAt ℝ G p)
    (hp : f p ∈ handleDomain) (he : (H i ∘ G) =ᶠ[𝓝 p] (φ ∘ (H i ∘ f))) {x : ℂ × ℂ}
    (hx : x ∈ handleDomain) (hGx : G p = x) (v : ℝ × ℝ) :
    mfderiv (𝓡∂ 4) (𝓡∂ 4) φ (H i (f p))
        ((H.push i (f p) (fderiv ℝ f p v)).snd : EuclideanSpace ℝ (Fin 4)) =
      ((H.push i x (fderiv ℝ G p v)).snd : EuclideanSpace ℝ (Fin 4)) := by
  subst hGx
  have hHd : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) (H i) (G p) :=
    (H.isLocalDiffeomorphAt' i _ hx).mdifferentiableAt (by simp)
  have hH0 : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) (H i) (f p) :=
    (H.isLocalDiffeomorphAt' i _ hp).mdifferentiableAt (by simp)
  have h1 := mfderiv_comp_apply p hHd hG.mdifferentiableAt v
  have h2 := mfderiv_comp_apply p (φ.mdifferentiable (by simp) _)
    (hH0.comp p hf.mdifferentiableAt) v
  have h3 := mfderiv_comp_apply p hH0 hf.mdifferentiableAt v
  rw [mfderiv_eq_fderiv] at h1 h3
  rw [h3] at h2
  exact (h1.symm.trans ((DFunLike.congr_fun he.mfderiv_eq v).trans h2)).symm

/-- **Openness at one point of a stage.** -/
theorem eventually_transversePoint_map (F : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) Ls)
    {φ : ℝ → W ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ W}
    (hφ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 4)) (𝓡∂ 4) ∞ fun q : ℝ × W => φ q.1 q.2) {u₀ : ℝ}
    (hφ0 : ∀ x, φ u₀ x = x) {i : Fin m} {x₀ : ℂ × ℂ} (hx₀ : x₀ ∈ handleDomain)
    (hoff : ∀ j, H i x₀ ∉ (F.ball j).image) (hT : H.TransversePoint i x₀ F.surface.frames) :
    ∀ᶠ q : ℝ × W in 𝓝 (u₀, H i x₀), ∀ x ∈ handleDomain, φ q.1 q.2 = H i x →
      q.2 ∈ F.surface.carrier → H.TransversePoint i x
        (Prod.map (tangentMap (𝓡∂ 4) (𝓡∂ 4) (φ q.1)) (tangentMap (𝓡∂ 4) (𝓡∂ 4) (φ q.1)) ''
          F.surface.frames) := by
  classical
  by_cases hc : H i x₀ ∈ F.surface.carrier
  swap
  · filter_upwards [(continuousAt_snd (p := (u₀, H i x₀))).preimage_mem_nhds
      (F.surface.isCompact_carrier'.isClosed.isOpen_compl.mem_nhds hc)] with q hq x _ _ h
    exact absurd h hq
  obtain ⟨O, f, hf, p₀, hp₀, rfl⟩ := exists_isPatch F hx₀ hc hoff
  let inv : W → ℂ × ℂ := invFunOn (H i) handleDomain
  let Φ : ℝ × ℝ × ℝ → ℂ × ℂ := fun a => inv (φ a.1 (H i (f a.2)))
  have hinv : ∀ x ∈ handleDomain, ContMDiffAt (𝓡∂ 4) 𝓘(ℝ, ℂ × ℂ) ∞ inv (H i x) ∧ inv (H i x) = x :=
    fun x hx => ⟨(Manifold.isLocalDiffeomorphAt_invFunOn isOpen_domain (H.injOn_apply i) hx
      (H.isLocalDiffeomorphAt' i x hx)).contMDiffAt, (H.injOn_apply i).leftInvOn_invFunOn hx⟩
  have hHf : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 4) ∞ (fun p => H i (f p)) O :=
    (H.contMDiffOn_apply i).comp hf.contDiffOn.contMDiffOn hf.mapsTo
  have hG : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 4) ∞
      (fun a : ℝ × ℝ × ℝ => φ a.1 (H i (f a.2))) (univ ×ˢ O) :=
    hφ.comp_contMDiffOn ((contDiff_fst.contMDiff.contMDiffOn).prodMk
      (hHf.comp contDiff_snd.contMDiff.contMDiffOn fun a ha => ha.2))
  let D : Set (ℝ × ℝ × ℝ) :=
    univ ×ˢ O ∩ (fun a => φ a.1 (H i (f a.2))) ⁻¹' (H i '' handleDomain)
  have hD : IsOpen D := hG.continuousOn.isOpen_inter_preimage (isOpen_univ.prod hf.isOpen)
    (H.isOpen_image i isOpen_domain subset_rfl)
  have hΦ : ContDiffOn ℝ ∞ Φ D := by
    intro a ha
    obtain ⟨x, hx, e⟩ := ha.2
    refine (contMDiffAt_iff_contDiffAt.1 ?_).contDiffWithinAt
    exact (e ▸ (hinv x hx).1 :).comp a
      (hG.contMDiffAt ((isOpen_univ.prod hf.isOpen).mem_nhds ha.1))
  have ha₀ : (u₀, p₀) ∈ D := ⟨⟨trivial, hp₀⟩, f p₀, hx₀, (hφ0 _).symm⟩
  -- the differential in the parameter
  let inr : ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ := ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)
  let Λ : ℝ × ℝ × ℝ → ℝ × ℝ →L[ℝ] ℂ := fun a =>
    (ContinuousLinearMap.fst ℝ ℂ ℂ).comp ((fderiv ℝ Φ a).comp inr)
  have hpart : ∀ a ∈ D, fderiv ℝ (fun p => Φ (a.1, p)) a.2 = (fderiv ℝ Φ a).comp inr  :=
      fun a ha => by
    have h1 : HasFDerivAt Φ (fderiv ℝ Φ a) (a.1, a.2) :=
      ((hΦ.contDiffAt (hD.mem_nhds ha)).differentiableAt (by simp)).hasFDerivAt
    exact (h1.comp a.2 (hasFDerivAt_prodMk_right a.1 a.2)).fderiv
  have hΛ : ContinuousOn Λ D :=
    continuousOn_const.clm_comp ((hΦ.continuousOn_fderiv_of_isOpen hD (by simp)).clm_comp
      continuousOn_const)
  have h₀ : Surjective (Λ (u₀, p₀)) := by
    obtain ⟨Q, hQ, hQp⟩ := F.surface.exists_mem_frames hc
    have hs := (hf.span_sup_eq_top_iff hQ hp₀ hQp).1 (hT Q hQ hQp)
    have he : (fun p => Φ (u₀, p)) =ᶠ[𝓝 p₀] f := by
      filter_upwards [hf.isOpen.mem_nhds hp₀] with p hp
      show inv (φ u₀ (H i (f p))) = f p
      rw [hφ0]
      exact (hinv _ (hf.mapsTo hp)).2
    have e := hpart _ ha₀
    rw [he.fderiv_eq] at e
    intro w
    obtain ⟨v, hv⟩ := hs w
    refine ⟨v, ?_⟩
    show ((fderiv ℝ Φ (u₀, p₀)).comp inr v).1 = w
    rw [← e]
    exact hv
  obtain ⟨U, hU, O', hO', hUO⟩ := mem_nhds_prod_iff.1 (inter_mem (hD.mem_nhds ha₀)
    ((hΛ.continuousAt (hD.mem_nhds ha₀)).preimage_mem_nhds
      (eventually_surjective_of_surjective h₀)))
  obtain ⟨O₁, hO₁, hO₁o, hp₁⟩ := _root_.mem_nhds_iff.1 (inter_mem hO' (hf.isOpen.mem_nhds hp₀))
  obtain ⟨Ω, hΩ, hΩe⟩ := hf.exists_open O₁ (fun p hp => (hO₁ hp).2) hO₁o
  have hnear : H i '' (Ω ∩ handleDomain) ∈ 𝓝 (H i (f p₀)) :=
    (H.isOpen_image i (hΩ.inter isOpen_domain) inter_subset_right).mem_nhds
      ⟨f p₀, ⟨(hΩe.subset ⟨p₀, hp₁, rfl⟩).1, hx₀⟩, rfl⟩
  rw [nhds_prod_eq]
  filter_upwards [Filter.prod_mem_prod hU hnear]
  rintro ⟨u, y⟩ ⟨hu, x', ⟨hxΩ, hxd⟩, rfl⟩ x hx hxy hy
  obtain ⟨p, hp, rfl⟩ := hΩe.symm.subset ⟨hxΩ, hxd, hy⟩
  obtain ⟨hpD, hsurj⟩ := hUO (Set.mk_mem_prod hu (hO₁ hp).1)
  have hΦx : Φ (u, p) = x := by
    show inv (φ u (H i (f p))) = x
    rw [hxy]
    exact (hinv x hx).2
  rintro _ ⟨Q, hQ, rfl⟩ hQp
  have hpr := F.surface.proj_eq_of_mem_frames hQ
  obtain ⟨⟨y', v₁⟩, ⟨y'', v₂⟩⟩ := Q
  cases (hpr : y'' = y')
  obtain rfl : y' = H i (f p) := (φ u).injective (hQp.trans hxy.symm)
  let w₁ : EuclideanSpace ℝ (Fin 4) := v₁
  let w₂ : EuclideanSpace ℝ (Fin 4) := v₂
  let E : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) :=
    (mfderiv (𝓡∂ 4) (𝓡∂ 4) (φ u) (H i (f p))).toLinearMap
  have hspan : Submodule.span ℝ ({w₁, w₂} : Set (EuclideanSpace ℝ (Fin 4))) =
      Submodule.span ℝ (range fun v : ℝ × ℝ =>
        ((H.push i (f p) (fderiv ℝ f p v)).snd : EuclideanSpace ℝ (Fin 4))) :=
    hf.span_eq _ hQ p (hO₁ hp).2 rfl
  have hchain : ∀ v : ℝ × ℝ, (E ((H.push i (f p) (fderiv ℝ f p v)).snd : EuclideanSpace ℝ (Fin 4)))
      = ((H.push i x (((fderiv ℝ Φ (u, p)).comp inr) v)).snd : EuclideanSpace ℝ (Fin 4)) := by
    intro v
    rw [← hpart _ hpD]
    refine mfderiv_push_of_comp (φ u)
      ((hf.contDiffOn.contDiffAt (hf.isOpen.mem_nhds (hO₁ hp).2)).differentiableAt (by simp))
      (((hΦ.contDiffAt (hD.mem_nhds hpD)).differentiableAt (by simp)).comp p
        (hasFDerivAt_prodMk_right (𝕜 := ℝ) u p).differentiableAt) hxd ?_ hx hΦx v
    have hD' : ∀ᶠ p' in 𝓝 p, (u, p') ∈ D :=
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) u p).continuousAt.preimage_mem_nhds (hD.mem_nhds hpD)
    filter_upwards [hD'] with p' hp'
    exact invFunOn_eq hp'.2
  refine span_sup_eq_top_of_surjective hx (M := (fderiv ℝ Φ (u, p)).comp inr) ?_ hsurj
  show Submodule.span ℝ ({E w₁, E w₂} : Set (EuclideanSpace ℝ (Fin 4))) = _
  rw [← image_pair, ← Submodule.map_span, hspan, Submodule.map_span]
  exact congrArg _ ((range_comp E _).symm.trans (congrArg range (funext hchain)))

/-- **Transversality to fixed cocores is open in the time of an isotopy.** -/
theorem eventually_isTransverse (hm : IsHandleMaps o T g η)
    (F : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) Ls)
    {ψ : ℝ → W ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ W}
    (hψ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 4)) (𝓡∂ 4) ∞ fun q : ℝ × W => ψ q.1 q.2)
    (h0 : ∀ x, ψ 0 x = x) (hb : ∀ u, ∀ x ∈ (𝓡∂ 4).boundary W, ψ u x = x)
    (A : Fin m → ℂ ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ) (hA : ∀ i w, 1 ≤ ‖w‖ → A i w = w) {u₀ : ℝ}
    (h : (H.shift A hA).IsTransverse (fun j => ψ u₀ '' (F.ball j).image)
      (Prod.map (tangentMap (𝓡∂ 4) (𝓡∂ 4) (ψ u₀)) (tangentMap (𝓡∂ 4) (𝓡∂ 4) (ψ u₀)) ''
        F.surface.frames)) :
    ∀ᶠ u in 𝓝 u₀, (H.shift A hA).IsTransverse (fun j => ψ u '' (F.ball j).image)
      (Prod.map (tangentMap (𝓡∂ 4) (𝓡∂ 4) (ψ u)) (tangentMap (𝓡∂ 4) (𝓡∂ 4) (ψ u)) ''
        F.surface.frames) := by
  obtain ⟨hTb, hTs⟩ := (isTransverse_shift_iff H A hA).1 h
  obtain ⟨X, hX, hXi, hSX, hBX⟩ := F.exists_compact_interior
  obtain ⟨hS, hSi⟩ := isCompact_stages hψ (u₀ - 1) (u₀ + 1) hX hXi
  obtain ⟨r, hr, -, -, hrad⟩ := H.exists_radius hm hS hSi (r₀ := 0) one_pos
  have ha : ∀ i, ‖A i 0‖ < 1 := fun i => norm_apply_lt_one (A i) (hA i) (by simp)
  have hI : Icc (u₀ - 1) (u₀ + 1) ∈ 𝓝 u₀ := Icc_mem_nhds (by linarith) (by linarith)
  have hmem : ∀ i (z : ℂ), ‖z‖ < 1 → ((A i 0, z) : ℂ × ℂ) ∈ handleDomain := fun i z hz =>
    ⟨mem_ball_zero_iff.2 ((ha i).trans one_lt_two), mem_ball_zero_iff.2 hz⟩
  -- a point of a stage on a cocore is near the core
  have hz : ∀ i, ∀ u ∈ Icc (u₀ - 1) (u₀ + 1), ∀ y ∈ X, ∀ z : ℂ, ‖z‖ < 1 →
      ψ u y = H i (A i 0, z) → z ∈ closedBall (0 : ℂ) r := fun i u hu y hy z hz e => by
    rcases hrad i _ (hmem i z hz) ⟨(u, y), ⟨hu, hy⟩, e⟩ with h | h
    · exact mem_closedBall_zero_iff.2 h.le
    · linarith [ha i, hr.2]
  let K : Fin m → Set W := fun i => H i '' ({A i 0} ×ˢ closedBall (0 : ℂ) r)
  have hK : ∀ i, IsClosed (K i) := fun i =>
    ((isCompact_singleton.prod (isCompact_closedBall _ _)).image_of_continuousOn
      ((H.contMDiffOn_apply i).continuousOn.mono (by
        rintro ⟨w, z⟩ ⟨rfl, hz'⟩
        exact hmem i z ((mem_closedBall_zero_iff.1 hz').trans_lt hr.2)))).isClosed
  have hcont : Continuous fun q : ℝ × W => ψ q.1 q.2 := hψ.continuous
  have hballs : ∀ i j, ∀ᶠ u in 𝓝 u₀, ∀ y ∈ (F.ball j).image, ψ u y ∉ K i := fun i j =>
    (F.ball j).isCompact_image.eventually_forall_of_forall_eventually fun y hy =>
      hcont.continuousAt.preimage_mem_nhds ((hK i).isOpen_compl.mem_nhds
        fun ⟨⟨w, z⟩, ⟨hw, hz'⟩, e⟩ => by
        obtain rfl : w = A i 0 := hw
        exact hTb j i z ((mem_closedBall_zero_iff.1 hz').trans_lt hr.2) ⟨y, hy, e.symm⟩)
  obtain ⟨F₀, hF₀b, hF₀c, hF₀f, -⟩ := F.exists_stage hψ h0 hb u₀
  have hF₀i : ∀ j, (F₀.ball j).image = ψ u₀ '' (F.ball j).image := fun j => by
    rw [Ball.image, Ball.image, image_image]
    exact (image_congr fun p hp => hF₀b j p hp).symm
  let φ : ℝ → W ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ W := fun u => (ψ u₀).symm.trans (ψ u)
  have hφ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 4)) (𝓡∂ 4) ∞ fun q : ℝ × W => φ q.1 q.2 :=
    hψ.comp (contMDiff_fst.prodMk ((ψ u₀).symm.contMDiff.comp contMDiff_snd))
  have hframes : ∀ u, Prod.map (tangentMap (𝓡∂ 4) (𝓡∂ 4) (φ u))
      (tangentMap (𝓡∂ 4) (𝓡∂ 4) (φ u)) '' F₀.surface.frames =
      Prod.map (tangentMap (𝓡∂ 4) (𝓡∂ 4) (ψ u)) (tangentMap (𝓡∂ 4) (𝓡∂ 4) (ψ u)) ''
        F.surface.frames := fun u => by
    rw [← hF₀f, image_image]
    simp only [φ, Prod.map_def, tangentMap_symm_trans_apply]
  -- the membership is repeated as the compactness argument forgets it
  have hsurf : ∀ i, ∀ᶠ u in 𝓝 u₀, ∀ y ∈ F.surface.carrier, y ∈ F.surface.carrier →
      ∀ z : ℂ, z ∈ closedBall (0 : ℂ) r → ψ u y = H i (A i 0, z) →
        H.TransversePoint i (A i 0, z) (Prod.map (tangentMap (𝓡∂ 4) (𝓡∂ 4) (ψ u))
          (tangentMap (𝓡∂ 4) (𝓡∂ 4) (ψ u)) '' F.surface.frames) := by
    intro i
    refine F.surface.isCompact_carrier'.eventually_forall_of_forall_eventually fun y hy => ?_
    by_cases hyK : ψ u₀ y ∈ K i
    · obtain ⟨⟨w, z₀⟩, ⟨hw, hz₀⟩, e⟩ := hyK
      obtain rfl : w = A i 0 := hw
      have hz₀' : ‖z₀‖ < 1 := (mem_closedBall_zero_iff.1 hz₀).trans_lt hr.2
      have hev := eventually_transversePoint_map (H := H) F₀ hφ (u₀ := u₀) (fun x => by simp [φ])
        (hmem i z₀ hz₀') (fun j hj => hTb j i z₀ hz₀' (hF₀i j ▸ hj))
        (transverseAt_iff_transversePoint.1 (hF₀f ▸ hTs i) z₀ hz₀')
      rw [e] at hev
      filter_upwards [((continuous_fst.prodMk ((ψ u₀).continuous.comp continuous_snd)).continuousAt
        (x := (u₀, y))).eventually hev] with q hq hqy z hz e'
      rw [← hframes]
      exact hq (A i 0, z) (hmem i z ((mem_closedBall_zero_iff.1 hz).trans_lt hr.2))
        (by simp only [φ, Function.comp_apply]; rw [symm_trans_apply]; exact e')
        (hF₀c ▸ mem_image_of_mem _ hqy)
    · filter_upwards [(hcont.continuousAt (x := (u₀, y))).preimage_mem_nhds
        ((hK i).isOpen_compl.mem_nhds hyK)] with q hq _ z hz e'
      exact absurd ⟨(A i 0, z), ⟨rfl, hz⟩, e'.symm⟩ hq
  filter_upwards [hI, eventually_all.2 fun i => eventually_all.2 (hballs i),
    eventually_all.2 hsurf] with u hu hB hS'
  refine (isTransverse_shift_iff H A hA).2 ⟨fun j i z hzn ⟨y, hy, e⟩ => ?_, fun i => ?_⟩
  · exact hB i j y hy ⟨(A i 0, z), ⟨rfl, hz i u hu y (hBX j hy) z hzn e⟩, e.symm⟩
  · rintro Q hQ z hzn hQp
    obtain ⟨Q₀, hQ₀, rfl⟩ := hQ
    have hy := (F.surface.proj_mem_carrier_of_mem_frames hQ₀).1
    exact hS' i _ hy hy z (hz i u hu _ (hSX hy) z hzn hQp) hQp _ (mem_image_of_mem _ hQ₀) hQp

end HandleChart

end Lasagna

end
