/-
Limits of polar maps at a stable vertex.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.AdaptedFrames
import Canon.Lemmas.GromovWitten.VirtualClass.CoreRoots
import Canon.Lemmas.GromovWitten.VirtualClass.FrameLimit
import Canon.Lemmas.GromovWitten.VirtualClass.PolarJoinIso
import Canon.Lemmas.GromovWitten.VirtualClass.StableVertex

/-!
# Limits at a stable vertex

A vector of polar parts at the marks of a stable curve, and a constant, give a function on the curve
and so a polar map.  It depends continuously on the vector, with its roots.

## Main results

* `GromovWitten.IsPolarJoin.isLimit`: the polar maps of converging vectors converge.
-/

open Function Set OnePoint Metric Manifold Filter Topology StableMappingClass.Moduli
open StableMappingClass.Recon Canon.Models.RiemannSphereOnePoint
open scoped Manifold ContDiff

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

universe u

namespace GromovWitten

variable {g n : ℕ}

open CurveBundle.Total in
/-- **Converging vectors in a frame** that is open at the limit: along a finer filter they come from
parameters and coordinates that converge. -/
theorem CurveBundle.Total.exists_tendsto_frame {ι : Type} {w : ι → ℕ} {V : CurveBundle g n w}
    {C₀ : StableNodalCurve g n} {F : CoverDiscs C₀} {hN : ∃ f P r, F.Normalises f P r}
    {q₀ : (Fin F.paramDim → ℂ) × (ι → ℂ)} {v₀ : V.Total}
    (h₀ : 𝓝 v₀ ≤ Filter.map (ofFrame V F hN) (𝓝 q₀)) {α : Type u} {l : Filter α}
    {C : α → StableNodalCurve g n} {v : ∀ a, V.fibre (C a)}
    (hv : Tendsto (fun a => (mk (v a) : V.Total)) l (𝓝 v₀)) :
    ∃ (β : Type u) (l' : Filter β) (π : β → α) (q : β → (Fin F.paramDim → ℂ) × (ι → ℂ)),
      l ≤ Filter.map π l' ∧ Tendsto π l' l ∧ Tendsto q l' (𝓝 q₀) ∧
        ∀ b, ∃ e, ∃ he : IsNodalIso (C (π b)) (F.curveFamily hN (q b).1) e,
          V.map e he (v (π b)) = (V.frame F hN (q b).1).symm (q b).2 := by
  let β := {b : α × ((Fin F.paramDim → ℂ) × (ι → ℂ)) // mk (v b.1) = ofFrame V F hN b.2}
  refine ⟨β, comap (fun b => b.1.1) l ⊓ comap (fun b => b.1.2) (𝓝 q₀), fun b => b.1.1,
    fun b => b.1.2, fun S hS => ?_, tendsto_comap.mono_left inf_le_left,
    tendsto_comap.mono_left inf_le_right, fun b => mk_eq_mk_iff.1 b.2⟩
  obtain ⟨A, ⟨A', hA', hA⟩, U, ⟨U', hU', hU⟩, hAU⟩ := mem_inf_iff.1 (mem_map.1 hS)
  filter_upwards [hA', hv.eventually (h₀ (image_mem_map hU'))] with a ha ⟨q, hq, hqa⟩
  have hb : (⟨(a, q), hqa.symm⟩ : β) ∈ A ∩ U := ⟨hA ha, hU hq⟩
  exact (Set.ext_iff.1 hAU _).2 hb

variable {μ : Fin n → ℕ} {α β : Type*} {l : Filter α} {l' : Filter β} {P₀ : PolarMap μ}
  {D₀ : Fin n → ℂ → P₀.curve.carrier} {P : α → PolarMap μ}
  {D : ∀ a, Fin n → ℂ → (P a).curve.carrier} {R R' : ℝ}

/-- Limits along a filter that is mapped to a coarser one. -/
theorem PolarMap.IsLimit.of_map {π : β → α} (hπ : l ≤ Filter.map π l')
    (h : P₀.IsLimit l' R D₀ (fun b => P (π b)) fun b => D (π b)) : P₀.IsLimit l R D₀ P D := by
  obtain ⟨z, hz, hr⟩ := h
  exact ⟨z, hz, hr.mono fun r hr ε hε => hπ (hr ε hε)⟩

/-- Limits over a region are limits over every smaller one. -/
theorem PolarMap.IsLimit.mono_radius (hR : R' ≤ R) (h : P₀.IsLimit l R D₀ P D) :
    P₀.IsLimit l R' D₀ P D := by
  obtain ⟨z, hz, hr⟩ := h
  refine ⟨z, hz, hr.mono fun r hr ε hε => (hr ε hε).mono fun a ⟨h, h1, h2⟩ => ⟨h, h1, ?_⟩⟩
  exact fun i u hu => h2 i u (lt_of_lt_of_le hu hR)

/-- **Functions in a frame.**  An isomorphism with a curve of a model family carries a function with
given polar parts to one whose polar parts are given by the frame. -/
theorem IsPolarJoin.frame (hμ : ∀ i, 0 < μ i) {N : ℕ} (hμN : ∀ i, μ i ≤ N)
    {z : ∀ C : StableNodalCurve g n, Fin n → C.carrier → ℂ} (hz : IsMarkCoordinates (N + 1) z)
    {κ : Fin n → ℕ} {C : StableNodalCurve g n} {x : (polarBundle g μ κ).fibre C} {c : ℂ}
    {f : C.carrier → ℂ} (hf : IsVertexFunction C (z C) x c f) {P : PolarMap μ} {t : Fin n → ℂ}
    {i : C.carrier → P.curve.carrier} {j : Fin n → OnePoint ℂ → P.curve.carrier}
    (h : IsPolarJoin C x f P t i j) {C' : StableNodalCurve g n} {F : CoverDiscs C'}
    {hN : ∃ f P r, F.Normalises f P r} {a : Fin F.paramDim → ℂ}
    {e : RiemannSurface.Biholomorph C.carrier (F.curveFamily hN a).carrier}
    (he : IsNodalIso C (F.curveFamily hN a) e) {y : (Σ i : Fin n, Unit ⊕ Fin (μ i - 1)) → ℂ}
    (hy : (polarBundle g μ κ).map e he x = ((polarBundle g μ κ).frame F hN a).symm y)
    {y' : ∀ i, ℂ × (Fin (μ i - 1) → ℂ)}
    (hy' : y' = fun k => (y ⟨k, .inl ()⟩, fun m => y ⟨k, .inr m⟩)) :
    IsPolarFunction (F.curveFamily hN a) (polarParts y' (frameCoordinate F hN z a))
        (f ∘ (biholSymm e).toEquiv) ∧
      (polarBranch (F.curveFamily hN a) y' (f ∘ (biholSymm e).toEquiv)).sum =
        (2 * g + n + ∑ i, μ i - 2 : ℕ) * c ∧
      IsPolarJoin (F.curveFamily hN a) (fun k => ((markFrame F hN k a).symm (y' k).1, (y' k).2))
        (f ∘ (biholSymm e).toEquiv) P t (i ∘ (biholSymm e).toEquiv) j := by
  have h1 : ((polarBundle g μ κ).frame F hN a).symm y =
      fun k => ((markFrame F hN k a).symm (y' k).1, (y' k).2) := by
    rw [hy']
    rfl
  have h2 := (polarBundle g μ κ).map_symm_map he x
  have h3 : IsVertexFunction (F.curveFamily hN a) (z _) ((polarBundle g μ κ).map e he x) c
      (f ∘ (biholSymm e).toEquiv) :=
    (IsVertexFunction.comp hz hμN hμ he.symm (h2.symm ▸ hf)).1
  have h4 := h3.isPolarFunction.card_polarBranch hμ (hz.order_mark _)
  have h5 := h3.sum_polarBranch
  have h6 := h3.isPolarFunction
  rw [hy, h1] at h4 h5 h6
  refine ⟨?_, ?_, ?_⟩
  · rwa [polarParts_frame] at h6
  · rw [← polarBranch_frame, h5, ← h4, Nat.add_sub_cancel]
  · rw [← h1, ← hy]
    refine h.comp he.symm (fun k => ?_) (fun k => ?_) fun y _ => rfl
    · exact (congrArg (fun x => (x k).1) h2).symm
    · exact (congrArg (fun x => (x k).2) h2).symm

/-- **Limits at a stable vertex.**  Let the vectors of polar parts at the marks of stable curves
converge, and the means of the branch points of functions with these polar parts.  Then the polar
maps that come from the functions converge. -/
theorem IsPolarJoin.isLimit (hg : 2 < 2 * g + n) (hμ : ∀ i, 0 < μ i) {N : ℕ} (hμN : ∀ i, μ i ≤ N)
    {z : ∀ C : StableNodalCurve g n, Fin n → C.carrier → ℂ} (hz : IsMarkCoordinates (N + 1) z)
    {κ : Fin n → ℕ} {C₀ : StableNodalCurve g n} {x₀ : (polarBundle g μ κ).fibre C₀} {c₀ : ℂ}
    {f₀ : C₀.carrier → ℂ} (hf₀ : IsVertexFunction C₀ (z C₀) x₀ c₀ f₀) {P₀ : PolarMap μ}
    {t₀ : Fin n → ℂ} {i₀ : C₀.carrier → P₀.curve.carrier}
    {j₀ : Fin n → OnePoint ℂ → P₀.curve.carrier} (h₀ : IsPolarJoin C₀ x₀ f₀ P₀ t₀ i₀ j₀)
    {α : Type u} {l : Filter α} {C : α → StableNodalCurve g n}
    {x : ∀ a, (polarBundle g μ κ).fibre (C a)} {c : α → ℂ} {f : ∀ a, (C a).carrier → ℂ}
    (hf : ∀ a, IsVertexFunction (C a) (z (C a)) (x a) (c a) (f a)) {P : α → PolarMap μ}
    {t : α → Fin n → ℂ} {i : ∀ a, (C a).carrier → (P a).curve.carrier}
    {j : ∀ a, Fin n → OnePoint ℂ → (P a).curve.carrier}
    (h : ∀ a, IsPolarJoin (C a) (x a) (f a) (P a) (t a) (i a) (j a))
    (hx : Tendsto (fun a => (.mk (x a) : (polarBundle g μ κ).Total)) l (𝓝 (.mk x₀)))
    (hc : Tendsto c l (𝓝 c₀)) {R R' : ℝ} (hR' : 0 < R') (hR : R' < R)
    {D₀ : Fin n → ℂ → P₀.curve.carrier} (hD₀ : P₀.IsRoots R D₀)
    (ht₀ : ∀ k, curveDeriv (D₀ k) 0 1 = t₀ k) {D : ∀ a, Fin n → ℂ → (P a).curve.carrier}
    (hD : ∀ a, (P a).IsRoots R (D a)) (ht : ∀ a k, curveDeriv (D a k) 0 1 = t a k) :
    P₀.IsLimit l R' D₀ P D := by
  have hRpos : 0 < R := hR'.trans hR
  have hi₀ := h₀.curve.2.injective
  -- the roots on the curve
  have hroot : ∀ k, ∃ v : ℂ → C₀.carrier, (x₀ k).1 ≠ 0 →
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) v (rootDisc (μ k) R) ∧
        ∀ u ∈ rootDisc (μ k) R, i₀ (v u) = D₀ k u := fun k => by
    by_cases hk : (x₀ k).1 = 0
    · exact ⟨fun _ => C₀.mark k, fun h => absurd hk h⟩
    · obtain ⟨v, -, hv, -, hvD⟩ := h₀.exists_root_core hD₀ hk
      exact ⟨v, fun _ => ⟨hv, hvD⟩⟩
  choose v hv using hroot
  obtain ⟨S, hS, hCS, hadapt⟩ := exists_adapted_frame hg C₀
  -- the rings and rays avoid the finite set
  obtain ⟨r₁, r₂, e, hr₁, hr, hr₂, he, hring⟩ := exists_ringRay μ hR
    (B := fun k => {u | (x₀ k).1 ≠ 0 ∧ u ∈ rootDisc (μ k) R ∧ v k u ∈ S}) fun k => by
      by_cases hk : (x₀ k).1 = 0
      · simp [hk]
      · refine Finite.of_finite_image (f := v k) (hS.subset (image_subset_iff.2 fun u hu => hu.2.2))
          fun u hu u' hu' huu => hD₀.injOn k hu.2.1 hu'.2.1 ?_
        rw [← (hv k hk).2 u hu.2.1, huu, (hv k hk).2 u' hu'.2.1]
  have hr₁0 : 0 < r₁ := hR'.trans hr₁
  have hKR : ∀ k, ringRay (μ k) r₁ r₂ (e k) 0 ⊆ rootDisc (μ k) R := fun k u hu =>
    lt_of_le_of_lt (norm_pow_le_of_mem_ringRay (he k) le_rfl hu) hr₂
  have hcont : ∀ k, (x₀ k).1 ≠ 0 → ContinuousOn (v k) (rootDisc (μ k) R) := fun k hk =>
    (hv k hk).1.continuousOn
  obtain ⟨F, hN, hFK, hFO, e₀, he₀, hcore, hframe⟩ := hadapt
    (⋃ k ∈ {k | (x₀ k).1 ≠ 0}, v k '' ringRay (μ k) r₁ r₂ (e k) 0)
    ((toFinite _).isCompact_biUnion fun k hk =>
      (isCompact_ringRay (hμ k) le_rfl).image_of_continuousOn ((hcont k hk).mono (hKR k)))
    (by
      rintro y ⟨hy, hyS⟩
      obtain ⟨k, hk, u, hu, rfl⟩ := mem_iUnion₂.1 hy
      have h1 := (hring k u ⟨hk, hKR k hu, hyS⟩).2 hu
      refine ⟨k, hi₀ ?_⟩
      rw [(hv k hk).2 u (hKR k hu), h1, hD₀.apply_zero, h₀.mark_curve k hk])
    (fun _ => ⋂ k ∈ {k | (x₀ k).1 ≠ 0}, (v k '' {u | ‖u‖ ^ μ k ∈ Icc r₁ r₂})ᶜ)
    (fun m => (biInter_mem (toFinite _)).2 fun k hk => by
      refine ((isCompact_pow_mem_Icc (hμ k) r₁ r₂).image_of_continuousOn
        ((hcont k hk).mono fun u hu => ?_)).isClosed.isOpen_compl.mem_nhds ?_
      · exact lt_of_le_of_lt hu.2 hr₂
      · rintro ⟨u, hu, hum⟩
        exact (hring k u ⟨hk, lt_of_le_of_lt hu.2 hr₂, hum ▸ hCS (Or.inr ⟨m, rfl⟩)⟩).1 hu)
  obtain ⟨hv₀, hnhds⟩ := hframe (polarBundle g μ κ) x₀
  obtain ⟨β, l', π, q, hπ, hπ', hq, hiso⟩ := CurveBundle.Total.exists_tendsto_frame hnhds hx
  choose e' he' hmap using hiso
  refine (PolarMap.IsLimit.of_map hπ ?_).mono_radius hr₁.le
  -- the functions in the frames
  have hfr : ∀ b, _ := fun b => (h (π b)).frame hμ hμN hz (hf (π b)) (he' b) (hmap b) rfl
  have hfr₀ := h₀.frame hμ hμN hz hf₀ he₀ (LinearEquiv.symm_apply_apply _ _).symm rfl
  have hq₁ := (continuous_fst.tendsto _).comp hq
  have hq₂ := tendsto_pi_nhds.1 ((continuous_snd.tendsto _).comp hq)
  have hv' : ∀ k, ((polarBundle g μ κ).frame F hN 0 ((polarBundle g μ κ).map e₀ he₀ x₀)
      ⟨k, .inl ()⟩ ≠ 0) → (x₀ k).1 ≠ 0 := fun k hk h0 => hk <| by
    change markFrame F hN k 0 (markDeriv k e₀ (x₀ k).1) = 0
    rw [h0]
    exact (congrArg _ (map_zero _)).trans (map_zero _)
  -- the rings and rays lie off the discs
  have hoff : ∀ k, (x₀ k).1 ≠ 0 → ∀ u ∈ ringRay (μ k) r₁ r₂ (e k) 0, ∀ s,
      v k u ∉ (F.coord (.inl s)).symm '' closedBall 0 2 := fun k hk u hu s hs =>
    disjoint_left.1 (hFK (.inl s) (by simp)) hs (mem_biUnion hk (mem_image_of_mem _ hu))
  refine isLimit_of_frame hg hμ hμN hz hq₁ (tendsto_pi_nhds.2 fun k =>
    (hq₂ ⟨k, .inl ()⟩).prodMk_nhds (tendsto_pi_nhds.2 fun m => hq₂ ⟨k, .inr m⟩))
    (fun b => (hfr b).1) hfr₀.1 ?_ hfr₀.2.2 (fun b => (hfr b).2.2) hRpos hD₀ ht₀
    (fun b => hD (π b)) (fun b => ht (π b)) hr₁0 hr hr₂ he (v := v)
    (fun k hk => (hv k (hv' k hk)).1) (fun k hk u hu => ?_) fun k hk u hu => ?_
  · rw [hfr₀.2.1]
    exact ((hc.comp hπ').const_mul _).congr fun b => (hfr b).2.1.symm
  · have h1 : v k u ∈ F.core := fun h1 => by
      obtain ⟨s, hs⟩ := mem_iUnion.1 h1
      exact hoff k (hv' k hk) u hu s (image_mono (closedBall_subset_closedBall one_le_two) hs)
    refine ⟨h1, ?_⟩
    rw [← hcore _ h1, ← (hv k (hv' k hk)).2 u (hKR k hu)]
    exact congrArg i₀ (e₀.toEquiv.symm_apply_apply _)
  · have h32 : closedBall (0 : ℂ) (3 / 2) ⊆ closedBall 0 2 :=
      closedBall_subset_closedBall (by norm_num)
    rintro (s | m) hs
    · exact hoff k (hv' k hk) u (Or.inl hu) s (image_mono h32 hs)
    · exact mem_iInter₂.1 (hFO m (image_mono h32 hs)) k (hv' k hk) ⟨u, hu, rfl⟩

end GromovWitten
