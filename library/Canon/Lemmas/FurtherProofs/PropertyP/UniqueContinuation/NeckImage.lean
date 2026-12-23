/-
Necks of framed manifolds, carried along, cut off and joined.
-/
import Canon.Lemmas.Manifold.FrameIdentification
import Canon.Lemmas.Manifold.FrameStokes
import Canon.Lemmas.FurtherProofs.PropertyP.UniqueContinuation.Global

/-!
# Images and unions of necks

Necks in the sense of unique continuation are carried to other manifolds by identifications of
framed manifolds, and two necks which agree over their common times are a neck.

## Main results

* `FurtherProofs.PropertyP.isPreconnected_image_mk_iff`: sets which are connected modulo a group.
* `FurtherProofs.PropertyP.IsNeck.inter_preimage`, `FurtherProofs.PropertyP.IsNeck.union`: parts
  and unions of necks.
* `FurtherProofs.PropertyP.IsNeck.image`: the image of a neck.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.PropertyP

section Quotient

variable {M G : Type*} [Group G] [MulAction G M] [TopologicalSpace M] {B : Set M}

/-- A set is connected modulo the group if invariant open sets do not divide it. -/
theorem isPreconnected_image_mk_iff :
    IsPreconnected (Quotient.mk (MulAction.orbitRel G M) '' B) ↔
      ∀ U V : Set M, IsOpen U → IsOpen V → (∀ (g : G), ∀ x ∈ U, g • x ∈ U) →
        (∀ (g : G), ∀ x ∈ V, g • x ∈ V) → B ⊆ U ∪ V → (B ∩ U).Nonempty → (B ∩ V).Nonempty →
          (B ∩ (U ∩ V)).Nonempty := by
  have hc : Continuous (Quotient.mk (MulAction.orbitRel G M)) := continuous_quotient_mk'
  constructor
  · intro h U V hU hV hUG hVG hB hBU hBV
    have h1 : ∀ {U : Set M}, (∀ (g : G), ∀ x ∈ U, g • x ∈ U) →
        Quotient.mk (MulAction.orbitRel G M) ⁻¹' (Quotient.mk (MulAction.orbitRel G M) '' U) = U :=
      fun {U} hUG => Subset.antisymm (fun x ⟨y, hy, hyx⟩ => by
        obtain ⟨g, rfl⟩ : y ∈ MulAction.orbit G x := Quotient.exact hyx
        simpa using hUG g⁻¹ _ hy) (subset_preimage_image _ _)
    have h2 : ∀ {U : Set M}, IsOpen U → (∀ (g : G), ∀ x ∈ U, g • x ∈ U) →
        IsOpen (Quotient.mk (MulAction.orbitRel G M) '' U) := fun {U} hU hUG =>
      isOpen_coinduced.2 ((congrArg IsOpen (h1 hUG)).mpr hU)
    obtain ⟨_, ⟨x, hx, rfl⟩, hxU, hxV⟩ := h _ _ (h2 hU hUG) (h2 hV hVG)
      (by rw [← image_union]; exact image_mono hB)
      (let ⟨x, hx, hxU⟩ := hBU; ⟨_, mem_image_of_mem _ hx, mem_image_of_mem _ hxU⟩)
      (let ⟨x, hx, hxV⟩ := hBV; ⟨_, mem_image_of_mem _ hx, mem_image_of_mem _ hxV⟩)
    exact ⟨x, hx, (h1 hUG).subset hxU, (h1 hVG).subset hxV⟩
  · intro h U V hU hV hB hBU hBV
    have h1 : ∀ (U : Set (Quotient (MulAction.orbitRel G M))) (g : G),
        ∀ x ∈ Quotient.mk (MulAction.orbitRel G M) ⁻¹' U,
          g • x ∈ Quotient.mk (MulAction.orbitRel G M) ⁻¹' U := fun U g x hx => by
      have h2 : Quotient.mk (MulAction.orbitRel G M) (g • x) = Quotient.mk _ x :=
        Quotient.sound ⟨g, rfl⟩
      exact (congrArg (· ∈ U) h2).mpr hx
    obtain ⟨x, hx, hxU, hxV⟩ := h _ _ (hU.preimage hc) (hV.preimage hc) (h1 U) (h1 V)
      (fun x hx => hB (mem_image_of_mem _ hx))
      (by obtain ⟨_, ⟨x, hx, rfl⟩, hxU⟩ := hBU; exact ⟨x, hx, hxU⟩)
      (by obtain ⟨_, ⟨x, hx, rfl⟩, hxV⟩ := hBV; exact ⟨x, hx, hxV⟩)
    exact ⟨_, mem_image_of_mem _ hx, hxU, hxV⟩

/-- The image of a set which is connected modulo the group. -/
theorem isPreconnected_image_mk_image {L : Type*} [TopologicalSpace L] [MulAction G L] {C : Set L}
    (hC : IsPreconnected (Quotient.mk (MulAction.orbitRel G L) '' C))
    {j : OpenPartialHomeomorph L M}
    (hg : ∀ (g : G), ∀ x ∈ j.source, g • x ∈ j.source ∧ j (g • x) = g • j x) (hCj : C ⊆ j.source) :
    IsPreconnected (Quotient.mk (MulAction.orbitRel G M) '' (j '' C)) := by
  rw [isPreconnected_image_mk_iff] at hC ⊢
  intro U V hU hV hUG hVG hB hBU hBV
  have h1 : ∀ {U : Set M}, (∀ (g : G), ∀ x ∈ U, g • x ∈ U) → ∀ (g : G), ∀ x ∈ j.source ∩ j ⁻¹' U,
      g • x ∈ j.source ∩ j ⁻¹' U := fun {U} hUG g x hx =>
    ⟨(hg g x hx.1).1, (congrArg (· ∈ U) (hg g x hx.1).2).mpr (hUG g _ hx.2)⟩
  obtain ⟨x, hx, hxU, hxV⟩ := hC _ _ (j.isOpen_inter_preimage hU) (j.isOpen_inter_preimage hV)
    (h1 hUG) (h1 hVG)
    (fun x hx => (hB (mem_image_of_mem j hx)).imp (fun h => ⟨hCj hx, h⟩) fun h => ⟨hCj hx, h⟩)
    (by obtain ⟨_, ⟨x, hx, rfl⟩, hxU⟩ := hBU; exact ⟨x, hx, hCj hx, hxU⟩)
    (by obtain ⟨_, ⟨x, hx, rfl⟩, hxV⟩ := hBV; exact ⟨x, hx, hCj hx, hxV⟩)
  exact ⟨j x, mem_image_of_mem j hx, hxU.2, hxV.2⟩

end Quotient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}

namespace IsNeck

variable {t : M → ℝ} {N N' : Set M} {T T' O : Set ℝ}

/-- A part of a neck. -/
theorem inter_preimage (h : IsNeck he t N T) (hO : IsOpen O) (hO' : O.OrdConnected) :
    IsNeck he t (N ∩ t ⁻¹' O) (T ∩ O) where
  isOpen := h.contMDiffOn.continuousOn.isOpen_inter_preimage h.isOpen hO
  contMDiffOn := h.contMDiffOn.mono inter_subset_left
  sum_sq x hx := h.sum_sq x hx.1
  frameDeriv_frameDeriv x i k hx := h.frameDeriv_frameDeriv x i k hx.1
  isOpen_times := h.isOpen_times.inter hO
  ordConnected := h.ordConnected.inter hO'
  mapsTo x hx := ⟨h.mapsTo hx.1, hx.2⟩
  isCompact_inter K hK hKT := by
    rw [inter_assoc, ← preimage_inter, inter_eq_right.2 (hKT.trans inter_subset_right)]
    exact h.isCompact_inter K hK (hKT.trans inter_subset_left)

/-- Two necks together which agree over the common times. -/
theorem union (h : IsNeck he t N T) (h' : IsNeck he t N' T') (hT : (T ∩ T').Nonempty)
    (hN : ∀ x ∈ N, t x ∈ T' → x ∈ N') (hN' : ∀ x ∈ N', t x ∈ T → x ∈ N) :
    IsNeck he t (N ∪ N') (T ∪ T') where
  isOpen := h.isOpen.union h'.isOpen
  contMDiffOn := h.contMDiffOn.union_of_isOpen h'.contMDiffOn h.isOpen h'.isOpen
  sum_sq x hx := hx.elim (h.sum_sq x) (h'.sum_sq x)
  frameDeriv_frameDeriv x i k hx :=
    hx.elim (h.frameDeriv_frameDeriv x i k) (h'.frameDeriv_frameDeriv x i k)
  isOpen_times := h.isOpen_times.union h'.isOpen_times
  ordConnected :=
    (h.ordConnected.isPreconnected.union' hT h'.ordConnected.isPreconnected).ordConnected
  mapsTo x hx := hx.imp (fun h1 => h.mapsTo h1) fun h1 => h'.mapsTo h1
  isCompact_inter K hK hKT := by
    obtain ⟨K₁, K₂, h1, h2, hK₁, hK₂, rfl⟩ :=
      hK.binary_compact_cover h.isOpen_times h'.isOpen_times hKT
    convert (h.isCompact_inter K₁ h1 hK₁).union (h'.isCompact_inter K₂ h2 hK₂) using 1
    ext x
    constructor
    · rintro ⟨hx | hx, hx' | hx'⟩
      exacts [.inl ⟨hx, hx'⟩, .inr ⟨hN x hx (hK₂ hx'), hx'⟩, .inl ⟨hN' x hx (hK₁ hx'), hx'⟩,
        .inr ⟨hx, hx'⟩]
    · exact fun hx => hx.elim (fun hx => ⟨.inl hx.1, .inl hx.2⟩) fun hx => ⟨.inr hx.1, .inr hx.2⟩

end IsNeck

variable [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M]

omit [Fintype ι] in
/-- Derivatives along a frame of functions which are smooth at a point. -/
private theorem mdifferentiableAt_frameDeriv (he : IsLocalFrameOn I E ∞ e univ) {f : M → ℝ}
    {U : Set M} (hU : IsOpen U) (hf : ContMDiffOn I 𝓘(ℝ) ∞ f U) {x : M} (hx : x ∈ U) (i : ι) :
    MDifferentiableAt I 𝓘(ℝ) (frameDeriv e i f) x := by
  obtain ⟨g, hg, hgf⟩ := exists_contMDiff_eventuallyEq (I := I) (f := f) (x := x) (by
    filter_upwards [hU.mem_nhds hx] with y hy using hf.contMDiffAt (hU.mem_nhds hy))
  have h1 := contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i) hg
  refine (h1.contMDiffAt.congr_of_eventuallyEq ?_).mdifferentiableAt (n := ∞) (by simp)
  filter_upwards [hgf.eventuallyEq_nhds] with y hy using (frameDeriv_eq_of_eventuallyEq hy i).symm

variable {L : Type*} [TopologicalSpace L] [ChartedSpace H L] [IsManifold I ∞ L] [T2Space L]
  [SigmaCompactSpace L] {e' : ι → (x : L) → TangentSpace I x} {he' : IsLocalFrameOn I E ∞ e' univ}

/-- **The image of a neck**, with the same time up to the direction and a constant. -/
theorem IsNeck.image {t : L → ℝ} {N : Set L} {T T' : Set ℝ} (h : IsNeck he' t N T)
    {j : OpenPartialHomeomorph L M} (hj : IsFrameIdentification e' e j) (hN : N ⊆ j.source)
    {u : M → ℝ} {ε c : ℝ} (hε : ε = 1 ∨ ε = -1) (hu : ∀ x ∈ N, u (j x) = ε * t x + c)
    (hT : ∀ r, r ∈ T' ↔ ε * (r - c) ∈ T) : IsNeck he u (j '' N) T' := by
  have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hO : IsOpen (j '' N) := j.isOpen_image_of_subset_source h.isOpen hN
  have hTeq : T' = (fun r => ε * (r - c)) ⁻¹' T := ext hT
  have hcont : Continuous fun r : ℝ => ε * (r - c) := by fun_prop
  have hud : ContMDiffOn I 𝓘(ℝ) ∞ u (j '' N) := by
    rintro _ ⟨x, hx, rfl⟩
    refine ContMDiffAt.contMDiffWithinAt ?_
    have h1 : ContMDiffAt I 𝓘(ℝ) ∞ (fun y => ε * t (j.symm y) + c) (j x) := by
      have h2 : ContMDiffAt I 𝓘(ℝ) ∞ t (j.symm (j x)) := by
        rw [j.left_inv (hN hx)]
        exact h.contMDiffOn.contMDiffAt (h.isOpen.mem_nhds hx)
      exact (contMDiffAt_const.mul (h2.comp (j x) (hj.contMDiffOn_symm.contMDiffAt
        (j.open_target.mem_nhds (j.map_source (hN hx)))))).add contMDiffAt_const
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [hO.mem_nhds ⟨x, hx, rfl⟩]
    rintro _ ⟨z, hz, rfl⟩
    rw [j.left_inv (hN hz), hu z hz]
  have hd1 : ∀ k, ∀ x ∈ N, frameDeriv e k u (j x) = ε * frameDeriv e' k t x := fun k x hx => by
    have h1 : MDifferentiableAt I 𝓘(ℝ) u (j x) :=
      (hud.contMDiffAt (hO.mem_nhds ⟨x, hx, rfl⟩)).mdifferentiableAt (by simp)
    have h2 : MDifferentiableAt I 𝓘(ℝ) t x :=
      (h.contMDiffOn.contMDiffAt (h.isOpen.mem_nhds hx)).mdifferentiableAt (by simp)
    have h3 : u ∘ j =ᶠ[𝓝 x] fun y => ε * t y + c := by
      filter_upwards [h.isOpen.mem_nhds hx] with y hy using hu y hy
    rw [← hj.frameDeriv_comp (hN hx) k h1, frameDeriv_eq_of_eventuallyEq h3,
      frameDeriv_comp_real (p := fun r => ε * r + c) (by fun_prop) h2]
    simp
  refine ⟨hO, hud, ?_, ?_, ?_, ?_, ?_, fun K hK hKT => ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    simp only [hd1 _ x hx, mul_pow, sq ε, hε2, one_mul, h.sum_sq x hx]
  · rintro _ i k ⟨x, hx, rfl⟩
    have h1 : MDifferentiableAt I 𝓘(ℝ) (frameDeriv e k u) (j x) :=
      mdifferentiableAt_frameDeriv he hO hud ⟨x, hx, rfl⟩ k
    have h2 : MDifferentiableAt I 𝓘(ℝ) (frameDeriv e' k t) x :=
      mdifferentiableAt_frameDeriv he' h.isOpen h.contMDiffOn hx k
    have h3 : frameDeriv e k u ∘ j =ᶠ[𝓝 x] fun y => ε * frameDeriv e' k t y := by
      filter_upwards [h.isOpen.mem_nhds hx] with y hy using hd1 k y hy
    have := FiniteDimensional.complete ℝ E
    rw [← hj.frameDeriv_comp (hN hx) i h1, frameDeriv_eq_of_eventuallyEq h3,
      frameDeriv_comp_real (p := fun r => ε * r) (by fun_prop) h2]
    have h4 : deriv (fun r : ℝ => ε * r) (frameDeriv e' k t x) = ε := by simp
    simp only [hd1 _ x hx, ← hj.structureFunction_eq (he := he) (he' := he') (hN hx), h4,
      h.frameDeriv_frameDeriv x i k hx, Finset.mul_sum, mul_assoc]
  · exact hTeq ▸ h.isOpen_times.preimage hcont
  · rw [hTeq]
    rcases hε with rfl | rfl
    · exact h.ordConnected.preimage_mono fun a b hab => by linarith
    · exact h.ordConnected.preimage_anti fun a b hab => by linarith
  · rintro _ ⟨x, hx, rfl⟩
    rw [hu x hx, hT, add_sub_cancel_right, ← mul_assoc, hε2, one_mul]
    exact h.mapsTo hx
  · have h1 : IsCompact ((fun r => ε * (r - c)) '' K) := hK.image hcont
    convert (h.isCompact_inter _ h1 ?_).image_of_continuousOn
      (j.continuousOn.mono (inter_subset_left.trans hN)) using 1
    · refine Subset.antisymm ?_ ?_
      · rintro _ ⟨⟨x, hx, rfl⟩, hxK⟩
        refine ⟨x, ⟨hx, u (j x), hxK, ?_⟩, rfl⟩
        show ε * (u (j x) - c) = t x
        rw [hu x hx, add_sub_cancel_right, ← mul_assoc, hε2, one_mul]
      · rintro _ ⟨x, ⟨hx, r, hr, hrx⟩, rfl⟩
        refine ⟨⟨x, hx, rfl⟩, ?_⟩
        show u (j x) ∈ K
        rw [hu x hx, ← hrx, ← mul_assoc, hε2, one_mul, sub_add_cancel]
        exact hr
    · rintro _ ⟨r, hr, rfl⟩
      exact (hT r).1 (hKT hr)

end FurtherProofs.PropertyP
