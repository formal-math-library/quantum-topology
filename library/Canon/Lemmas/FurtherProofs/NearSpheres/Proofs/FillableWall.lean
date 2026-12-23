/-
Walls of least weight: zero sets whose loops are filled within them.
-/
import Canon.Bridge.Proofs.CassonGordon.CutAndPaste
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.SpherePair.Position.Discs
import Canon.Bridge.Proofs.Waldhausen.InjectsGlue

/-!
# Walls whose loops are fillable

A regular zero set is changed inside an open set.  The part of it where a second function is not
negative, a *wall*, is a compact surface, and compressing the wall along a singular disc on one of
its sides whose rim is essential in it lowers its weight.  So a wall of least weight has no such
discs.  A singular disc on both sides is brought to one side by filling innermost circles, after a
collar of the wall is collapsed.

## Main definitions

* `FurtherProofs.NearSpheres.IsWall h₀ W h`: `h` has regular zeros and is `h₀` off a compact part
  of `W`.

## Main results

* `FurtherProofs.NearSpheres.exists_fillable_wall`: a zero set can be changed inside an open set
  so that its loops bounding singular discs there bound singular discs in it.
-/

open Set Metric Function Topology Canon WaldhausenSphere
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.NearSpheres

variable {N : Type*} [TopologicalSpace N]

/-- Loops of a set are fillable in it if they are null-homotopic as soon as they bound. -/
theorem fillable_of_nullhomotopic {A T : Set N}
    (h : ∀ (F : EuclideanSpace ℝ (Fin 2) → N) (γ : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, T)),
      ContinuousOn F (closedBall 0 1) → MapsTo F (closedBall 0 1) A → (∀ z, (γ z : N) = F z) →
        γ.Nullhomotopic) : Fillable A T T := fun F hF hFA hFT => by
  let L : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := Complex.orthonormalBasisOneI.repr
  have hL : MapsTo L.symm (closedBall 0 1) (closedBall 0 1) := fun p hp =>
    mem_closedBall_zero_iff.2 ((L.symm.norm_map p).trans_le (mem_closedBall_zero_iff.1 hp))
  have hL' : MapsTo L.symm (sphere 0 1) (sphere 0 1) := fun p hp =>
    mem_sphere_zero_iff_norm.2 ((L.symm.norm_map p).trans (mem_sphere_zero_iff_norm.1 hp))
  let γ : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, T) :=
    ⟨fun z => ⟨F (L.symm z), hFT (hL' z.2)⟩, (hF.comp_continuous
      (L.symm.continuous.comp continuous_subtype_val)
      fun z => sphere_subset_closedBall (hL' z.2)).subtype_mk _⟩
  let k : C(Circle, sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    ⟨fun u => ⟨L u, mem_sphere_zero_iff_norm.2 ((L.norm_map _).trans (Circle.norm_coe u))⟩,
      (L.continuous.comp continuous_subtype_val).subtype_mk _⟩
  obtain ⟨G, hG, hGT, hGγ⟩ := (nullhomotopic_iff_exists_disc (γ.comp k)).1
    ((h (F ∘ L.symm) γ (hF.comp L.symm.continuous.continuousOn hL) (hFA.comp hL)
      fun _ => rfl).comp_left k)
  refine ⟨G, hG, hGT, fun z hz => (hGγ ⟨z, hz⟩).trans ?_⟩
  exact congrArg F (L.symm_apply_apply z)

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {h₀ h σ : N → ℝ} {W : Set N}

/-- A smooth function with regular zeros that agrees with a given one off a compact part of a given
set. -/
structure IsWall (h₀ : N → ℝ) (W : Set N) (h : N → ℝ) : Prop where
  contMDiff : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h
  regular : ∀ x, h x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0
  eqOn : ∃ C, IsCompact C ∧ C ⊆ W ∧ EqOn h h₀ Cᶜ

/-- Walls of the opposite function. -/
theorem IsWall.neg (hw : IsWall h₀ W h) : IsWall (-h₀) W (-h) where
  contMDiff := contDiff_neg.contMDiff.comp hw.contMDiff
  regular := fun x hx hd => hw.regular x (neg_eq_zero.1 hx) (by
    rw [mfderiv_neg] at hd
    exact neg_eq_zero.1 hd)
  eqOn := hw.eqOn.imp fun C hC => ⟨hC.1, hC.2.1, fun x hx => congrArg Neg.neg (hC.2.2 hx)⟩

/-- The zeros of a wall where `σ` is positive lie in the set where it was changed, if those of the
given function do. -/
theorem IsWall.mem (hw : IsWall h₀ W h) (hz : ∀ x, 0 < σ x → h₀ x = 0 → x ∈ W) {x : N}
    (hx : h x = 0) (hσ : 0 < σ x) : x ∈ W := by
  obtain ⟨C, -, hCW, hC⟩ := hw.eqOn
  by_cases hxC : x ∈ C
  · exact hCW hxC
  · exact hz x hσ ((hC hxC).symm.trans hx)

variable [T2Space N] [CompactSpace N] [IsManifold (𝓡 3) ∞ N]

/-- The part of the zeros of a wall where `σ` is not negative is a surface with boundary. -/
theorem IsWall.halfLevel (hw : IsWall h₀ W h) (hσ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ σ)
    (hWσ : ∀ x ∈ W, 0 < σ x) (htr : ∀ x, h₀ x = 0 → σ x = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (h₀ y, σ y)) x)) :
    IsTopologicalManifoldWithBoundary 2 {x | h x = 0 ∧ 0 ≤ σ x} ∧
      manifoldBoundary 2 {x | h x = 0 ∧ 0 ≤ σ x} =
        {x : {x | h x = 0 ∧ 0 ≤ σ x} | σ x = 0} := by
  obtain ⟨C, hC, hCW, hCh⟩ := hw.eqOn
  refine isTopologicalManifoldWithBoundary_halfLevel hw.contMDiff hσ hw.regular fun x hx hx0 => ?_
  have hxC : x ∉ C := fun h => (hWσ x (hCW h)).ne' hx0
  have he : (fun y => (h y, σ y)) =ᶠ[𝓝 x] fun y => (h₀ y, σ y) := by
    filter_upwards [hC.isClosed.isOpen_compl.mem_nhds hxC] with y hy
    rw [hCh hy]
  rw [he.mfderiv_eq]
  exact htr x ((hCh hxC).symm.trans hx) hx0

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [T2Space N] [CompactSpace N]
  [IsManifold (𝓡 3) ∞ N] in
/-- A loop that is essential in a part of a surface with all inner points bounds no disc in the
surface. -/
theorem not_boundsDiscIn {S T : Set N} (hS : IsTopologicalManifoldWithBoundary 2 S)
    (hST : ∀ x : S, x ∈ manifoldInterior 2 S → (x : N) ∈ T)
    {δ : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, T)} (hδ : ¬ δ.Nullhomotopic) :
    ¬ BoundsDiscIn S (range fun z => (δ z : N)) := by
  rintro ⟨f, hf, hfS, hrim⟩
  have hfT : ∀ p, f p ∈ T := fun p => by
    rcases (mem_closedBall_zero_iff.1 p.2).lt_or_eq with hp | hp
    · exact hST ⟨f p, hfS ⟨p, rfl⟩⟩ ((isOpen_image_openDisc hS
        (hf.continuous.subtype_mk fun q => hfS ⟨q, rfl⟩)
        fun q q' hq => hf.injective (congrArg Subtype.val hq)).2 ⟨p, hp, rfl⟩)
    · obtain ⟨z, hz⟩ := hrim.le ⟨p, hp, rfl⟩
      exact hz ▸ (δ z).2
  have hmem : ∀ z, (δ z : N) ∈ range f := fun z => image_subset_range f _ (hrim.ge ⟨z, rfl⟩)
  let f' : C(closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, T) :=
    ⟨fun p => ⟨f p, hfT p⟩, hf.continuous.subtype_mk _⟩
  let ρ : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    ⟨fun z => hf.toHomeomorph.symm ⟨δ z, hmem z⟩, hf.toHomeomorph.symm.continuous.comp
      ((continuous_subtype_val.comp δ.continuous).subtype_mk _)⟩
  have := (convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).contractibleSpace
    (nonempty_closedBall.2 zero_le_one)
  refine hδ ((?_ : f'.comp ρ = δ) ▸ ((id_nullhomotopic _).comp_left ρ).comp_right f')
  exact ContinuousMap.ext fun z => Subtype.ext
    (congrArg (fun w : range f => (w : N)) (hf.toHomeomorph.apply_symm_apply ⟨δ z, hmem z⟩))

omit [CompactSpace N] [IsManifold (𝓡 3) ∞ N] in
/-- Compressing a compact surface along a disc whose rim bounds no disc in it lowers the weight. -/
theorem surfaceWeight_lt {S S' : Set N} (hS : IsTopologicalManifoldWithBoundary 2 S)
    (hSc : IsCompact S) (hS' : IsTopologicalManifoldWithBoundary 2 S') (hSc' : IsCompact S')
    {c : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2) × ℝ) N}
    (hc : letI := spaceHalfCharts N; IsCompressionChart S c) (hcS : S' = compressed S c)
    (hin : ∀ x : S', (x : N) ∈ c.target → x ∈ manifoldInterior 2 S')
    (hno : ¬ BoundsDiscIn S (c '' (sphere 0 1 ×ˢ {0}))) : surfaceWeight S' < surfaceWeight S := by
  subst hcS
  let := spaceHalfCharts N
  have hcc : compressionCentres c ⊆ c.target := by
    rintro _ (rfl | rfl) <;>
      exact c.map_source (hc.centre_mem_source (by simp [abs_of_pos centreHeight.pos]))
  refine hc.surfaceWeight_compressed_lt_of_isCompact hS hSc hS' hSc' (fun y hy => hin y (hcc hy))
    hno fun y hb h1 => ?_
  have : LocallyPathConnectedSpace (compressed S c) := hS'.locallyPathConnectedSpace
  have : CompactSpace (compressed S c) := isCompact_iff_compactSpace.1 hSc'
  have : CompactSpace (connectedComponent y) :=
    isCompact_iff_compactSpace.1 isClosed_connectedComponent.isCompact
  have : ConnectedSpace (connectedComponent y) :=
    isConnected_iff_connectedSpace.1 isConnected_connectedComponent
  exact nonempty_homeomorph_sphere_of_homTwoCard_eq_one
    (hS'.of_isOpenEmbedding isOpen_connectedComponent.isOpenEmbedding_subtypeVal) hb h1

/-- Compressing a wall along a disc on its upper side whose rim is essential lowers the weight. -/
theorem IsWall.exists_weight_lt (hw : IsWall h₀ W h) (hσ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ σ)
    (hW : IsOpen W) (hWσ : ∀ x ∈ W, 0 < σ x) (htr : ∀ x, h₀ x = 0 → σ x = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (h₀ y, σ y)) x))
    (hz : ∀ x, 0 < σ x → h₀ x = 0 → x ∈ W) {F : EuclideanSpace ℝ (Fin 2) → N}
    (hF : ContinuousOn F (closedBall 0 1)) (hFW : MapsTo F (closedBall 0 1) {x | x ∈ W ∧ 0 ≤ h x})
    (γ : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, {x // x ∈ W ∧ h x = 0}))
    (hγ : ∀ p, (γ p : N) = F p) (hnull : ¬ γ.Nullhomotopic) :
    ∃ h', IsWall h₀ W h' ∧
      surfaceWeight {x | h' x = 0 ∧ 0 ≤ σ x} < surfaceWeight {x | h x = 0 ∧ 0 ≤ σ x} := by
  let := spaceHalfCharts N
  obtain ⟨c, f, h', K, δ, hc, -, hcW, hK, hKc, heq, hs, hreg, hzero, hδc, hδ⟩ :=
    exists_compressed_level hW hw.contMDiff.contMDiffOn (fun x _ => hw.regular x) hF hFW γ hγ hnull
  have hev : ∀ x ∉ K, h' =ᶠ[𝓝 x] h := fun x hx =>
    Filter.eventuallyEq_of_mem (hK.isClosed.isOpen_compl.mem_nhds hx) heq
  have hw' : IsWall h₀ W h' := by
    refine ⟨fun x => ?_, fun x hx => ?_, ?_⟩
    · by_cases hxK : x ∈ K
      · exact hs.contMDiffAt (hW.mem_nhds (hcW (hKc hxK)))
      · exact hw.contMDiff.contMDiffAt.congr_of_eventuallyEq (hev x hxK)
    · by_cases hxK : x ∈ K
      · exact hreg x (hcW (hKc hxK)) hx
      · rw [(hev x hxK).mfderiv_eq]
        exact hw.regular x ((heq hxK).symm.trans hx)
    · obtain ⟨C, hC, hCW, hCh⟩ := hw.eqOn
      refine ⟨C ∪ K, hC.union hK, union_subset hCW (hKc.trans hcW), fun x hx => ?_⟩
      rw [compl_union] at hx
      exact (heq hx.2).trans (hCh hx.1)
  -- in the open set the walls are all zeros
  have hmem : ∀ {f : N → ℝ} {x : N}, x ∈ W →
      (x ∈ {x | f x = 0 ∧ 0 ≤ σ x} ↔ x ∈ {x | x ∈ W ∧ f x = 0}) := fun hx =>
    ⟨fun h => ⟨hx, h.1⟩, fun h => ⟨h.2, (hWσ _ hx).le⟩⟩
  have hcpt : ∀ {f : N → ℝ}, IsWall h₀ W f → IsCompact {x | f x = 0 ∧ 0 ≤ σ x} := fun hf =>
    ((isClosed_eq hf.contMDiff.continuous continuous_const).inter
      (isClosed_le continuous_const hσ.continuous)).isCompact
  obtain ⟨hS, hSb⟩ := hw.halfLevel hσ hWσ htr
  obtain ⟨hS', hSb'⟩ := hw'.halfLevel hσ hWσ htr
  refine ⟨h', hw', surfaceWeight_lt hS (hcpt hw) hS' (hcpt hw') (c := c) ⟨hc.source_eq,
    hc.target_subset, fun p hp => (hmem (hcW (c.map_source hp))).trans (hc.mem_iff p hp)⟩
    (ext fun y => ?_) (fun x hx => by_contra fun hn => (hWσ _ (hcW hx)).ne' (hSb'.subset hn)) ?_⟩
  · by_cases hy : y ∈ c.target
    · rw [← c.right_inv hy, IsCompressionChart.mem_compressed_iff (c.map_target hy),
        hmem (by rw [c.right_inv hy]; exact hcW hy), hzero,
        IsCompressionChart.mem_compressed_iff (c.map_target hy)]
    · rw [IsCompressionChart.mem_compressed_iff_of_notMem hy, mem_ofPred_eq,
        heq fun hyK => hy (hKc hyK)]
      rfl
  · have hrim : c '' (sphere 0 1 ×ˢ {0}) = range fun z => (δ z : N) := by
      ext x
      constructor
      · rintro ⟨⟨z, _⟩, ⟨hz, rfl⟩, rfl⟩
        exact ⟨⟨z, hz⟩, hδc _⟩
      · rintro ⟨z, rfl⟩
        exact ⟨(z, 0), ⟨z.2, rfl⟩, (hδc z).symm⟩
    rw [hrim]
    exact not_boundsDiscIn (T := {x | x ∈ W ∧ h x = 0}) hS (fun x hx => ⟨hw.mem hz x.2.1
      (x.2.2.lt_of_ne' fun h0 => (hSb.superset h0 : x ∈ manifoldBoundary 2 _) hx), x.2.1⟩) hδ

/-- A wall of least weight has its loops fillable on both sides. -/
theorem exists_isWall_fillable (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h₀)
    (hreg : ∀ x, h₀ x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h₀ x ≠ 0) (hσ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ σ)
    (hW : IsOpen W) (hWσ : ∀ x ∈ W, 0 < σ x) (htr : ∀ x, h₀ x = 0 → σ x = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (h₀ y, σ y)) x))
    (hz : ∀ x, 0 < σ x → h₀ x = 0 → x ∈ W) :
    ∃ h, IsWall h₀ W h ∧
      Fillable {x | x ∈ W ∧ 0 ≤ h x} {x | x ∈ W ∧ h x = 0} {x | x ∈ W ∧ h x = 0} ∧
      Fillable {x | x ∈ W ∧ h x ≤ 0} {x | x ∈ W ∧ h x = 0} {x | x ∈ W ∧ h x = 0} := by
  obtain ⟨_, ⟨h, hw, rfl⟩, hmin⟩ := wellFounded_lt.has_min
    ((fun h : N → ℝ => surfaceWeight {x | h x = 0 ∧ 0 ≤ σ x}) '' {h | IsWall h₀ W h})
    ⟨_, h₀, ⟨hh, hreg, ∅, isCompact_empty, empty_subset _, fun _ _ => rfl⟩, rfl⟩
  refine ⟨h, hw, fillable_of_nullhomotopic fun F γ hF hFA hγ => by_contra fun hn => ?_,
    fillable_of_nullhomotopic fun F γ hF hFA hγ => by_contra fun hn => ?_⟩
  · obtain ⟨h', hw', hlt⟩ := hw.exists_weight_lt hσ hW hWσ htr hz hF hFA γ hγ hn
    exact hmin _ ⟨h', hw', rfl⟩ hlt
  · have hs : ∀ f : N → ℝ, {x | (-f) x = 0 ∧ 0 ≤ σ x} = {x | f x = 0 ∧ 0 ≤ σ x} := fun f =>
      ext fun x => and_congr_left' neg_eq_zero
    let e : {x // x ∈ W ∧ h x = 0} ≃ₜ {x // x ∈ W ∧ (-h) x = 0} :=
      Homeomorph.setCongr (ext fun x => and_congr_right' neg_eq_zero.symm)
    let e₁ : C({x // x ∈ W ∧ h x = 0}, {x // x ∈ W ∧ (-h) x = 0}) := e
    let e₂ : C({x // x ∈ W ∧ (-h) x = 0}, {x // x ∈ W ∧ h x = 0}) := e.symm
    have htr' : ∀ x, (-h₀) x = 0 → σ x = 0 →
        Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => ((-h₀) y, σ y)) x) := fun x hx hx0 => by
      let L : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ := (ContinuousLinearEquiv.neg ℝ).prodCongr (.refl ℝ ℝ)
      have h1 := HasMFDerivAt.comp x (L : ℝ × ℝ →L[ℝ] ℝ × ℝ).hasMFDerivAt
        ((hh.prodMk_space hσ).mdifferentiableAt (x := x) (by simp)).hasMFDerivAt
      exact (congrArg (fun D : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℝ => Surjective D)
        h1.mfderiv).mpr (L.surjective.comp (htr x (neg_eq_zero.1 hx) hx0))
    obtain ⟨h', hw', hlt⟩ := hw.neg.exists_weight_lt hσ hW hWσ htr'
      (fun x hx hx0 => hz x hx (neg_eq_zero.1 hx0)) hF (fun p hp => ⟨(hFA hp).1,
        neg_nonneg.2 (hFA hp).2⟩) (e₁.comp γ) (fun p => hγ p) fun hn' => hn (by
          rw [show γ = e₂.comp (e₁.comp γ) from
            ContinuousMap.ext fun z => (e.symm_apply_apply (γ z)).symm]
          exact hn'.comp_right e₂)
    rw [hs h] at hlt
    refine hmin _ ⟨-h', neg_neg h₀ ▸ hw'.neg, rfl⟩ ?_
    beta_reduce
    rwa [hs h']

/-- The lower half of a thin collar of the zeros is collapsed to them by a map that leaves a compact
part of an open set in the open set. -/
theorem exists_collapse_of_isCompact (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ x, h x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0) (hW : IsOpen W) {K : Set N}
    (hK : IsCompact K) (hKW : K ⊆ W) :
    ∃ (η : ℝ) (r : N → N), 0 < η ∧ Continuous r ∧ MapsTo r K W ∧ (∀ x, 0 ≤ h x → r x = x) ∧
      ∀ x, h (r x) = max (h x) (min 0 (3 * h x + 6 * η)) := by
  obtain ⟨ε, c, hε, hc, hch, hc0⟩ := Chartwise.IsCompactSide.exists_slab (h := h)
    ⟨hh, hreg, (isClosed_le continuous_const hh.continuous).isCompact⟩
  have : CompactSpace {x | h x = 0} :=
    isCompact_iff_compactSpace.1 (isClosed_eq hh.continuous continuous_const).isCompact
  -- all points with small values lie in the collar
  obtain ⟨m, hm, hcm⟩ := hc.isOpen_range.isClosed_compl.isCompact.exists_forall_le'
    hh.continuous.abs.continuousOn (a := 0)
    fun x (hx : x ∉ range c) => abs_pos.2 fun h0 => hx ⟨_, hc0 ⟨x, h0⟩⟩
  -- the fibres from points of the compact set to the zeros stay in the open set
  let τ : Icc (-(1 / 2) : ℝ) 0 × Icc (0 : ℝ) 1 → Ioo (-1 : ℝ) 1 := fun q =>
    ⟨q.2 * q.1, by nlinarith [q.1.2.1, q.1.2.2, q.2.2.1, q.2.2.2], by
      nlinarith [q.1.2.1, q.1.2.2, q.2.2.1, q.2.2.2]⟩
  have hτ : Continuous τ := Continuous.subtype_mk (by fun_prop) _
  let B : Set ({x | h x = 0} × Icc (-(1 / 2) : ℝ) 0 × Icc (0 : ℝ) 1) :=
    {q | c (q.1, τ (q.2.1, 1)) ∈ K ∧ c (q.1, τ q.2) ∉ W}
  have hB : IsClosed B := by
    refine (hK.isClosed.preimage (hc.continuous.comp (continuous_fst.prodMk (hτ.comp
      ((continuous_fst.comp continuous_snd).prodMk continuous_const))))).inter
      (hW.isClosed_compl.preimage (hc.continuous.comp (continuous_fst.prodMk
        (hτ.comp continuous_snd))))
  have hτ0 : ∀ q, (τ q : ℝ) = 0 → τ q = ⟨0, by simp⟩ := fun q hq => Subtype.ext hq
  obtain ⟨m', hm', hBm⟩ := hB.isCompact.exists_forall_le' (f := fun q => -(q.2.1 : ℝ)) (a := 0)
    (by fun_prop) fun q hq => neg_pos.2 (q.2.1.2.2.lt_of_ne fun h0 => hq.2 (hKW (by
      have h1 := hq.1
      rw [hτ0 _ (by simp [τ, h0]), hc0] at h1 ⊢
      exact h1)))
  set η : ℝ := min m (min (ε * m') (ε / 2)) / 4
  have hη : 0 < η := by positivity
  have h1 : 3 * η < m := by
    have := min_le_left m (min (ε * m') (ε / 2))
    simp only [η]
    linarith
  have h2 : 3 * η < ε * m' := by
    have := (min_le_right m (min (ε * m') (ε / 2))).trans (min_le_left _ _)
    have : 0 < ε * m' := by positivity
    simp only [η]
    linarith
  have h3 : 3 * η < ε / 2 := by
    have := (min_le_right m (min (ε * m') (ε / 2))).trans (min_le_right _ _)
    simp only [η]
    linarith
  let ψ : Ioo (-1 : ℝ) 1 → Ioo (-1 : ℝ) 1 := fun t =>
    ⟨max t (min 0 (3 * t + 6 * η / ε)), lt_max_of_lt_left t.2.1,
      max_lt t.2.2 ((min_le_left _ _).trans_lt one_pos)⟩
  have hψ : Continuous ψ := Continuous.subtype_mk (by fun_prop) _
  let r : N → N := Function.extend c (fun p => c (p.1, ψ p.2)) id
  have hr : ∀ p, r (c p) = c (p.1, ψ p.2) := fun p => hc.injective.extend_apply _ _ p
  have hεψ : ∀ t, ε * ψ t = max (ε * t) (min 0 (3 * (ε * t) + 6 * η)) := fun t => by
    simp only [ψ]
    rw [mul_max_of_nonneg _ _ hε.le, mul_min_of_nonneg _ _ hε.le, mul_zero]
    congr 2
    field_simp
  have hfix : ∀ a : ℝ, 0 ≤ a ∨ a ≤ -(3 * η) → max a (min 0 (3 * a + 6 * η)) = a := fun a ha =>
    max_eq_left (ha.elim (fun h => (min_le_left _ _).trans h)
      fun h => (min_le_right _ _).trans (by linarith))
  have hid : ∀ x, 0 ≤ h x ∨ h x ≤ -(3 * η) → r x = x := fun x hx => by
    by_cases hxc : x ∈ range c
    · obtain ⟨⟨s, t⟩, rfl⟩ := hxc
      rw [hch] at hx
      have := (hεψ t).trans (hfix _ hx)
      rw [hr, show ψ t = t from Subtype.ext (mul_left_cancel₀ hε.ne' this)]
    · exact extend_apply' _ _ _ hxc
  have hout : ∀ x ∉ range c, 0 < h x ∨ h x < -(3 * η) := fun x hx =>
    (lt_abs.1 (h1.trans_le (hcm x hx))).imp (by intro; linarith) (by intro; linarith)
  refine ⟨η, r, hη, continuous_iff_continuousAt.2 fun x => ?_, fun x hx => ?_,
    fun x hx => hid x (.inl hx), fun x => ?_⟩
  · by_cases hxc : x ∈ range c
    · obtain ⟨p, rfl⟩ := hxc
      rw [← hc.continuousAt_iff]
      exact (hc.continuous.comp (continuous_fst.prodMk (hψ.comp continuous_snd))).continuousAt.congr
        (.of_forall fun q => (hr q).symm)
    · have ho : {y | 0 < h y ∨ h y < -(3 * η)} ∈ 𝓝 x :=
        ((isOpen_lt continuous_const hh.continuous).union
          (isOpen_lt hh.continuous continuous_const)).mem_nhds (hout x hxc)
      exact continuousAt_id.congr (Filter.eventuallyEq_of_mem ho fun y hy =>
        (hid y (hy.imp le_of_lt le_of_lt)).symm)
  · by_cases h0 : 0 ≤ h x ∨ h x ≤ -(3 * η)
    · rw [hid x h0]
      exact hKW hx
    · rw [not_or, not_le, not_le] at h0
      obtain ⟨⟨s, t⟩, rfl⟩ : x ∈ range c := by_contra fun hxc =>
        (hout x hxc).elim h0.1.not_gt h0.2.not_gt
      rw [hch] at h0
      rw [hr]
      have ht0 : (t : ℝ) < 0 := by nlinarith [h0.1]
      have htε : -(1 / 2) < (t : ℝ) := by nlinarith [h0.2]
      have hψ0 : (ψ t : ℝ) ≤ 0 := max_le ht0.le (min_le_left _ _)
      have hψt : (t : ℝ) ≤ ψ t := le_max_left _ _
      by_contra hn
      have hu : (ψ t : ℝ) / t ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg_of_nonpos hψ0 ht0.le, (div_le_one_of_neg ht0).2 hψt⟩
      have hq := hBm (s, ⟨t, htε.le, ht0.le⟩, ⟨_, hu⟩) ⟨by
        rwa [show τ (⟨t, htε.le, ht0.le⟩, 1) = t from Subtype.ext (by simp [τ])], by
        rwa [show τ (⟨t, htε.le, ht0.le⟩, ⟨_, hu⟩) = ψ t from
          Subtype.ext (div_mul_cancel₀ _ ht0.ne)]⟩
      simp only at hq
      nlinarith [h0.2]
  · by_cases hxc : x ∈ range c
    · obtain ⟨⟨s, t⟩, rfl⟩ := hxc
      rw [hr, hch, hch, hεψ]
    · have h0 := (hout x hxc).imp le_of_lt le_of_lt
      rw [hid x h0, hfix _ h0]

/-- Loops of the zeros that bound discs in an open set bound discs in the zeros if those that bound
discs on one side do. -/
theorem fillable_of_sides (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ x, h x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0) (hW : IsOpen W)
    (hpos : Fillable {x | x ∈ W ∧ 0 ≤ h x} {x | x ∈ W ∧ h x = 0} {x | x ∈ W ∧ h x = 0})
    (hneg : Fillable {x | x ∈ W ∧ h x ≤ 0} {x | x ∈ W ∧ h x = 0} {x | x ∈ W ∧ h x = 0}) :
    Fillable W {x | x ∈ W ∧ h x = 0} {x | x ∈ W ∧ h x = 0} := fun F hF hFW hFT => by
  obtain ⟨η, r, hη, hr, hrW, hr0, hrh⟩ := exists_collapse_of_isCompact hh hreg hW
    ((isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn hF) hFW.image_subset
  have hrF : ∀ z ∈ closedBall (0 : ℂ) 1, r (F z) ∈ W := fun z hz => hrW (mem_image_of_mem F hz)
  have h1 : ∀ x, -η ≤ h x + η → 0 ≤ h (r x) := fun x hx => by
    rw [hrh, min_eq_left (by linarith)]
    exact le_max_right _ _
  have h2 : ∀ x, h x + η ≤ η → h (r x) ≤ 0 := fun x hx => by
    rw [hrh]
    exact max_le (by linarith) (min_le_left _ _)
  obtain ⟨G, hG, hGA, hGF⟩ := exists_disc_of_fillable (A := {x | x ∈ W ∧ 0 ≤ h x})
    (B := {x | x ∈ W ∧ h x ≤ 0}) (S := {x | x ∈ W ∧ h x = 0}) (fun x hx => ⟨hx.1, hx.2.ge⟩)
    (fun x hx => ⟨hx.1, hx.2.le⟩) subset_rfl hpos hneg (hr.comp_continuousOn hF)
    (f := fun z => h (F z) + η) ((hh.continuous.comp_continuousOn hF).add continuousOn_const) hη
    (fun z hz => by rw [(hFT hz).2, zero_add]) (fun z hz hz' => ⟨hrF z hz, h1 _ hz'⟩)
    (fun z hz hz' => ⟨hrF z hz, h2 _ hz'⟩)
    fun z hz hz' => ⟨hrF z hz, le_antisymm (h2 _ (abs_le.1 hz').2) (h1 _ (abs_le.1 hz').1)⟩
  have hGF' : EqOn G F (sphere 0 1) := fun z hz => (hGF hz).trans (hr0 _ (hFT hz).2.ge)
  obtain ⟨F', hF', hF'T, hF'G⟩ := hpos G hG hGA fun z hz => by
    rw [hGF' hz]
    exact hFT hz
  exact ⟨F', hF', hF'T, hF'G.trans hGF'⟩

/-- A regular zero set can be changed inside a given open set so that its loops bounding
singular discs there bound singular discs in it. -/
theorem exists_fillable_wall {h₀ σ : N → ℝ} (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h₀)
    (hσ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ σ) (hreg : ∀ x, h₀ x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h₀ x ≠ 0)
    (htr : ∀ x, h₀ x = 0 → σ x = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (h₀ y, σ y)) x))
    {F : Set N} (hF : IsClosed F) (hF0 : ∀ x ∈ F, 0 ≤ σ x → h₀ x ≠ 0) :
    ∃ (h : N → ℝ) (C : Set N), ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h ∧
      (∀ x, h x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0) ∧ IsCompact C ∧
      C ⊆ {x | 0 < σ x ∧ x ∉ F} ∧ EqOn h h₀ Cᶜ ∧
      Fillable {x | 0 < σ x ∧ x ∉ F} {x | 0 < σ x ∧ h x = 0} {x | 0 < σ x ∧ h x = 0} := by
  have hW : IsOpen {x | 0 < σ x ∧ x ∉ F} :=
    (isOpen_lt continuous_const hσ.continuous).inter hF.isOpen_compl
  have hz : ∀ x, 0 < σ x → h₀ x = 0 → x ∈ {x | 0 < σ x ∧ x ∉ F} := fun x hx hx0 =>
    ⟨hx, fun hxF => hF0 x hxF hx.le hx0⟩
  obtain ⟨h, hw, hpos, hneg⟩ := exists_isWall_fillable hh hreg hσ hW (fun x hx => hx.1) htr hz
  obtain ⟨C, hC, hCW, hCh⟩ := hw.eqOn
  have hT : {x | x ∈ {x | 0 < σ x ∧ x ∉ F} ∧ h x = 0} = {x | 0 < σ x ∧ h x = 0} :=
    ext fun x => ⟨fun hx => ⟨hx.1.1, hx.2⟩, fun hx => ⟨hw.mem hz hx.2 hx.1, hx.2⟩⟩
  exact ⟨h, C, hw.contMDiff, hw.regular, hC, hCW, hCh,
    hT ▸ fillable_of_sides hw.contMDiff hw.regular hW hpos hneg⟩

end FurtherProofs.NearSpheres
