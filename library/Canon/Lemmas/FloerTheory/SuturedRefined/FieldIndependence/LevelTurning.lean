/-
The low level, the holonomy of the two flows there and the logarithm of its turning.
-/
import Canon.Lemmas.FloerTheory.SuturedRefined.FieldIndependence.SideFlows
import Canon.Lemmas.Surface.SupportedTurning.Descent

/-!
# The turning of the holonomy

The low level is an open surface: each of its components carries the orbits of a component of the
surface without the lower circles, which reaches the boundary.  In a continuous frame of the
level the holonomy from the first flow to the second turns the first vector by a factor with a
logarithm that vanishes over the outside of the compact part.

## Main definitions

* `FarFloer.Sutured.SideData.level`: the low level.

## Main results

* `FarFloer.Sutured.SideData.not_isCompact_level_component`: no component is compact.
* `FarFloer.Sutured.SideData.exists_turning`: the frame and the logarithm.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Topology Complex

noncomputable section

namespace FarFloer.Sutured

open _root_.Sutured

/-- Two continuous fields of an open surface and a trivialisation which reads them as `1` and
`I`. -/
theorem exists_frame_of_trivialisation {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [SigmaCompactSpace S] (hS : ∀ p : S, ¬ IsCompact (connectedComponent p)) :
    ∃ (τ : ∀ p : S, TangentSpace 𝓘(ℝ, ℂ) p →L[ℝ] ℂ) (X₁ X₂ : ∀ p : S, TangentSpace 𝓘(ℝ, ℂ) p),
      Continuous (fun v : TangentBundle 𝓘(ℝ, ℂ) S => τ v.1 v.2) ∧
      (∀ p, 0 < ContinuousLinearMap.det (R := ℝ) (M := ℂ) (τ p)) ∧
      Continuous (fun p => (⟨p, X₁ p⟩ : TangentBundle 𝓘(ℝ, ℂ) S)) ∧
      Continuous (fun p => (⟨p, X₂ p⟩ : TangentBundle 𝓘(ℝ, ℂ) S)) ∧
      ∀ p, τ p (X₁ p) = 1 ∧ τ p (X₂ p) = I := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ S := HeegaardFloer.SmoothEmbedding.isManifold_real S
  have : IsManifold 𝓘(ℝ, ℂ) 1 S := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨F, hF, hFS⟩ := Surface.exists_contMDiff_noncritical hS
  obtain ⟨W, ξ, -, hFW, hξ0, hξ⟩ :=
    Sutured.CountedSpinc.exists_continuousOn_field_of_contMDiff hF
  obtain rfl : W = univ := eq_univ_of_forall fun p => hFW (hFS p)
  obtain ⟨τ, hτ, hdet⟩ := Surface.exists_trivialisation hS
  let u : ∀ p : S, TangentSpace 𝓘(ℝ, ℂ) p := fun p => (1 * ξ p : ℂ)
  let w : ∀ p : S, TangentSpace 𝓘(ℝ, ℂ) p := fun p => (I * ξ p : ℂ)
  have hu : Continuous fun p => (⟨p, u p⟩ : TangentBundle 𝓘(ℝ, ℂ) S) :=
    continuousOn_univ.1 (hξ 1)
  have hw : Continuous fun p => (⟨p, w p⟩ : TangentBundle 𝓘(ℝ, ℂ) S) :=
    continuousOn_univ.1 (hξ I)
  set A : S → ℂ := fun p => τ p (u p)
  set B : S → ℂ := fun p => τ p (w p)
  have hA : Continuous A := hτ.comp hu
  have hB : Continuous B := hτ.comp hw
  have hinj : ∀ p, Injective (τ p) := fun p => by
    let T : ℂ →L[ℝ] ℂ := τ p
    exact ((Module.End.isUnit_iff _).1 ((LinearMap.isUnit_iff_isUnit_det (T : ℂ →ₗ[ℝ] ℂ)).2
      (isUnit_iff_ne_zero.2 (hdet p).ne'))).1
  set Δ : S → ℝ := fun p => (A p).re * (B p).im - (A p).im * (B p).re
  have hΔ : ∀ p, Δ p ≠ 0 := fun p h0 => by
    -- a real combination of the two read vectors would vanish
    have hzero : ∀ r s : ℝ, r • A p + s • B p = 0 → r = 0 ∧ s = 0 := fun r s h => by
      have h1 : τ p (r • u p + s • w p) = τ p 0 := by
        rw [map_add, map_smul, map_smul, map_zero]; exact h
      have h2 : ((r : ℂ) + s * I) * ξ p = 0 := by
        have h3 : r • (1 * ξ p) + s • (I * ξ p) = (0 : ℂ) := hinj p h1
        rw [real_smul, real_smul] at h3
        linear_combination h3
      have h4 := (mul_eq_zero.1 h2).resolve_right (hξ0 p trivial)
      exact ⟨by simpa using congrArg re h4, by simpa using congrArg im h4⟩
    by_cases hre : (A p).re = 0 ∧ (B p).re = 0
    · obtain ⟨r, s⟩ := hzero (B p).im (-(A p).im) (Complex.ext (by simp [hre.1, hre.2])
        (by simp; ring))
      have := hzero 1 0 (Complex.ext (by simp [hre.1]) (by simp [neg_eq_zero.1 s]))
      exact one_ne_zero this.1
    · obtain ⟨r, s⟩ := hzero (B p).re (-(A p).re) (Complex.ext (by simp; ring) (by
        simp only [Δ] at h0
        simp; linarith))
      exact hre ⟨neg_eq_zero.1 s, r⟩
  have hAc : Continuous fun p => (A p).re := continuous_re.comp hA
  have hAs : Continuous fun p => (A p).im := continuous_im.comp hA
  have hBc : Continuous fun p => (B p).re := continuous_re.comp hB
  have hBs : Continuous fun p => (B p).im := continuous_im.comp hB
  have hΔc : Continuous Δ := (hAc.mul hBs).sub (hAs.mul hBc)
  have hcomb : ∀ {a b : S → ℝ}, Continuous a → Continuous b →
      Continuous fun p => (⟨p, a p • u p + b p • w p⟩ : TangentBundle 𝓘(ℝ, ℂ) S) :=
    fun {a b} ha hb => ((((contMDiff_zero_iff (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, ℝ))).2 ha).smul_section
      (contMDiff_zero_iff.2 hu)).add_section (((contMDiff_zero_iff (I := 𝓘(ℝ, ℂ))
        (I' := 𝓘(ℝ, ℝ))).2 hb).smul_section (contMDiff_zero_iff.2 hw))).continuous
  refine ⟨τ, fun p => ((B p).im / Δ p) • u p + (-(A p).im / Δ p) • w p,
    fun p => (-(B p).re / Δ p) • u p + ((A p).re / Δ p) • w p, hτ, hdet,
    hcomb (hBs.div hΔc hΔ) (hAs.neg.div hΔc hΔ), hcomb (hBc.neg.div hΔc hΔ) (hAc.div hΔc hΔ),
    fun p => ⟨?_, ?_⟩⟩
  all_goals
    rw [map_add, map_smul, map_smul]
    show (_ : ℝ) • A p + (_ : ℝ) • B p = _
    have := hΔ p
    refine Complex.ext ?_ ?_ <;> simp <;> field_simp <;> simp only [Δ] <;> ring

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D D' : BalancedDiagram γ}

namespace SideData

variable (P : SideData D D')

/-- The low level in the interior. -/
abbrev level : Set M := {q : M | q ∈ (𝓡∂ 3).interior M ∧ D.height q = P.c}

/-- The point of the low level below a point of the surface off the circles. -/
theorem levelPoint_mem_level {z : D.Surface} (hz : ∀ i, z ∉ range (D.lower i)) :
    levelPoint D.height P.Θ P.c (D.inclusion z) ∈ P.level := by
  obtain ⟨h1, h2, -⟩ := P.side.levelPoint_low P.neg_one_lt P.c_neg.le P.c_lt hz
  exact ⟨h1, h2⟩

/-- The point below is continuous off the circles. -/
theorem continuousAt_levelPoint {z : D.Surface} (hz : ∀ i, z ∉ range (D.lower i)) :
    ContinuousAt (fun w => levelPoint D.height P.Θ P.c (D.inclusion w)) z :=
  ContinuousAt.comp (g := levelPoint D.height P.Θ P.c)
    (P.side.flow.continuousAt_flow_levelTime
      (P.side.field_ne_zero_of_eq_zero (inclusion_mem D z).2)
      ((P.side.exists_time_iff_not_mem_range P.neg_one_lt P.c_neg.le P.c_lt z).2 hz))
    D.isEmbedding.continuous.continuousAt

/-- A part of the surface that lies over a compact part of the level keeps away from the
boundary. -/
theorem notMem_boundary_of_mem_closure {C : Set P.level} (hC : IsCompact C) {A : Set D.Surface}
    (hA : ∀ z ∈ A, levelPoint D.height P.Θ P.c (D.inclusion z) ∈ Subtype.val '' C) {y : M}
    (hy : y ∈ closure (D.inclusion '' A)) : y ∉ (𝓡∂ 3).boundary M := by
  intro hyb
  have h := P.side.flow
  have hy0 : D.height y = 0 := closure_minimal
    (by rintro _ ⟨z, -, rfl⟩; exact (inclusion_mem D z).2)
    (isClosed_eq h.contMDiff_height.continuous continuous_const) hy
  have hyi : y ∉ (𝓡∂ 3).interior M := by rwa [← mem_compl_iff, ModelWithCorners.compl_interior]
  have hex : ∃ t, D.height (P.Θ t y) = P.c :=
    (P.side.exists_time_level_or P.neg_one_lt P.c_neg.le hy0).resolve_right fun ⟨i, hi⟩ => by
      obtain ⟨t, ht⟩ := (hi.eventually ((Brouwer.isOpen_manifoldInterior (𝓡∂ 3)).mem_nhds
        (P.side.mem_interior i))).exists
      exact hyi ((h.mem_interior_iff t y).1 ht)
  have hmem : levelPoint D.height P.Θ P.c y ∈ closure (Subtype.val '' C) :=
    (h.continuousAt_flow_levelTime (P.side.field_ne_zero_of_eq_zero hy0)
      hex).continuousWithinAt.mem_closure hy (by rintro _ ⟨z, hz, rfl⟩; exact hA z hz)
  rw [(hC.image continuous_subtype_val).isClosed.closure_eq] at hmem
  obtain ⟨l, -, hl⟩ := hmem
  exact hyi ((h.mem_interior_iff (levelTime D.height P.Θ P.c y) y).1
    (show levelPoint D.height P.Θ P.c y ∈ _ from hl ▸ l.2.1))

/-- The points below a connected part of the surface off the circles are in one component. -/
theorem exists_preconnected_below {A : Set D.Surface} (hA : IsPreconnected A)
    (hoff : ∀ z ∈ A, ∀ i, z ∉ range (D.lower i)) :
    IsPreconnected {l : P.level | ∃ z ∈ A, levelPoint D.height P.Θ P.c (D.inclusion z) = l} := by
  refine IsEmbedding.subtypeVal.isInducing.isPreconnected_image.1 ?_
  have e : Subtype.val '' {l : P.level | ∃ z ∈ A, levelPoint D.height P.Θ P.c (D.inclusion z) = l} =
      (fun w => levelPoint D.height P.Θ P.c (D.inclusion w)) '' A := by
    ext q
    exact ⟨fun ⟨l, ⟨z, hz, he⟩, hl⟩ => ⟨z, hz, he.trans hl⟩,
      fun ⟨z, hz, he⟩ => ⟨⟨q, he ▸ P.levelPoint_mem_level (hoff z hz)⟩, ⟨z, hz, he⟩, rfl⟩⟩
  rw [e]
  exact hA.image _ fun z hz => (P.continuousAt_levelPoint (hoff z hz)).continuousWithinAt

variable [ChartedSpace ℂ P.level] [RiemannSurface P.level]

omit [RiemannSurface P.level] in
/-- **The level is open.**  No component of the level is compact. -/
theorem not_isCompact_level_component (x : P.level) : ¬ IsCompact (connectedComponent x) := by
  intro hC
  have : LocallyConnectedSpace P.level := ChartedSpace.locallyConnectedSpace ℂ P.level
  have hfin : {y : P.level | ¬∃ t, D.height (P.Θ t y) = 0}.Finite :=
    ((P.side.finite_feet P.neg_one_lt P.c_neg.le P.c_lt P.saddle).preimage
      Subtype.val_injective.injOn).subset fun y hy => ⟨y.2.2, hy⟩
  obtain ⟨x', hx0, hx'⟩ := (dense_compl_of_finite hfin).exists_mem_open isOpen_connectedComponent
    ⟨x, mem_connectedComponent⟩
  have hr : ∃ t, D.height (P.Θ t x') = 0 := not_not.1 fun h => absurd h (by simpa using hx0)
  obtain ⟨w, hw, -, hwx⟩ :=
    P.side.exists_crossing P.neg_one_lt P.c_neg.le P.c_lt x'.2.1 x'.2.2 hr
  have hwc : w ∉ Manifold3.circleSet D.lower := fun h =>
    let ⟨i, hi⟩ := mem_iUnion.1 h; hw i hi
  obtain ⟨y, hy, hyb⟩ := D.lower_reaches w hwc
  have hoff : ∀ z ∈ connectedComponentIn (Manifold3.circleSet D.lower)ᶜ w,
      ∀ i, z ∉ range (D.lower i) := fun z hz i hi =>
    connectedComponentIn_subset _ _ hz (mem_iUnion.2 ⟨i, hi⟩)
  refine P.notMem_boundary_of_mem_closure hC (fun z hz => ?_) hy hyb
  refine ⟨⟨_, P.levelPoint_mem_level (hoff z hz)⟩, ?_, rfl⟩
  rw [← connectedComponent_eq_iff_mem.2 hx']
  exact (P.exists_preconnected_below isPreconnected_connectedComponentIn
    hoff).subset_connectedComponent
    (x := x') ⟨w, mem_connectedComponentIn hwc, hwx⟩ ⟨z, hz, rfl⟩

/-- **The turning.**  The holonomy of the two flows on the level, a frame, and a logarithm of the
factor by which the holonomy turns its first vector, zero over the outside. -/
theorem exists_turning (hj : ContMDiff 𝓘(ℝ, ℂ) (𝓡∂ 3) ∞ (Subtype.val : P.level → M))
    (hjpos : ∀ z : P.level, IsPositiveFrame o (z : M)
      ![P.v z, mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) Subtype.val z (1 : ℂ),
        mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) Subtype.val z Complex.I])
    (hjr : ∀ z : P.level, ∃ π : M → ℂ,
      ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℂ) ∞ π (z : M) ∧ ∀ᶠ x in 𝓝 z, π x.1 = chartAt ℂ z x) :
    ∃ (ψ : P.level ≃ₜ P.level) (F K : Set P.level) (hoff : EqOn ψ id Kᶜ)
      (X₁ X₂ : ∀ y : P.level, TangentSpace 𝓘(ℝ, ℂ) y) (lam : P.level → ℂ),
      F.Finite ∧ IsCompact K ∧ F ⊆ K ∧
      (Subtype.val '' F = {q | q ∈ (𝓡∂ 3).interior M ∧ D.height q = P.c ∧
        ¬∃ t, D.height (P.Θ t q) = 0}) ∧
      (∀ y, y ∈ K ↔ ∀ z ∉ P.core, levelPoint D.height P.Θ P.c (D.inclusion z) ≠ y.1) ∧
      (∀ {x y} (hx : x ∉ K) (hy : y ∉ K) (p : Path x y), (∀ t, p t ∉ F) →
        ((p.map ψ.continuous).cast (hoff hx).symm (hoff hy).symm).Homotopic p) ∧
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ψ Fᶜ ∧
      (∀ z, (∀ i, z ∉ range (D.lower i)) →
        ∀ y : P.level, y.1 = levelPoint D.height P.Θ P.c (D.inclusion z) →
          (ψ y).1 = levelPoint D'.height P.Θ' P.c (D.inclusion z)) ∧
      Continuous (fun p => (⟨p, X₁ p⟩ : TangentBundle 𝓘(ℝ, ℂ) P.level)) ∧
      Continuous (fun p => (⟨p, X₂ p⟩ : TangentBundle 𝓘(ℝ, ℂ) P.level)) ∧
      (∀ (p : P.level) (r s : ℝ), r • X₁ p + s • X₂ p = 0 → r = 0 ∧ s = 0) ∧
      ContinuousOn lam Fᶜ ∧ (∀ y ∉ K, lam y = 0) ∧
      ∀ y ∉ F, mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ y (X₁ y) =
        (exp (lam y)).re • X₁ (ψ y) + (exp (lam y)).im • X₂ (ψ y) := by
  obtain ⟨ψ, F, K, hoff, hF, hK, hFK, hFe, hKe, hpath, hsm, hdet, hcross⟩ :=
    P.side.exists_holonomy P.side' D.contMDiff
      (fun z => by
        rw [P.eq_field _ ((inclusion_mem D z).2.ge.trans' P.c_neg.le) (inclusion_mem D z).2.le]
        exact D.positive z)
      P.positive' P.neg_one_lt P.c_neg P.lt_b P.b_lt P.b_lt' P.saddle P.saddle' P.bottom
      P.isCompact_core (fun i => (image_subset_iff.1 (P.circle_subset i)).trans
        (P.nearCircles_subset.trans interior_subset))
      (fun z hz s h1 h0 => ⟨s, (P.agree z (fun h => hz (interior_subset h)) s h1 h0).1⟩) hj hjpos
      hjr
  have hS := P.not_isCompact_level_component
  have : LocallyConnectedSpace P.level := ChartedSpace.locallyConnectedSpace ℂ P.level
  have : LocallyCompactSpace P.level := ChartedSpace.locallyCompactSpace ℂ P.level
  have : SecondCountableTopology (EuclideanHalfSpace 3) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) M
  have : SecondCountableTopology P.level :=
    IsEmbedding.subtypeVal.isInducing.secondCountableTopology
  obtain ⟨τ, X₁, X₂, hτ, hτd, hX₁, hX₂, hread⟩ := exists_frame_of_trivialisation hS
  have hτi : ∀ p, Injective (τ p) := fun p => by
    let T : ℂ →L[ℝ] ℂ := τ p
    exact ((Module.End.isUnit_iff _).1 ((LinearMap.isUnit_iff_isUnit_det (T : ℂ →ₗ[ℝ] ℂ)).2
      (isUnit_iff_ne_zero.2 (hτd p).ne'))).1
  have hends : ∀ p ∉ K, ¬ IsCompact (closure (connectedComponentIn Kᶜ p)) := by
    intro p hp hc
    obtain ⟨z, hz, hzp⟩ : ∃ z ∉ P.core, levelPoint D.height P.Θ P.c (D.inclusion z) = p.1 := by
      simpa [not_forall] using mt (hKe p).2 hp
    have hoffC : ∀ w ∈ connectedComponentIn P.coreᶜ z, ∀ i, w ∉ range (D.lower i) :=
      fun w hw i hi => connectedComponentIn_subset _ _ hw
        (interior_subset (P.nearCircles_subset (P.circle_subset i ⟨w, hi, rfl⟩)))
    have hbelow : {l : P.level | ∃ w ∈ connectedComponentIn P.coreᶜ z,
        levelPoint D.height P.Θ P.c (D.inclusion w) = l} ⊆ connectedComponentIn Kᶜ p := by
      refine (P.exists_preconnected_below isPreconnected_connectedComponentIn
        hoffC).subset_connectedComponentIn ⟨z, mem_connectedComponentIn hz, hzp⟩ ?_
      rintro l ⟨w, hw, hwl⟩ hlK
      exact (hKe l).1 hlK w (connectedComponentIn_subset _ _ hw) hwl
    refine P.filled z hz ?_
    have hsub : closure (D.inclusion '' connectedComponentIn P.coreᶜ z) ⊆ range D.inclusion := by
      intro y hy
      refine D.range_inclusion.symm.subset ⟨?_, ?_⟩
      · rw [← ModelWithCorners.compl_boundary]
        exact P.notMem_boundary_of_mem_closure hc (fun w hw =>
          ⟨⟨_, P.levelPoint_mem_level (hoffC w hw)⟩, subset_closure (hbelow ⟨w, hw, rfl⟩), rfl⟩) hy
      · exact closure_minimal (by rintro _ ⟨w, -, rfl⟩; exact (inclusion_mem D w).2)
          (isClosed_eq P.side.flow.contMDiff_height.continuous continuous_const) hy
    rw [D.isEmbedding.isInducing.isCompact_iff,
      D.isEmbedding.isInducing.closure_eq_preimage_closure_image,
      image_preimage_eq_of_subset hsub]
    exact isClosed_closure.isCompact
  obtain ⟨ℓ, hℓ, hℓ0, hℓe⟩ := Surface.exists_log_complexPart hS hτ hτd ψ hF hK hFK hends hoff hsm
    hdet hpath
  obtain ⟨T, hTc, hT⟩ := Surface.exists_continuous_reading hτ hτi hF.isClosed.isOpen_compl
    (hsm.of_le (by simp))
  have hTd : ∀ y ∉ F, 0 < (T y).det := fun y hy => by
    let A : ℂ →L[ℝ] ℂ := τ y
    let B : ℂ →L[ℝ] ℂ := τ (ψ y)
    let C : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ y
    have h : (T y).comp A = B.comp C := ContinuousLinearMap.ext (hT y)
    have h1 : (T y).det * A.det = B.det * C.det := by
      rw [← show ((T y).comp A).det = (T y).det * A.det from LinearMap.det_comp _ _, h]
      exact LinearMap.det_comp _ _
    exact (mul_pos_iff_of_pos_right (hτd y)).1 (h1 ▸ mul_pos (hτd (ψ y)) (hdet y hy))
  have hq : ∀ y ∉ F, 0 < (1 + conjPart (T y) / linearPart (T y)).re := fun y hy => by
    simpa using re_pos_one_add_conjPart_div (hTd y hy) (u := 1) (by simp)
  refine ⟨ψ, F, K, hoff, X₁, X₂, fun y => ℓ y + log (1 + conjPart (T y) / linearPart (T y)), hF, hK,
    hFK, hFe, hKe, hpath, hsm, hcross, hX₁, hX₂, fun p r s h => ?_, ?_, fun y hy => ?_,
    fun y hy => ?_⟩
  · have h1 := congrArg (τ p) h
    rw [map_add, map_smul, map_smul, (hread p).1, (hread p).2, map_zero] at h1
    exact ⟨by simpa using congrArg re h1, by simpa using congrArg im h1⟩
  · exact hℓ.add ((continuousOn_const.add ((continuous_conjPart.comp_continuousOn hTc).div
      (continuous_linearPart.comp_continuousOn hTc)
      fun y hy => linearPart_ne_zero_of_det_pos (hTd y hy))).clog
      fun y hy => Or.inl (hq y hy))
  · have hid : T y = ContinuousLinearMap.id ℝ ℂ := Surface.apply_eq_of_fixed hτi
      (fun x _ v => hT x v) hK.isClosed.isOpen_compl (fun x hx => hoff hx) hy fun h => hy (hFK h)
    simp [hℓ0 y hy, hid, conjPart]
  · refine hτi (ψ y) ?_
    rw [map_add, map_smul, map_smul, (hread _).1, (hread _).2]
    show τ (ψ y) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ y (X₁ y)) = _
    rw [← hT y (X₁ y), (hread y).1, real_smul, real_smul, mul_one, re_add_im, exp_add,
      exp_log (fun h => by have := hq y hy; rw [h] at this; exact lt_irrefl _ this),
      hℓe y hy (T y) (ContinuousLinearMap.ext (hT y)), apply_eq_parts, map_one, mul_one, mul_one]
    field_simp [linearPart_ne_zero_of_det_pos (hTd y hy)]

end SideData

end FarFloer.Sutured

end
