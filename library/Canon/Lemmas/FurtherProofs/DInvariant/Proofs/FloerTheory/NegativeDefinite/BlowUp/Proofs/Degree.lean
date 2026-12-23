import Canon.Lemmas.Bordism.BoundarylessEnds
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.AlgebraicTopology.RelativeCup
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.BlowUp.Proofs.Collapse
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.HandleCalculus.ProjectiveTrisection.Degree

/-!
# Fundamental cycles under the collapses

The collapse onto the bordism carries fundamental cycles to fundamental cycles.  The collapse
onto the plane carries one, up to a chain in the affine chart about `[0 : 0 : 1]`, to the negative
of a fundamental cycle of the complex orientation.  So an integral cocycle which vanishes on that
chart and has value one on the line has square minus one on the image.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.BlowUp.exists_of_mem_boundary`: the
  boundary of a blow-up.
*
  `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.BlowUp.IsCollapsePair.isFundamentalCycle_push`:
  degree one.
*
  `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.BlowUp.IsCollapsePair.cup_self_push_eq_neg_one`:
  the plane. -/

open scoped Manifold ContDiff Topology

open Set Function Filter Metric Topology Module AlgebraicTopology
  FurtherProofs.DInvariant.AlgebraicTopology BordismB FurtherProofs.DInvariant.BordismB Kirby
  FurtherProofs.DInvariant.Kirby Kirby.ProjectivePlane

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.BlowUp

open FurtherProofs.DInvariant

/-- Four-space. -/
@[reducible] private def R4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The two-sphere. -/
@[reducible] private def S2 : Type := ↥(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)

variable {A B : BordismB.ClosedOrientedManifold 3} {W W' : BordismB A B} {i : R4 → W.carrier}
  {j₁ : W.carrier → W'.carrier} {j₂ : reversedPlane.carrier → W'.carrier}

/-- A boundary point of a blow-up is one of the bordism. -/
theorem exists_of_mem_boundary (h : IsBlowUp W W' i j₁ j₂) {p : W'.carrier}
    (hp : p ∈ (𝓡∂ 4).boundary W'.carrier) :
    ∃ x ∈ (𝓡∂ 4).boundary W.carrier, x ∉ range i ∧ j₁ x = p := by
  rw [← range_boundaryMap] at hp
  obtain ⟨a, rfl⟩ := hp
  have hi : ∀ {x}, x ∈ (𝓡∂ 4).boundary W.carrier → x ∉ range i := fun hx ⟨v, hv⟩ =>
    h.isBall.notMem_boundary v (hv ▸ hx)
  cases a with
  | inl a => exact ⟨_, inEnd_mem_boundary W a, hi (inEnd_mem_boundary W a), h.map_inEnd a⟩
  | inr b => exact ⟨_, outEnd_mem_boundary W b, hi (outEnd_mem_boundary W b), h.map_outEnd b⟩

/-- A map which inverts a positive local diffeomorphism near a point which it takes only there
carries local cycles to local cycles. -/
theorem isLocalCycleAt_push_of_inverse {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type}
    [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [IsManifold I 1 X]
    {oX : Manifold.Orientation I X} {c : C(W'.carrier, X)} {j : X → W'.carrier} {x : X}
    (hx : I.IsInteriorPoint x) (hj : IsLocalDiffeomorphAt I (𝓡∂ 4) ∞ j x)
    (ho : oX.PreservesAt W'.orientation j x) (hcj : c ∘ j =ᶠ[𝓝 x] id)
    (huniq : ∀ z, c z = x → z = j x) {z : singularChain W'.carrier (2 + 2)}
    (hz : Manifold.IsLocalCycleAt W'.orientation z (j x)) :
    Manifold.IsLocalCycleAt oX (singularChainPush (2 + 2) c z) x := by
  have hx' : c (j x) = x := hcj.self_of_nhds
  have hint : (𝓡∂ 4).IsInteriorPoint (j x) := (hj.isInteriorPoint_iff (by simp)).1 hx
  have hev : hj.localInverse =ᶠ[𝓝 (j x)] c := by
    have h1 : ∀ᶠ y in 𝓝 (j x), c (j (hj.localInverse y)) = hj.localInverse y := by
      have ht : Tendsto hj.localInverse (𝓝 (j x)) (𝓝 x) := by
        have h := hj.localInverse_contMDiffAt.continuousAt
        rwa [ContinuousAt, hj.localInverse_left_inv hj.localInverse_mem_target] at h
      exact ht.eventually hcj
    filter_upwards [h1, hj.localInverse_eventuallyEq_right] with y hy hy'
    rw [← hy, show j (hj.localInverse y) = y from hy']
  have hcd : MDifferentiableAt (𝓡∂ 4) I c (j x) :=
    (hj.localInverse_contMDiffAt.mdifferentiableAt (by simp)).congr_of_eventuallyEq hev.symm
  have hor : W'.orientation.PreservesAt oX c (j x) :=
    Manifold.Orientation.PreservesAt.of_comp_right ho
      ((oX.preservesAt_id x).congr_of_eventuallyEq hcj.symm) hcd
      (hj.contMDiffAt.mdifferentiableAt (by simp))
  have h := Manifold.IsLocalCycleAt.push (o := W'.orientation) (o' := oX)
    finrank_euclideanSpace_fin c hint (hx'.symm ▸ hx) hcd hor
    (fun y hy => huniq y (hy.trans hx')) hz
  rwa [hx'] at h

namespace IsCollapsePair

variable {h : IsBlowUp W W' i j₁ j₂} {c₁ : C(W'.carrier, W.carrier)}
  {c₂ : C(W'.carrier, ProjectivePlane)}

/-- The first collapse carries the boundary to the boundary. -/
theorem mapsTo_boundary (hc : IsCollapsePair h c₁ c₂) :
    MapsTo c₁ ((𝓡∂ 4).boundary W'.carrier) ((𝓡∂ 4).boundary W.carrier) := by
  intro p hp
  obtain ⟨x, hx, hxr, rfl⟩ := exists_of_mem_boundary h hp
  rw [hc.left_inv x fun hx' => hxr (image_subset_range _ _ hx')]
  exact hx

/-- The second collapse carries the boundary into the affine chart about `[0 : 0 : 1]`. -/
theorem mapsTo_boundary_affine (hc : IsCollapsePair h c₁ c₂) :
    MapsTo c₂ ((𝓡∂ 4).boundary W'.carrier) (affine 2) := by
  intro p hp
  obtain ⟨x, -, hxr, rfl⟩ := exists_of_mem_boundary h hp
  exact hc.mapsTo_affine x fun e => hxr ⟨0, e.symm⟩

/-- **The collapse onto the bordism has degree one.** -/
theorem isFundamentalCycle_push (hc : IsCollapsePair h c₁ c₂)
    {z : singularChain W'.carrier (2 + 2)}
    (hz : Manifold.IsFundamentalCycle W'.orientation z) :
    Manifold.IsFundamentalCycle W.orientation (singularChainPush (2 + 2) c₁ z) := by
  have hi := h.isBall
  have hn := HandleCalculus.Wall.isNeck_of_sumData h
  obtain ⟨hr, hb, hloc⟩ := Manifold.isFundamentalCycle_iff.1 hz
  have hb' : singularChainBoundary W.carrier (2 + 2) (singularChainPush (2 + 2) c₁ z) ∈
      singularChainsIn W.carrier ((𝓡∂ 4).boundary W.carrier) (2 + 2 - 1) := by
    rw [singularChainBoundary_singularChainPush]
    exact singularChainPush_mem_singularChainsIn _ _ (fun _ hx => hc.mapsTo_boundary hx) hb
  have hcl : IsClosed (i '' closedBall 0 2) :=
    ((isCompact_closedBall 0 2).image hn.left.continuous).isClosed
  have hout : ∀ x, (𝓡∂ 4).IsInteriorPoint x → x ∉ i '' closedBall 0 2 →
      Manifold.IsLocalCycleAt W.orientation (singularChainPush (2 + 2) c₁ z) x := fun x hx hxK => by
    have hne : x ≠ i 0 := fun e => hxK (e ▸ ⟨0, mem_closedBall_self zero_le_two, rfl⟩)
    refine isLocalCycleAt_push_of_inverse hx (h.smooth₁ ⟨x, hne⟩) (h.preserves₁ x hne)
      (eventually_of_mem (hcl.isOpen_compl.mem_nhds hxK) fun y hy => hc.left_inv y hy)
      (fun w hw => (hc.unique w (by rw [hw]; exact hxK)).trans (congrArg j₁ hw))
      (hloc _ (((h.smooth₁ ⟨x, hne⟩).isInteriorPoint_iff (by simp)).1 hx))
  refine Manifold.isFundamentalCycle_iff.2 ⟨hr, hb', fun x hx => ?_⟩
  by_cases hxK : x ∈ i '' closedBall 0 2
  · have hfar : i (EuclideanSpace.single 0 3) ∉ i '' closedBall 0 2 := by
      rw [hn.left.injective.mem_set_image, mem_closedBall_zero_iff]
      simp
      norm_num
    refine (hout _ (hi.isInteriorPoint _) hfar).of_isPreconnected hr hn.left.isOpen_range
      (isPreconnected_range hn.left.continuous) ?_
      (singularChainsIn_mono (fun y hy ⟨v, hv⟩ => hi.notMem_boundary v (hv ▸ hy)) _ hb')
      (mem_range_self _) (image_subset_range _ _ hxK)
    rintro _ ⟨v, rfl⟩
    exact hi.isInteriorPoint v
  · exact hout x hx hxK

/-- **The collapse onto the plane reverses the complex orientation**: an integral cocycle zero
on the affine chart about `[0 : 0 : 1]` with value one on the line has square minus one on the
image of a fundamental cycle. -/
theorem cup_self_push_eq_neg_one (hc : IsCollapsePair h c₁ c₂)
    {o : Manifold.Orientation (𝓡 2) S2} {μ : singularChain S2 2}
    (hμ : Manifold.IsFundamentalCycle o μ)
    (ho : ∀ c, (Manifold.Orientation.euclidean 2).PreservesAt o planeParam c)
    {a : singularCochain ProjectivePlane ℤ 2}
    (ha : singularCoboundary ℤ ProjectivePlane ℤ 2 a = 0) (hav : IsVanishingOn a (affine 2))
    (haμ : Finsupp.linearCombination ℤ a (singularChainPush 2 infLine μ) = 1)
    {z : singularChain W'.carrier (2 + 2)}
    (hz : Manifold.IsFundamentalCycle W'.orientation z) :
    Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℤ ℤ) 2 2 a a)
      (singularChainPush (2 + 2) c₂ z) = -1 := by
  obtain ⟨hr, hb, hloc⟩ := Manifold.isFundamentalCycle_iff.1 hz
  have hbA : singularChainBoundary ProjectivePlane (2 + 2) (singularChainPush (2 + 2) c₂ z) ∈
      singularChainsIn ProjectivePlane (affine 2) 3 := by
    rw [singularChainBoundary_singularChainPush]
    exact singularChainPush_mem_singularChainsIn _ _ (fun _ hx => hc.mapsTo_boundary_affine hx) hb
  have : ContractibleSpace (affine 2) := ((chart 2).toHomeomorphSourceTarget.trans
    (Homeomorph.Set.univ R4)).contractibleSpace
  have hbb : singularChainBoundary ProjectivePlane 3
      (singularChainBoundary ProjectivePlane 4 (singularChainPush (2 + 2) c₂ z)) = 0 :=
    singularChainBoundary_singularChainBoundary 2 _
  obtain ⟨w, hw, hwb⟩ := exists_boundary_eq_of_contractibleSpace (k := 2) hbA hbb
  set ζ : singularChain ProjectivePlane 4 := singularChainPush (2 + 2) c₂ z - w with hζ
  have hζb : singularChainBoundary ProjectivePlane 4 ζ = 0 := by
    rw [hζ, map_sub]
    exact sub_eq_zero.2 hwb.symm
  -- the point `[1 : 0 : 0]`
  let p₀ : ProjectivePlane := chartInv 0 0
  have hp₀ : p₀ ∉ affine 2 := by
    show chartInv 0 0 ∉ affine 2
    simp [chartInv, mk_mem_affine, ProjectivePlane.vec_zero]
  have hp₀' : p₀ ∉ chartInv 2 '' closedBall 0 2 := by
    rintro ⟨v, -, e⟩
    exact hp₀ (e ▸ chartInv_mem_affine 2 v)
  have hp₀o : p₀ ≠ origin := fun e => hp₀ (e ▸ chartInv_mem_affine 2 0)
  have hcl : IsClosed (chartInv 2 '' closedBall 0 2) :=
    ((isCompact_closedBall 0 2).image (continuous_chartInv 2)).isClosed
  have hl₀ : Manifold.IsLocalCycleAt (-ProjectivePlane.orientation)
      (singularChainPush (2 + 2) c₂ z) p₀ := by
    have hj := h.isLocalDiffeomorphAt_planeMap hp₀o
    refine isLocalCycleAt_push_of_inverse BoundarylessManifold.isInteriorPoint hj ?_
      (eventually_of_mem (hcl.isOpen_compl.mem_nhds hp₀') fun y hy => hc.right_inv y hy)
      (fun w hw => (hc.unique_right w (by rw [hw]; exact hp₀')).trans
        (congrArg (planeMap j₂) hw))
      (hloc _ ((hj.isInteriorPoint_iff (by simp)).1 BoundarylessManifold.isInteriorPoint))
    exact Manifold.Orientation.PreservesAt.comp (h.preserves₂ _ (toPlane_symm_ne hp₀o))
      ((preserves_projectivePlaneModelDiffeo _).diffeomorph_symm p₀)
      ((h.smooth₂ ⟨_, toPlane_symm_ne hp₀o⟩).contMDiffAt.mdifferentiableAt (by simp))
      (toPlane.symm.contMDiff.mdifferentiableAt (by simp))
  have hl₁ : Manifold.IsLocalCycleAt (-ProjectivePlane.orientation) ζ p₀ := by
    have hw' : w ∈ singularChainsIn ProjectivePlane ({p₀}ᶜ : Set ProjectivePlane) 4 :=
      singularChainsIn_mono (fun y hy (e : y = p₀) => hp₀ (e ▸ hy)) _ hw
    refine hl₀.of_homologousRel ⟨0, -w, Submodule.neg_mem _ hw', ?_⟩
    rw [map_zero, hζ]
    abel
  have : ConnectedSpace ProjectivePlane := HandleCalculus.ProjectivePlane.connectedSpace
  have hfund : Manifold.IsFundamentalCycle (-ProjectivePlane.orientation) ζ :=
    Manifold.isFundamentalCycle_iff.2 ⟨finrank_euclideanSpace_fin,
      by rw [hζb]; exact Submodule.zero_mem _, fun x _ =>
        hl₁.of_isPreconnected finrank_euclideanSpace_fin isOpen_univ isPreconnected_univ
          (fun _ _ => BoundarylessManifold.isInteriorPoint)
          (by rw [hζb]; exact Submodule.zero_mem _) (mem_univ _) (mem_univ _)⟩
  have hpos := hfund.neg_orientation
  rw [Manifold.Orientation.neg_neg] at hpos
  let r : singularCochain ProjectivePlane ℝ 2 := fun σ => (a σ : ℝ)
  have hcast : ∀ {k : ℕ} (φ : singularCochain ProjectivePlane ℤ k)
      (c : singularChain ProjectivePlane k),
      Finsupp.linearCombination ℤ (fun σ => (φ σ : ℝ)) c =
        ((Finsupp.linearCombination ℤ φ c : ℤ) : ℝ) := fun φ c => by
    simp [Finsupp.linearCombination_apply, Finsupp.sum, Int.cast_sum, zsmul_eq_mul]
  have hone := cup_self_eq_one hμ ho hpos (r := r) (by
    funext σ
    have e := congrFun ha σ
    simp only [singularCoboundary_apply_eq_sum, zsmul_eq_mul, Pi.zero_apply] at e ⊢
    simpa [r] using congrArg (Int.cast : ℤ → ℝ) e) (by rw [hcast, haμ, Int.cast_one])
  rw [show cochainCup (LinearMap.mul ℝ ℝ) 2 2 r r =
      fun σ => ((cochainCup (LinearMap.mul ℤ ℤ) 2 2 a a σ : ℤ) : ℝ) from
    funext fun σ => (Int.cast_mul _ _).symm, hcast] at hone
  have hint : Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℤ ℤ) 2 2 a a) (-ζ) = 1 := by
    exact_mod_cast hone
  have hcup : IsVanishingOn (cochainCup (LinearMap.mul ℤ ℤ) 2 2 a a) (affine 2) :=
    mem_relativeCochains_iff_isVanishingOn.1
      (cochainCup_mem_relativeCocycles (LinearMap.mul ℤ ℤ) (φ := a) (ψ := a)
        ⟨mem_relativeCochains_iff_isVanishingOn.2 hav, ha⟩
        ⟨mem_relativeCochains_iff_isVanishingOn.2 hav, ha⟩).1
  have hw0 : Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℤ ℤ) 2 2 a a) w = 0 :=
    hcup.linearCombination_eq_zero hw
  rw [map_neg, hζ, map_sub, hw0, sub_zero] at hint
  omega

end IsCollapsePair

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.BlowUp

end
