/-
Rings weighted by an integral polynomial in v keep the lattice of a surface with points.
-/
import Canon.Bridge.Proofs.BHMV.LagrangianExists
import Canon.Bridge.Proofs.GilmerMasbaum.SectorTangles.MeridianBands
import Canon.Bridge.Proofs.GilmerMasbaum.SectorTangles.PreimageTangles
import Canon.Lemmas.Checks.PointStateSpace.BordismMaps
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.BandLevels
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.ChartCut
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.KnotVector
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.RawMaps
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.SolidRing
import Canon.Lemmas.FurtherNotions.PointAction.Proofs.ThroughStrands
import Canon.Lemmas.Skein.BandLift

/-!
# Weighted rings next to a tangle

Let `v = (X + 2) / (1 - A ^ 2)`.  In a 3-manifold bounded by a surface with banded points take a
tangle together with parallel rings, a number of circles round one axis, and weight the numbers of
rings by the coefficients of a polynomial in `v` with coefficients in `O_p`.  The sum lies in the
lattice: the rings lie in a solid ring without points of the tangle, where
`FurtherTheorems.GraphLikeBasis.sum_cable_mem_connectedLattice` holds, and gluing its exterior with the
tangle is a linear map that keeps connected fillings connected.

## Main results

* `FurtherTheorems.GraphLikeBasis.sum_rings_mem_connectedLattice`: rings in a filling.
* `FurtherTheorems.GraphLikeBasis.sum_throughMap_rings_mem_connectedLattice`: rings in a bordism which
  is glued behind the fillings of a surface without points.
* `FurtherTheorems.GraphLikeBasis.sum_throughMap_preimage_mem_connectedLattice`: the same for a part of
  a larger bordism.
-/

open scoped Manifold ContDiff Topology
open Set Function Polynomial BordismB Manifold Skein WRT WRT.PointStateSpace
open Canon.BHMVPlanar (vColour)
open GilmerMasbaum (axialPt)
open FurtherNotions.PointAction

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

variable {p : ℕ} {A : ℂˣ} {S T E : ExtendedSurface} {P : BandedPoints S}

/-- **Gluing a bordism with a tangle** to 3-manifolds without points.  The tangle ends at the
outgoing surface only.  If the bordism is connected, connected fillings stay connected, so the
lattice goes into the lattice. -/
theorem exists_fillMap (hp : 3 ≤ p) (hA : IsPrimitiveRoot (A : ℂ) (2 * p))
    [Nonempty T.surface.carrier] {M : ExtendedBordismB T S} [ConnectedSpace M.toBordismB.carrier]
    {V : Set M.toBordismB.carrier} (hV : IsThrough (BandedPoints.empty T) P M.toBordismB V) :
    ∃ U : PointStateSpace p A (BandedPoints.empty T) →ₗ[ℂ] PointStateSpace p A P,
      (∀ {F : PointFilling (BandedPoints.empty T)} {X : ExtendedBordismB F.1.1 S}
        {L : Set X.toBordismB.carrier} (hL : P.IsTangle X.toBordismB.outCollar L)
        {j₁ : F.2.1.toBordismB.carrier → X.toBordismB.carrier}
        {j₂ : M.toBordismB.carrier → X.toBordismB.carrier}, F.2.1.IsGluing M X j₁ j₂ →
        L = j₁ '' F.2.2.1 ∪ j₂ '' V → U (mk p A F) = mk p A (⟨F.1, X, L, hL⟩ : PointFilling P)) ∧
      ∀ x ∈ connectedLattice p A (BandedPoints.empty T), U x ∈ connectedLattice p A P := by
  obtain ⟨U, hU⟩ := exists_stateMap (toState p A P ∘ₗ throughMap hp hA hV)
    fun F ⟨i, _⟩ => Fin.elim0 i
  have hmk : ∀ {F : PointFilling (BandedPoints.empty T)} {X : ExtendedBordismB F.1.1 S}
      {L : Set X.toBordismB.carrier} (hL : P.IsTangle X.toBordismB.outCollar L)
      {j₁ : F.2.1.toBordismB.carrier → X.toBordismB.carrier}
      {j₂ : M.toBordismB.carrier → X.toBordismB.carrier}, F.2.1.IsGluing M X j₁ j₂ →
      L = j₁ '' F.2.2.1 ∪ j₂ '' V → U (mk p A F) = mk p A (⟨F.1, X, L, hL⟩ : PointFilling P) :=
    fun {F X L} hL {j₁ j₂} hj hset => (LinearMap.congr_fun hU (rawMk p A F)).trans
      (congrArg (toState p A P) (throughMap_rawMk hp hA hV hL hj hset))
  refine ⟨U, hmk, fun x hx => ?_⟩
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨F, hF, rfl⟩ := hx
    obtain ⟨X, j₁, j₂, hX⟩ := ExtendedBordismB.exists_extendedGluing F.2.1 M
    rw [hmk (hV.isTangle hX) hX rfl]
    exact Submodule.subset_span ⟨_, Checks.PointVectors.connectedSpace_of_isGluing hX, rfl⟩
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul r x _ hx =>
    rw [LinearMap.map_smul_of_tower]
    exact Submodule.smul_mem _ r hx

/-- A compact space with a continuous injection onto a connected set of a Hausdorff space is
connected. -/
theorem connectedSpace_of_range {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    [CompactSpace Y] [T2Space Z] {f : Y → Z} (hf : Continuous f) (hi : Injective f)
    (h : IsConnected (range f)) : ConnectedSpace Y := by
  rw [connectedSpace_iff_univ]
  refine ⟨?_, ?_⟩
  · obtain ⟨_, y, rfl⟩ := h.nonempty
    exact ⟨y, mem_univ y⟩
  · exact (hf.isClosedEmbedding hi).isInducing.isPreconnected_image.1 (image_univ ▸ h.2)

/-- **Cutting a solid ring out of a filling.**  A solid ring and its exterior are connected pieces
of a connected filling, glued along a connected surface. -/
theorem exists_ringCut [IsEmpty E.surface.carrier] (X : ExtendedBordismB E S)
    [ConnectedSpace X.toBordismB.carrier] {ψ : EuclideanSpace ℝ (Fin 3) → X.toBordismB.carrier}
    {U : Set (EuclideanSpace ℝ (Fin 3))} (hU : IsOpen U)
    (hψ : IsLocalDiffeomorphOn (𝓡 3) (𝓡∂ (2 + 1)) ∞ ψ U) (hψi : InjOn ψ U) {a : ℝ} (ha : 0 < a)
    (ha' : a < 9 / 16) (haU : {q | ringHeight a q ≤ 1} ⊆ U) {s : ℝ} (hs : 0 < s) (hs' : s < 1) :
    ∃ (T : ExtendedSurface) (_ : ConnectedSpace T.surface.carrier) (V : ExtendedBordismB E T)
      (_ : ConnectedSpace V.toBordismB.carrier) (M : ExtendedBordismB T S)
      (_ : ConnectedSpace M.toBordismB.carrier) (j₁ : V.toBordismB.carrier → X.toBordismB.carrier)
      (j₂ : M.toBordismB.carrier → X.toBordismB.carrier), V.IsGluing M X j₁ j₂ ∧
        range j₁ = ψ '' {q | ringHeight a q ≤ s} ∧ range j₂ = (ψ '' {q | ringHeight a q < s})ᶜ := by
  let N : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)) := ⟨U, hU⟩
  have hval : ∀ Z ⊆ U, (Subtype.val : N → _) '' (Subtype.val ⁻¹' Z) = Z := fun Z hZ =>
    image_preimage_eq_of_subset fun q hq => ⟨⟨q, hZ hq⟩, rfl⟩
  have himg : ∀ Z ⊆ U, (fun q : N => ψ q) '' (Subtype.val ⁻¹' Z) = ψ '' Z := fun Z hZ =>
    (image_comp ψ Subtype.val _).trans (congrArg _ (hval Z hZ))
  obtain ⟨L, W₁, W₂, j₁, j₂, hG, h₁, h₂⟩ := exists_isGluing_domain (m := 2)
    (ψ := fun q : N => ψ q) (ρ := fun q : N => ringHeight a q)
    (fun q => (Manifold.isLocalDiffeomorph_subtype_val N q).comp _ _ (hψ q))
    (fun q q' h => Subtype.ext (hψi q.2 q'.2 h))
    ((contDiff_ringHeight a).contMDiff.comp contMDiff_subtype_val)
    (Subtype.isCompact_iff.2 ((hval _ haU).symm ▸ isCompact_ringHeight_le ha 1)) hs' fun q hq hc =>
    fderiv_ringHeight_ne_zero ha ha' hs hs'.le hq (mfderiv_eq_fderiv.symm.trans
      ((isCriticalPoint_comp_iff_of_isLocalDiffeomorphAt (isLocalDiffeomorph_subtype_val N q)
        ((contDiff_ringHeight a).contMDiff.mdifferentiableAt (by simp))).1 hc).2)
  replace h₁ : range j₁ = ψ '' {q | ringHeight a q ≤ s} :=
    h₁.trans (himg {q | ringHeight a q ≤ s} fun q hq => haU (le_trans hq hs'.le))
  replace h₂ : range j₂ = (ψ '' {q | ringHeight a q < s})ᶜ :=
    h₂.trans (congrArg _ (himg {q | ringHeight a q < s} fun q hq =>
      haU ((le_of_lt hq).trans hs'.le)))
  obtain ⟨hc₁, hc₂⟩ := isConnected_ringHeight ha ha' hs.le hs'.le
  obtain ⟨l, hl⟩ := L.exists_isLagrangianB
  obtain ⟨β, hβ, -⟩ := id hl
  have hψc : ContinuousOn ψ U := hψ.contMDiffOn.continuousOn
  have hseam : range (fun z => j₁ (W₁.outEnd z)) = ψ '' {q | ringHeight a q = s} := by
    have h3 : range (fun z => j₁ (W₁.outEnd z)) = range j₁ ∩ range j₂ := by
      ext x
      constructor
      · rintro ⟨z, rfl⟩
        exact ⟨mem_range_self _, W₂.inEnd z, ((hG.eq_iff _ _).2 ⟨z, rfl, rfl⟩).symm⟩
      · rintro ⟨⟨w, rfl⟩, v, hv⟩
        obtain ⟨z, rfl, -⟩ := (hG.eq_iff w v).1 hv.symm
        exact ⟨z, rfl⟩
    rw [h3, h₁, h₂]
    ext x
    constructor
    · rintro ⟨⟨q, hq, rfl⟩, hx⟩
      exact ⟨q, le_antisymm hq (not_lt.1 fun h => hx ⟨q, h, rfl⟩), rfl⟩
    · rintro ⟨q, hq, rfl⟩
      have hq : ringHeight a q = s := hq
      refine ⟨⟨q, hq.le, rfl⟩, fun ⟨q', hq', h⟩ => ?_⟩
      have hq' : ringHeight a q' < s := hq'
      exact hq'.ne (hψi (haU (hq'.le.trans hs'.le)) (haU (hq.le.trans hs'.le)) h ▸ hq)
  have : ConnectedSpace L.carrier := connectedSpace_of_range
    (hG.continuous_left.comp W₁.outEnd.continuous)
    (hG.injective_left.comp fun z z' h => congrArg Prod.snd (W₁.injective_outCollar h))
    (hseam ▸ hc₂.image ψ (hψc.mono fun q hq => haU (le_of_eq_of_le hq hs'.le)))
  have : ConnectedSpace W₁.carrier := connectedSpace_of_range hG.continuous_left hG.injective_left
    (h₁ ▸ hc₁.image ψ (hψc.mono fun q hq => haU (le_trans hq hs'.le)))
  -- an open and closed part of the exterior which avoids the seam is empty
  have hpart : ∀ C : Set W₂.carrier, IsClopen C → (∀ z, W₂.inEnd z ∉ C) → C = ∅ := by
    intro C hC hz
    have h5 : (j₂ '' C)ᶜ = range j₁ ∪ j₂ '' Cᶜ := by
      ext x
      constructor
      · intro hx
        have hx' : x ∈ range j₁ ∪ range j₂ := hG.range_union.ge (mem_univ x)
        rcases hx' with h | ⟨v, rfl⟩
        · exact Or.inl h
        · exact Or.inr ⟨v, fun hv => hx ⟨v, hv, rfl⟩, rfl⟩
      · rintro (⟨w, rfl⟩ | ⟨v, hv, rfl⟩) ⟨v', hv', h⟩
        · obtain ⟨z, -, rfl⟩ := (hG.eq_iff w v').1 h.symm
          exact hz z hv'
        · have h6 : v' = v := hG.injective_right h
          subst h6
          exact hv hv'
    have h6 : IsOpen (j₂ '' C) := by
      rw [← isClosed_compl_iff, h5]
      exact (isCompact_range hG.continuous_left).isClosed.union
        (hC.compl.1.isCompact.image hG.continuous_right).isClosed
    have h7 : IsClopen (j₂ '' C) := ⟨(hC.1.isCompact.image hG.continuous_right).isClosed, h6⟩
    rcases isClopen_iff.1 h7 with h | h
    · exact Set.image_eq_empty.1 h
    · obtain ⟨z⟩ : Nonempty L.carrier := inferInstance
      have h8 : j₂ (W₂.inEnd z) ∈ j₂ '' C := by
        rw [h]
        exact mem_univ _
      obtain ⟨v, hv, h9⟩ := h8
      have h10 : v = W₂.inEnd z := hG.injective_right h9
      rw [h10] at hv
      exact (hz z hv).elim
  have : ConnectedSpace W₂.carrier := by
    obtain ⟨z₀⟩ : Nonempty L.carrier := inferInstance
    refine connectedSpace_iff_clopen.2 ⟨⟨W₂.inEnd z₀⟩, fun C hC => ?_⟩
    rcases isClopen_iff.1 (hC.preimage W₂.inEnd.continuous) with h | h
    · refine Or.inl (hpart C hC fun z hz => ?_)
      have hz' : z ∈ W₂.inEnd ⁻¹' C := hz
      rw [h] at hz'
      exact hz'
    · refine Or.inr (compl_empty_iff.1 (hpart Cᶜ hC.compl fun z hz => ?_))
      have hz' : z ∈ W₂.inEnd ⁻¹' C := by
        rw [h]
        exact mem_univ z
      exact hz hz'
  exact ⟨⟨L, l, hl⟩, ‹_›, ⟨W₁, 0⟩, ‹_›, ⟨W₂, X.weight +
    β.maslovIndexB (W₁.pushLagrangian E.lagrangian) l (W₂.pullLagrangian S.lagrangian)⟩, ‹_›, j₁,
    j₂, ⟨hG, β, hβ, by simp⟩, h₁, h₂⟩

/-- The circles of radius three quarters round an axis form a band. -/
theorem isBandFamily_axialPt {t η : ℝ} (hη : η ≠ 0) :
    IsBandFamily (𝓡 3) fun _ : Fin 1 => axialPt t η := by
  refine ⟨fun _ => (GilmerMasbaum.contDiff_axialPt t η).contMDiff, fun _ u w => ?_,
    fun _ u w _ => ?_, fun i j u w u' w' _ _ h => ?_,
    fun _ _ _ _ => BoundarylessManifold.isInteriorPoint⟩
  · have hu : 2 * Real.pi * (u + 1) = 2 * Real.pi * u + 2 * Real.pi := by ring
    ext i
    fin_cases i
    · show 3 / 4 * Real.cos (2 * Real.pi * (u + 1)) = 3 / 4 * Real.cos (2 * Real.pi * u)
      rw [hu, Real.cos_add_two_pi]
    · rfl
    · show -(3 / 4 * Real.sin (2 * Real.pi * (u + 1))) = -(3 / 4 * Real.sin (2 * Real.pi * u))
      rw [hu, Real.sin_add_two_pi]
  · rw [mfderiv_eq_fderiv]
    show Injective (fderiv ℝ (axialPt t η) (u, w))
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    rw [GilmerMasbaum.fderiv_axialPt] at hv
    have e0 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) hv
    have e1 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) hv
    have e2 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) hv
    simp [hη] at e0 e1 e2
    refine Prod.ext ?_ e1
    by_contra hne
    have := Real.sin_sq_add_cos_sq (2 * Real.pi * u)
    simp [e0.resolve_right hne, e2.resolve_right hne] at this
  · obtain ⟨hl, hk⟩ := GilmerMasbaum.axialPt_inj h
    exact ⟨Subsingleton.elim _ _, mul_left_cancel₀ hη (add_left_cancel hl), hk⟩

/-- The points of the band at given heights. -/
theorem image_axialPt {r : ℝ} (hr : r ≠ 0) (Z : Set ℝ) :
    axialPt 0 r '' {z | r * z.2 ∈ Z} = {q | q 0 ^ 2 + q 2 ^ 2 = 9 / 16 ∧ q 1 ∈ Z} := by
  ext q
  constructor
  · rintro ⟨⟨u, w⟩, hw, rfl⟩
    refine ⟨?_, ?_⟩
    · show (3 / 4 * Real.cos (2 * Real.pi * u)) ^ 2 +
        (-(3 / 4 * Real.sin (2 * Real.pi * u))) ^ 2 = 9 / 16
      linear_combination (9 / 16 : ℝ) * Real.sin_sq_add_cos_sq (2 * Real.pi * u)
    · show 0 + r * w ∈ Z
      rwa [zero_add]
  · rintro ⟨hq, hZ⟩
    obtain ⟨θ, hx, hy⟩ := exists_polar (q 0) (-q 2)
    have h34 : √(q 0 ^ 2 + (-q 2) ^ 2) = 3 / 4 := by
      rw [neg_sq, hq, show (9 / 16 : ℝ) = (3 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h34] at hx hy
    have hθ : 2 * Real.pi * (θ / (2 * Real.pi)) = θ := mul_div_cancel₀ θ Real.two_pi_pos.ne'
    refine ⟨(θ / (2 * Real.pi), q 1 / r), by simpa [mul_div_cancel₀ _ hr] using hZ, ?_⟩
    ext i
    fin_cases i
    · show 3 / 4 * Real.cos (2 * Real.pi * (θ / (2 * Real.pi))) = q 0
      rw [hθ, hx]
    · show 0 + r * (q 1 / r) = q 1
      rw [zero_add, mul_div_cancel₀ _ hr]
    · show -(3 / 4 * Real.sin (2 * Real.pi * (θ / (2 * Real.pi)))) = q 2
      rw [hθ, ← hy, neg_neg]

/-- The band of the half width `r` lies in the solid ring. -/
theorem exists_ringBand {X : BordismB E.surface S.surface} {V : BordismB E.surface T.surface}
    {M : BordismB T.surface S.surface} {j₁ : V.carrier → X.carrier} {j₂ : M.carrier → X.carrier}
    (hG : IsGluing V M X j₁ j₂) {ψ : EuclideanSpace ℝ (Fin 3) → X.carrier}
    {U : Set (EuclideanSpace ℝ (Fin 3))} (hU : IsOpen U)
    (hψ : IsLocalDiffeomorphOn (𝓡 3) (𝓡∂ (2 + 1)) ∞ ψ U) (hψi : InjOn ψ U) {a : ℝ}
    (haU : {q | ringHeight a q ≤ 1} ⊆ U) {s : ℝ} (hs : s < 1)
    (h₂ : range j₂ = (ψ '' {q | ringHeight a q < s})ᶜ) {r : ℝ} (hr : 0 < r)
    (hrs : (r / (4 / 5)) ^ 2 < s) :
    ∃ b : Fin 1 → ℝ × ℝ → V.carrier, IsBandFamily (𝓡∂ (2 + 1)) b ∧
      ∀ u w, |w| ≤ 1 → j₁ (b 0 (u, w)) = ψ (axialPt 0 r (u, w)) := by
  let N : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)) := ⟨U, hU⟩
  have hmem : ∀ u w, |w| ≤ 1 → ringHeight a (axialPt 0 r (u, w)) < s := fun u w hw => by
    obtain ⟨h1, h2⟩ := (image_axialPt hr.ne' {r * w}).le ⟨(u, w), rfl, rfl⟩
    rw [ringHeight, h1, mem_singleton_iff.1 h2, sub_self, zero_div, mul_div_right_comm, mul_pow]
    nlinarith [(sq_le_one_iff_abs_le_one w).2 hw, sq_nonneg (r / (4 / 5))]
  obtain ⟨f, hf, hfe⟩ := (isBandFamily_axialPt (t := 0) hr.ne').exists_lift (I := 𝓡 3)
    (j := (Subtype.val : N → _)) Subtype.val_injective (by
      rw [ModelWithCorners.interior_eq_univ]
      exact isOpen_univ) (fun w _ => Manifold.isLocalDiffeomorph_subtype_val N w) fun _ u w hw =>
        ⟨⟨_, haU ((hmem u w hw).le.trans hs.le)⟩, BoundarylessManifold.isInteriorPoint, rfl⟩
  have hψN : IsLocalDiffeomorph (𝓡 3) (𝓡∂ (2 + 1)) ∞ fun q : N => ψ q := fun q =>
    (Manifold.isLocalDiffeomorph_subtype_val N q).comp _ _ (hψ q)
  have hseam : ∀ w, (𝓡∂ (2 + 1)).IsInteriorPoint w → w ∉ V.outCollar '' {p | p.1.1 0 = 0} :=
    fun w hw h => ((𝓡∂ (2 + 1)).isInteriorPoint_iff_not_isBoundaryPoint _).1 hw
      (show w ∈ (𝓡∂ (2 + 1)).boundary _ from V.boundary_eq ▸ Or.inr h)
  obtain ⟨b, hb, hbf⟩ := (hf.comp_of_injOn hψN.contMDiff
    (fun q _ q' _ h => Subtype.ext (hψi q.2 q'.2 h))
    (fun q _ => ((hψN q).mfderivToContinuousLinearEquiv (by simp)).injective) fun q _ =>
      ((hψN q).isInteriorPoint_iff (by simp)).1 BoundarylessManifold.isInteriorPoint).exists_lift
    hG.injective_left ((𝓡∂ (2 + 1)).isOpen_interior (n := ∞) (by simp)) (fun w hw =>
      hG.isLocalDiffeomorphAt_left w (hseam w hw)) fun i u w hw => by
    have hz : ψ (f i (u, w)) ∉ range j₂ := fun h => h₂.le h
      ⟨_, (hmem u w hw), congrArg ψ (hfe i u w hw).symm⟩
    obtain ⟨v, hv⟩ := (hG.range_union.ge (mem_univ (ψ (f i (u, w))))).resolve_right hz
    refine ⟨v, ((hG.isLocalDiffeomorphAt_left v fun h => hz ?_).isInteriorPoint_iff (by simp)).2
      (hv ▸ ((hψN _).isInteriorPoint_iff (by simp)).1 BoundarylessManifold.isInteriorPoint), hv⟩
    obtain ⟨y, rfl⟩ := (IsGluing.mem_outSeam_iff _ v).1 h
    exact ⟨M.inCollar (halfLineMk 0, y), ((hG.eq_iff _ _).2 ⟨y, rfl, rfl⟩).symm.trans hv⟩
  exact ⟨b, hb, fun u w hw => (hbf 0 u w hw).trans (congrArg ψ (hfe 0 u w hw))⟩

/-- **Weighted rings next to a tangle.**  In a connected filling of a surface with banded points let
the tangle `L i` consist of a tangle `L₀` and of `i` parallel rings, circles round an axis at the
heights `σ i` in coordinates `ψ` near the rings.  Weighted by the coefficients of an integral
polynomial in `v` these tangles add up to an element of the lattice. -/
theorem sum_rings_mem_connectedLattice [Fact p.Prime] (hp2 : p ≠ 2)
    (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) [hE : IsEmpty E.surface.carrier]
    (X : ExtendedBordismB E S) [ConnectedSpace X.toBordismB.carrier]
    {ψ : EuclideanSpace ℝ (Fin 3) → X.toBordismB.carrier} {U : Set (EuclideanSpace ℝ (Fin 3))}
    (hU : IsOpen U) (hψ : IsLocalDiffeomorphOn (𝓡 3) (𝓡∂ (2 + 1)) ∞ ψ U) (hψi : InjOn ψ U)
    (hband : {q : EuclideanSpace ℝ (Fin 3) | q 0 ^ 2 + q 2 ^ 2 = 9 / 16 ∧ |q 1| ≤ 4 / 5} ⊆ U)
    {Q : ℂ[X]} (hQ : Q ∈ Submodule.span (integralRing p A) (range fun j : ℕ => vColour A ^ j))
    {σ : ℕ → Finset ℝ} {η : ℕ → ℝ} (hσ : ∀ i ≤ Q.natDegree, (σ i).card = i ∧ 0 < η i ∧
      ∀ t ∈ σ i, |t| + η i < 4 / 5 ∧ ∀ t' ∈ σ i, t ≠ t' → 2 * η i < |t - t'|)
    {L₀ : Set X.toBordismB.carrier}
    (hL₀ : Disjoint L₀ (ψ '' {q | q 0 ^ 2 + q 2 ^ 2 = 9 / 16 ∧ |q 1| ≤ 4 / 5}))
    {L : ℕ → Set X.toBordismB.carrier} (hL : ∀ i, P.IsTangle X.toBordismB.outCollar (L i))
    (hLσ : ∀ i ≤ Q.natDegree, L i = L₀ ∪
      ψ '' {q | q 0 ^ 2 + q 2 ^ 2 = 9 / 16 ∧ q 1 ∈ {y | ∃ t ∈ σ i, |y - t| ≤ η i}}) :
    ∑ i ∈ Finset.range (Q.natDegree + 1),
        Q.coeff i • mk p A (⟨⟨E, hE⟩, X, L i, hL i⟩ : PointFilling P) ∈
      connectedLattice p A P := by
  classical
  have hp : 3 ≤ p := by
    obtain ⟨d, hd⟩ := (Fact.out : p.Prime).odd_of_ne_two hp2
    have := (Fact.out : p.Prime).two_le
    omega
  have hψc : ContinuousOn ψ U := hψ.contMDiffOn.continuousOn
  -- the tangle without rings
  have hLL₀ : L 0 = L₀ := by
    rw [hLσ 0 (Nat.zero_le _), Finset.card_eq_zero.1 (hσ 0 (Nat.zero_le _)).1]
    simp
  have hT : P.IsTangle X.toBordismB.outCollar L₀ := hLL₀ ▸ hL 0
  have hcl : IsClosed L₀ := hT.isRelLink.isCompact_of_isRelLink.isClosed
  -- a solid ring without points of the tangle
  obtain ⟨a, ha, ha', haU⟩ := exists_ringHeight_subset (U := U ∩ ψ ⁻¹' L₀ᶜ)
    (hψc.isOpen_inter_preimage hU hcl.isOpen_compl) fun q hq =>
      ⟨hband hq, fun h => disjoint_left.1 hL₀ h (mem_image_of_mem ψ hq)⟩
  -- the levels
  obtain ⟨r, ⟨hσr, hr⟩, hr'⟩ : ∃ r : ℝ, ((∀ i ∈ Finset.range (Q.natDegree + 1), ∀ t ∈ σ i,
      |t| + η i < r) ∧ 0 < r) ∧ r < 4 / 5 := by
    refine Filter.Eventually.exists (f := 𝓝[<] (4 / 5 : ℝ)) (Filter.Eventually.and
      (Filter.Eventually.and ((Finset.eventually_all _).2 fun i hi =>
        (Finset.eventually_all _).2 fun t ht => eventually_nhdsWithin_of_eventually_nhds
          (eventually_gt_nhds ((hσ i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))).2.2 t ht).1))
      (eventually_nhdsWithin_of_eventually_nhds (eventually_gt_nhds (by norm_num))))
      self_mem_nhdsWithin)
  obtain ⟨s, hs, hs'⟩ := exists_between (show (r / (4 / 5)) ^ 2 < 1 by
    rw [sq_lt_one_iff₀ (by positivity), div_lt_one (by norm_num)]
    exact hr')
  have hs0 : 0 < s := (sq_nonneg _).trans_lt hs
  obtain ⟨T, _, V, _, M, _, j₁, j₂, hG, h₁, h₂⟩ := exists_ringCut X hU hψ hψi ha ha'
    (haU.trans inter_subset_left) hs0 hs'
  obtain ⟨b, hb, hbψ⟩ := exists_ringBand hG.1 hU hψ hψi (haU.trans inter_subset_left) hs' h₂ hr hs
  -- the exterior of the ring with the tangle
  have hside : L₀ ⊆ (range j₁)ᶜ := fun x hx hxj => by
    obtain ⟨q, hq, rfl⟩ := h₁.le hxj
    exact (haU (le_trans hq hs'.le)).2 hx
  have hV : IsThrough (BandedPoints.empty T) P M.toBordismB (j₂ ⁻¹' L₀) :=
    isThrough_empty_left.2 (GilmerMasbaum.isTangle_preimage_of_part P
      M.toBordismB.isLocalDiffeomorph_outCollar M.toBordismB.isCollarMap_outCollar
      (K := (range j₁)ᶜ) hG.1.injective_right
      (isCompact_range hG.1.continuous_left).isClosed.isOpen_compl
      (fun z hz => (hG.1.range_union.ge (mem_univ z)).resolve_left hz) (fun w hw =>
        hG.1.isLocalDiffeomorphAt_right w fun hs => hw (by
          obtain ⟨y, rfl⟩ := (IsGluing.mem_inSeam_iff _ w).1 hs
          exact ⟨V.toBordismB.outCollar (halfLineMk 0, y), (hG.1.eq_iff _ _).2 ⟨y, rfl, rfl⟩⟩))
      hG.1.exists_outCollar hT hside)
  obtain ⟨Φ, hΦ, hΦl⟩ := exists_fillMap hp hA hV
  -- the rings
  obtain ⟨q, hq⟩ := Export.exists_skeinModule_toStateSpace hp hA V
  obtain ⟨ε, hε⟩ := exists_linearEquiv_stateSpace T p A
  have hmk : ∀ i ≤ Q.natDegree, Φ (mk p A (P := BandedPoints.empty T) ⟨⟨E, hE⟩, V,
      cable (𝓡∂ (2 + 1)) b fun _ => i, (isTangle_empty_outCollar_iff V _).2 ⟨_, rfl⟩⟩) =
        mk p A (⟨⟨E, hE⟩, X, L i, hL i⟩ : PointFilling P) := by
    intro i hi
    obtain ⟨hcard, hη, hσi⟩ := hσ i hi
    have hσr' := hσr i (Finset.mem_range.2 (Nat.lt_succ_iff.2 hi))
    obtain ⟨K, hK, hiso⟩ := exists_cable_bandIsotopic hb (σ i) hη hr (fun t ht => (hσr' t ht).le)
      fun t ht => (hσi t ht).2
    rw [hcard] at hiso
    have h3 := hε E hE V (cable (𝓡∂ (2 + 1)) b fun _ => i)
    rw [← hq, SkeinModule.mk_eq_of_isotopic _ _ _ hiso.isotopic, hq, hε E hE V K] at h3
    rw [← h3]
    refine hΦ (hL i) hG ?_
    have hj₁ : j₁ '' (K : Set V.toBordismB.carrier) =
        ψ '' {q | q 0 ^ 2 + q 2 ^ 2 = 9 / 16 ∧ q 1 ∈ {y | ∃ t ∈ σ i, |y - t| ≤ η i}} := by
      rw [hK, ← image_axialPt hr.ne', image_image, image_image]
      refine image_congr fun ⟨u, w⟩ ⟨t, ht, hw⟩ => hbψ u w ?_
      have h4 := abs_le.1 hw
      have h5 := abs_le.1 (le_sub_iff_add_le.2 (hσr' t ht).le)
      exact abs_le.2 ⟨by nlinarith, by nlinarith⟩
    rw [hLσ i hi, hj₁, image_preimage_eq_of_subset, union_comm]
    exact fun x hx => (hG.1.range_union.ge (mem_univ x)).resolve_left (hside hx)
  have hsum := hΦl _ (sum_cable_mem_connectedLattice hp2 hA V hb (P := fun _ => Q) fun _ => hQ)
  refine (congrArg (· ∈ connectedLattice p A P) ?_).mp hsum
  rw [map_sum]
  refine Eq.trans (Finset.sum_nbij' (fun k => k 0) (fun i _ => i) (fun k hk =>
    Fintype.mem_piFinset.1 hk 0) (fun i hi => Fintype.mem_piFinset.2 fun _ => hi)
    (fun k _ => funext fun c => congrArg k (Subsingleton.elim 0 c)) (fun _ _ => rfl) fun k hk => ?_)
    (Finset.sum_subset (supp_subset_range_natDegree_succ (p := Q)) fun i _ hi => ?_)
  · obtain ⟨i, rfl⟩ : ∃ i, k = fun _ => i :=
      ⟨k 0, funext fun c => congrArg k (Subsingleton.elim c 0)⟩
    rw [map_smul, Fin.prod_univ_one,
      hmk i (le_natDegree_of_mem_supp i (Fintype.mem_piFinset.1 hk 0))]
  · rw [notMem_support_iff.1 hi, zero_smul]

/-- **Maps of weighted rings.**  Let the tangle `V i` of a connected bordism, without points at the
incoming end, consist of `V₀` and of `i` parallel rings.  Weighted by the coefficients of an
integral polynomial in `v` the maps of these tangles carry the lattice into the lattice. -/
theorem sum_throughMap_rings_mem_connectedLattice [Fact p.Prime] (hp2 : p ≠ 2) (hp : 3 ≤ p)
    (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) [Nonempty T.surface.carrier] {C : ExtendedBordismB T S}
    [ConnectedSpace C.toBordismB.carrier] {ψ : EuclideanSpace ℝ (Fin 3) → C.toBordismB.carrier}
    {U : Set (EuclideanSpace ℝ (Fin 3))} (hU : IsOpen U)
    (hψ : IsLocalDiffeomorphOn (𝓡 3) (𝓡∂ (2 + 1)) ∞ ψ U) (hψi : InjOn ψ U)
    (hband : {q : EuclideanSpace ℝ (Fin 3) | q 0 ^ 2 + q 2 ^ 2 = 9 / 16 ∧ |q 1| ≤ 4 / 5} ⊆ U)
    {Q : ℂ[X]} (hQ : Q ∈ Submodule.span (integralRing p A) (range fun j : ℕ => vColour A ^ j))
    {σ : ℕ → Finset ℝ} {η : ℕ → ℝ} (hσ : ∀ i ≤ Q.natDegree, (σ i).card = i ∧ 0 < η i ∧
      ∀ t ∈ σ i, |t| + η i < 4 / 5 ∧ ∀ t' ∈ σ i, t ≠ t' → 2 * η i < |t - t'|)
    {V₀ : Set C.toBordismB.carrier}
    (hV₀ : Disjoint V₀ (ψ '' {q | q 0 ^ 2 + q 2 ^ 2 = 9 / 16 ∧ |q 1| ≤ 4 / 5}))
    {V : ℕ → Set C.toBordismB.carrier}
    (hV : ∀ i, IsThrough (BandedPoints.empty T) P C.toBordismB (V i))
    (hVσ : ∀ i ≤ Q.natDegree, V i = V₀ ∪
      ψ '' {q | q 0 ^ 2 + q 2 ^ 2 = 9 / 16 ∧ q 1 ∈ {y | ∃ t ∈ σ i, |y - t| ≤ η i}})
    {x : RawSpace p A (BandedPoints.empty T)}
    (hx : toState p A _ x ∈ connectedLattice p A (BandedPoints.empty T)) :
    toState p A P (∑ i ∈ Finset.range (Q.natDegree + 1), Q.coeff i • throughMap hp hA (hV i) x) ∈
      connectedLattice p A P := by
  obtain ⟨W, hW⟩ := exists_stateMap (toState p A P ∘ₗ
    ∑ i ∈ Finset.range (Q.natDegree + 1), Q.coeff i • throughMap hp hA (hV i))
      fun F ⟨i, _⟩ => Fin.elim0 i
  have hWx : ∀ x, toState p A P (∑ i ∈ Finset.range (Q.natDegree + 1),
      Q.coeff i • throughMap hp hA (hV i) x) = W (toState p A _ x) := fun x => by
    rw [← LinearMap.comp_apply W, hW]
    simp
  rw [hWx]
  generalize toState p A _ x = y at hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨F, hF, rfl⟩ := hy
    obtain ⟨X, j₁, j₂, hX⟩ := ExtendedBordismB.exists_extendedGluing F.2.1 C
    have := Checks.PointVectors.connectedSpace_of_isGluing hX
    have := F.1.2
    have hseam : ∀ q ∈ U, ψ q ∉ C.toBordismB.inCollar '' {p | p.1.1 0 = 0} := fun q hq h =>
      ((𝓡∂ (2 + 1)).isInteriorPoint_iff_not_isBoundaryPoint _).1
        (((hψ ⟨q, hq⟩).isInteriorPoint_iff (by simp)).1 BoundarylessManifold.isInteriorPoint)
        (show ψ q ∈ (𝓡∂ (2 + 1)).boundary _ from C.toBordismB.boundary_eq ▸ Or.inl h)
    have hdis : Disjoint (j₁ '' F.2.2.1 ∪ j₂ '' V₀)
        (j₂ ∘ ψ '' {q | q 0 ^ 2 + q 2 ^ 2 = 9 / 16 ∧ |q 1| ≤ 4 / 5}) := by
      refine disjoint_left.2 ?_
      rintro _ h ⟨q, hq, rfl⟩
      rcases h with ⟨w, -, hw⟩ | ⟨v, hv, hw⟩
      · obtain ⟨y, -, hy⟩ := (hX.1.eq_iff _ _).1 hw
        exact hseam q (hband hq) ((IsGluing.mem_inSeam_iff _ _).2 ⟨y, hy⟩)
      · exact disjoint_left.1 hV₀ hv ⟨q, hq, (hX.1.injective_right hw).symm⟩
    have key := sum_rings_mem_connectedLattice (P := P) hp2 hA X (ψ := j₂ ∘ ψ) hU
      (fun q => (hψ q).comp _ _ (hX.1.isLocalDiffeomorphAt_right _ (hseam q q.2)))
      (hX.1.injective_right.injOn.comp hψi (mapsTo_univ _ _)) hband hQ hσ
      hdis (fun i => (hV i).isTangle hX) fun i hi => by
        rw [hVσ i hi, image_union, union_assoc, image_comp]
    refine (congrArg (· ∈ connectedLattice p A P) ?_).mp key
    refine Eq.trans ?_ (hWx (rawMk p A F))
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [map_smul, throughMap_rawMk hp hA (hV i) ((hV i).isTangle hX) hX rfl]
      rfl
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul r x _ hx =>
    rw [LinearMap.map_smul_of_tower]
    exact Submodule.smul_mem _ r hx

/-- **Maps of weighted rings in a part of a bordism.**  The same for the second part of a gluing,
with the tangles and the coordinates of the rings given in the gluing. -/
theorem sum_throughMap_preimage_mem_connectedLattice [Fact p.Prime] (hp2 : p ≠ 2) (hp : 3 ≤ p)
    (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) [Nonempty T.surface.carrier] {C : ExtendedBordismB T S}
    [ConnectedSpace C.toBordismB.carrier] {R : ExtendedSurface} {D : BordismB R.surface T.surface}
    {Z : BordismB R.surface S.surface} {i₁ : D.carrier → Z.carrier}
    {i₂ : C.toBordismB.carrier → Z.carrier} (hDC : IsGluing D C.toBordismB Z i₁ i₂)
    {ψ : EuclideanSpace ℝ (Fin 3) → Z.carrier} {U : Set (EuclideanSpace ℝ (Fin 3))} (hU : IsOpen U)
    (hψ : IsLocalDiffeomorphOn (𝓡 3) (𝓡∂ (2 + 1)) ∞ ψ U) (hψi : InjOn ψ U)
    (hψD : ∀ q ∈ U, ψ q ∉ range i₁)
    (hband : {q : EuclideanSpace ℝ (Fin 3) | q 0 ^ 2 + q 2 ^ 2 = 9 / 16 ∧ |q 1| ≤ 4 / 5} ⊆ U)
    {Q : ℂ[X]} (hQ : Q ∈ Submodule.span (integralRing p A) (range fun j : ℕ => vColour A ^ j))
    {σ : ℕ → Finset ℝ} {η : ℕ → ℝ} (hσ : ∀ i ≤ Q.natDegree, (σ i).card = i ∧ 0 < η i ∧
      ∀ t ∈ σ i, |t| + η i < 4 / 5 ∧ ∀ t' ∈ σ i, t ≠ t' → 2 * η i < |t - t'|)
    {V₀ : Set Z.carrier} (hV₀ : Disjoint V₀ (ψ '' {q | q 0 ^ 2 + q 2 ^ 2 = 9 / 16 ∧ |q 1| ≤ 4 / 5}))
    {V : ℕ → Set C.toBordismB.carrier}
    (hV : ∀ i, IsThrough (BandedPoints.empty T) P C.toBordismB (V i))
    (hVσ : ∀ i ≤ Q.natDegree, V i = i₂ ⁻¹' (V₀ ∪
      ψ '' {q | q 0 ^ 2 + q 2 ^ 2 = 9 / 16 ∧ q 1 ∈ {y | ∃ t ∈ σ i, |y - t| ≤ η i}}))
    {x : RawSpace p A (BandedPoints.empty T)}
    (hx : toState p A _ x ∈ connectedLattice p A (BandedPoints.empty T)) :
    toState p A P (∑ i ∈ Finset.range (Q.natDegree + 1), Q.coeff i • throughMap hp hA (hV i) x) ∈
      connectedLattice p A P := by
  let φ := invFun i₂ ∘ ψ
  have hφ : ∀ q ∈ U, i₂ (φ q) = ψ q := fun q hq =>
    invFun_eq ((hDC.range_union.ge (mem_univ _)).resolve_left (hψD q hq))
  have himg : ∀ B ⊆ U, φ '' B = i₂ ⁻¹' (ψ '' B) := fun B hB => by
    ext v
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨q, hq, (hφ q (hB hq)).symm⟩
    · rintro ⟨q, hq, hv⟩
      exact ⟨q, hq, hDC.injective_right ((hφ q (hB hq)).trans hv)⟩
  refine sum_throughMap_rings_mem_connectedLattice hp2 hp hA hU (ψ := φ) (fun q => ?_)
    (fun q hq q' hq' h => hψi hq hq' (by rw [← hφ q hq, ← hφ q' hq', h])) hband hQ hσ
    (V₀ := i₂ ⁻¹' V₀) ?_ hV (fun i hi => ?_) hx
  · refine Manifold.isLocalDiffeomorphAt_of_comp_left hDC.injective_right
      (hDC.isLocalDiffeomorphAt_right _ fun h => hψD q q.2 ?_)
      (isLocalDiffeomorphAt_congr_of_eventuallyEq (hψ q)
        (Filter.eventually_of_mem (hU.mem_nhds q.2) fun q' hq' => (hφ q' hq').symm))
    obtain ⟨y, hy⟩ := (IsGluing.mem_inSeam_iff _ _).1 h
    exact ⟨D.outCollar (halfLineMk 0, y), ((hDC.eq_iff _ _).2 ⟨y, rfl, hy⟩).trans (hφ q q.2)⟩
  · rw [himg _ hband]
    exact hV₀.preimage i₂
  · rw [hVσ i hi, preimage_union, himg]
    rintro q ⟨hq, t, ht, hqt⟩
    have h1 := abs_le.1 hqt
    have h2 := abs_lt.1 (lt_sub_iff_add_lt.2 ((hσ i hi).2.2 t ht).1)
    exact hband ⟨hq, abs_le.2 ⟨by linarith, by linarith⟩⟩

end FurtherTheorems.GraphLikeBasis
