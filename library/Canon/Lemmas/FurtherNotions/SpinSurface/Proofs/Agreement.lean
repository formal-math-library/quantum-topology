/-
The spin structures of a surgery as restrictions from the complement of a surface.
-/
import Canon.Bridge.Proofs.SpinModular.FrameClasses.StatementMeridians
import Canon.Lemmas.FurtherNotions.SpinSurface.BoundaryValues
import Canon.Lemmas.FurtherNotions.SpinSurface.CappingSurface
import Canon.Lemmas.FurtherNotions.SpinSurface.Characterization
import Canon.Lemmas.FurtherNotions.SpinSurface.FrameCollar
import Canon.Lemmas.FurtherNotions.SpinSurface.Models.Restriction
import Canon.Lemmas.FurtherNotions.SpinSurface.Proofs.BallPart
import Canon.Lemmas.FurtherNotions.SpinSurface.Proofs.BoundaryMap
import Canon.Lemmas.FurtherNotions.SpinSurface.Proofs.DualExterior
import Canon.Lemmas.FurtherNotions.SpinSurface.Proofs.Handles
import Canon.Lemmas.FurtherNotions.SpinSurface.SimplyConnected

/-!
# The spin structure of a characteristic sublink

Let `M` be the result of surgery on a framed link `L` in the 3-sphere and the boundary of the
2-handlebody `W` of `L`, and let `C` be a characteristic sublink.  The cores of the handles attached
along `C`, capped off in the ball, make a closed surface `F_C` in `W`.  Its complement has exactly
one spin structure that extends across no component of `F_C`, and the restriction of this structure
to `M` is the spin structure that differs from that of the sphere on the meridians of `C` and on no
other meridian.  So the description of the spin structure of a characteristic sublink by the
complement of a surface and that by the values on the meridians agree.

## Main results

* `FurtherNotions.SpinSurface.exists_isSpinCharacterization`: existence.
* `FurtherNotions.SpinSurface.isBoundaryOf_iff_isMeridianValue`,
  `FurtherNotions.SpinSurface.isSublinkSpinStructure_iff`: the agreement.
-/

open scoped Manifold ContDiff
open Metric Module Manifold SimplyConnectedFour TopologicalSpace

noncomputable section

namespace FurtherNotions.SpinSurface

open OrientedFrameBundle FundamentalGroup

variable {m : ℕ} {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]

/-- A spin structure of the complement of a surface is a spin characterization if its restriction
`s` to a smaller open set has, for each component, the value `-1` on the rim of a disc of frames
that meets the surface in this component only. -/
theorem isSpinCharacterization_of_isRestriction [IsManifold (𝓡∂ 4) 1 W]
    {oW : Manifold.Orientation (𝓡∂ 4) W} {U A : Opens W} [ConnectedSpace U] [ConnectedSpace A]
    {q : OrientedFrameBundle (oW.restrictOpens U)} {r : OrientedFrameBundle (oW.restrictOpens A)}
    {F : Set W} (hU : (U : Set W) = Fᶜ) {hAU : A ≤ U} {s : SpinStructureB (oW.restrictOpens A) r}
    {t : SpinStructureB (oW.restrictOpens U) q} (hst : IsRestriction hAU s t)
    (h : ∀ x ∈ F, ∃ (Δ : C(closedBall (0 : ℂ) 1, OrientedFrameBundle oW))
      (δ : C(Circle, OrientedFrameBundle (oW.restrictOpens A))),
      (∀ w, (proj (Δ w) : W) ∈ (A : Set W) ∪ connectedComponentIn F x) ∧
      IsImageLoop (Subtype.val : A → W) δ (Δ.comp Circle.toClosedBall) ∧
      ∀ g, RepresentsLoop g δ → s.1 g = -1) : IsSpinCharacterization t F := by
  refine ⟨hU, fun x hx hK => ?_⟩
  obtain ⟨Δ, δ, hΔ, hδ, hval⟩ := h x hx
  have := pathConnectedSpace_frames r
  have := pathConnectedSpace_frames q
  obtain ⟨u, hu⟩ := exists_representsLoop r δ
  obtain ⟨u', hu'⟩ := exists_representsLoop q ((inclFrames hAU).comp δ)
  have h1 : t.1 u' = 1 := hK.apply_eq_one Δ (fun w => (hΔ w).imp_left (hAU ·)) (fun z => ?_) hu'
  · rw [← isRestriction_iff.1 hst δ u u' hu hu', hval u hu] at h1
    exact absurd h1 (by decide)
  · have h2 := (isImageFrame_push (oW.restrictOpens_preserves A) contMDiff_subtype_val (δ z)).eq
      (hδ z)
    exact ((openFrames_inclFrames hAU (δ z)).trans h2) ▸
      isImageFrame_push (oW.restrictOpens_preserves U) contMDiff_subtype_val _

variable [T2Space W] [IsManifold (𝓡∂ 4) ∞ W] {oW : Manifold.Orientation (𝓡∂ 4) W} {U : Opens W}
  {M : Type} [TopologicalSpace M] [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {p : OrientedFrameBundle o}
  {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {T : Knot.Tube L.toLink} {g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M} {j : M → W}
  {φ : Kirby.Trace (Kirby.attachingMap T) ≃ₜ W} {b : EuclideanSpace ℝ (Fin 4) → W}
  {η : Fin m → ℂ × ℂ → W} {C : Finset (Fin m)} {S : Set (EuclideanSpace ℝ (Fin 4))}

omit [T2Space W] [ConnectedSpace M] in
/-- The boundary does not meet the closed surface. -/
theorem boundaryMap_notMem_closedSurface (hW : Kirby.IsTwoHandlebodyData oW T φ b η)
    (hj : IsBoundaryMap o oW T g b j) (hS : IsCappingSurface L.toLink C S) (x : M) :
    j x ∉ closedSurface b η C S := fun h =>
  ((𝓡∂ 4).isInteriorPoint_iff_not_isBoundaryPoint _).1
    (closedSurface_subset_interior (isHandleMaps hW) hS h)
      (hj.isBoundary.2.2.1 ▸ Set.mem_range_self x : j x ∈ (𝓡∂ 4).boundary W)

/-- **Existence.**  If a spin structure `σ` of the surgered manifold differs from that of the sphere
on the meridians of the sublink `C` and on no other meridian, then the complement of the surface of
`C` has a spin characterization with the values of `σ` on the frames of the boundary off the
cocores. -/
theorem exists_isSpinCharacterization [ConnectedSpace U]
    (hg : Kirby.IsSurgeryExterior L T M o g) (hW : Kirby.IsTwoHandlebodyData oW T φ b η)
    (hj : IsBoundaryMap o oW T g b j) (hS : IsCappingSurface L.toLink C S)
    (hU : (U : Set W) = (closedSurface b η C S)ᶜ)
    {hd : finrank ℝ (EuclideanSpace ℝ (Fin 3)) + 1 = finrank ℝ (EuclideanSpace ℝ (Fin 4))}
    {F : C(OrientedFrameBundle o, OrientedFrameBundle (oW.restrictOpens U))}
    (hF : ∀ p, (openFrames oW U (F p)).1.1 = j p.1.1 ∧ ∀ i,
      (openFrames oW U (F p)).1.2 (Fin.cast hd i.succ) =
        ⟨j p.1.1, mfderiv (𝓡 3) (𝓡∂ 4) j p.1.1 (vec p i)⟩)
    {σ : SpinStructureB o p} (hσ : ∀ k, GeneralisedSpinStructure.IsMeridianValue (c := (-1 : ℤˣ))
      σ g T k (if k ∈ C then -1 else 1)) (r : OrientedFrameBundle (oW.restrictOpens U)) :
    ∃ t : SpinStructureB (oW.restrictOpens U) r,
      IsSpinCharacterization t (closedSurface b η C S) ∧
      ∀ γ : C(Circle, OrientedFrameBundle o), (∀ z, j (γ z).1.1 ∉ cocores η) →
        ∀ u v, RepresentsLoop u γ → RepresentsLoop v (F.comp γ) → t.1 v = σ.1 u := by
  have h := isHandleMaps hW
  have hcl := isClosed_cocores hW
  let V : Opens M := ⟨j ⁻¹' (cocores η)ᶜ, hcl.isOpen_compl.preimage hj.isBoundary.1.continuous⟩
  let A : Opens W := ⟨(closedSurface b η C S ∪ cocores η)ᶜ,
    ((isCompact_closedSurface h hS).isClosed.union hcl).isOpen_compl⟩
  have hAU : A ≤ U := fun x hx => hU.symm.subset fun h1 => hx (Or.inl h1)
  have hVA : ∀ x, x ∈ V ↔ j x ∈ A := fun x =>
    ⟨fun hx h1 => h1.elim (boundaryMap_notMem_closedSurface hW hj hS x) hx,
      fun hx h1 => hx (Or.inr h1)⟩
  have hA : ConnectedSpace A :=
    isConnected_iff_connectedSpace.1 (isConnected_compl_union_cocores hW hS)
  have hV : PathConnectedSpace V := pathConnectedSpace_dualExterior hW hj rfl
  obtain ⟨y⟩ := hA.toNonempty
  obtain ⟨q, -⟩ := exists_proj_eq (oW.restrictOpens A) (by simp) y
  obtain ⟨s, hneg, hval⟩ := exists_spin_ballPart hW hS rfl q
  have := pathConnectedSpace_frames q
  -- the values over the boundary
  have hs : ∀ (γ : C(Circle, OrientedFrameBundle o))
      (γ' : C(Circle, OrientedFrameBundle (oW.restrictOpens A))),
      (∀ z, inclFrames hAU (γ' z) = F (γ z)) → ∀ u v, RepresentsLoop u γ →
        RepresentsLoop v γ' → s.1 v = σ.1 u := fun γ γ' hγ u v hu hv => by
    refine apply_eq_of_isMeridianValue (F := (openFrames oW U).comp F) hj.isBoundary.1 hF hVA
      (fun x₀ f hf => eq_one_of_forall_positiveMeridian hW hj rfl hf) hσ
      (fun k c c' e hc hcc' he a ha q₀ σ₀ hσ₀ u hu => ?_)
      (fun z => by rw [← openFrames_inclFrames hAU, hγ]; rfl) hu hv
    let w : C(Circle, ClosedBall.PositiveFrames 4) :=
      ⟨fun z => ⟨ClosedBall.boundaryVectors 3 (c z), ClosedBall.boundaryVectors_mem _⟩,
        ((ClosedBall.continuous_boundaryVectors 3).comp c.continuous).subtype_mk _⟩
    refine apply_eq_of_eventually (hd := hd) (v := w) hg hW hj (fun z => by
        rw [hc]
        exact notMem_of_mem_exterior_scale (positiveMeridian_mem_exterior T k z)) hcc'
      (fun z => ⟨(congrArg (fun q => q.1.1) (he z)).trans (hF (c' z)).1, fun i => ?_⟩)
      (fun _ _ => rfl) s ?_ ha
    · have h1 := congrArg (fun t : TangentBundle (𝓡∂ 4) W => (t.2 : EuclideanSpace ℝ (Fin 4)))
        ((congrArg (fun q => q.1.2 (Fin.cast hd i.succ)) (he z)).trans ((hF (c' z)).2 i))
      refine Eq.trans ?_ h1
      show _ = mfderiv (𝓡∂ 4) (𝓡∂ 4) (Subtype.val : A → W) _ _
      rw [mfderiv_opens_subtype_val]
      rfl
    · filter_upwards [hval k] with r hr δ hδ a ha
      exact hr c δ hc hδ a ha hσ₀ u hu
  -- the extension over the cocores
  obtain ⟨t, ht⟩ := exists_isRestriction_of_apply_eq hW hj.isBoundary (fun i q hq =>
    handle_mem_closedSurface_iff h hS ⟨ball_subset_closedBall hq.1, hq.2⟩) hAU rfl hU F
    (fun p => (hF p).1) σ s hs r
  refine ⟨t, isSpinCharacterization_of_isRestriction hU ht hneg, fun γ hγ u v hu hv => ?_⟩
  obtain ⟨γ', hγ'⟩ := exists_openFrames_eq (V := A) ((openFrames oW U).comp (F.comp γ)) fun z => by
    show (openFrames oW U (F (γ z))).1.1 ∈ A
    rw [(hF (γ z)).1]
    exact (hVA _).1 (hγ z)
  obtain ⟨v', hv'⟩ := exists_representsLoop q γ'
  have h1 : ∀ z, inclFrames hAU (γ' z) = F (γ z) := fun z => injective_openFrames U
    ((openFrames_inclFrames hAU (γ' z)).trans (hγ' z))
  rw [← hs γ γ' h1 u v' hu hv']
  exact (isRestriction_iff.1 ht γ' v' v hv'
    ((ContinuousMap.ext h1 : (inclFrames hAU).comp γ' = F.comp γ) ▸ hv)).symm

/-- **The spin structure of a characteristic sublink.**  The complement of the closed surface of a
characteristic sublink `C` in the 2-handlebody has exactly one spin structure that extends across no
component of the surface.  It restricts to the spin structure of the surgered manifold that differs
from that of the sphere on the meridians of `C` and on no other meridian. -/
theorem isBoundaryOf_iff_isMeridianValue [T2Space M] [CompactSpace M] (p : OrientedFrameBundle o)
    (hg : Kirby.IsSurgeryExterior L T M o g) (hW : Kirby.IsTwoHandlebodyData oW T φ b η)
    (hj : IsBoundaryMap o oW T g b j)
    (hC : ∀ i, ∑ k ∈ C, L.toLink.linkingMatrix L.framing i k ≡
      L.toLink.linkingMatrix L.framing i i [ZMOD 2])
    (hS : IsCappingSurface L.toLink C S) (hU : (U : Set W) = (closedSurface b η C S)ᶜ) :
    ∃ _ : ConnectedSpace U,
      (∀ q : OrientedFrameBundle (oW.restrictOpens U),
        ∃! s : SpinStructureB (oW.restrictOpens U) q,
          IsSpinCharacterization s (closedSurface b η C S)) ∧
      ∃ (i : M → U) (F : C(OrientedFrameBundle o, OrientedFrameBundle (oW.restrictOpens U))),
        (∀ x, (i x : W) = j x) ∧
        ∀ s : SpinStructureB (oW.restrictOpens U) (F p),
          IsSpinCharacterization s (closedSurface b η C S) →
          ∀ σ : SpinStructureB o p, σ.IsBoundaryOf i F s ↔
            ∀ k, GeneralisedSpinStructure.IsMeridianValue (c := (-1 : ℤˣ)) σ g T k
              (if k ∈ C then -1 else 1) := by
  have h := isHandleMaps hW
  have : SimplyConnectedSpace W := simplyConnectedSpace hW
  have hF : IsClosed (closedSurface b η C S) := (isCompact_closedSurface h hS).isClosed
  have hflat : ∀ x ∈ closedSurface b η C S, ∃ c : PlaneChart (ℝ × ℝ) W (closedSurface b η C S),
      x ∈ c.source := fun x hx => exists_planeChart h hS hx
  have hUc : ConnectedSpace U := isConnected_iff_connectedSpace.1
    (hU ▸ isConnected_of_compl_subset hF hflat subset_rfl)
  have hjU : ∀ x, j x ∈ U := fun x =>
    hU.symm.subset (boundaryMap_notMem_closedSurface hW hj hS x)
  have hb := isBoundary_restrictOpens hj.isBoundary U hjU
  have hE : 0 < finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by simp
  -- the outward frames, in the complement and in the handlebody
  obtain ⟨hd, G, hG⟩ := exists_outwardFrames hb
  have hG' : ∀ p, (openFrames oW U (G p)).1.1 = j p.1.1 ∧ ∀ i,
      (openFrames oW U (G p)).1.2 (Fin.cast hd i.succ) =
        ⟨j p.1.1, mfderiv (𝓡 3) (𝓡∂ 4) j p.1.1 (vec p i)⟩ := fun p =>
    ⟨congrArg Subtype.val (hG p).1, fun i => (congrArg (tangentMap (𝓡∂ 4) (𝓡∂ 4)
      (Subtype.val : U → W)) ((hG p).2.2 i)).trans (Bundle.TotalSpace.ext rfl (heq_of_eq
        (mfderiv_comp_apply p.1.1 ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
          (hb.1.mdifferentiableAt one_ne_zero) (vec p i)).symm))⟩
  obtain ⟨σ₁, hσ₁, huniq⟩ := (SpinModular.characteristicSublinks (p₀ := p) hg).2 C hC
  refine ⟨hUc, fun q => ?_, fun x => ⟨j x, hjU x⟩, G, fun x => rfl, fun s hs σ => ?_⟩
  · obtain ⟨t, ht, -⟩ := exists_isSpinCharacterization hg hW hj hS hU hG' hσ₁ q
    exact ⟨t, ht, fun s hs => hs.eq hF hflat ht⟩
  obtain ⟨t, ht, hval⟩ := exists_isSpinCharacterization hg hW hj hS hU hG' hσ₁ (G p)
  obtain rfl : s = t := hs.eq hF hflat ht
  -- the restriction to the boundary has the values on the meridians
  obtain ⟨σ₂, hσ₂⟩ := exists_isBoundaryOf hb hE hG p s
  have hv := (isBoundaryOf_iff hb hE hG σ₂ s).1 hσ₂
  have h12 : σ₂ = σ₁ := huniq σ₂ fun k => ⟨(hσ₁ k).1, fun q₀ σ₀ hσ₀ γ γ' hγ hγ' u u' hu hu' => by
    rw [hv, hval γ' (fun z => ?_) u' _ hu' (hu'.map G)]
    · exact (hσ₁ k).2 q₀ σ₀ hσ₀ γ γ' hγ hγ' u u' hu hu'
    · rw [(hγ' z).1, hγ, hj.apply_eq _
        (notMem_of_mem_exterior_scale (positiveMeridian_mem_exterior T k z))]
      exact ball_notMem_cocores hW (sphere_subset_closedBall (T.positiveMeridian k z).2)⟩
  refine ⟨fun hσ => ?_, fun hσ => ?_⟩
  · obtain rfl : σ = σ₂ := Subtype.ext (MonoidHom.ext fun u =>
      ((isBoundaryOf_iff hb hE hG σ s).1 hσ u).trans (hv u).symm)
    rw [h12]
    exact hσ₁
  · rwa [huniq σ hσ, ← h12]

/-- The spin structure of a closed surgered manifold that belongs to a characteristic sublink `C` is
the one that differs from that of the sphere on the meridians of `C` and on no other meridian. -/
theorem isSublinkSpinStructure_iff [T2Space M] [CompactSpace M]
    (hg : Kirby.IsSurgeryExterior L T M o g)
    (hC : ∀ i, ∑ k ∈ C, L.toLink.linkingMatrix L.framing i k ≡
      L.toLink.linkingMatrix L.framing i i [ZMOD 2]) (σ : SpinStructureB o p) :
    IsSublinkSpinStructure L T g C σ ↔
      ∀ k, GeneralisedSpinStructure.IsMeridianValue (c := (-1 : ℤˣ)) σ g T k
        (if k ∈ C then -1 else 1) := by
  refine ⟨fun h => h.isMeridianValue hg, fun hσ => ?_⟩
  obtain ⟨W, _, _, _, _, _, oW, φ, b, η, j, hW, -, hj⟩ := exists_twoHandlebodyData_isBoundaryMap hg
  obtain ⟨S, hS, -⟩ := exists_isCappingSurface L.toLink C
  obtain ⟨_, hs, i, F, hi, h⟩ := isBoundaryOf_iff_isMeridianValue p hg hW hj hC hS
    (U := ⟨_, (isCompact_closedSurface (isHandleMaps hW) hS).isClosed.isOpen_compl⟩) rfl
  obtain ⟨s, hs, -⟩ := hs (F p)
  exact ⟨W, _, _, inferInstance, oW, φ, b, η, j, S, _, inferInstance, i, F, s, hW, hj, hS, rfl,
    hs.2, hi, (h s hs σ).2 hσ⟩

end FurtherNotions.SpinSurface

end
