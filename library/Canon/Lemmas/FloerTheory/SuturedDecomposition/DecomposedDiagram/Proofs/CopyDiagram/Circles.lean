/-
The circles on the middle of a copy of the cut model.
-/
import Canon.Lemmas.FloerTheory.SuturedDecomposition.DecomposedDiagram.Proofs.CopyDiagram.HalfCurves
import Canon.Lemmas.FloerAnalysis.HS.PairData
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Lemmas.Sutured.DiagramCircles

/-!
# The lifted circles

The circles of the diagram lift to the decomposed surface.  On the middle of a copy of the cut
model the lifts are where the half trajectories into the zeros meet it, and no region they cut
out is away from the boundary.

## Main results

* `FarFloer.Sutured.exists_liftCircles`
* `FarFloer.Sutured.CutData.IsModelCopy.image_liftCircle`
* `FarFloer.Sutured.exists_boundary_mem_closure`
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace FarFloer.Sutured

open _root_.Sutured Manifold

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] {C : SurfaceCut X}
  {d : ℕ}

/-- Embedded circles in a piece lift to embedded circles. -/
theorem exists_liftCircles (P : TopologicalSpace.Opens X) {L : P → C.Decomposed}
    (hL : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω L) (hLp : ∀ x, C.proj (L x) = x) {c : Fin d → Circle → X}
    (hc : ∀ k, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (c k)) (hP : ∀ k s, c k s ∈ P) :
    ∃ c' : Fin d → Circle → C.Decomposed,
      (∀ k, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (c' k)) ∧
        (∀ k s, C.proj (c' k s) = c k s) ∧
          ∀ k, range (c' k) = L '' (Subtype.val ⁻¹' range (c k)) := by
  have hproj : ∀ k s, C.proj (L ⟨c k s, hP k s⟩) = c k s := fun k s => hLp _
  have hLr : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ L := fun x =>
    ⟨(hL x).1, ((hL x).2.restrict_scalars ℝ).of_le le_top⟩
  have hs : ∀ k, ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ fun s => L ⟨c k s, hP k s⟩ := fun k =>
    hLr.comp fun s => (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff ..).1
      (show ContMDiffAt (𝓡 1) 𝓘(ℝ, ℂ) ∞ (Subtype.val ∘ fun s => (⟨c k s, hP k s⟩ : P)) s from
        (hc k).contMDiff s)
  refine ⟨fun k s => L ⟨c k s, hP k s⟩, fun k => isSmoothEmbedding_of_injective_mfderiv
    (by simp) (hs k) (fun s t h => ?_) fun s u v h => ?_, hproj, fun k => ?_⟩
  · exact (hc k).isEmbedding.injective
      ((hproj k s).symm.trans ((congrArg C.proj h).trans (hproj k t)))
  · refine (hc k).isImmersion.injective_mfderiv (by simp) s ?_
    have hfun : (c k : Circle → X) = C.proj ∘ fun s => L ⟨c k s, hP k s⟩ :=
      funext fun s => (hproj k s).symm
    rw [hfun, mfderiv_comp s (C.contMDiff_proj_real.mdifferentiableAt (by simp))
      ((hs k).mdifferentiableAt (by simp))]
    exact congrArg (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) C.proj _) h
  · ext z
    constructor
    · rintro ⟨s, rfl⟩
      exact ⟨⟨c k s, hP k s⟩, ⟨s, rfl⟩, rfl⟩
    · rintro ⟨x, ⟨s, hs⟩, rfl⟩
      exact ⟨s, congrArg L (Subtype.ext hs)⟩

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- **Regions over the surface reach the boundary.**  If the regions of the circles reach the
boundary, so do those of their lifts on an embedded copy of the decomposed surface that is closed
in the interior. -/
theorem exists_boundary_mem_closure {N : Type} [TopologicalSpace N]
    [ChartedSpace (EuclideanHalfSpace 3) N] [CompactSpace N] [T2Space M] {ι : C.Decomposed → N}
    (hι : Topology.IsEmbedding ι) (hclosed : closure (range ι) ∩ (𝓡∂ 3).interior N ⊆ range ι)
    {incl : X → M} (hincl : Continuous incl) (hint : ∀ p, incl p ∈ (𝓡∂ 3).interior M)
    {c : Fin d → Circle → X} (hc : HeegaardFloer.CurveFamily.IsCurveFamily c)
    (hreach : ∀ p ∉ Manifold3.circleSet c,
      (closure (incl '' connectedComponentIn (Manifold3.circleSet c)ᶜ p) ∩
        (𝓡∂ 3).boundary M).Nonempty)
    {c' : Fin d → Circle → C.Decomposed} (hc' : ∀ k, Continuous (c' k))
    (hproj : ∀ k s, C.proj (c' k s) = c k s) :
    ∀ p ∉ Manifold3.circleSet c',
      (closure (ι '' connectedComponentIn (Manifold3.circleSet c')ᶜ p) ∩
        (𝓡∂ 3).boundary N).Nonempty := by
  intro p hp
  by_contra hemp
  have : LocallyConnectedSpace X := ChartedSpace.locallyConnectedSpace ℂ X
  have : LocallyConnectedSpace C.Decomposed := ChartedSpace.locallyConnectedSpace ℂ C.Decomposed
  set O : Set C.Decomposed := (Manifold3.circleSet c')ᶜ
  have hO : IsOpen O := (isClosed_iUnion_of_finite fun k =>
    (isCompact_range (hc' k)).isClosed).isOpen_compl
  have hO' : IsOpen (Manifold3.circleSet c)ᶜ := (isClosed_iUnion_of_finite fun k =>
    (isCompact_range (hc.continuous k)).isClosed).isOpen_compl
  set W : Set C.Decomposed := connectedComponentIn O p
  -- the closure of the region is compact
  have hsub : closure (ι '' W) ⊆ range ι := fun q hq =>
    hclosed ⟨closure_mono (image_subset_range ι W) hq, by
      by_contra hqi
      exact hemp ⟨q, hq, by rw [← (𝓡∂ 3).compl_interior]; exact hqi⟩⟩
  have hK : IsCompact (closure W) := by
    rw [hι.isCompact_iff, hι.closure_eq_preimage_closure_image,
      image_preimage_eq_inter_range, inter_eq_left.2 hsub]
    exact isClosed_closure.isCompact
  have hin : ∀ x ∈ closure W, x ∈ O → x ∈ W := fun x hx hxO => by
    obtain ⟨y, hyx, hyW⟩ := mem_closure_iff.1 hx _ hO.connectedComponentIn
      (mem_connectedComponentIn hxO)
    rw [show W = connectedComponentIn O x from
      (connectedComponentIn_eq hyW).trans (connectedComponentIn_eq hyx).symm]
    exact mem_connectedComponentIn hxO
  set V : Set X := C.proj '' W
  have hVo : IsOpen V := C.isLocalHomeomorph_proj.isOpenMap _ hO.connectedComponentIn
  have hQ : IsCompact (C.proj '' closure W) := hK.image C.continuous_proj
  -- a component below it
  obtain ⟨x₀, hx₀V, hx₀⟩ := (FloerAnalysis.dense_compl_iUnion_range hc).inter_open_nonempty V hVo
    ⟨_, mem_image_of_mem C.proj (mem_connectedComponentIn hp)⟩
  have hback : ∀ x ∉ Manifold3.circleSet c, x ∈ C.proj '' closure W → x ∈ V := by
    rintro _ hx ⟨y, hy, rfl⟩
    refine ⟨y, hin y hy fun hyc => hx ?_, rfl⟩
    obtain ⟨k, s, rfl⟩ := mem_iUnion.1 hyc
    exact mem_iUnion.2 ⟨k, s, (hproj k s).symm⟩
  set U : Set X := connectedComponentIn (Manifold3.circleSet c)ᶜ x₀
  have hUsub : U ⊆ (Manifold3.circleSet c)ᶜ := connectedComponentIn_subset _ _
  have hUV : U ⊆ C.proj '' closure W := by
    refine isPreconnected_connectedComponentIn.subset_left_of_subset_union hVo
      hQ.isClosed.isOpen_compl (disjoint_compl_right.mono_left (image_mono subset_closure))
      (fun x hx => ?_) ⟨x₀, mem_connectedComponentIn hx₀, hx₀V⟩ |>.trans (image_mono subset_closure)
    by_cases h : x ∈ C.proj '' closure W
    · exact Or.inl (hback x (hUsub hx) h)
    · exact Or.inr h
  obtain ⟨q, hq, hqb⟩ := hreach x₀ hx₀
  obtain ⟨x, -, rfl⟩ := (hQ.image hincl).isClosed.closure_subset_iff.2 (image_mono hUV) hq
  rw [← (𝓡∂ 3).compl_interior] at hqb
  exact hqb (hint x)

variable [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M} {γ : SuturedManifold o}
  {D : BalancedDiagram γ}

namespace CutData.IsModelCopy

variable {C : SurfaceCut D.Surface} {S : DecomposingSurface γ} {K : CutData D C S}
  {MN : Type} [TopologicalSpace MN] [ChartedSpace (EuclideanHalfSpace 3) MN]
  [IsManifold (𝓡∂ 3) ∞ MN] [CompactSpace MN] [T2Space MN]
  {oN : Manifold.Orientation (𝓡∂ 3) MN} {γN : SuturedManifold oN} {e : MN → M} {a : ℝ}

/-- **The circles on the middle.**  The lift of a circle is where the half trajectories into the
zero over that of the circle meet the middle. -/
theorem image_liftCircle (hK : K.IsModelCopy γN e a) {w : ∀ q : MN, TangentSpace (𝓡∂ 3) q}
    (hw : ∀ q, 1 / 4 ≤ K.radius (e q) → mfderiv (𝓡∂ 3) (𝓡∂ 3) e q (w q) = D.field (e q))
    {ι : C.Decomposed → MN}
    (hmid : ∀ z, K.level (e (ι z)) = 0 ∧ ∃ z' t, D.IsOnPiece C S z' t (e (ι z)) ∧
      (1 / 2 ≤ K.rho z → z' = z) ∧ (1 / 2 ≤ K.rho z' → z' = z))
    {s : Set ℝ} {l : Filter ℝ} {P : TopologicalSpace.Opens D.Surface} {L : P → C.Decomposed}
    (hsl : s = Iic 0 ∧ l = atBot ∧ range L = range C.liftA ∨
      s = Ici 0 ∧ l = atTop ∧ range L = range C.liftB)
    (hLp : ∀ x, C.proj (L x) = x) {A : Set D.Surface}
    (hρ : ∀ z ∈ L '' (Subtype.val ⁻¹' A), 2 < K.rho z) {a₀ : MN} (h0 : D.field (e a₀) = 0)
    (hA : D.inclusion '' A = {q | q ∈ range D.inclusion ∧ ∃ c : ℝ → M,
      IsMIntegralCurveOn c D.field s ∧ c 0 = q ∧ Tendsto c l (𝓝 (e a₀))}) :
    ι '' (L '' (Subtype.val ⁻¹' A)) = {q | q ∈ range ι ∧ ∃ c : ℝ → MN,
      IsMIntegralCurveOn c w s ∧ c 0 = q ∧ Tendsto c l (𝓝 a₀)} := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨z, hz, rfl⟩
    refine ⟨mem_range_self z, ?_⟩
    obtain ⟨hH, z', t, hpc, hzz, -⟩ := hmid z
    have hρz := hρ z hz
    obtain rfl : z' = z := hzz (by linarith)
    obtain ⟨x, hx, rfl⟩ := hz
    obtain ⟨-, c, hc, hc0, hlim⟩ := hA.subset (mem_image_of_mem D.inclusion hx)
    refine hK.exists_halfCurve_copy hw hpc ?_ (by linarith) hH h0 hc (by rw [hLp, hc0]) hlim
    exact hsl.imp (fun h => ⟨h.1, h.2.1, h.2.2.subset (mem_range_self x)⟩)
      fun h => ⟨h.1, h.2.1, h.2.2.subset (mem_range_self x)⟩
  · rintro _ ⟨⟨z, rfl⟩, cN, hc, hc0, hlim⟩
    obtain ⟨-, z', t, hpc, -, hzz⟩ := hmid z
    obtain ⟨hρ', hA', hB', c, hc', hc'0, hlim'⟩ := hK.exists_halfCurve_diagram hw hpc
      (hsl.imp (fun h => ⟨h.1, h.2.1⟩) fun h => ⟨h.1, h.2.1⟩) h0 hc hc0 hlim
    obtain rfl : z' = z := hzz hρ'
    obtain ⟨p, hp, hpe⟩ := hA.superset ⟨mem_range_self _, c, hc', hc'0, hlim'⟩
    obtain ⟨x, rfl⟩ : z' ∈ range L := by
      rcases hsl with ⟨h1, -, h2⟩ | ⟨h1, -, h2⟩
      exacts [h2.superset (hA' h1), h2.superset (hB' h1)]
    have hpx : p = x := D.isEmbedding.injective (hpe.trans (congrArg _ (hLp x)))
    exact mem_image_of_mem ι ⟨x, show (x : D.Surface) ∈ A from hpx ▸ hp, rfl⟩

end CutData.IsModelCopy

end FarFloer.Sutured

end
