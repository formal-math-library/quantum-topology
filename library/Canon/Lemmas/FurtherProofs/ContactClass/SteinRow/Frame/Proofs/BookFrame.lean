/-
The surface of a wide tube of the binding of a surgery, and its frames.
-/
import Canon.Lemmas.FloerAnalysis.Diag.Proofs.GenericStructureExists
import Canon.Lemmas.FurtherProofs.ContactClass.BindingSurgery.DualTube
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Frame.Proofs.AngledFrame
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Frame.Proofs.BandsFrame
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Frame.Proofs.BookTunnels
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Frame.Proofs.PageBands
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Frame.Proofs.PageGenus
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Frame.Proofs.WideTube
import Canon.Lemmas.FurtherProofs.ContactClass.Wound.FarData

/-!
# The surface of a surgery on a binding

The tube of twice the radius of that of a surgery on the binding of an open book has tunnels in a
page.  Its surface with them has upper bands, and for every number of fingers a frame for winding
diagrams of their lower circles.  The angle of the pages is an angle of all of these frames, with
one least generator.

## Main definitions

* `FurtherProofs.ContactClass.BookFrame S`: the surface with its upper bands.
* `FurtherProofs.ContactClass.BookFrame.IsFrame`: its frames.

## Main results

* `FurtherProofs.ContactClass.nonempty_bookFrame`: the surface exists.
* `FurtherProofs.ContactClass.BookFrame.exists_isFrame`: so do frames.
* `FurtherProofs.ContactClass.BookFrame.exists_angle`: the angle and the least generator.
-/

open Set Function Manifold3 Manifold3.TunnelFilling FloerAnalysis FloerAnalysis.Surgery
open FloerAnalysis.Diag FloerAnalysis.Isotopy HeegaardFloer FarFloer.LensSpace
open scoped Manifold ContDiff Real ComplexConjugate

noncomputable section

namespace FurtherProofs.ContactClass

variable {X : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {ρ : X.carrier → ℂ}

/-- The surface of a wide tube of the binding of a surgery with tunnels in a page, as a Riemann
surface with upper bands. -/
structure BookFrame (S : BindingSurgery X K ρ) where
  /-- The dual tube, which identifies the manifolds off the tubes. -/
  dual : DualTube X S.result S.tube.1
  /-- The identification is that of the cobordism. -/
  outEnd_eq : ∀ y, dual.toBase y ∉ S.tube.1.closedTube →
    S.cobordism.bordism.outEnd y = S.cylinder (dual.toBase y, 1)
  /-- The wide tube. -/
  tube : Knot.Tube K
  /-- It has twice the radius. -/
  tube_apply : ∀ s w, tube 0 (s, w) = S.tube.1 0 (s, 2 * w)
  /-- The number of tunnels. -/
  number : ℕ
  /-- It is twice the genus of the fibre. -/
  exists_isOfType_fibration : ∃ g, number = 2 * g ∧
    _root_.Surface.IsOfType ↥{y | S.fibration y = 1} g 0 0
  /-- The turn of the pages. -/
  turn : ℝ → X.carrier ≃ₜ X.carrier
  /-- The strips that sweep the tunnels. -/
  strip : Fin number → ℝ × ℝ → X.carrier
  /-- The turn is smooth. -/
  contMDiff_turn :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × X.carrier => turn p.1 p.2
  /-- The tunnels are swept by strips of the page. -/
  isPageTunnels : IsPageTunnels ρ turn tube strip
  /-- The turn rotates the discs of a wider tube. -/
  turn_tube : ∀ (u t : ℝ) (w : ℂ), ‖w‖ ≤ 3 / 2 →
    turn u (tube 0 (t, w)) = tube 0 (t, (Circle.exp u : ℂ) * w)
  /-- The page off the tube is cut along the tunnels. -/
  exists_isPageDiscs : ∃ Q a c δ₀ δ₁ δ₂, IsPageDiscs ρ turn tube strip Q a c δ₀ δ₁ δ₂
  /-- The middle lines of the strips are the parts off the tube of the middle arcs of an open book
  with strips, which are radial in the wider tube. -/
  exists_isStripBook : ∃ (T : Knot.Tube K) (δ : ℝ) (F : Fin number → ℝ × ℝ → X.carrier),
    IsStripBook X.orientation T ρ δ F ∧ ∀ i,
      (fun y => strip i (0, y)) '' Icc (-1) 1 =
        (fun s => F i (s, 0)) '' Icc 0 1 \ tube.openTube ∧
      ∀ t, ∀ s ∈ Icc (0 : ℝ) (3 / 2), tube 0 (t, -(s : ℂ)) ∈ (fun s => F i (s, 0)) '' Icc 0 1 →
        ∀ s' ∈ Icc (0 : ℝ) (3 / 2), tube 0 (t, -(s' : ℂ)) ∈ (fun s => F i (s, 0)) '' Icc 0 1
  /-- The exterior is a handlebody. -/
  isSmoothHandlebody :
    IsSmoothHandlebody (number + 1) (tunnelExterior (backTube tube) (pageTunnel turn strip))
  /-- The surface. -/
  Level : Type
  /-- Its topology. -/
  [topologicalSpaceLevel : TopologicalSpace Level]
  /-- It is a Hausdorff space. -/
  [t2SpaceLevel : T2Space Level]
  /-- It is compact. -/
  [compactSpaceLevel : CompactSpace Level]
  /-- Its charts. -/
  [chartedSpaceLevel : ChartedSpace (EuclideanSpace ℝ (Fin 2)) Level]
  /-- It is smooth. -/
  [isManifoldLevel : IsManifold (𝓡 2) ∞ Level]
  /-- Its orientation. -/
  levelOrientation : Manifold.Orientation (𝓡 2) Level
  /-- Its collar. -/
  collar : Level × ℝ → X.carrier
  /-- The collar is one of the surface of the tube with tunnels. -/
  isCollar : SurfaceCollar (-X.orientation) (backTube tube) (pageTunnel turn strip)
    levelOrientation collar
  /-- The surface as a Riemann surface. -/
  Surface : Type
  /-- Its topology. -/
  [topologicalSpace : TopologicalSpace Surface]
  /-- Its charts. -/
  [chartedSpace : ChartedSpace ℂ Surface]
  /-- They are holomorphic. -/
  [riemannSurface : RiemannSurface Surface]
  /-- The type of the surface. -/
  isOfType : _root_.Surface.IsOfType Surface (number + 1) 0 0
  /-- The two are one smooth surface. -/
  toLevel : Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ Level
  /-- The orientation of the complex structure. -/
  complexOrientation : Manifold.Orientation 𝓘(ℝ, ℂ) Surface
  /-- It is that of the plane. -/
  complexOrientation_eq : ∀ x, complexOrientation.toFun x =
    (Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)).orientation
  /-- The orientations agree. -/
  preserves : complexOrientation.Preserves levelOrientation toLevel
  /-- The place of the meridian. -/
  place : ℝ
  /-- The angle of the parallel. -/
  angle : ℝ
  /-- The lower circles. -/
  lower : Fin (number + 1) → Circle → Surface
  /-- The bands about the upper circles. -/
  band : Fin (number + 1) → ℝ × ℝ → Surface
  /-- The parallel. -/
  parallel : Circle → Surface
  /-- The width of the band about the parallel. -/
  width : ℝ
  /-- The angle on the band of the meridian. -/
  slope : ℝ × ℝ → ℝ
  /-- The bands are upper bands. -/
  isUpperBands : IsUpperBands ρ (backTube tube) (pageTunnel turn strip) (level collar ∘ toLevel)
    place angle lower band parallel width slope

namespace BookFrame

variable {S : BindingSurgery X K ρ} (B : BookFrame S)

instance : TopologicalSpace B.Level := B.topologicalSpaceLevel

instance : T2Space B.Level := B.t2SpaceLevel

instance : CompactSpace B.Level := B.compactSpaceLevel

instance : ChartedSpace (EuclideanSpace ℝ (Fin 2)) B.Level := B.chartedSpaceLevel

instance : IsManifold (𝓡 2) ∞ B.Level := B.isManifoldLevel

instance : TopologicalSpace B.Surface := B.topologicalSpace

instance : ChartedSpace ℂ B.Surface := B.chartedSpace

instance : RiemannSurface B.Surface := B.riemannSurface

instance : Nonempty B.Surface := B.isOfType.connectedSpace.toNonempty

/-- The tunnels. -/
abbrev tunnel : Fin B.number → EuclideanSpace ℝ (Fin 3) → X.carrier :=
  pageTunnel B.turn B.strip

/-- The surface in the manifold of the binding. -/
abbrev inclusion : B.Surface → X.carrier :=
  level B.collar ∘ B.toLevel

/-- The frames for winding diagrams of the lower circles, moved by an isotopy that fixes the last of
them, the halves of the upper circles over the page and the meridian from there to the parallel. -/
structure IsFrame (F : WindingFrame B.Surface (B.number + 1)) : Prop where
  /-- It is a frame of the tube. -/
  exists_isTubeFrame : ∃ δ σ, IsTubeFrame (backTube B.tube) B.tunnel B.inclusion F B.place δ σ
  /-- The angle of the parallel. -/
  s₀_eq : F.s₀ = B.angle
  /-- The upper circles. -/
  band_zero : ∀ j s, F.band j (s, 0) = B.band j (s, 0)
  /-- The parallel. -/
  range_long : range F.long = range B.parallel
  /-- The bands about the upper circles of the tunnels miss the torus. -/
  band_notMem_boundaryTorus : ∀ (i : Fin B.number) (p : ℝ × ℝ), |p.2| < 1 →
    B.inclusion (F.band i.castSucc p) ∉ (backTube B.tube).boundaryTorus 0
  /-- The lower circles are moved, and the map of the frame is a function of the angle. -/
  exists_isotopy : ∃ D : AmbientIsotopy 𝓘(ℝ, ℂ) (range (B.lower (Fin.last B.number)) ∪
      upperArcs ρ B.inclusion B.band ∪
        B.band (Fin.last B.number) '' (Icc B.angle (2 * π) ×ˢ {0})),
    F.lower = (fun i => D.map 1 ∘ B.lower i) ∧
      ∃ r : ℝ → ℝ, Continuous r ∧ (∀ s, r (s + 2 * π) = r s + 2 * π) ∧
        ∀ p s, ρ (B.inclusion p) = -(Circle.exp (-s) : ℂ) → F.map (D.map 1 p) = Circle.exp (r s)
  /-- The lower circles and the upper ones have far data. -/
  hasFarData : F.HasFarData

variable {B}

/-- **Frames exist**, with tips of fingers beside the longitude, for every number of fingers. -/
theorem exists_isFrame (hρ : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ) ∞ ρ (⋃ j, range (K j))ᶜ) {N : ℕ}
    (hN : 0 < N) : ∃ F, B.IsFrame F ∧ HasTipsBeside F (Fin.last B.number) N := by
  obtain ⟨F, δ, σ, D, hF, hlow, hs₀, hband, hlong, hT, htip, ⟨r, hr, -, hr2, hmap⟩, Q, K', circ, lo,
      hi, ch, q, hfar, -, hQ, hK'⟩ :=
    B.isUpperBands.exists_tubeFrame B.isPageTunnels hρ B.isCollar B.toLevel B.isOfType hN
  exact ⟨F, ⟨⟨δ, σ, hF⟩, hs₀, hband, hlong, hT, ⟨D, hlow, r, hr, hr2, hmap⟩, Q, K', circ, lo, hi,
    ch, q, hfar, hQ, hK'⟩, htip⟩

/-- **The angle of the frames** and their least generator. -/
theorem exists_angle (hρ : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ) ∞ ρ (⋃ j, range (K j))ᶜ) :
    ∃ (A : C(B.Surface, Circle)) (c : Fin (B.number + 1) → Circle),
      (∀ p, (A p : ℂ) = -conj (ρ (B.inclusion p))) ∧
        ∀ F, B.IsFrame F → IsFrameAngle F (Fin.last B.number) A ∧ IsLeastTuple F A c := by
  obtain ⟨A, c, hA, h⟩ := B.isUpperBands.exists_angle B.isPageTunnels hρ B.isCollar B.toLevel
  refine ⟨A, c, hA, fun F hF => ?_⟩
  obtain ⟨⟨δ, σ, hT⟩, hs₀, hband, hlong, -, ⟨D, hlow, hr⟩, -⟩ := hF
  exact h F D hT.index_eq hlow hs₀ hband hlong hr

end BookFrame

/-- **The surface exists.** -/
theorem nonempty_bookFrame (hB : IsSupportingOpenBook.IsOpenBook X.orientation K ρ)
    (S : BindingSurgery X K ρ) : Nonempty (BookFrame S) := by
  have := X.t2Space
  obtain ⟨E, hE⟩ := exists_dualTube_of_isTwoHandle S.isTwoHandle
  obtain ⟨T, d, δ, F, hT, hF⟩ := exists_wideBook hB S
  obtain ⟨H, G, hHs, h, hHT, hQ, T', F', hT', hF'⟩ := hF.exists_isPageTunnels
  obtain ⟨Q, a, c, δ₀, δ₁, δ₂, hD⟩ := id hQ
  obtain ⟨hH, -⟩ := hD.isSmoothHandlebody_and_exists_circles h X.orientation
  have hφ : IsTunnelCharts (backTube T).closedTube (pageTunnel H G) :=
    (closedTube_backTube T).symm ▸ h.isTunnelCharts
  have hH' : IsSmoothHandlebody (d + 1) (tunnelExterior (backTube T) (pageTunnel H G)) := by
    rwa [tunnelExterior, tunnelBody, closedTube_backTube]
  have ho : (backTube T).PreservesOrientation (-X.orientation) :=
    preservesOrientation_scale_neg_one T.conj fun i =>
      T.preserves_comp_discConj i (by
        rw [Manifold.Orientation.neg_neg]
        exact hF.preservesOrientation i)
  have hρ : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ) ∞ ρ (⋃ j, range (K j))ᶜ := fun x hx =>
    (hB.1 x hx).1.contMDiffWithinAt
  obtain ⟨Z, _, _, _, _, _, _, oZ, C, hC⟩ := exists_surfaceCollar (-X.orientation) hφ hH'
  obtain ⟨R, _, _, _, _, _, _, _, oS, Φ, hoS, hS, hΦ, -⟩ :=
    exists_generic_complexStructure (hC.isOfType ho hφ hH') oZ finite_empty
  obtain ⟨a₀, θ₀, α, b, p, w, σ, hR⟩ := exists_upperBands h hD hρ ho hC hoS Φ hΦ
  exact ⟨⟨E, hE, T, hT, d, hF.exists_isOfType_fibration S, H, G, hHs, h, hHT, hQ,
    ⟨T', δ, F', hT', hF'⟩, hH', Z, oZ, C, hC, R, hS, Φ, oS, hoS, hΦ, a₀, θ₀, α, b, p, w, σ, hR⟩⟩

end FurtherProofs.ContactClass

end
