/-
The geometry shared by the diagrams of a knot and of its surgeries.
-/
import Canon.Lemmas.FloerAnalysis.Flavours.GenericPair
import Canon.Lemmas.FloerAnalysis.MINUS.PointedGenericPath
import Canon.Lemmas.HeegaardFloer.SphereRationalHomology
import Canon.Lemmas.KnotFloer.SurgeryFormula.SwapNormalisation
import Canon.Lemmas.FurtherProofs.RationalSurgery.HeegaardFloer.Proofs.RationalGrading
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.KnotDiagramExists
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.PathTransfer
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.PictureTransport
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.Reduction
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.SurgeryDiagram
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.SurgeryLabels
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.TwistedLevels

/-!
# The geometry of a surgery on a knot

For a zero-framed tube of a knot in the three-sphere and a coefficient `n / q` one surface carries
a tube frame with a far picture, a gap with places, the curve of the surgery with parameters that
do not depend on the number of turns and a twisted system for every small shift and number of
turns; the lower circles miss the first half of the meridian after the longitude, whose band
begins in the region of the basepoint, and the crossings of the curves of a sweep.  Its complex
structure is generic for the diagram of the knot and for that of the surgery, so both have analytic
data; the second is admissible, and residues name its `Spin^c` structures.

Ozsváth and Szabó, *Knot Floer homology and integer surgeries*, Section 4; *Knot Floer homology
and rational surgeries*, Section 4.

## Main definitions

* `KnotFloer.SurgeryFormula.SurgeryGeometry`: the surface with the frame and the systems.
* `KnotFloer.SurgeryFormula.SurgeryGeometry.knotDiagram`, `surgeryDiagram`: the two diagrams.
* `KnotFloer.SurgeryFormula.HasClassComparisons`: comparisons of all classes on every geometry.

## Main results

* `KnotFloer.SurgeryFormula.exists_surgeryGeometry`: it exists.
* `KnotFloer.SurgeryFormula.SurgeryGeometry.exists_lifts`: the normalised lifts.
* `KnotFloer.SurgeryFormula.SurgeryGeometry.exists_diagrams`: both diagrams, with the labels.
-/

open scoped Manifold ContDiff Topology Real DirectSum Polynomial
open Set Filter Function Metric Manifold Manifold3 Manifold3.TunnelFilling FloerAnalysis
  FurtherProofs.RationalSurgery.FloerAnalysis FloerAnalysis.Surgery
  FurtherProofs.RationalSurgery.FloerAnalysis.Surgery FloerAnalysis.Diag FloerAnalysis.ConeTails
  HeegaardFloer

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open _root_.KnotFloer _root_.KnotFloer.SurgeryFormula
open FurtherProofs.RationalSurgery

/-- The three-sphere. -/
@[reducible] private def S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- *The geometry of the surgery with coefficient `n / q`* along a tube: a surface with a tube
frame, far picture, gap and places, the parameters of the surgery curve, a system for all turns,
and no spheres through the generators of the knot and of the surgery. -/
structure SurgeryGeometry {K : Knot.Link (𝓡 3) S3 1} (T : Knot.Tube K) (q : ℕ) (n : ℤ) :
    Type 1 where
  /-- The number of tunnels. -/
  t : ℕ
  /-- The tunnels. -/
  φT : Fin t → E3 → S3
  /-- The surface of the collar. -/
  X : Type
  [topologyX : TopologicalSpace X]
  [t2X : T2Space X]
  [compactX : CompactSpace X]
  [chartedX : ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [manifoldX : IsManifold (𝓡 2) ∞ X]
  /-- Its orientation. -/
  oX : Manifold.Orientation (𝓡 2) X
  /-- The collar. -/
  collar : X × ℝ → S3
  isCollar : SurfaceCollar (Manifold.sphereOrientation 3) T φT oX collar
  isTunnel : IsTunnelCharts T.closedTube φT
  isHandlebody : IsSmoothHandlebody (t + 1) (tunnelExterior T φT)
  /-- The Riemann surface. -/
  S : Type
  [topologyS : TopologicalSpace S]
  [chartedS : ChartedSpace ℂ S]
  [riemannS : RiemannSurface S]
  [nonemptyS : Nonempty S]
  /-- Its complex orientation. -/
  oS : Manifold.Orientation 𝓘(ℝ, ℂ) S
  oS_eq : ∀ x, oS.toFun x =
    (Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)).orientation
  /-- It lies over the surface of the collar. -/
  Φ : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ X
  preserves : oS.Preserves oX Φ
  /-- The frame. -/
  F : WindingFrame S (t + 1)
  /-- The position of its first window. -/
  a₀ : ℝ
  /-- The width of its windows. -/
  δ₀ : ℝ
  /-- The angle in its windows. -/
  σ : ℝ × ℝ → ℝ
  frame : IsTubeFrame T φT (level collar ∘ Φ) F a₀ δ₀ σ
  /-- The far points. -/
  Q : Set S
  /-- The compact set of the far data. -/
  far : Set S
  /-- The compact set of the short paths. -/
  short : Set S
  /-- The circles of the squares. -/
  circ : S → Fin (t + 1)
  /-- The lower bounds of the squares. -/
  lo : S → ℝ
  /-- The upper bounds of the squares. -/
  hi : S → ℝ
  /-- The charts of the squares. -/
  ch : S → OpenPartialHomeomorph (univ : Set S) ℂ
  /-- The corners of the squares. -/
  sq : S → ZMod 4 → S
  /-- The weighted points. -/
  z : Finset S
  /-- The basepoint of the surgery. -/
  p : S
  /-- The radii. -/
  R : Set ℝ
  picture : IsFarPicture F (coarseFamily F) Q far short circ lo hi ch sq z p R
  knotFar : ∃ (Q' K' : Set S) (circ' : S → Fin (t + 1)) (lo' hi' : S → ℝ)
    (ch' : S → OpenPartialHomeomorph (univ : Set S) ℂ) (q' : S → ZMod 4 → S),
    HS.IsFarData F.lower F.core Q' K' circ' lo' hi' ch' q' ∧
      F.band F.μ (F.s₀, -(3 / 4)) ∈ Q' ∧ F.band F.μ (F.s₀, 3 / 4) ∈ Q' ∧ p ∈ Q' ∧
      Disjoint F.halfBands K'
  /-- No lower circle meets the first half of the meridian after the longitude. -/
  free : ∀ i, ∀ y ∈ Icc F.s₀ (F.s₀ + π), y ∉ F.level F.μ i
  /-- No lower circle crosses a tunnel at an angle where two waves of a sweep cross. -/
  free_tunnel : ∀ j, j ≠ F.μ → ∀ i, ∀ y ∈ F.level j i,
    Real.cos y ≠ 0 ∧ 8 * Real.sin y ≠ Real.cos y ∧ 4 * Real.sin y ≠ Real.cos y
  /-- No lower circle crosses the meridian at an angle where two heights of a sweep cross. -/
  free_meridian : ∀ i, ∀ y ∈ F.level F.μ i,
    cosineHump (2 / 5) 2 (y - (F.s₀ + π)) ≠ 2 / 3 ∧
      cosineHump (1 / 4) (3 / 4) (y - (F.s₀ + π)) ≠ 1 / 2
  /-- The band of the meridian next after the longitude is in the region of the basepoint. -/
  quadrant : ∀ᶠ s in 𝓝[>] F.s₀, F.band F.μ (s, -(15 / 16)) ∈
    connectedComponentIn (univ \ (circleSet F.lower ∪ circleSet (coarseFamily F))) p
  /-- The gap. -/
  η : ℝ
  /-- The places. -/
  Pl : Type
  [fintypePl : Fintype Pl]
  /-- The circle of a place. -/
  place : Pl → Fin (t + 1)
  /-- The position of a place. -/
  position : Pl → ℝ → ℝ
  gap : IsFarGap T φT (level collar ∘ Φ) F σ (far ∪ short) R η
  places : IsGapPlaces T (level collar ∘ Φ) F a₀ δ₀ σ η place position
  q_pos : 0 < q
  /-- The width of the slots. -/
  ε : ℝ
  /-- The first slot. -/
  b : ℝ
  /-- The phase of the waves. -/
  φ : ℝ
  /-- The curve of the surgery. -/
  γ : Circle → S
  /-- The curves with every small shift of the second row of slots and every number of turns. -/
  δ : ℝ → ℕ → ℕ → Circle → S
  width_pos : 0 < ε
  le_half : b + ε * q ≤ F.s₀ + η / 2
  le_eighth : b + ε * q ≤ F.s₀ + 1 / 8
  system : ∀ c : ℝ, c < 0 → -c ≤ ε / 2 → ∀ m a : ℕ, a < m → |n| < q * m →
    IsTwistedSystem T φT (level collar ∘ Φ) F a₀ δ₀ σ q n m a ε b c η φ γ (δ c m a)
  sphere_knot : ∀ u v : ℂ → SymmetricProductSpace S (t + 1),
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (t + 1) → ℂ) u →
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (t + 1) → ℂ) v → (∀ z : ℂ, z ≠ 0 → u z = v z⁻¹) →
    u 0 ∈ torus (range ∘ F.lower) ∩ torus (range ∘ F.core) → ∀ z, u z = u 0
  sphere_surgery : ∀ u v : ℂ → SymmetricProductSpace S (t + 1),
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (t + 1) → ℂ) u →
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (t + 1) → ℂ) v → (∀ z : ℂ, z ≠ 0 → u z = v z⁻¹) →
    u 0 ∈ torus (range ∘ F.lower) ∩ torus (range ∘ shiftedFamily F φ γ) → ∀ z, u z = u 0

namespace SurgeryGeometry

variable {K : Knot.Link (𝓡 3) S3 1} {T : Knot.Tube K} {q : ℕ} {n : ℤ}
  (G : SurgeryGeometry T q n)

instance : TopologicalSpace G.X := G.topologyX

instance : T2Space G.X := G.t2X

instance : CompactSpace G.X := G.compactX

instance : ChartedSpace (EuclideanSpace ℝ (Fin 2)) G.X := G.chartedX

instance : IsManifold (𝓡 2) ∞ G.X := G.manifoldX

instance : TopologicalSpace G.S := G.topologyS

instance : ChartedSpace ℂ G.S := G.chartedS

instance : RiemannSurface G.S := G.riemannS

instance : Nonempty G.S := G.nonemptyS

instance : Fintype G.Pl := G.fintypePl

end SurgeryGeometry

/-- **The geometry exists.** -/
theorem exists_surgeryGeometry {K : Knot.Link (𝓡 3) S3 1} (T : Knot.Tube K)
    (hz : T.IsZeroFramed) (ho : T.PreservesOrientation (Manifold.sphereOrientation 3))
    {q : ℕ} (hq : 0 < q) {n : ℤ} (hn : IsCoprime (q : ℤ) n) :
    Nonempty (SurgeryGeometry T q n) := by
  classical
  have : ConnectedSpace S3 :=
    Subtype.connectedSpace (isConnected_sphere (by simp [← Module.finrank_eq_rank]) _ zero_le_one)
  obtain ⟨t, φT, a₀, δ, θ₀, hδ, -, hφ, hH, hfeet, hlong⟩ :=
    exists_tunnelFrame (Manifold.sphereOrientation 3) T
  obtain ⟨X, _, _, _, _, _, _, oX, C, h⟩ :=
    exists_surfaceCollar (Manifold.sphereOrientation 3) hφ hH
  obtain ⟨S₀, _, _, _, _, _, _, _, oS₀, Φ₀, hoS₀, hS₀, hΦ₀, -⟩ :=
    Diag.exists_generic_complexStructure (h.isOfType ho hφ hH) oX (finite_empty (α := X))
  obtain ⟨F, δ₀, σ, W, cs, Q, far, short, circ, lo, hi, ch, sq, z, p, R, hP,
      Q₁, K₁, circ₁, lo₁, hi₁, ch₁, sq₁, hfar₁, hm₁, hp₁, hz₁, hK₁, hfree, ⟨hfree₁, hfree₂⟩, η₁,
      hη₁, hquad⟩ :=
    exists_isFarPicture h ho hz hφ hH hoS₀ Φ₀ hΦ₀ hS₀ (lt_min hδ one_pos) (min_le_right δ 1)
      (fun a θ ha => hfeet a θ (ha.trans (by linarith [min_le_left δ 1]))) hlong
  obtain ⟨η, Pl, _, cP, Xp, hG, hPl⟩ := exists_isFarGap h hφ W hP
  obtain ⟨ε, b, φ, γ, hε, hb, hb8, hsys⟩ :=
    exists_isTwistedSystem h hφ W hG.toIsFamilyGap hq hn
  choose δs hδs using hsys
  -- one system gives the crossings
  set m₀ := n.natAbs + 1 with hm₀
  have hslope : |n| < q * (m₀ : ℕ) := by
    have h1 : (1 : ℤ) ≤ q := by exact_mod_cast hq
    have h2 : (m₀ : ℤ) = |n| + 1 := by simp [hm₀]
    nlinarith [abs_nonneg n]
  have hc : -(ε / 2) < 0 := neg_lt_zero.2 (half_pos hε)
  have hcle : -(-(ε / 2)) ≤ ε / 2 := (neg_neg _).le
  have D := hδs _ hc hcle m₀ 0 (Nat.succ_pos _) hslope
  set fam := IsTwistedSystem.families F φ γ (δs _ hc hcle m₀ 0 (Nat.succ_pos _) hslope)
  set P : Set S₀ := ⋃ (i) (j), ⋃ (_ : i ≠ j),
    (⋃ k, range (fam i k)) ∩ ⋃ l, range (fam j l)
  have hfin : P.Finite := finite_iUnion fun i => finite_iUnion fun j => finite_iUnion fun hij =>
    finite_curves_inter (D.isCurveFamily i) (D.isCurveFamily j) (D.crosses i j hij)
  obtain ⟨S, _, _, _, _, oS, Φ, e, hoS, hΦ, hpos, hΦe, hgen⟩ :=
    exists_generic_surface (g := t + 1) (h.isOfType ho hφ hH) hoS₀ Φ₀ hΦ₀ hfin
  have he : ∀ x, (level C ∘ Φ) (e x) = (level C ∘ Φ₀) x := fun x =>
    congrArg (level C) (hΦe x)
  have hι : Injective (level C ∘ Φ) := fun x y hxy =>
    Φ.injective (congrArg Prod.fst (h.injective hxy))
  have hmem : ∀ i j : Fin 4, i ≠ j → ∀ k l, range (fam i k) ∩ range (fam j l) ⊆ P :=
    fun i j hij k l x hx => mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨j, mem_iUnion.2 ⟨hij,
      mem_iUnion.2 ⟨k, hx.1⟩, mem_iUnion.2 ⟨l, hx.2⟩⟩⟩⟩
  have hcore : (F.transport e hpos).core = fun j => e ∘ F.core j := F.core_transport e hpos
  exact ⟨{
    t := t, φT := φT, X := X, oX := oX, collar := C, isCollar := h, isTunnel := hφ
    isHandlebody := hH
    S := S, oS := oS, oS_eq := hoS, Φ := Φ, preserves := hΦ
    F := F.transport e hpos, a₀ := a₀, δ₀ := δ₀, σ := σ
    frame := W.transport e hpos (funext he)
    Q := e '' Q, far := e '' far, short := e '' short, circ := circ ∘ e.symm
    lo := lo ∘ e.symm, hi := hi ∘ e.symm, ch := fun x => HS.mapChart e (ch (e.symm x))
    sq := fun x k => e (sq (e.symm x) k), z := z.map ⟨e, e.injective⟩, p := e p, R := R
    picture := hP.transport e hpos
    knotFar := by
      refine ⟨e '' Q₁, e '' K₁, circ₁ ∘ e.symm, lo₁ ∘ e.symm, hi₁ ∘ e.symm,
        fun x => HS.mapChart e (ch₁ (e.symm x)), fun x k => e (sq₁ (e.symm x) k), ?_,
        mem_image_of_mem e hm₁, mem_image_of_mem e hp₁, mem_image_of_mem e hz₁, ?_⟩
      · rw [hcore]
        exact hfar₁.map_diffeomorph e F.lower_isSmoothEmbedding F.isCurveFamily_lower
          (fun j => (F.isSmoothEmbedding_core j).isEmbedding.continuous) hpos
      · have hbands : (F.transport e hpos).halfBands = e '' F.halfBands := by
          simp only [WindingFrame.halfBands, image_iUnion, image_image]
          rfl
        rw [hbands]
        exact (disjoint_image_iff e.injective).2 hK₁
    free := hfree, free_tunnel := hfree₁, free_meridian := hfree₂
    quadrant := by
      filter_upwards [Ioo_mem_nhdsGT (lt_add_of_pos_right F.s₀ hη₁)] with s hs
      have hm := hquad s hs (-(15 / 16)) ⟨by norm_num, by norm_num⟩
      have hx := connectedComponentIn_nonempty_iff.1 ⟨_, hm⟩
      have hinj : Injective e := e.injective
      have hsurj : Surjective e := e.surjective
      have himg : e '' (univ \ (circleSet F.lower ∪ circleSet cs)) =
          univ \ (circleSet (F.transport e hpos).lower ∪
            circleSet (coarseFamily (F.transport e hpos))) := by
        rw [hP.picture, ← circleSet_coarseFamily, coarseFamily_transport,
          HS.circleSet_diffeomorph_comp, image_sdiff hinj, image_univ, image_union,
          hsurj.range_eq]
        exact congrArg (fun A => univ \ (A ∪ _))
          (HS.circleSet_diffeomorph_comp e F.lower).symm
      rw [← himg]
      exact (e.toHomeomorph.image_connectedComponentIn hx).subset (mem_image_of_mem e hm)
    η := η, Pl := Pl, place := cP, position := Xp
    gap := by
      rw [← image_union]
      exact hG.transport e hpos he
    places := hPl.transport e hpos he
    q_pos := hq, ε := ε, b := b, φ := φ, γ := e ∘ γ
    δ := fun c m a => if hma : (c < 0 ∧ -c ≤ ε / 2) ∧ a < m ∧ |n| < q * m then
      e ∘ δs c hma.1.1 hma.1.2 m a hma.2.1 hma.2.2 else e ∘ γ
    width_pos := hε, le_half := hb, le_eighth := hb8
    system := fun c h1 h2 m a h3 h4 => by
      rw [dif_pos ⟨⟨h1, h2⟩, h3, h4⟩]
      exact (hδs c h1 h2 m a h3 h4).transport e hpos he hι
    sphere_knot := by
      rw [hcore]
      exact hgen F.lower F.core F.lower_disjoint fun k l => hmem 0 3 (by decide) k l
    sphere_surgery := by
      rw [shiftedFamily_transport]
      exact hgen F.lower (shiftedFamily F φ γ) F.lower_disjoint
        fun k l => hmem 0 1 (by decide) k l }⟩

namespace SurgeryGeometry

variable {K : Knot.Link (𝓡 3) S3 1} {T : Knot.Tube K} {q : ℕ} {n : ℤ}
  (G : SurgeryGeometry T q n)

instance : CompactSpace G.S := G.Φ.symm.toHomeomorph.compactSpace

/-- The system without extra turns that fixes the diagrams. -/
theorem first : IsTwistedSystem T G.φT (level G.collar ∘ G.Φ) G.F G.a₀ G.δ₀ G.σ q n
    (n.natAbs + 1) 0 G.ε G.b (-(G.ε / 2)) G.η G.φ G.γ (G.δ (-(G.ε / 2)) (n.natAbs + 1) 0) := by
  refine G.system _ (neg_lt_zero.2 (half_pos G.width_pos)) (neg_neg _).le _ _ (Nat.succ_pos _) ?_
  have h1 : (1 : ℤ) ≤ q := by exact_mod_cast G.q_pos
  have h2 : ((n.natAbs + 1 : ℕ) : ℤ) = |n| + 1 := by simp
  nlinarith [abs_nonneg n]

/-- The pair of the knot. -/
@[reducible] def knotPair : PointedDiagram :=
  (G.F.tripleW 0 0).pair 0 2 (by decide)

/-- The quadruple of the first system about the far basepoint. -/
@[reducible] private def firstQuadruple : MultiDiagram 4 :=
  G.first.quadruple G.p (G.first.base_notMem G.picture G.gap)

/-- The lower circles are smoothly embedded. -/
private theorem lower_isSmoothEmbedding (i : Fin (G.t + 1)) :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (G.F.lower i) :=
  G.firstQuadruple.curve_isSmoothEmbedding 0 i

/-- The circles of the surgery are smoothly embedded. -/
private theorem upper_isSmoothEmbedding (i : Fin (G.t + 1)) :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (shiftedFamily G.F G.φ G.γ i) :=
  G.firstQuadruple.curve_isSmoothEmbedding 1 i

/-- The lower circles are disjoint. -/
private theorem lower_disjoint :
    Pairwise fun i j => Disjoint (range (G.F.lower i)) (range (G.F.lower j)) :=
  G.firstQuadruple.curve_disjoint 0

/-- The circles of the surgery are disjoint. -/
private theorem upper_disjoint : Pairwise fun i j =>
    Disjoint (range (shiftedFamily G.F G.φ G.γ i)) (range (shiftedFamily G.F G.φ G.γ j)) :=
  G.firstQuadruple.curve_disjoint 1

/-- The lower circles cross those of the surgery. -/
private theorem lower_transverse (i j : Fin (G.t + 1)) (s u : Circle)
    (h : G.F.lower i s = shiftedFamily G.F G.φ G.γ j u) :
    ((starRingEnd ℂ) (velocity (G.F.lower i) s) *
      velocity (shiftedFamily G.F G.φ G.γ j) u).im ≠ 0 :=
  G.firstQuadruple.transverse 0 1 (by decide) i j s u h

/-- The far basepoint lies off all these circles. -/
private theorem base_notMem_pair :
    G.p ∉ (⋃ i, range (G.F.lower i)) ∪ ⋃ i, range (shiftedFamily G.F G.φ G.γ i) := fun h =>
  h.elim (G.firstQuadruple.w_notMem (0 : Fin 1) 0) (G.firstQuadruple.w_notMem (0 : Fin 1) 1)

/-- The surface without the lower circles has one component. -/
private theorem lower_component (x : G.S) (hx : x ∉ ⋃ i, range (G.F.lower i)) :
    ∃! _ : Fin 1, G.p ∈ connectedComponentIn (⋃ i, range (G.F.lower i))ᶜ x :=
  G.firstQuadruple.component 0 x hx

/-- The surface without the circles of the surgery has one component. -/
private theorem upper_component (x : G.S)
    (hx : x ∉ ⋃ i, range (shiftedFamily G.F G.φ G.γ i)) :
    ∃! _ : Fin 1, G.p ∈ connectedComponentIn (⋃ i, range (shiftedFamily G.F G.φ G.γ i))ᶜ x :=
  G.firstQuadruple.component 1 x hx

/-- The pair of the surgery about the far basepoint.  Its fields are spelled out, and the proofs
among them speak of no system: as a pair of `firstQuadruple` it makes the kernel compare that
system with every other one. -/
@[reducible] def surgeryPair : PointedDiagram where
  genus := G.t + 1
  k := 1
  d := G.t + 1
  d_add_one := rfl
  d_pos := Nat.succ_pos G.t
  Surface := G.S
  riemannSurface := G.riemannS
  nonemptySurface := G.nonemptyS
  isOfType := G.F.isOfType
  lower := G.F.lower
  upper := shiftedFamily G.F G.φ G.γ
  w := fun _ => G.p
  lower_isSmoothEmbedding := G.lower_isSmoothEmbedding
  upper_isSmoothEmbedding := G.upper_isSmoothEmbedding
  lower_disjoint := G.lower_disjoint
  upper_disjoint := G.upper_disjoint
  transverse := G.lower_transverse
  w_injective := injective_of_subsingleton _
  w_notMem _ := G.base_notMem_pair
  lower_component := G.lower_component
  upper_component := G.upper_component

/-- *The diagram of the knot* with the data `A`. -/
def knotDiagram (A : AnalyticData G.knotPair) {H₁ H₂ : Set S3} {ι : G.S → S3}
    (hc : IsComplexHeegaardDiagram (Manifold.sphereOrientation 3) (G.t + 1) 1 H₁ H₂
      (fun i : Fin (G.t + 1 + 1 - 1) => ι ∘ G.F.lower i)
      (fun i : Fin (G.t + 1 + 1 - 1) => ι ∘ G.F.core i) (fun _ => ι G.F.wPoint) ι) :
    AnalyticDiagram (Manifold.sphereOrientation 3) :=
  analyticDiagramOfData (w := G.F.wPoint) hc G.sphere_knot A.exists_isNearlySymmetric
    A.meetsEveryRegion (A.w_mem (0 : Fin 1)) A.disjoint_closure

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace E3 Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y}

/-- *The diagram of the surgery* with the data `A`. -/
def surgeryDiagram (A : AnalyticData G.surgeryPair) {H₁ H₂ : Set Y} {j : G.S → Y}
    (hc : IsComplexHeegaardDiagram o (G.t + 1) 1 H₁ H₂
      (fun i : Fin (G.t + 1 + 1 - 1) => j ∘ G.F.lower i)
      (fun i : Fin (G.t + 1 + 1 - 1) => j ∘ shiftedFamily G.F G.φ G.γ i) (fun _ => j G.p) j) :
    AnalyticDiagram o :=
  analyticDiagramOfData (w := G.p) hc G.sphere_surgery A.exists_isNearlySymmetric
    A.meetsEveryRegion (A.w_mem (0 : Fin 1)) A.disjoint_closure

/-- **The normalised lifts exist.** -/
theorem exists_lifts : ∃ (Hb : Fin (G.t + 1) → ℝ → ℝ) (M : Fin (G.t + 1) → ℝ × ℝ → ℝ)
    (R : ℝ × ℝ → ℝ) (Hw : ℝ → ℝ), G.F.IsBandLifts Hb M ∧
      IsGapLift T (level G.collar ∘ G.Φ) G.F G.a₀ G.δ₀ G.σ G.η (M G.F.μ) R ∧
      IsFractionalLift G.F G.a₀ G.δ₀ q n G.ε G.b
        (fun j θ => G.b + turnLevel q n G.ε j θ) G.γ (M G.F.μ) R Hw := by
  obtain ⟨Hb, H, hW⟩ := G.F.isWindingData
  obtain ⟨M, hM⟩ := WindingFrame.exists_bandLifts hW
  have hι : Topology.IsEmbedding (level G.collar ∘ G.Φ) :=
    (Continuous.isClosedEmbedding
      ((contMDiff_level G.isCollar.isLocalDiffeomorph).continuous.comp G.Φ.continuous)
      fun x y e => G.Φ.injective (congrArg Prod.fst (G.isCollar.injective e))).isEmbedding
  obtain ⟨R, hR⟩ := exists_isGapLift G.frame hι G.gap.toIsFamilyGap (hM.continuous G.F.μ)
    (hM.exp_eq G.F.μ)
  have D := G.first
  obtain ⟨Hw, hHw⟩ := D.first.exists_isFractionalLift D.width_pos (by
      rw [abs_of_pos (by linarith [D.radius_lt, D.neg])]
      linarith [G.le_half]) (hM.continuous G.F.μ) (hM.exp_eq G.F.μ)
    (fun s u => by simp [hM.add_two_pi, WindingFrame.coreDegree]) hR
  exact ⟨Hb, M, R, Hw, hM, hR, hHw⟩

/-- The diagram of the knot has a generator. -/
theorem nonempty_generator (A : AnalyticData G.knotPair) {H₁ H₂ : Set S3} {ι : G.S → S3}
    (hc : IsComplexHeegaardDiagram (Manifold.sphereOrientation 3) (G.t + 1) 1 H₁ H₂
      (fun i : Fin (G.t + 1 + 1 - 1) => ι ∘ G.F.lower i)
      (fun i : Fin (G.t + 1 + 1 - 1) => ι ∘ G.F.core i) (fun _ => ι G.F.wPoint) ι) :
    Nonempty ↥(torus (range ∘ G.F.lower) ∩ torus (range ∘ G.F.core)) := by
  obtain ⟨a, b, u, lab, -, -, -, -, -, hodd⟩ :=
    _root_.FloerAnalysis.CrossingRing.exists_label_of_isRationalHomologySphere
      (isRationalHomologySphere_of_homeomorph_sphere (Homeomorph.refl S3)) (G.knotDiagram A hc)
      G.t.succ_pos
  obtain ⟨x, -⟩ := Set.nonempty_of_ncard_ne_zero (hodd 0).pos.ne'
  exact ⟨x⟩

/-- **Both diagrams exist, with labels**: for data of the two pairs the knot has a second
basepoint, the surgery is admissible, and residues of `q` times the label name its structures. -/
theorem exists_diagrams [CompactSpace Y] (hz : T.IsZeroFramed) (hn : n ≠ 0)
    (hY : IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => n)
      (fun _ => (q : ℤ)) o) (A₁ : AnalyticData G.knotPair) (A : AnalyticData G.surgeryPair)
    {Hb : Fin (G.t + 1) → ℝ → ℝ} {M : Fin (G.t + 1) → ℝ × ℝ → ℝ} {R : ℝ × ℝ → ℝ} {Hw : ℝ → ℝ}
    (hM : G.F.IsBandLifts Hb M)
    (hHw : IsFractionalLift G.F G.a₀ G.δ₀ q n G.ε G.b
      (fun j θ => G.b + turnLevel q n G.ε j θ) G.γ (M G.F.μ) R Hw) :
    ∃ (H₁ H₂ : Set S3) (ι : G.S → S3)
      (hc₁ : IsComplexHeegaardDiagram (Manifold.sphereOrientation 3) (G.t + 1) 1 H₁ H₂
        (fun i : Fin (G.t + 1 + 1 - 1) => ι ∘ G.F.lower i)
        (fun i : Fin (G.t + 1 + 1 - 1) => ι ∘ G.F.core i) (fun _ => ι G.F.wPoint) ι)
      (U₁ U₂ : Set Y) (j : G.S → Y)
      (hc : IsComplexHeegaardDiagram o (G.t + 1) 1 U₁ U₂
        (fun i : Fin (G.t + 1 + 1 - 1) => j ∘ G.F.lower i)
        (fun i : Fin (G.t + 1 + 1 - 1) => j ∘ shiftedFamily G.F G.φ G.γ i) (fun _ => j G.p) j),
      IsSecondBasepoint K (G.knotDiagram A₁ hc₁) G.F.zPoint ∧
      (G.surgeryDiagram A hc).IsAdmissible ∧
      ∃ r : ZMod n.natAbs → SmoothEulerStructure (𝓡 3) Y, Bijective r ∧
        ∀ i, (G.surgeryDiagram A hc).spinGenerators (r i) =
          {x | (q : ZMod n.natAbs) * surgeryLabel n.natAbs (shiftedFamily G.F G.φ G.γ)
            (update (fun k s => M k (s, shiftHeight G.φ s)) G.F.μ Hw) x.1 = i} := by
  have : SimplyConnectedSpace S3 :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have ho : T.PreservesOrientation (Manifold.sphereOrientation 3) := hY.2.1
  obtain ⟨H₁, H₂, ι, hc₁, hK⟩ := exists_knotDiagram_of_isKnotDiagramOf
    (G.frame.isKnotDiagramOf_tripleW G.isCollar ho G.isTunnel G.isHandlebody G.oS_eq G.preserves
      0 0) G.sphere_knot A₁
  obtain ⟨U₁, U₂, j, hc, hadm⟩ := G.first.exists_surgeryDiagram G.isCollar G.isTunnel
    G.isHandlebody G.oS_eq G.preserves (G.first.base_notMem G.picture G.gap) hz hn hY
    G.sphere_surgery A
  obtain ⟨r, hr, hlab⟩ := G.first.exists_bijective_spinClass hz hn hY hM hHw
    (G.nonempty_generator A₁ hc₁) hc G.sphere_surgery A.exists_isNearlySymmetric
    A.meetsEveryRegion (A.w_mem (0 : Fin 1)) A.disjoint_closure
  exact ⟨H₁, H₂, ι, hc₁, U₁, U₂, j, hc, hK, hadm, r, hr, fun i => Set.ext fun x => hlab x i⟩

end SurgeryGeometry

/-- The coefficient ring of the knot complexes. -/
@[reducible] private def FU : Type := MvPolynomial (Fin 1) (ZMod 2)

/-- *Comparisons of the classes*: on every geometry a bijection `u` from the indices onto the
residues makes the class of `u i` compare with cones with the labels `s i` at arbitrarily large
levels.  Each level may have data and a regular path of the surgery of its own and a knot complex
of its own, only held to any property that is generic for all data of the knot. -/
def HasClassComparisons {K : Knot.Link (𝓡 3) S3 1} (T : Knot.Tube K) (q : ℕ) (n : ℤ)
    (s : ℕ → ℤ → ℤ) {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace E3 Y]
    [IsManifold (𝓡 3) ∞ Y] (o : Manifold.Orientation (𝓡 3) Y) : Prop :=
  ∀ (G : SurgeryGeometry T q n) (Hb : Fin (G.t + 1) → ℝ → ℝ) (M : Fin (G.t + 1) → ℝ × ℝ → ℝ)
    (R : ℝ × ℝ → ℝ) (Hw : ℝ → ℝ), G.F.IsBandLifts Hb M →
    IsGapLift T (level G.collar ∘ G.Φ) G.F G.a₀ G.δ₀ G.σ G.η (M G.F.μ) R →
    IsFractionalLift G.F G.a₀ G.δ₀ q n G.ε G.b (fun j θ => G.b + turnLevel q n G.ε j θ) G.γ
      (M G.F.μ) R Hw →
    ∃ u : Fin n.natAbs → ZMod n.natAbs, Bijective u ∧
      ∀ (A₁ : AnalyticData G.knotPair) (A : AnalyticData G.surgeryPair) (H₁ H₂ : Set S3)
        (ι : G.S → S3)
        (hc₁ : IsComplexHeegaardDiagram (Manifold.sphereOrientation 3) (G.t + 1) 1 H₁ H₂
          (fun i : Fin (G.t + 1 + 1 - 1) => ι ∘ G.F.lower i)
          (fun i : Fin (G.t + 1 + 1 - 1) => ι ∘ G.F.core i) (fun _ => ι G.F.wPoint) ι)
        (U₁ U₂ : Set Y) (j : G.S → Y)
        (hc : IsComplexHeegaardDiagram o (G.t + 1) 1 U₁ U₂
          (fun i : Fin (G.t + 1 + 1 - 1) => j ∘ G.F.lower i)
          (fun i : Fin (G.t + 1 + 1 - 1) => j ∘ shiftedFamily G.F G.φ G.γ i) (fun _ => j G.p) j),
        IsSecondBasepoint K (G.knotDiagram A₁ hc₁) G.F.zPoint →
        (G.surgeryDiagram A hc).IsAdmissible →
        ∀ P : KnotComplex (G.knotDiagram A₁ hc₁).Generator → Prop,
          (∀ A₂ : AnalyticData G.knotPair,
            SurgeryFormula.HoldsForKnotComplex K (G.knotDiagram A₂ hc₁) G.F.zPoint P) →
          ∀ i : Fin n.natAbs,
            let D := G.surgeryDiagram A hc
            let S : Set D.Generator := {x | (q : ZMod n.natAbs) * surgeryLabel n.natAbs
              (shiftedFamily G.F G.φ G.γ) (update (fun k s => M k (s, shiftHeight G.φ s)) G.F.μ Hw)
              x.1 = u i}
            ∃ M₁ : {M : D.Generator → ℤ // D.IsRelativeGrading S M}, ∀ N₁ : ℕ, ∃ N ≥ N₁,
              ∃ (C : KnotComplex (G.knotDiagram A₁ hc₁).Generator) (hC : HasFlipEquivalence C),
                P C ∧ ∃ (A' : AnalyticData G.surgeryPair) (J' : D.StructurePath),
                  FlavourLevels.IsPlusRegular A' J' ∧
                  Nonempty (SurgeryComparisonData hC (fun k => s i (n.sign * k)) n.sign
                    (fun k => coneShift (s i) 1 (n.sign * k))
                    (fun x y : S => levelCount SymmetricProductSpace.mk (range ∘ D.lower)
                      (range ∘ D.upper) D.basepoint J' (x.1 : D.SymProduct) (y.1 : D.SymProduct))
                    (fun x : S => M₁.1 x) N)

variable {K : Knot.Link (𝓡 3) S3 1} {T : Knot.Tube K} {Y : Type} [TopologicalSpace Y]
  [T2Space Y] [CompactSpace Y] [ChartedSpace E3 Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y}

/-- The labels of the classes read in the direction of the sign of the coefficient are unbounded
on both sides. -/
theorem tendsto_signedLabel (i : ℤ) {p q : ℤ} (hp : p ≠ 0) (hq : 0 < q) :
    (∀ r, ∃ N, ∀ k ≥ N, r ≤ (i + p * (p.sign * k)) / q) ∧
      ∀ r, ∃ M, ∀ k ≤ M, (i + p * (p.sign * k)) / q ≤ r := by
  simpa only [← mul_assoc, mul_comm p p.sign, Int.sign_mul_self_eq_abs] using
    tendsto_rationalLabel i (abs_pos.2 hp) hq

/-- **One pair of diagrams with the pieces of all classes.** -/
theorem exists_diagrams_of_levels (hz : T.IsZeroFramed) {q : ℕ} (hq : 0 < q) {n : ℤ}
    (hn : n ≠ 0) (hqn : IsCoprime (q : ℤ) n)
    (hinv : ∃ (k : ℕ) (M₀ : Fin k → ℤ) (A₀ : Fin k → Fin 1 → ℚ)
      (δ₀ : (Fin k →₀ FU) →ₗ[FU] (Fin k →₀ FU)),
      ∀ (D : AnalyticDiagram (Manifold.sphereOrientation 3)) (z : D.Surface), 0 < D.genus →
        IsSecondBasepoint K D z → SurgeryFormula.HoldsForKnotComplex K D z fun C =>
          FilteredHomotopyEquivalent (fun i : Fin 1 => Pi.single i (1 : ℚ))
              (maslovPiece C.maslov) (alexanderLevel id fun x _ => (C.alexander x : ℚ))
              C.differential (maslovPiece M₀) (alexanderLevel id A₀) δ₀ ∧
            HasSphereColumn C ∧ HasSphereRow C)
    (hY : IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => n)
      (fun _ => (q : ℤ)) o) {s : ℕ → ℤ → ℤ}
    (hs : ∀ i, (∀ r, ∃ N, ∀ k ≥ N, r ≤ s i (n.sign * k)) ∧
      ∀ r, ∃ M, ∀ k ≤ M, s i (n.sign * k) ≤ r)
    (hlev : HasClassComparisons T q n s o) :
    ∃ (D₁ : AnalyticDiagram (Manifold.sphereOrientation 3)) (z₁ : D₁.Surface)
      (D : AnalyticDiagram o) (t : Fin n.natAbs → SmoothEulerStructure (𝓡 3) Y),
      0 < D₁.genus ∧ IsSecondBasepoint K D₁ z₁ ∧ D.IsAdmissible ∧ Bijective t ∧
      ∀ P, SurgeryFormula.HoldsForKnotComplex K D₁ z₁ P →
        D.HoldsForGenericPath fun J => ∀ i : Fin n.natAbs,
          ∃ M : {M : D.Generator → ℤ // D.IsRelativeGrading (D.spinGenerators (t i)) M},
          ∃ (C₁ : KnotComplex D₁.Generator) (hC₁ : HasFlipEquivalence C₁), P C₁ ∧
            HasRelativelyGradedEquiv (R := ZMod 2) (coneHomologyDegree C₁ hC₁ (s i) 1)
              (D.homologyDegree J .plus (D.spinGenerators (t i)) M) := by
  obtain ⟨k, M₀, A₀, δ₀, hall⟩ := hinv
  obtain ⟨G⟩ := exists_surgeryGeometry T hz hY.2.1 hq hqn
  obtain ⟨Hb, M, R, Hw, hM, hR, hHw⟩ := G.exists_lifts
  obtain ⟨u, hu, hG⟩ := hlev G Hb M R Hw hM hR hHw
  obtain ⟨A₁⟩ := Diag.nonempty_analyticData G.knotPair
  obtain ⟨A⟩ := Diag.nonempty_analyticData G.surgeryPair
  obtain ⟨H₁, H₂, ι, hc₁, U₁, U₂, j, hc, hK, hadm, r, hr, hclass⟩ :=
    G.exists_diagrams hz hn hY A₁ A hM hHw
  have : Finite (G.surgeryDiagram A hc).Generator := AnalyticBridge.finite_generator _
  have : SimplyConnectedSpace S3 :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  refine ⟨_, _, G.surgeryDiagram A hc, r ∘ u, G.t.succ_pos, hK, hadm, hr.comp hu,
    fun P hP => ?_⟩
  obtain ⟨J₁, ⟨⟨C₁, hC₁⟩, hP₁⟩, -, h₁⟩ := AnalyticBridge.exists_of_holdsForGenericPath
    (FlavourLevels.holdsForGenericPath_and _ hP (hall _ _ G.t.succ_pos hK))
  obtain ⟨hf₁, hcol₁, hrow₁⟩ := h₁ C₁ hC₁
  have hd : 0 < (G.surgeryDiagram A hc).genus + 1 - 1 := Nat.succ_pos G.t
  refine holdsForGenericPath_mono
    (AnalyticBridge.holdsForGenericPath_isRegular (G.surgeryDiagram A hc) hd) fun J hJ i => ?_
  obtain ⟨M₁, hcmp⟩ := hG A₁ A _ _ _ hc₁ _ _ _ hc hK hadm (fun C =>
    FilteredHomotopyEquivalent (fun i : Fin 1 => Pi.single i (1 : ℚ)) (maslovPiece C.maslov)
        (alexanderLevel id fun x _ => (C.alexander x : ℚ)) C.differential (maslovPiece M₀)
        (alexanderLevel id A₀) δ₀ ∧
      HasSphereColumn C ∧ HasSphereRow C)
    (fun A₂ => hall (G.knotDiagram A₂ hc₁) G.F.zPoint G.t.succ_pos hK) i
  obtain ⟨M', hM'⟩ := exists_piece_of_levels hadm (hclass (u i)).symm
    (RationalGrading.gradingIndeterminacy_eq_zero (hY.isRationalHomologySphere hz hn) _
      G.t.succ_pos _)
    (A := AnalyticBridge.data (G.surgeryDiagram A hc) hd) hJ (hasFlipEquivalence hcol₁ hrow₁)
    (σ := n.sign) (by
      rcases lt_or_gt_of_ne hn with h | h
      exacts [Or.inr (Int.sign_eq_neg_one_of_neg h), Or.inl (Int.sign_eq_one_of_pos h)])
    (hs i) ⟨M₁, fun N₁ => by
      obtain ⟨N, hN, C, hC, ⟨hf, -, -⟩, A', J', hreg, hE⟩ := hcmp N₁
      exact ⟨N, hN, C, hC, nonempty_knotEquivalence hf hf₁, A', J', hreg, hE⟩⟩
  exact ⟨M', C₁, _, hP₁ C₁ hC₁, hM'⟩

variable
  (hinv : ∃ (k : ℕ) (M₀ : Fin k → ℤ) (A₀ : Fin k → Fin 1 → ℚ)
    (δ₀ : (Fin k →₀ FU) →ₗ[FU] (Fin k →₀ FU)),
    ∀ K' : Knot.Link (𝓡 3) S3 1, K.IsotopicB K' →
    ∀ (D : AnalyticDiagram (Manifold.sphereOrientation 3)) (z : D.Surface),
      0 < D.genus → IsSecondBasepoint K' D z →
      SurgeryFormula.HoldsForKnotComplex K' D z fun C =>
        FilteredHomotopyEquivalent (fun i : Fin 1 => Pi.single i (1 : ℚ))
            (maslovPiece C.maslov) (alexanderLevel id fun x _ => (C.alexander x : ℚ))
            C.differential (maslovPiece M₀) (alexanderLevel id A₀) δ₀ ∧
          GridConcordance.IsHatKnotComplex K' (knotColumn C) ∧ HasSphereColumn C ∧ HasSphereRow C)

include hinv in
/-- The invariant read on the knot itself. -/
theorem exists_invariant_self :
    ∃ (k : ℕ) (M₀ : Fin k → ℤ) (A₀ : Fin k → Fin 1 → ℚ)
      (δ₀ : (Fin k →₀ FU) →ₗ[FU] (Fin k →₀ FU)),
      ∀ (D : AnalyticDiagram (Manifold.sphereOrientation 3)) (z : D.Surface), 0 < D.genus →
        IsSecondBasepoint K D z → SurgeryFormula.HoldsForKnotComplex K D z fun C =>
          FilteredHomotopyEquivalent (fun i : Fin 1 => Pi.single i (1 : ℚ))
              (maslovPiece C.maslov) (alexanderLevel id fun x _ => (C.alexander x : ℚ))
              C.differential (maslovPiece M₀) (alexanderLevel id A₀) δ₀ ∧
            HasSphereColumn C ∧ HasSphereRow C := by
  obtain ⟨k, M₀, A₀, δ₀, h⟩ := hinv
  exact ⟨k, M₀, A₀, δ₀, fun D z hg hK =>
    holdsForGenericPath_mono (h K (Knot.Link.IsotopicB.refl K) D z hg hK)
      fun J hJ => ⟨hJ.1, fun C hC => ⟨(hJ.2 C hC).1, (hJ.2 C hC).2.2⟩⟩⟩

include hinv

/-- **The rational formula from the comparisons of the classes.** -/
theorem rationalSurgery_of_levels (hz : T.IsZeroFramed) {p q : ℤ} (hp : p ≠ 0) (hq : 1 ≤ q)
    (hpq : Int.gcd p q = 1)
    (hY : IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => p) (fun _ => q) o)
    (hlev : HasClassComparisons T q.toNat p (fun i k => ((i : ℤ) + p * k) / q) o) :
    (∃ (D₀ : AnalyticDiagram (Manifold.sphereOrientation 3)) (z₀ : D₀.Surface),
      0 < D₀.genus ∧ IsSecondBasepoint K D₀ z₀) ∧
    ∃ t : Fin p.natAbs → SmoothEulerStructure (𝓡 3) Y, Bijective t ∧
      ∀ (D₀ : AnalyticDiagram (Manifold.sphereOrientation 3)) (z₀ : D₀.Surface), 0 < D₀.genus →
        IsSecondBasepoint K D₀ z₀ → SurgeryFormula.HoldsForKnotComplex K D₀ z₀ fun C =>
          ∃ hC : HasFlipEquivalence C,
            IsTotalPlusHomology o (ModuleCat.of (ZMod 2)[X]
              (⨁ i : Fin p.natAbs, coneHomology C hC (fun k => ((i : ℤ) + p * k) / q) 1)) ∧
            ∀ i : Fin p.natAbs, IsSpinPlusHomology o (t i)
              (coneHomologyDegree C hC (fun k => ((i : ℤ) + p * k) / q) 1) := by
  have hcast : (q.toNat : ℤ) = q := Int.toNat_of_nonneg (by omega)
  obtain ⟨D₁, z₁, D, t, hg, hK, hD, ht, h⟩ := exists_diagrams_of_levels hz (by omega) hp
    (by rw [hcast]; exact (Int.isCoprime_iff_gcd_eq_one.2 hpq).symm) (exists_invariant_self hinv)
    (by rw [hcast]; exact hY) (fun i => tendsto_signedLabel (i : ℤ) hp (by omega)) hlev
  exact rationalSurgery_of_comparisons (exists_invariant_self hinv) p q hg hK D hD t ht h

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
