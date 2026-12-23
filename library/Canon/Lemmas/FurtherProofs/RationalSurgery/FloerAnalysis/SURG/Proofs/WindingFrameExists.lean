/-
Frames for the winding diagrams of the large surgeries exist.
-/
import Canon.Lemmas.FloerAnalysis.Diag.Proofs.GenericStructureExists
import Canon.Lemmas.FloerAnalysis.Diag.SphereThroughGenerator
import Canon.Lemmas.FloerAnalysis.INV.MovedDiagram
import Canon.Lemmas.FloerAnalysis.SURG.PositiveJacobian
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.FrameTransport
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.FramingShift
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.Proofs.TunnelFrame
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.Proofs.WindingKnot
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.Proofs.WindingSurgery

/-!
# Existence of winding frames

A knot in the three-sphere with a zero-framed tube that preserves orientation has a frame for
winding diagrams: its cores present the knot, for all numbers of turns its winding family
presents the surgery with coefficient one more than the turns, and it has far data beside the
meridian that its thin bands do not meet.  No non-constant holomorphic sphere passes through a
generator of the knot's diagram: the frame is carried to a complex structure that is generic for
its finitely many crossings.

## Main results

* `FloerAnalysis.Surgery.IsTubeFrame.exists_transport_generic`: the frame on a generic surface.
* `FloerAnalysis.Surgery.exists_windingFrame`: the frame.
* `FloerAnalysis.Surgery.exists_windingFrame_surgeries`: for every knot such a frame with the
  surgeries presented by both triples.
-/

open scoped Manifold ContDiff Topology Real
open Set Function Metric Manifold3 Manifold3.TunnelFilling FloerAnalysis.Diag

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Surgery

open _root_.FloerAnalysis _root_.FloerAnalysis.Surgery
open FurtherProofs.RationalSurgery

/-- A tube frame read on another Riemann surface of the same smooth surface. -/
theorem IsTubeFrame.transport {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y]
    {K : Knot.Link (𝓡 3) Y 1} {T : Knot.Tube K} {t : ℕ} {φ : Fin t → E3 → Y}
    {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    {S' : Type*} [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] {ι : S → Y}
    {ι' : S' → Y} {F : WindingFrame S (t + 1)} {a₀ δ₀ : ℝ} {σ : ℝ × ℝ → ℝ}
    (W : IsTubeFrame T φ ι F a₀ δ₀ σ) (e : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S')
    (hpos : ∀ x, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e x : ℂ →L[ℝ] ℂ).det) (he : ι' ∘ e = ι) :
    IsTubeFrame T φ ι' (F.transport e hpos) a₀ δ₀ σ := by
  have hc : ∀ c : Circle → S, ι' '' range (⇑e ∘ c) = ι '' range c := fun c => by
    rw [range_comp, ← image_comp, he]
  refine ⟨W.index_eq, W.pos, W.le_one, W.band_notMem_feet, W.parallel_notMem_feet,
    W.contDiff_angle, W.angle_add_two_pi, W.angle_zero, fun p hp => ?_, ?_, fun j => ?_,
    fun i => ?_⟩
  · exact (congrFun he _).trans (W.level_band p hp)
  · exact (congrArg range (funext fun u => congrFun he (F.long u))).trans W.level_long
  · exact (hc (graphCircle (F.band j) 0)).trans (W.level_core j)
  · exact (hc (F.lower i)).symm ▸ W.lower_disc i

/-- **A tube frame on a generic surface.**  A tube frame with far data is carried to a complex
structure for which no holomorphic sphere passes through a generator of the cores. -/
theorem IsTubeFrame.exists_transport_generic {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    [ChartedSpace E3 Y] [IsManifold (𝓡 3) ∞ Y]
    {K : Knot.Link (𝓡 3) Y 1} {T : Knot.Tube K} {t : ℕ} {φ : Fin t → E3 → Y}
    {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X]
    {oX : Manifold.Orientation (𝓡 2) X} {C : X × ℝ → Y}
    {S₀ : Type} [TopologicalSpace S₀] [ChartedSpace ℂ S₀] [RiemannSurface S₀] [Nonempty S₀]
    {Φ₀ : S₀ ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ X} {oS₀ : Manifold.Orientation 𝓘(ℝ, ℂ) S₀}
    {F : WindingFrame S₀ (t + 1)} {a₀ δ₀ : ℝ} {σ : ℝ × ℝ → ℝ}
    (W : IsTubeFrame T φ (level C ∘ Φ₀) F a₀ δ₀ σ) (hX : _root_.Surface.IsOfType X (t + 1) 0 0)
    (hoS₀ : ∀ x, oS₀.toFun x =
      (Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)).orientation)
    (hΦ₀ : oS₀.Preserves oX Φ₀)
    (hfar : ∃ (Q K' : Set S₀) (circ : S₀ → Fin (t + 1)) (lo hi : S₀ → ℝ)
        (ch : S₀ → OpenPartialHomeomorph (univ : Set S₀) ℂ) (q : S₀ → ZMod 4 → S₀),
      HS.IsFarData F.lower F.core Q K' circ lo hi ch q ∧
      F.band F.μ (F.s₀, -(3 / 4)) ∈ Q ∧ F.band F.μ (F.s₀, 3 / 4) ∈ Q ∧
      ∀ j (p : ℝ × ℝ), |p.2| ≤ 1 / 2 → F.band j p ∉ K') :
    ∃ (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace ℂ S) (_ : RiemannSurface S)
      (_ : Nonempty S) (oS : Manifold.Orientation 𝓘(ℝ, ℂ) S)
      (Φ : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ X) (e : S₀ ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S)
      (hpos : ∀ x, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e x : ℂ →L[ℝ] ℂ).det),
      (∀ x, oS.toFun x =
        (Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)).orientation) ∧
      oS.Preserves oX Φ ∧
      IsTubeFrame T φ (level C ∘ Φ) (F.transport e hpos) a₀ δ₀ σ ∧
      (∀ u v : ℂ → SymmetricProductSpace S (t + 1),
        MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (t + 1) → ℂ) u →
        MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (t + 1) → ℂ) v → (∀ z : ℂ, z ≠ 0 → u z = v z⁻¹) →
        u 0 ∈ HeegaardFloer.torus (range ∘ (F.transport e hpos).lower) ∩
          HeegaardFloer.torus (range ∘ (F.transport e hpos).core) → ∀ z, u z = u 0) ∧
      ∃ (Q K' : Set S) (circ : S → Fin (t + 1)) (lo hi : S → ℝ)
        (ch : S → OpenPartialHomeomorph (univ : Set S) ℂ) (q : S → ZMod 4 → S),
        HS.IsFarData (F.transport e hpos).lower (F.transport e hpos).core Q K' circ lo hi ch q ∧
        (F.transport e hpos).band (F.transport e hpos).μ
          ((F.transport e hpos).s₀, -(3 / 4)) ∈ Q ∧
        (F.transport e hpos).band (F.transport e hpos).μ ((F.transport e hpos).s₀, 3 / 4) ∈ Q ∧
        ∀ j (p : ℝ × ℝ), |p.2| ≤ 1 / 2 → (F.transport e hpos).band j p ∉ K' := by
  obtain ⟨Q, K', circ, lo, hi, ch, q, hfar, hQ₁, hQ₂, hK'⟩ := hfar
  have : T2Space S₀ := Φ₀.symm.toHomeomorph.t2Space
  have : CompactSpace S₀ := Φ₀.symm.toHomeomorph.compactSpace
  -- a complex structure that is generic for the crossings
  obtain ⟨S, tS, cS, rS, _, nS, _, _, oS, Φ, hoS, -, hΦ, hgen⟩ :=
    Diag.exists_generic_complexStructure hX oX
      (P := Φ₀ '' ⋃ i, ⋃ j, range (F.lower i) ∩ range (F.core j))
      ((finite_iUnion fun i => finite_iUnion fun j =>
        (finite_curves_inter F.isCurveFamily_lower F.isCurveFamily_core
          F.crosses_lower_core).subset (inter_subset_inter
            (subset_iUnion (fun i => range (F.lower i)) i)
            (subset_iUnion (fun j => range (F.core j)) j))).image _)
  set e : S₀ ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S := Φ₀.trans Φ.symm with he
  have hpos : ∀ x, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e x : ℂ →L[ℝ] ℂ).det := fun x =>
    det_mfderiv_pos_of_preserves hoS₀ hoS ((hΦ.diffeomorph_symm (Φ₀ x)).comp (hΦ₀ x)
      (Φ.symm.mdifferentiable (by simp) _) (Φ₀.mdifferentiable (by simp) _))
  have hι : (Diag.level C ∘ Φ) ∘ ⇑e = Diag.level C ∘ Φ₀ := funext fun x =>
    congrArg (Diag.level C) (Φ.apply_symm_apply (Φ₀ x))
  refine ⟨S, tS, cS, rS, nS, oS, Φ, e, hpos, hoS, hΦ, W.transport e hpos hι,
    Diag.forall_eq_apply_zero_of_mem_torus_inter (F.transport e hpos).lower_disjoint
      (Q := Φ ⁻¹' (Φ₀ '' ⋃ i, ⋃ j, range (F.lower i) ∩ range (F.core j))) (fun i j x hx => ?_)
      (fun p hp hpP => hgen p hp hpP),
    e '' Q, e '' K', circ ∘ e.symm, lo ∘ e.symm, hi ∘ e.symm,
    fun x => HS.mapChart e (ch (e.symm x)), fun x k => e (q (e.symm x) k),
    hfar.map_diffeomorph e F.lower_isSmoothEmbedding F.isCurveFamily_lower
      (fun j => (F.isSmoothEmbedding_core j).isEmbedding.continuous) hpos,
    mem_image_of_mem e hQ₁, mem_image_of_mem e hQ₂, fun j p hp hm => ?_⟩
  · obtain ⟨⟨s, rfl⟩, u, hu⟩ := hx
    refine ⟨F.lower i s, mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨j, mem_range_self s, u, e.injective hu⟩⟩,
      ?_⟩
    exact (Φ.apply_symm_apply _).symm
  · obtain ⟨x, hx, hxe⟩ := hm
    exact hK' j p hp (e.injective hxe ▸ hx)

/-- **Winding frames exist.** -/
theorem exists_windingFrame {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (T : Knot.Tube K) (ho : T.PreservesOrientation (Manifold.sphereOrientation 3))
    (hz : T.IsZeroFramed) :
    ∃ (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace ℂ S) (_ : RiemannSurface S)
      (_ : Nonempty S) (d : ℕ) (F : WindingFrame S d),
      (∀ a b, ((F.tripleW a b).pair 0 2 (by decide)).IsKnotDiagramOf
        (Manifold.sphereOrientation 3) (fun _ => F.zPoint) K) ∧
      (∀ u v : ℂ → SymmetricProductSpace S d, MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin d → ℂ) u →
        MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin d → ℂ) v → (∀ z : ℂ, z ≠ 0 → u z = v z⁻¹) →
        u 0 ∈ HeegaardFloer.torus (range ∘ F.lower) ∩ HeegaardFloer.torus (range ∘ F.core) →
          ∀ z, u z = u 0) ∧
      (∀ (a b : ℕ) (Y : Type) [TopologicalSpace Y] [T2Space Y]
        [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
        (o : Manifold.Orientation (𝓡 3) Y),
        IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => ((a + b + 1 : ℕ) : ℤ))
          (fun _ => 1) o →
        ((F.tripleZ a b).pair 0 1 (by decide)).IsDiagramOf o) ∧
      ∃ (Q K' : Set S) (circ : S → Fin d) (lo hi : S → ℝ)
        (ch : S → OpenPartialHomeomorph (univ : Set S) ℂ) (q : S → ZMod 4 → S),
        HS.IsFarData F.lower F.core Q K' circ lo hi ch q ∧
        F.band F.μ (F.s₀, -(3 / 4)) ∈ Q ∧ F.band F.μ (F.s₀, 3 / 4) ∈ Q ∧
        ∀ j (p : ℝ × ℝ), |p.2| ≤ 1 / 2 → F.band j p ∉ K' := by
  have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    Subtype.connectedSpace (isConnected_sphere (by simp [← Module.finrank_eq_rank]) _ zero_le_one)
  obtain ⟨t, φ, a₀, δ, θ₀, hδ, -, hφ, hH, hfeet, hlong⟩ :=
    exists_tunnelFrame (Manifold.sphereOrientation 3) T
  obtain ⟨X, _, _, _, _, _, _, oX, C, h⟩ :=
    exists_surfaceCollar (Manifold.sphereOrientation 3) hφ hH
  obtain ⟨S₀, _, _, _, _, _, _, _, oS₀, Φ₀, hoS₀, hS₀, hΦ₀, -⟩ :=
    Diag.exists_generic_complexStructure (h.isOfType ho hφ hH) oX (finite_empty (α := X))
  obtain ⟨F, δ₀, σ, W, hfar⟩ :=
    h.exists_tubeFrame ho hz hφ hH hoS₀ Φ₀ hΦ₀ hS₀
      (lt_min hδ one_pos) (min_le_right δ 1)
      (fun a θ ha => hfeet a θ (ha.trans (by linarith [min_le_left δ 1]))) hlong
  obtain ⟨S, _, _, _, _, oS, Φ, e, hpos, hoS, hΦ, W', hs, hfar'⟩ :=
    W.exists_transport_generic (h.isOfType ho hφ hH) hoS₀ hΦ₀ hfar
  refine ⟨S, ‹_›, ‹_›, ‹_›, ‹_›, t + 1, F.transport e hpos, ?_, ?_, ?_, ?_⟩
  · exact fun a b => W'.isKnotDiagramOf_tripleW h ho hφ hH hoS hΦ a b
  · exact hs
  · exact fun a b Y _ _ _ _ o hM => W'.isDiagramOf_tripleZ h hφ hH hoS hΦ a b hM
  · exact hfar'

/-- In the triple with `w` the lower circles and the winding family are a diagram of the manifold
that they present with `z`. -/
theorem WindingFrame.isDiagramOf_tripleW {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {d : ℕ} (F : WindingFrame S d) (a b : ℕ) {Y : Type}
    [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
    [IsManifold (𝓡 3) ∞ Y] {o : Manifold.Orientation (𝓡 3) Y}
    (h : ((F.tripleZ a b).pair 0 1 (by decide)).IsDiagramOf o) :
    ((F.tripleW a b).pair 0 1 (by decide)).IsDiagramOf o :=
  INV.isDiagramOf_moveBasepoints h (w' := fun _ => F.wPoint)
    fun _ => F.mem_connectedComponentIn_zPoint a b

/-- **The frame of a knot with its surgeries.**  Every knot in the three-sphere has a zero-framed
tube and a frame for winding diagrams whose cores present the knot and whose winding families
present, with either basepoint, closed surgeries with all coefficients above the turns. -/
theorem exists_windingFrame_surgeries
    (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    ∃ T : Knot.Tube K, T.IsZeroFramed ∧
      T.PreservesOrientation (Manifold.sphereOrientation 3) ∧
      ∃ (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace ℂ S) (_ : RiemannSurface S)
        (_ : Nonempty S) (d : ℕ) (F : WindingFrame S d),
        (∀ a b, ((F.tripleW a b).pair 0 2 (by decide)).IsKnotDiagramOf
          (Manifold.sphereOrientation 3) (fun _ => F.zPoint) K) ∧
        (∀ u v : ℂ → SymmetricProductSpace S d, MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin d → ℂ) u →
          MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin d → ℂ) v → (∀ z : ℂ, z ≠ 0 → u z = v z⁻¹) →
          u 0 ∈ HeegaardFloer.torus (range ∘ F.lower) ∩ HeegaardFloer.torus (range ∘ F.core) →
            ∀ z, u z = u 0) ∧
        (∀ a b : ℕ, ∃ (N : Type) (_ : TopologicalSpace N) (_ : T2Space N) (_ : CompactSpace N)
          (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) N) (_ : IsManifold (𝓡 3) ∞ N)
          (o : Manifold.Orientation (𝓡 3) N),
          IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T
            (fun _ => ((a + b + 1 : ℕ) : ℤ)) (fun _ => 1) o ∧
          ((F.tripleW a b).pair 0 1 (by decide)).IsDiagramOf o ∧
          ((F.tripleZ a b).pair 0 1 (by decide)).IsDiagramOf o) ∧
        ∃ (Q K' : Set S) (circ : S → Fin d) (lo hi : S → ℝ)
          (ch : S → OpenPartialHomeomorph (univ : Set S) ℂ) (q : S → ZMod 4 → S),
          HS.IsFarData F.lower F.core Q K' circ lo hi ch q ∧
          F.band F.μ (F.s₀, -(3 / 4)) ∈ Q ∧ F.band F.μ (F.s₀, 3 / 4) ∈ Q ∧
          ∀ j (p : ℝ × ℝ), |p.2| ≤ 1 / 2 → F.band j p ∉ K' := by
  obtain ⟨T, hz, ho, -⟩ := Knot.Tube.exists_isZeroFramed_preservesOrientation_sphere K isOpen_univ
    (subset_univ _)
  obtain ⟨S, tS, cS, rS, nS, d, F, hK, hs, hY, hfar⟩ := exists_windingFrame T ho hz
  refine ⟨T, hz, ho, S, tS, cS, rS, nS, d, F, hK, hs, fun a b => ?_, hfar⟩
  obtain ⟨N, _, _, _, _, _, o, hN⟩ := exists_isOrientedDehnSurgery_int ho ((a + b + 1 : ℕ) : ℤ)
  exact ⟨N, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, o, hN, F.isDiagramOf_tripleW a b (hY a b N o hN),
    hY a b N o hN⟩

end FurtherProofs.RationalSurgery.FloerAnalysis.Surgery

end
