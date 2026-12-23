import Canon.Lemmas.FloerAnalysis.Diag.Proofs.GenericStructureExists
import Canon.Lemmas.FloerAnalysis.SURG.Plus.AuxSmall
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.TriangleLower
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Frame.Proofs.Tunnel.OneTunnel
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.SURG.Proofs.FrameBands
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.SURG.Proofs.TriangleFrameExists

/-!
# Frames with at least one tunnel

A framed knot has a frame of the surgery triangle in its coordinates on the surface of a tube
with a positive number of tunnels, generic for the auxiliary family.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.exists_tunnelFrame_pos`: thin tunnels off a
  band and a parallel.
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.exists_triangleFrame_pos`: the frame. -/

open scoped Manifold ContDiff Topology Real

open Set Filter Function Metric Manifold3 Manifold3.TunnelFilling FloerAnalysis
  FloerAnalysis.Surgery FurtherProofs.DInvariant.FloerAnalysis.Surgery FloerAnalysis.Diag

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

open FurtherProofs.DInvariant

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
  [ChartedSpace E3 Y] [IsManifold (𝓡 3) ∞ Y] {oY : Manifold.Orientation (𝓡 3) Y}
  {K : Knot.Link (𝓡 3) Y 1} {T : Knot.Tube K}

/-- A positive number of tunnels with a handlebody as exterior can be made so thin that their
closed feet miss a band about a meridian and a parallel. -/
theorem exists_tunnelFrame_pos (oY : Manifold.Orientation (𝓡 3) Y) (T : Knot.Tube K) :
    ∃ (t : ℕ) (φ : Fin t → E3 → Y) (a₀ δ θ₀ : ℝ), 0 < t ∧ 0 < δ ∧
      IsTunnelCharts T.closedTube φ ∧ IsSmoothHandlebody (t + 1) (tunnelExterior T φ) ∧
      (∀ a θ : ℝ, |a - a₀| ≤ 2 * δ →
        T 0 (a, (Circle.exp θ : ℂ)) ∉ ⋃ i, φ i '' closedFeet) ∧
      ∀ a : ℝ, T 0 (a, (Circle.exp θ₀ : ℂ)) ∉ ⋃ i, φ i '' closedFeet := by
  obtain ⟨t, φ, ht, hφ, hH⟩ := exists_tunnelCharts_pos oY T
  set y := fun p : Fin t × Bool => φ p.1 (WithLp.toLp 2 ![0, 0, endHeight p.2]) with hy
  obtain ⟨a₀, θ₀, hoff⟩ := exists_offset T y fun p => by
    show _ ∈ φ p.1 ⁻¹' T.boundaryTorus 0
    rw [preimage_boundaryTorus hφ]
    simp [abs_endHeight]
  have hc : Continuous fun p : ℝ × Circle => T 0 (p.1, (p.2 : ℂ)) :=
    (T.contMDiff 0).continuous.comp (by fun_prop)
  have hev : ∀ᶠ a in 𝓝 a₀, ∀ u ∈ (univ : Set Circle), ∀ p, T 0 (a, (u : ℂ)) ≠ y p :=
    isCompact_univ.eventually_forall_of_forall_eventually fun u _ => eventually_all.2 fun p =>
      (hc.tendsto (a₀, u)).eventually_ne ((hoff p).1 u)
  obtain ⟨r, hr, hball⟩ := nhds_basis_closedBall.eventually_iff.1 hev
  set f : ℝ → Y := fun a => T 0 (a, (Circle.exp θ₀ : ℂ)) with hf
  set B := (fun p : ℝ × Circle => T 0 (p.1, (p.2 : ℂ))) '' (closedBall a₀ r ×ˢ univ) with hB
  have hL : IsClosed (range f) := by
    rw [← Periodic.image_Icc (fun a => T.periodic 0 a _) Real.two_pi_pos 0]
    exact (isCompact_Icc.image (hc.comp (continuous_id.prodMk continuous_const))).isClosed
  have hBc : IsClosed B :=
    (((isCompact_closedBall a₀ r).prod isCompact_univ).image hc).isClosed
  obtain ⟨ε, hε, hε1, hfeet⟩ := exists_thin_feet_subset hφ (hBc.union hL).isOpen_compl fun i b => by
    rintro (⟨⟨a, u⟩, ⟨ha, -⟩, he⟩ | ⟨a, ha⟩)
    · exact hball ha u (mem_univ _) (i, b) he
    · exact (hoff (i, b)).2 a ha
  refine ⟨t, fun i => φ i ∘ thin ε, a₀, r / 2, θ₀, ht, half_pos hr,
    isTunnelCharts_comp_thin hφ hε.ne', isSmoothHandlebody_thin hφ hε hε1 hH,
    fun a θ ha h => ?_, fun a h => ?_⟩ <;> obtain ⟨i, hi⟩ := mem_iUnion.1 h
  · exact hfeet i hi (Or.inl ⟨(a, Circle.exp θ),
      ⟨by rw [mem_closedBall, Real.dist_eq]; linarith, mem_univ _⟩, rfl⟩)
  · exact hfeet i hi (Or.inr (mem_range_self a))

/-- **A frame of the surgery triangle with a tunnel**: in the coordinates of a framed knot, with
lower circles that bound discs of the exterior and generic for the auxiliary family, on the
surface of a tube with at least one tunnel. -/
theorem exists_triangleFrame_pos (hT : T.PreservesOrientation oY) :
    ∃ (n : ℕ) (φ : Fin n → E3 → Y) (X : Type) (_ : TopologicalSpace X) (_ : T2Space X)
      (_ : CompactSpace X) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) X)
      (_ : IsManifold (𝓡 2) ∞ X) (oX : Manifold.Orientation (𝓡 2) X) (C : X × ℝ → Y) (S : Type)
      (_ : TopologicalSpace S) (_ : ChartedSpace ℂ S) (_ : RiemannSurface S) (_ : Nonempty S)
      (_ : CompactSpace S) (_ : ConnectedSpace S) (oS : Manifold.Orientation 𝓘(ℝ, ℂ) S)
      (Φ : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ X) (a₀ θ₀ R : ℝ) (F : TriangleFrame S n),
      0 < n ∧ IsTunnelCharts T.closedTube φ ∧
      IsSmoothHandlebody (n + 1) (tunnelExterior T φ) ∧ SurfaceCollar oY T φ oX C ∧
      (∀ x, oS.toFun x =
        (Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)).orientation) ∧
      oS.Preserves oX Φ ∧ IsTriangleCoordinates T φ (level C ∘ Φ) a₀ θ₀ R F.band F.torus ∧
      F.radius ≤ R ∧ (∀ k, Bridge.BoundsSingularDisc (tunnelExterior T φ)
        ((level C ∘ Φ) '' range (F.lower k))) ∧ F.IsAuxGeneric := by
  obtain ⟨n, φ, a₀, δ, θ₀, hn, hδ, hφ, hH, hfeet, hlong⟩ := exists_tunnelFrame_pos oY T
  obtain ⟨X, _, _, _, _, _, _, oX, C, h⟩ := exists_surfaceCollar oY hφ hH
  obtain ⟨S, _, _, _, _, _, _, _, oS, Φ, hoS, -, hΦ, -⟩ :=
    Diag.exists_generic_complexStructure (h.isOfType hT hφ hH) oX (finite_empty (α := X))
  obtain ⟨R, G, A, H⟩ := h.exists_triangleCoordinates hT hφ hoS hΦ hδ hfeet hlong
  obtain ⟨α, hα, hαd, hαc, hαD, hαb, hαP, hαt, -⟩ :=
    h.exists_lowerCircles_fingers hφ hH Φ isOpen_univ (mem_univ (A (3 * R / 4, 3 * R / 4)))
      (b := Sum.elim (fun i => graphCircle (G i) 0) fun o : Bool =>
        Manifold.circleDescent fun u =>
          A (0 + u • if o then meridianDirection else longitudeDirection))
      (by
        rintro (i | _ | _)
        · exact (H.isBand i).isSmoothEmbedding_graph contDiff_const (fun _ => rfl) fun _ => by simp
        exacts [(H.isSmoothEmbedding_axis (Or.inr rfl)).2,
          (H.isSmoothEmbedding_axis (Or.inl rfl)).2])
      (P := insert (A (0, 0)) (phasePoints G ∪ TriangleFrame.auxPlaces G A))
      (((finite_range _).union ((finite_range _).insert _)).insert _)
  obtain ⟨F, hlow, hband, htor, -, hFr⟩ := H.exists_frame h hφ hα hαd hαc.isPreconnected
    (fun k i => hαt k (Sum.inl i))
    (fun w hw k => by
      rcases hw with rfl | rfl
      exacts [hαt k (Sum.inr true), hαt k (Sum.inr false)])
    (fun k => (hαP k).mono_right (subset_union_left.trans (subset_insert _ _))) hαb
    (fun k hk => disjoint_left.1 (hαP k) hk (mem_insert _ _))
  subst hlow hband htor
  exact ⟨n, φ, X, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    oX, C, S, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, oS, Φ, a₀, θ₀, R, F, hn, hφ, hH, h, hoS, hΦ, H, hFr, hαD,
    F.isAuxGeneric_of_disjoint fun k =>
      (hαP k).mono_right (subset_union_right.trans (subset_insert _ _))⟩

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

end
