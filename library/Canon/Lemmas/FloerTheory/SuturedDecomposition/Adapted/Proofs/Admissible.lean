/-
A good decomposing surface has an adapted admissible balanced diagram.
-/
import Canon.Bridge.Proofs.Sutured.Nice.Swept.DiagramIsotopy
import Canon.Lemmas.FloerTheory.SuturedDecomposition.Adapted.Proofs.EdgeArcs
import Canon.Lemmas.FloerTheory.SuturedDecomposition.Adapted.Proofs.Existence
import Canon.Lemmas.FloerTheory.SuturedDecomposition.Adapted.Proofs.RelativeAdmissible
import Canon.Lemmas.FloerTheory.SuturedDecomposition.VelocityDifferential
import Canon.Lemmas.Sutured.AdmissibleIsotopy
import Canon.Lemmas.Sutured.Decomposition.MoveDecomposition

/-!
# Admissible adapted diagrams

The upper circles of an adapted diagram are isotoped off the first edges to admissible position,
transverse to the second edges.  The base points are the regions of the boundary outside a compact
set; as every component of the complement of the upper circles and the first edges reaches the
boundary, fingers get to them.  The field carries out the isotopy and the surface follows.

## Main results

* `FarFloer.Sutured.exists_reachingBase`: the base points.
* `FarFloer.Sutured.exists_isotoped_admissible`: the admissible diagram.
* `FarFloer.Sutured.exists_adapted_admissible`: a good surface has an adapted admissible diagram.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Filter Function Sutured
open Manifold3 (circleSet)

noncomputable section

namespace FarFloer.Sutured

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}

/-- **Base points near the boundary.**  Off a compact set there is a closed set whose points
reach the boundary off every closed set that misses it and which meets every component of the
complement of any set that reaches the boundary. -/
theorem exists_reachingBase (D : BalancedDiagram γ) {A₀ : Set D.Surface} (hA₀ : IsCompact A₀) :
    ∃ Z : Set D.Surface, IsClosed Z ∧ Disjoint Z A₀ ∧
      (∀ A : Set D.Surface, IsClosed A → Disjoint Z A → Z ⊆ D.reachingPoints A) ∧
      ∀ (A : Set D.Surface) (x : D.Surface),
        (closure (D.inclusion '' connectedComponentIn Aᶜ x) ∩ (𝓡∂ 3).boundary M).Nonempty →
        ∃ y ∈ Z, y ∈ connectedComponentIn Aᶜ x := by
  have : T2Space D.Surface := D.t2Space_surface
  have : LocallyCompactSpace D.Surface := ChartedSpace.locallyCompactSpace ℂ D.Surface
  have : LocallyConnectedSpace D.Surface := ChartedSpace.locallyConnectedSpace ℂ D.Surface
  obtain ⟨L₀, hL₀, hAL₀⟩ := exists_compact_superset hA₀
  refine ⟨closure (D.reachingPoints L₀), isClosed_closure, ?_, fun A hA hd z hz => ?_,
    fun A x ⟨q, hq, hqb⟩ => ?_⟩
  · exact (disjoint_compl_left.mono_left (closure_minimal
      (fun y hy h => hy.1 (interior_subset h)) isOpen_interior.isClosed_compl)).mono_right hAL₀
  · have hzA : z ∉ A := disjoint_left.1 hd hz
    obtain ⟨y, hyA, hy⟩ := mem_closure_iff.1 hz _ hA.isOpen_compl.connectedComponentIn
      (mem_connectedComponentIn hzA)
    have hsub : connectedComponentIn L₀ᶜ y ⊆ connectedComponentIn Aᶜ y := by
      refine isPreconnected_connectedComponentIn.subset_connectedComponentIn
        (mem_connectedComponentIn hy.1) fun u hu huA => disjoint_left.1 hd (subset_closure ?_) huA
      exact ⟨connectedComponentIn_subset _ _ hu, connectedComponentIn_eq hu ▸ hy.2⟩
    refine ⟨hzA, hy.2.mono (inter_subset_inter_left _ (closure_mono (image_mono ?_)))⟩
    rw [connectedComponentIn_eq hyA]
    exact hsub
  · have h0 : D.height q = 0 := closure_minimal (t := D.height ⁻¹' {0})
      (image_subset_iff.2 fun w _ => (D.range_inclusion.subset (mem_range_self w)).2)
      (isClosed_singleton.preimage D.isGradientLike.2.1.continuous) hq
    have hN : (D.inclusion '' L₀)ᶜ ∈ 𝓝 q :=
      (hL₀.image D.isEmbedding.continuous).isClosed.isOpen_compl.mem_nhds fun ⟨w, _, hw⟩ =>
        ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint q).1
          (hw ▸ (D.range_inclusion.subset (mem_range_self w)).1) hqb
    obtain ⟨U, hU, hUN, hUc⟩ := D.exists_nhds_isPreconnected_surface hqb h0 hN
    obtain ⟨_, hyU, y, hy, rfl⟩ := mem_closure_iff_nhds.1 hq U hU
    have hyL : y ∈ L₀ᶜ := fun h => hUN hyU (mem_image_of_mem _ h)
    have hsub : D.inclusion ⁻¹' U ⊆ connectedComponentIn L₀ᶜ y :=
      (D.isEmbedding.isInducing.isPreconnected_image.1
        ((image_preimage_eq_inter_range (f := D.inclusion)).symm ▸ hUc)).subset_connectedComponentIn
        hyU fun u hu h => hUN hu (mem_image_of_mem _ h)
    refine ⟨y, subset_closure ⟨hyL, q, mem_closure_iff_nhds.2 fun V hV => ?_, hqb⟩, hy⟩
    obtain ⟨_, ⟨hV', hU'⟩, u, -, rfl⟩ := mem_closure_iff_nhds.1 hq _ (inter_mem hV hU)
    exact ⟨_, hV', mem_image_of_mem _ (hsub hU')⟩

/-- **An isotoped admissible diagram.**  An adapted diagram whose circles cross the edges can be
changed to an admissible one, with the surface moved along an isotopy that preserves the parts of
the boundary. -/
theorem exists_isotoped_admissible {D : BalancedDiagram γ} {C : SurfaceCut D.Surface}
    {S : DecomposingSurface γ} (ha : D.IsAdaptedTo C S) (hcr : D.CrossesEdges C) :
    ∃ (m : Nice.FieldMove D) (G : ℝ → M ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ M)
      (h : IsDecomposingTube γ fun p => G 1 (S.tube p)),
      γ.IsPreservingIsotopy G ∧ m.diagram.IsAdaptedTo C (S.withTube _ h) ∧
        m.diagram.CrossesEdges C ∧ m.diagram.IsAdmissible := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ D.Surface :=
    HeegaardFloer.SmoothEmbedding.isManifold_real D.Surface
  have : T2Space D.Surface := D.t2Space_surface
  have : SecondCountableTopology D.Surface := D.secondCountableTopology_surface
  have : LocallyCompactSpace D.Surface := ChartedSpace.locallyCompactSpace ℂ D.Surface
  have : LocallyConnectedSpace D.Surface := ChartedSpace.locallyConnectedSpace ℂ D.Surface
  have hlow : IsCompact (circleSet D.lower) := isCompact_iUnion fun i =>
    isCompact_range (D.lower_isSmoothEmbedding i).isEmbedding.continuous
  have hup : IsCompact (circleSet D.upper) := isCompact_iUnion fun i =>
    isCompact_range (D.upper_isSmoothEmbedding i).isEmbedding.continuous
  obtain ⟨Z, hZ, hZA, hZr, hZm⟩ := exists_reachingBase D (hlow.union hup)
  obtain ⟨hZl, hZu⟩ := disjoint_union_right.1 hZA
  -- every component off the upper circles, the first edges and the base comes near the base
  have hcl : ∀ x ∉ circleSet D.upper ∪ (C.edgeA ∪ Z), ∃ y ∈ Z,
      y ∈ closure (connectedComponentIn (circleSet D.upper ∪ (C.edgeA ∪ Z))ᶜ x) := by
    intro x hx
    set F := (circleSet D.upper ∪ (C.edgeA ∪ Z))ᶜ
    have hF : IsOpen F := (hup.isClosed.union (C.isClosed_edgeA.union hZ)).isOpen_compl
    have hx' : x ∉ circleSet D.upper ∪ C.edgeA := fun h => hx (h.imp id Or.inl)
    obtain ⟨y, hyZ, hy⟩ := hZm _ x (closure_component_inter_boundary_nonempty ha hx')
    by_contra hcon
    push Not at hcon
    have hsub : connectedComponentIn (circleSet D.upper ∪ C.edgeA)ᶜ x ⊆
        connectedComponentIn F x := by
      refine isPreconnected_connectedComponentIn.subset_left_of_subset_union
        hF.connectedComponentIn isClosed_closure.isOpen_compl
        (disjoint_compl_right.mono_left subset_closure) (fun u hu => ?_)
        ⟨x, mem_connectedComponentIn hx', mem_connectedComponentIn hx⟩
      by_cases huK : u ∈ closure (connectedComponentIn F x)
      · refine Or.inl ?_
        have huF : u ∈ F := by
          rintro (h | h | h)
          exacts [connectedComponentIn_subset _ _ hu (Or.inl h),
            connectedComponentIn_subset _ _ hu (Or.inr h), hcon u h huK]
        obtain ⟨v, hvu, hvK⟩ := mem_closure_iff.1 huK _ (hF.connectedComponentIn (x := u))
          (mem_connectedComponentIn huF)
        rw [connectedComponentIn_eq hvK, ← connectedComponentIn_eq hvu]
        exact mem_connectedComponentIn huF
      · exact Or.inr huK
    exact connectedComponentIn_subset _ _ (hsub hy) (Or.inr (Or.inr hyZ))
  obtain ⟨L, hL, hLP, Φ, hcross, hadm, htr⟩ :=
    Isotopy.exists_ambientIsotopy_admissible_transverse
      D.lower_isSmoothEmbedding D.lower_pairwise_disjoint D.upper_isSmoothEmbedding
      D.upper_pairwise_disjoint (b := Z) (E := C.edgeB) (C.isClosed_edgeA.union hZ)
      subset_union_right hZl
      (disjoint_union_left.2 ⟨disjoint_iUnion_right.2 fun k => (ha.disjoint_upper k).symm, hZu⟩)
      hcl (fun x hx => hZm _ x (D.lower_reaches x hx)) (fun x hx => hZm _ x (D.upper_reaches x hx))
      (fun L hL => exists_edgeCircles ha (Or.inr rfl) hL)
  obtain ⟨m, G, h, hG, hadapted, hmc, hmn⟩ :=
    Nice.exists_isotoped_adapted ha true hL (hLP.mono_right subset_union_left) Φ hcross
  have hl : ∀ i, m.diagram.lower i = D.lower i := fun i => funext fun t => hmn i t
  have hu : ∀ i, m.diagram.upper i = Φ.map 1 ∘ D.upper i := fun i => funext fun t => hmc i t
  refine ⟨m, G, h, hG, hadapted, ?_, ?_⟩
  · rintro c E (⟨⟨k, rfl⟩, rfl⟩ | ⟨⟨k, rfl⟩, rfl⟩) s hs
    · rw [hl k] at hs ⊢
      exact hcr _ _ (Or.inl ⟨⟨k, rfl⟩, rfl⟩) s hs
    · rw [hu k] at hs ⊢
      obtain ⟨e, he, heE, t, het, him⟩ := htr k s hs
      set c := Φ.map 1 ∘ D.upper k
      obtain ⟨φ, W, hW, hsW, hφ, hiff, hne⟩ :=
        exists_edgeEquation_surface ha (Or.inr rfl) hs
      have hφs := hφ.contMDiffAt (hW.mem_nhds hsW)
      refine ⟨φ, hφs, mem_of_superset (hW.mem_nhds hsW) hiff, fun h0 => hne ?_⟩
      set dφ : ℂ →L[ℝ] ℝ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) φ (c s) with hdφ
      have hce : c s = e t := het.symm
      have hd := hφs.mdifferentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0)
      have hcs : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ c :=
        (Φ.map 1).contMDiff.comp (D.upper_isSmoothEmbedding k).contMDiff
      -- the differential kills the velocity of the edge
      have h1 : dφ (HeegaardFloer.velocity e t) = 0 := by
        rw [hdφ, hce]
        refine (mfderiv_velocity_eq_comp he (hce ▸ hd)).trans ?_
        have hev : φ ∘ e =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
          filter_upwards [he.continuous.continuousAt.preimage_mem_nhds
            (hce ▸ hW.mem_nhds hsW)] with u hu
          exact (hiff _ hu).1 (heE (mem_range_self _))
        rw [hev.mfderiv_eq, mfderiv_const]
        rfl
      -- and that of the circle, if the crossing is not transverse
      have h2 : dφ (HeegaardFloer.velocity c s) = 0 := by
        refine (mfderiv_velocity_eq_comp hcs hd).trans ?_
        rw [h0]
        rfl
      refine ContinuousLinearMap.ext fun z => ?_
      set u : ℂ := HeegaardFloer.velocity e t
      set w : ℂ := HeegaardFloer.velocity c s
      have hz : ((conj u * w).im) • z = ((conj z * w).im) • u + ((conj u * z).im) • w := by
        apply Complex.ext <;> simp [Complex.mul_im] <;> ring
      have h3 := congrArg dφ hz
      simp only [map_smul, map_add, h1, h2, smul_zero, add_zero] at h3
      exact (smul_eq_zero.1 h3).resolve_left him
  · have hfix : ∀ z ∈ Z, Φ.map 1 z = z := fun z hz =>
      Φ.map_eq_self 1 z fun hzL => disjoint_left.1 hLP hzL (Or.inr hz)
    have hoff : Disjoint Z (circleSet D.lower ∪ circleSet fun j => Φ.map 1 ∘ D.upper j) := by
      refine disjoint_union_right.2 ⟨hZl, disjoint_left.2 fun z hz hzc => ?_⟩
      obtain ⟨j, u, hu'⟩ := mem_iUnion.1 hzc
      exact disjoint_left.1 hZu hz
        (mem_iUnion.2 ⟨j, u, (Φ.map 1).injective (hu'.trans (hfix z hz).symm)⟩)
    have hcl' : IsClosed (circleSet D.lower ∪ circleSet fun j => Φ.map 1 ∘ D.upper j) :=
      hlow.isClosed.union (isCompact_iUnion fun j => isCompact_range ((Φ.map 1).continuous.comp
        (D.upper_isSmoothEmbedding j).isEmbedding.continuous)).isClosed
    have key : Manifold3.IsAdmissibleDiagram univ D.lower (fun j => Φ.map 1 ∘ D.upper j)
        (D.reachingPoints (circleSet D.lower ∪ circleSet fun j => Φ.map 1 ∘ D.upper j)) :=
      fun φ hφ => hadm φ ⟨hφ.1, fun y hy => hφ.2.1 y (hZr _ hcl' hoff hy), hφ.2.2⟩
    show Manifold3.IsAdmissibleDiagram univ m.diagram.lower m.diagram.upper
      (m.diagram.reachingPoints (circleSet m.diagram.lower ∪ circleSet m.diagram.upper))
    rw [show m.diagram.lower = D.lower from funext hl,
      show m.diagram.upper = fun j => Φ.map 1 ∘ D.upper j from funext hu]
    exact key

variable {S : DecomposingSurface γ}

/-- **A good decomposing surface has an adapted admissible diagram**: some balanced diagram is
admissible and adapted, with circles transverse to the edges, to a good surface with the same
decomposition and outer structures. -/
theorem exists_adapted_admissible (hγ : γ.IsBalanced) [Nonempty M] (hS : S.IsGood) {M' : Type}
    [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace 3) M'] [IsManifold (𝓡∂ 3) ∞ M']
    [CompactSpace M'] [T2Space M'] {o' : Manifold.Orientation (𝓡∂ 3) M'}
    {γ' : SuturedManifold o'} (hdec : S.IsDecomposition γ') :
    ∃ (D : BalancedDiagram γ) (C : SurfaceCut D.Surface) (S₁ : DecomposingSurface γ),
      Nonempty D.Surface ∧ D.IsAdmissible ∧ D.IsAdaptedTo C S₁ ∧ D.CrossesEdges C ∧
      (S₁.IsDecomposition γ' ∧ S₁.IsGood) ∧ ∀ s, S₁.IsOuter s ↔ S.IsOuter s := by
  obtain ⟨D, C, S₁, hne, ha, hcr, hg, hd, ho⟩ := exists_adapted hγ hS hdec
  obtain ⟨m, G, h, hG, hadapted, hcr', hadm⟩ := exists_isotoped_admissible ha hcr
  have hT := hγ.tori_eq_empty
  exact ⟨m.diagram, C, S₁.withTube _ h, hne, hadm, hadapted, hcr',
    ⟨hd.withTube_moved hG hT h fun _ => rfl, isGood_withTube hg h fun x _ =>
      ⟨hG.mem_rPlus_iff 1 _, hG.mem_rMinus_iff 1 _⟩⟩,
    fun s => (S₁.isOuter_withTube_iff hG hT h fun _ => rfl).trans (ho s)⟩

end FarFloer.Sutured

end
