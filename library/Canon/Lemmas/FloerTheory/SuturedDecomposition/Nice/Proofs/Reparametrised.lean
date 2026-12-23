/-
A balanced diagram moved to another parametrisation of its surface.
-/
import Canon.Bridge.Proofs.Sutured.Nice.CurveImage
import Canon.Lemmas.FloerApplications.Sutured.Split.OverlapOrientation
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Lemmas.Sutured.Decomposition.Adapted
import Canon.Lemmas.Sutured.DiagramCircles
import Canon.Sutured.GeneratorSpinc

/-!
# Another parametrisation of the surface of a diagram

An orientation-preserving diffeomorphism of a Riemann surface onto the surface of a balanced
diagram gives a diagram on that Riemann surface, with the same field, height and zeros, the
composed inclusion and the circles drawn back.  A surface in normal position over a cut of the
old surface is in normal position over the cut drawn back.

## Main results

* `FarFloer.Sutured.exists_reparametrised`.
-/

open Set Filter Function Topology
open Sutured Sutured.BalancedDiagram
open scoped Manifold ContDiff

noncomputable section

namespace FarFloer.Sutured

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D : BalancedDiagram γ}

/-- **Another parametrisation.**  A positive diffeomorphism onto the surface of a diagram gives a
diagram on its domain over which the surface is in normal position as well. -/
theorem exists_reparametrised {C : SurfaceCut D.Surface} {S : DecomposingSurface γ}
    (ha : D.IsAdaptedTo C S) {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
    (e : X ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D.Surface)
    (he : ∀ x, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e x : ℂ →L[ℝ] ℂ).det) :
    ∃ (D₂ : BalancedDiagram γ) (h : D₂.size = D.size) (f : D₂.Surface → X)
      (C₂ : SurfaceCut D₂.Surface), Bijective f ∧
      IsLocalDiffeomorph 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω f ∧ D₂.IsAdaptedTo C₂ S ∧
      (D.CrossesEdges C → D₂.CrossesEdges C₂) ∧
      (Nonempty D.Generator → Nonempty D₂.Generator) ∧
      (∀ p, D.inclusion (e (f p)) = D₂.inclusion p) ∧
      (∀ k s, e (f (D₂.lower k s)) = D.lower (Fin.cast h k) s) ∧
      (∀ k s, e (f (D₂.upper k s)) = D.upper (Fin.cast h k) s) ∧
      e ∘ f '' C₂.region = C.region ∧ e ∘ f '' C₂.edgeA = C.edgeA ∧
      e ∘ f '' C₂.edgeB = C.edgeB := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ X := HeegaardFloer.SmoothEmbedding.isManifold_real _
  have : IsManifold 𝓘(ℝ, ℂ) ∞ D.Surface := HeegaardFloer.SmoothEmbedding.isManifold_real _
  have : T2Space D.Surface := D.isEmbedding.t2Space
  let eH : X ≃ₜ D.Surface := e.toHomeomorph
  have hsurj : Surjective e := eH.surjective
  have hd : ∀ x, mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) (D.inclusion ∘ e) x =
      (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) D.inclusion (e x)).comp (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e x) :=
    fun x => mfderiv_comp x (D.contMDiff.mdifferentiable (by simp) _)
      (e.mdifferentiable (by simp) x)
  have hback : ∀ c : Circle → D.Surface, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c →
      Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (e.symm ∘ c) := fun c hc => by
    obtain ⟨hs, hi, hd'⟩ := (Manifold.isSmoothEmbedding_iff_injective_mfderiv (by simp)).1 hc
    refine (Manifold.isSmoothEmbedding_iff_injective_mfderiv (by simp)).2
      ⟨e.symm.contMDiff.comp hs, e.symm.injective.comp hi, fun u => ?_⟩
    rw [mfderiv_comp u (e.symm.mdifferentiable (by simp) _) (hs.mdifferentiable (by simp) u)]
    exact (e.symm.mfderivToContinuousLinearEquiv (by simp) _).injective.comp (hd' u)
  have hcomp : ∀ E : Set D.Surface, ∀ p ∈ e ⁻¹' E,
      (D.inclusion ∘ e) '' connectedComponentIn (e ⁻¹' E) p =
        D.inclusion '' connectedComponentIn E (e p) := fun E p hp => by
    rw [image_comp]
    refine congrArg (D.inclusion '' ·) ((eH.image_connectedComponentIn hp).trans ?_)
    rw [show eH '' (e ⁻¹' E) = E from image_preimage_eq E hsurj]
    rfl
  have hrange : range (D.inclusion ∘ e) = range D.inclusion := hsurj.range_comp _
  have himg : ∀ E : Set D.Surface, (D.inclusion ∘ e) '' (e ⁻¹' E) = D.inclusion '' E := fun E => by
    rw [image_comp, image_preimage_eq E hsurj]
  have hcirc : ∀ c : Circle → D.Surface,
      (D.inclusion ∘ e) '' range (e.symm ∘ c) = D.inclusion '' range c := fun c => by
    rw [← range_comp, ← range_comp]
    exact congrArg range (funext fun u => congrArg D.inclusion (e.apply_symm_apply _))
  have hset : ∀ {n : ℕ} (a : Fin n → Circle → D.Surface),
      Manifold3.circleSet (fun i => e.symm ∘ a i) = e ⁻¹' Manifold3.circleSet a := fun a => by
    simp only [Manifold3.circleSet, preimage_iUnion, range_comp]
    refine iUnion_congr fun i => ?_
    ext x
    exact ⟨fun ⟨y, hy, hx⟩ => by rw [mem_preimage, ← hx, e.apply_symm_apply]; exact hy,
      fun hx => ⟨e x, hx, e.symm_apply_apply x⟩⟩
  have hreach : ∀ {n : ℕ} (a : Fin n → Circle → D.Surface),
      (∀ p ∉ Manifold3.circleSet a,
        (closure (D.inclusion '' connectedComponentIn (Manifold3.circleSet a)ᶜ p) ∩
          (𝓡∂ 3).boundary M).Nonempty) →
      ∀ q ∉ Manifold3.circleSet (fun i => e.symm ∘ a i),
        (closure ((D.inclusion ∘ e) ''
          connectedComponentIn (Manifold3.circleSet fun i => e.symm ∘ a i)ᶜ q) ∩
            (𝓡∂ 3).boundary M).Nonempty := fun {n} a h q hq => by
    rw [hset] at hq ⊢
    rw [← preimage_compl, hcomp (Manifold3.circleSet a)ᶜ q hq]
    exact h (e q) hq
  let D₂ : BalancedDiagram γ :=
    { size := D.size
      Surface := X
      inclusion := D.inclusion ∘ e
      lower := fun i => e.symm ∘ D.lower i
      upper := fun i => e.symm ∘ D.upper i
      field := D.field
      height := D.height
      lowerZero := D.lowerZero
      upperZero := D.upperZero
      tori_eq_empty := D.tori_eq_empty
      isGradientLike := D.isGradientLike
      isEmbedding := D.isEmbedding.comp eH.isEmbedding
      contMDiff := D.contMDiff.comp e.contMDiff
      injective_mfderiv := fun x => by
        rw [hd]
        exact (D.injective_mfderiv _).comp (e.mfderivToContinuousLinearEquiv (by simp) x).injective
      range_inclusion := hrange.trans D.range_inclusion
      positive := fun x => by
        set L : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e x
        set κ : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
          mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) D.inclusion (e x)
        have hL : ∀ v : ℂ, (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) (D.inclusion ∘ e) x v :
            EuclideanSpace ℝ (Fin 3)) = κ (L v) := fun v => DFunLike.congr_fun (hd x) v
        have h := (isPositiveFrame_iff_det _ _).1 (D.positive (e x))
        refine (isPositiveFrame_iff_det _ _).2 ?_
        show 0 < o.sign spaceBasis.orientation (D.inclusion (e x)) *
          spaceDet ![D.field (D.inclusion (e x)),
            (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) (D.inclusion ∘ e) x (1 : ℂ) :
              EuclideanSpace ℝ (Fin 3)),
            (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) (D.inclusion ∘ e) x Complex.I :
              EuclideanSpace ℝ (Fin 3))]
        rw [hL 1, hL Complex.I]
        exact lt_of_lt_of_eq (mul_pos (he x) h)
          ((mul_left_comm _ _ _).trans (congrArg _ (spaceDet_comp_plane _ κ L).symm))
      lower_isSmoothEmbedding := fun i => hback _ (D.lower_isSmoothEmbedding i)
      upper_isSmoothEmbedding := fun i => hback _ (D.upper_isSmoothEmbedding i)
      range_lower := fun i => by rw [hcirc, D.range_lower i, hrange]
      range_upper := fun i => by rw [hcirc, D.range_upper i, hrange]
      transverse := by
        refine _root_.Sutured.Nice.crosses_of_crosses_comp (φ := e)
          (fun i => (e.symm.contMDiff.of_le (by simp)).comp (D.isCurveFamily_lower.contMDiff i))
          (fun i => (e.symm.contMDiff.of_le (by simp)).comp (D.isCurveFamily_upper.contMDiff i))
          (e.mdifferentiable (by simp)) ?_
        intro i j s t hst
        have h1 : ∀ c : Circle → D.Surface, e ∘ e.symm ∘ c = c :=
          fun c => funext fun u => e.apply_symm_apply (c u)
        simp only [h1] at hst ⊢
        exact D.transverse i j s t hst
      lower_reaches := hreach D.lower D.lower_reaches
      upper_reaches := hreach D.upper D.upper_reaches }
  let C₂ : SurfaceCut X :=
    { region := e ⁻¹' C.region
      edgeA := e ⁻¹' C.edgeA
      edgeB := e ⁻¹' C.edgeB
      isClosed_region := C.isClosed_region.preimage e.continuous
      isClosed_edgeA := C.isClosed_edgeA.preimage e.continuous
      isClosed_edgeB := C.isClosed_edgeB.preimage e.continuous
      edgeA_subset := preimage_mono C.edgeA_subset
      edgeB_subset := preimage_mono C.edgeB_subset
      disjoint_edges := C.disjoint_edges.preimage e
      frontier_subset := (eH.preimage_frontier C.region).symm.subset.trans
        (preimage_mono C.frontier_subset)
      nonempty_outside := by
        obtain ⟨p, hp⟩ := C.nonempty_outside
        exact ⟨e.symm p, fun h => hp (by simpa using h)⟩ }
  have hint : interior C₂.region = e ⁻¹' interior C.region := (eH.preimage_interior C.region).symm
  have hadapted : D₂.IsAdaptedTo C₂ S := by
    refine
      { frontier_eq := ?_
        closure_interior := ?_
        disjoint_lower := fun k => ?_
        disjoint_upper := fun k => ?_
        nonempty_boundary := ha.nonempty_boundary
        exists_trajectory := fun q hq => ?_
        existsUnique_crossing := fun p hp => ha.existsUnique_crossing (e p) (hint.subset hp)
        positive := fun x p hp => ha.positive x (e p) (hint.subset hp)
        ends_edgeA := fun p hp => ha.ends_edgeA (e p) hp
        begins_edgeB := fun p hp => ha.begins_edgeB (e p) hp
        eq_of_mem_carrier := ha.eq_of_mem_carrier
        edge_reaches := fun E hE p hp => ?_
        edge_smooth := fun E hE q hq => ?_ }
    · show frontier (eH ⁻¹' C.region) = _
      rw [← eH.preimage_frontier, ha.frontier_eq]
      rfl
    · show closure (interior (eH ⁻¹' C.region)) = eH ⁻¹' C.region
      rw [← eH.preimage_interior, ← eH.preimage_closure, ha.closure_interior]
    · refine Set.disjoint_left.2 fun x ⟨u, hu⟩ hx =>
        Set.disjoint_left.1 (ha.disjoint_lower k) ⟨u, rfl⟩ ?_
      rw [← e.apply_symm_apply (D.lower k u), show e.symm (D.lower k u) = x from hu]
      exact hx
    · refine Set.disjoint_left.2 fun x ⟨u, hu⟩ hx =>
        Set.disjoint_left.1 (ha.disjoint_upper k) ⟨u, rfl⟩ ?_
      rw [← e.apply_symm_apply (D.upper k u), show e.symm (D.upper k u) = x from hu]
      exact hx
    · obtain ⟨p, hp, t, ht⟩ := ha.exists_trajectory q hq
      obtain ⟨x, rfl⟩ := hsurj p
      exact ⟨x, hint.symm.subset hp, t, ht⟩
    · obtain ⟨E', hE', rfl⟩ : ∃ E', (E' = C.edgeA ∨ E' = C.edgeB) ∧ E = e ⁻¹' E' := by
        rcases hE with rfl | rfl
        exacts [⟨_, Or.inl rfl, rfl⟩, ⟨_, Or.inr rfl, rfl⟩]
      show (closure ((D.inclusion ∘ e) '' _) ∩ _).Nonempty
      rw [hcomp E' p hp]
      exact ha.edge_reaches E' hE' (e p) hp
    · obtain ⟨E', hE', rfl⟩ : ∃ E', (E' = C.edgeA ∨ E' = C.edgeB) ∧ E = e ⁻¹' E' := by
        rcases hE with rfl | rfl
        exacts [⟨_, Or.inl rfl, rfl⟩, ⟨_, Or.inr rfl, rfl⟩]
      obtain ⟨O, φ, v, h1, h2, h3, h4, h5⟩ :=
        ha.edge_smooth E' hE' q (by rwa [← himg E'])
      exact ⟨O, φ, v, h1, h2, h3, fun p hp => h4 (e p) hp, h5⟩
  refine ⟨D₂, rfl, id, C₂, bijective_id, (Diffeomorph.refl 𝓘(ℂ, ℂ) X ω).isLocalDiffeomorph,
    hadapted, fun hcr => ?_, fun ⟨x⟩ => ?_, fun p => rfl, fun k s => e.apply_symm_apply _,
    fun k s => e.apply_symm_apply _, image_preimage_eq _ hsurj, image_preimage_eq _ hsurj,
    image_preimage_eq _ hsurj⟩
  · -- the circles cross the edges
    intro c E hcE s hs
    obtain ⟨c', E', hc', rfl, rfl⟩ : ∃ (c' : Circle → D.Surface) (E' : Set D.Surface),
        ((∃ k, c' = D.lower k) ∧ E' = C.edgeA ∨ (∃ k, c' = D.upper k) ∧ E' = C.edgeB) ∧
          c = e.symm ∘ c' ∧ E = e ⁻¹' E' := by
      rcases hcE with ⟨⟨k, rfl⟩, rfl⟩ | ⟨⟨k, rfl⟩, rfl⟩
      exacts [⟨_, _, Or.inl ⟨⟨k, rfl⟩, rfl⟩, rfl, rfl⟩, ⟨_, _, Or.inr ⟨⟨k, rfl⟩, rfl⟩, rfl, rfl⟩]
    have hes : e ((e.symm ∘ c') s) = c' s := e.apply_symm_apply _
    obtain ⟨φ, hφ, hev, hne⟩ := hcr c' E' hc' s (hes ▸ hs)
    refine ⟨φ ∘ e, (hes.symm ▸ hφ).comp _ e.contMDiff.contMDiffAt, ?_, ?_⟩
    · exact (e.continuous.tendsto' _ _ hes).eventually hev
    · rwa [show (φ ∘ e) ∘ e.symm ∘ c' = φ ∘ c' from funext fun u =>
        congrArg φ (e.apply_symm_apply _)]
  · -- a generator
    obtain ⟨p, hp, hpx⟩ := x.2.1
    obtain ⟨q, hq, hqx⟩ := x.2.2
    obtain ⟨σ, hσ⟩ := (SymmetricProductSpace.mk_eq_mk_iff p q).1 (hpx.trans hqx.symm)
    refine ⟨⟨SymmetricProductSpace.mk fun k => e.symm (p k),
      ⟨_, fun k => (hp k).imp fun u hu => congrArg e.symm hu, rfl⟩,
      ⟨fun k => e.symm (q k), fun k => (hq k).imp fun u hu => congrArg e.symm hu,
        ((SymmetricProductSpace.mk_eq_mk_iff _ _).2 ⟨σ, ?_⟩).symm⟩⟩⟩
    funext k
    exact congrArg e.symm (congrFun hσ k)

end FarFloer.Sutured

end
