import Canon.Lemmas.FloerAnalysis.Diag.Proofs.GenericStructureNear
import Canon.Lemmas.FloerAnalysis.SURG.TriangleFrameTransport
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.SURG.Proofs.TriangleGeneratorTriangles

/-!
# Frames on generic surfaces

The complex structure of a surface with a frame of the surgery triangle can be chosen after the
frame, generic near the finitely many crossings of the lower circles with the coarse picture.
Then for small widths no holomorphic sphere passes through a generator of the pairs of the lower
circles with the three thin families, so that these pairs are diagrams with analytic data.  Only
the lower circles, the bands and the coordinates enter, so one choice serves every basepoint of
the frame.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.isAuxGeneric_transport`: genericity is
  carried along.
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.exists_generic_transport`: the generic
  surface. -/

open scoped Manifold ContDiff

open Set Function Manifold3 FloerAnalysis FloerAnalysis.Surgery FloerAnalysis.Diag

open HeegaardFloer (torus)

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

open FurtherProofs.DInvariant

/-- A frame carried along is generic for the auxiliary family when the frame is. -/
theorem isAuxGeneric_transport {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S] [RiemannSurface S']
    (e : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S') {t : ℕ} (F : TriangleFrame S t)
    (hpos : ∀ x, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e x : ℂ →L[ℝ] ℂ).det) (hF : F.IsAuxGeneric) :
    (F.transport e hpos).IsAuxGeneric where
  phases i s hs h := by
    rw [TriangleFrame.circleSet_lower_transport] at h
    exact hF.phases i s hs (e.injective.mem_set_image.1 h)
  far h := by
    rw [TriangleFrame.circleSet_lower_transport] at h
    exact hF.far (e.injective.mem_set_image.1 h)

/-- **A frame on a surface with a generic complex structure.**  A frame on a surface diffeomorphic
to a smooth surface `X` can be carried to a Riemann surface, compatibly with the diffeomorphisms
to `X`, so that for small widths no sphere passes through a generator of a pair of the lower
circles with the meridian, the middle or the longitude system. -/
theorem exists_generic_transport {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X]
    {oX : Manifold.Orientation (𝓡 2) X} {n : ℕ} (hX : _root_.Surface.IsOfType X (n + 1) 0 0)
    {S₀ : Type} [TopologicalSpace S₀] [ChartedSpace ℂ S₀] [RiemannSurface S₀] [Nonempty S₀]
    {oS₀ : Manifold.Orientation 𝓘(ℝ, ℂ) S₀} {Φ₀ : S₀ ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ X}
    (hoS₀ : ∀ x, oS₀.toFun x =
      (Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)).orientation)
    (hΦ₀ : oS₀.Preserves oX Φ₀) (F : TriangleFrame S₀ n) :
    ∃ (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace ℂ S) (_ : RiemannSurface S)
      (_ : T2Space S) (_ : Nonempty S) (_ : CompactSpace S) (_ : ConnectedSpace S)
      (oS : Manifold.Orientation 𝓘(ℝ, ℂ) S) (Φ : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ X)
      (e : S₀ ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S)
      (hpos : ∀ x, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e x : ℂ →L[ℝ] ℂ).det),
      (∀ x, oS.toFun x =
        (Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)).orientation) ∧
      oS.Preserves oX Φ ∧ _root_.Surface.IsOfType S (n + 1) 0 0 ∧ ⇑Φ ∘ ⇑e = ⇑Φ₀ ∧
      ∃ ε₀ > 0, ∀ ε (hε : 0 < ε) (hε' : ε ≤ 1), ε < ε₀ → ∀ B : Fin (n + 1) → Circle → S,
        circleSet B ⊆ circleSet (F.transport e hpos).meridianSystem ∪
          circleSet ((F.transport e hpos).middleSystem hε hε') ∪
          circleSet ((F.transport e hpos).longitudeSystem ε) →
        ∀ u v : ℂ → SymmetricProductSpace S (n + 1),
          MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (n + 1) → ℂ) u →
          MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (n + 1) → ℂ) v → (∀ z : ℂ, z ≠ 0 → u z = v z⁻¹) →
          u 0 ∈ torus (range ∘ (F.transport e hpos).lower) ∩ torus (range ∘ B) →
          ∀ z, u z = u 0 := by
  classical
  have : CompactSpace S₀ := Φ₀.symm.toHomeomorph.compactSpace
  have hfin : (circleSet F.lower ∩ circleSet F.coarseSystem).Finite := F.finite_lower_coarse
  obtain ⟨S, _, _, _, _, _, _, _, oS, Φ, hoS, hS, hΦ, W, hW, hWP, hgen⟩ :=
    exists_generic_complexStructure_near hX oX (hfin.image Φ₀)
  let e : S₀ ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S := Φ₀.trans Φ.symm
  have hpos : ∀ x, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e x : ℂ →L[ℝ] ℂ).det := fun x =>
    det_mfderiv_pos_of_preserves hoS₀ hoS ((hΦ.diffeomorph_symm (Φ₀ x)).comp (hΦ₀ x)
      (Φ.symm.mdifferentiable (by simp) _) (Φ₀.mdifferentiable (by simp) _))
  set G := F.transport e hpos with hG
  set P : Set S := circleSet G.lower ∩ circleSet G.coarseSystem with hP
  have hPW : ∀ c ∈ P, Φ c ∈ Φ₀ '' (circleSet F.lower ∩ circleSet F.coarseSystem) := by
    intro c hc
    rw [hP, TriangleFrame.circleSet_lower_transport,
      TriangleFrame.circleSet_coarseSystem_transport, ← image_inter (f := ⇑e) e.injective] at hc
    obtain ⟨x, hx, rfl⟩ := hc
    exact ⟨x, hx, (Φ.apply_symm_apply _).symm⟩
  set V : S → Set S := fun c =>
    Φ ⁻¹' W (Φ c) ∩ ⋂ (k : Fin (n + 1)) (_ : c ∉ range (G.lower k)), (range (G.lower k))ᶜ
  have hVo : ∀ c, IsOpen (V c) := fun c => ((hW _).preimage Φ.continuous).inter
    (isOpen_iInter_of_finite fun k => isOpen_iInter_of_finite fun _ =>
      (isCompact_range (G.lower_isSmoothEmbedding k).contMDiff.continuous).isClosed.isOpen_compl)
  have hown : ∀ k, ∀ c ∈ P, ∀ x ∈ range (G.lower k), x ∈ V c → c ∈ range (G.lower k) :=
    fun k c _ x hx hxc => by_contra fun hk => mem_iInter₂.1 hxc.2 k hk hx
  obtain ⟨ε₀, hε₀, hnear⟩ := G.exists_crossings_subset
    (isOpen_biUnion fun c (_ : c ∈ P) => hVo c)
    (fun x hx => mem_iUnion₂.2 ⟨x, hx, hWP _ (hPW x hx), mem_iInter₂.2 fun k hk => hk⟩)
  refine ⟨S, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, oS, Φ, e, hpos, hoS, hΦ, hS,
    funext fun x => Φ.apply_symm_apply (Φ₀ x), ε₀, hε₀,
    fun ε hε hε' hlt B hB u v hu hv huv h0 => ?_⟩
  -- each vertex of the generator is near the crossing of its own lower circle
  obtain ⟨⟨p, hp, e₀⟩, p', hp', e₁⟩ := h0
  obtain ⟨σ, hσ⟩ := (SymmetricProductSpace.mk_eq_mk_iff p' p).1 (e₁.trans e₀.symm)
  have hc : ∀ i, ∃ c ∈ P, p i ∈ V c := fun i => mem_iUnion₂.1 (hnear ε hε hε' hlt
    ⟨mem_iUnion.2 ⟨i, hp i⟩, hB (mem_iUnion.2 ⟨σ i, hσ ▸ hp' (σ i)⟩)⟩) |>.imp
      fun c h => ⟨h.1, h.2⟩
  choose c hcP hcV using hc
  have hcA : ∀ i, c i ∈ range (G.lower i) := fun i => hown i (c i) (hcP i) (p i) (hp i) (hcV i)
  exact hgen (Φ ∘ c) (Φ.injective.comp fun i j hij => by_contra fun hne =>
    disjoint_left.1 (G.lower_disjoint hne) (hcA i) (hij ▸ hcA j)) (fun i => hPW _ (hcP i)) p
    (fun i => (hcV i).1) u v hu hv huv e₀.symm

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

end
