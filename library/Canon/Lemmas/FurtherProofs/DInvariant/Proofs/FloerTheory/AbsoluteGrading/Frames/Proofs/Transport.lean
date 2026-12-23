import Canon.Bridge.Proofs.Surface.OfType
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Frames.System
import Canon.Lemmas.FloerAnalysis.Diag.ComplexOrientation
import Canon.Lemmas.Manifold.MovePoints
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Proofs.CutVertexOfCircles

/-!
# Transport of pointed systems

Two systems of circles of the same genus are carried to one another, with their marked points, by
a diffeomorphism of positive Jacobian: the cut systems are matched by the classification of cut
systems, and the marked point is then moved inside the connected complement of the circles.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.exists_planeModel`: a closed Riemann surface
  over the real plane.
* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.IsPointedSystem.exists_transport`: the
  diffeomorphism. -/

open Set Function Topology HeegaardFloer

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

open _root_.FloerTheory.AbsoluteGrading

/-- A closed connected Riemann surface is a closed oriented surface over the real plane, oriented
by its complex structure. -/
theorem exists_planeModel (S : Type) [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    {g : ℕ} (hS : Surface.IsOfType S g 0 0) :
    ∃ (T : Canon.ClosedOrientedManifold 2) (oS : Manifold.Orientation 𝓘(ℝ, ℂ) S)
      (o : Manifold.Orientation (𝓡 2) T.carrier) (d : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓡 2⟯ T.carrier),
      T.orientation = o.toOther ∧ oS.Preserves o d ∧
      (∀ x, oS.toFun x =
        (Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)).orientation) ∧
      ConnectedSpace T.carrier ∧ Canon.IsSurfaceOfType g 0 T.carrier := by
  have := hS.compactSpace
  let L : ℂ ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv
  set ψ := L.toHomeomorph.toOpenPartialHomeomorph
  have hψ : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 2) ∞ ψ ψ.source := L.contDiff.contMDiff.contMDiffOn
  have hψ' : ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ ψ.symm ψ.target :=
    L.symm.contDiff.contMDiff.contMDiffOn
  have h : ∀ x : S, chartAt ℂ x x ∈ ψ.source := fun _ => mem_univ _
  have : IsManifold (𝓡 2) ∞ (Manifold.ModelChange ψ S h) :=
    Manifold.ModelChange.isManifold 𝓘(ℝ, ℂ) (𝓡 2) hψ hψ' S h
  have : IsManifold (𝓡 2) 1 (Manifold.ModelChange ψ S h) := .of_le (n := ∞) (by simp)
  have : IsManifold 𝓘(ℝ, ℂ) 1 S := .of_le (n := ∞) (by simp)
  obtain ⟨oS, hoS⟩ := FloerAnalysis.Diag.exists_complexPositive_orientation S
  set o := Manifold.ModelChange.orientation (h := h) (hψ.of_le (by simp)) (hψ'.of_le (by simp)) oS
  let T : Canon.ClosedOrientedManifold 2 :=
    { carrier := Manifold.ModelChange ψ S h
      orientation := o.toOther }
  let d : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓡 2⟯ T.carrier :=
    Manifold.ModelChange.diffeomorph 𝓘(ℝ, ℂ) (𝓡 2) hψ hψ' S h
  have hT : Surface.IsOfType T.carrier g 0 0 := hS.of_homeomorph d.toHomeomorph
  exact ⟨T, oS, o, d, rfl, Manifold.ModelChange.preserves_equiv _ _ oS, hoS, hT.connectedSpace,
    hT.isSurfaceOfType⟩

/-- The circles of a system, read over the real plane, are the curves of a maximal cut system. -/
private theorem exists_cutVertex {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] {z : S} {g : ℕ} {a : Fin g → Circle → S} (ha : IsPointedSystem z a)
    {T : Canon.ClosedOrientedManifold 2} [ConnectedSpace T.carrier]
    (d : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓡 2⟯ T.carrier) (hT : Canon.IsSurfaceOfType g 0 T.carrier) :
    ∃ v : Canon.CutVertex g T.carrier, ∀ i, (v.curve i).range = d '' range (a i) := by
  have := SmoothEmbedding.isManifold_real S
  have hs : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (d ∘ a i) := fun i => by
    obtain ⟨h₁, h₂, h₃⟩ := (Manifold.isSmoothEmbedding_iff_injective_mfderiv (by simp)).1
      (ha.isSmoothEmbedding i)
    refine (Manifold.isSmoothEmbedding_iff_injective_mfderiv (by simp)).2
      ⟨d.contMDiff.comp h₁, d.injective.comp h₂, fun x => ?_⟩
    rw [mfderiv_comp x (d.contMDiff.mdifferentiable (by simp) _)
      (h₁.mdifferentiable (by simp) _), ← d.mfderivToContinuousLinearEquiv_coe (by simp)]
    exact (d.mfderivToContinuousLinearEquiv (by simp) (a i x)).injective.comp (h₃ x)
  obtain ⟨v, hv⟩ := DInvariant.exists_cutVertex_of_circles hT
    (Diffeomorph.refl (𝓡 2) T.carrier ∞) hs (fun i j hij => by
      simp only [range_comp d]
      exact disjoint_image_of_injective d.injective (ha.disjoint hij))
    (by
      have heq : (⋃ i, range (d ∘ a i))ᶜ = d '' (⋃ i, range (a i))ᶜ := by
        rw [image_compl_eq (show Bijective d from d.bijective), image_iUnion]
        simp [range_comp]
      rw [heq]
      exact ha.isConnected_compl.image _ d.continuous.continuousOn)
  exact ⟨v, fun i => (hv i).trans ((image_id _).trans (range_comp _ _))⟩

/-- **Transport of pointed systems**: two systems of one genus are carried to one another, with
their marked points, by a diffeomorphism of positive Jacobian. -/
theorem IsPointedSystem.exists_transport {S S' : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] {z : S}
    {z' : S'} {g : ℕ} {a : Fin g → Circle → S} {a' : Fin g → Circle → S'}
    (ha : IsPointedSystem z a) (ha' : IsPointedSystem z' a') :
    ∃ Φ : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S',
      (∀ x, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ x : ℂ →L[ℝ] ℂ).det) ∧ Φ z = z' ∧
        ∀ i, Φ '' range (a i) = range (a' i) := by
  obtain ⟨T, oS, o, d, hTo, hd, hoS, _, hT⟩ := exists_planeModel S ha.isOfType
  obtain ⟨T', oS', o', d', hTo', hd', hoS', _, hT'⟩ := exists_planeModel S' ha'.isOfType
  obtain ⟨v, hv⟩ := exists_cutVertex ha d hT
  obtain ⟨v', hv'⟩ := exists_cutVertex ha' d' hT'
  obtain ⟨e, he, hev⟩ := Canon.CutVertex.exists_diffeomorph_image_eq v v'
  have he' : o.Preserves o' e := (o.preserves_toOther_iff o' e).1 (hTo ▸ hTo' ▸ he)
  set φ := (d.trans e).trans d'.symm
  have hde : oS.Preserves o' (⇑e ∘ ⇑d) := fun x =>
    Manifold.Orientation.PreservesAt.comp (he' (d x)) (hd x) (e.mdifferentiable (by simp) _)
      (d.mdifferentiable (by simp) _)
  have hφ : oS.Preserves oS' φ := fun x =>
    Manifold.Orientation.PreservesAt.comp (f := ⇑e ∘ ⇑d) (hd'.diffeomorph_symm _) (hde x)
      (d'.symm.mdifferentiable (by simp) _) ((d.trans e).mdifferentiable (by simp) _)
  have hφa : ∀ i, φ '' range (a i) = range (a' i) := fun i => by
    show (⇑d'.symm ∘ (⇑e ∘ ⇑d)) '' _ = _
    rw [image_comp, image_comp, ← hv, hev, hv', ← image_comp]
    simp
  -- move the marked point in the complement of the circles
  have := SmoothEmbedding.isManifold_real S'
  have hzφ : φ z ∈ (⋃ i, range (a' i))ᶜ := fun h => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 h
    rw [← hφa i] at hi
    obtain ⟨y, hy, hyz⟩ := hi
    exact ha.notMem i (φ.injective hyz ▸ hy)
  have hz' : z' ∈ (⋃ i, range (a' i))ᶜ := fun h => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 h
    exact ha'.notMem i hi
  obtain ⟨m, hm, hmfix, hmo, -⟩ := Manifold.exists_diffeomorph_apply_eq_of_isPreconnected
    (I := 𝓘(ℝ, ℂ)) ha'.isClosed_iUnion.isOpen_compl ha'.isConnected_compl.isPreconnected
    (fun x _ => BoundarylessManifold.isInteriorPoint) hzφ hz'
  refine ⟨φ.trans m, fun x => ?_, hm, fun i => ?_⟩
  · have key (l : ℂ ≃ₗ[ℝ] ℂ) (A : ℂ →L[ℝ] ℂ)
        (o : _root_.Orientation ℝ ℂ (Fin (Module.finrank ℝ ℂ))) (hl : ∀ v, l v = A v)
        (h : _root_.Orientation.reindex ℝ ℂ (finCongr l.finrank_eq)
          (_root_.Orientation.map (Fin (Module.finrank ℝ ℂ)) l o) = o) : 0 < A.det := by
      simp only [finCongr_refl, _root_.Orientation.reindex_refl, Equiv.refl_apply] at h
      have hdet := (_root_.Orientation.map_eq_iff_det_pos o l (Fintype.card_fin _)).1 h
      have hA : l.toLinearMap = A.toLinearMap := LinearMap.ext hl
      rw [hA] at hdet
      exact hdet
    obtain ⟨l, hl, h⟩ :=
      (hmo oS').comp hφ (m.mdifferentiable (by simp)) (φ.mdifferentiable (by simp)) x
    simp only [hoS, hoS'] at h
    exact key l _ _ hl h
  show (⇑m ∘ ⇑φ) '' _ = _
  rw [image_comp, hφa]
  exact (EqOn.image_eq fun y hy => hmfix y fun h => h (mem_iUnion.2 ⟨i, hy⟩)).trans (image_id _)

end FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading
