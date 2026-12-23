import Canon.Lemmas.NegativeDefiniteFilling.LoopSurgery.Positivity
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.NegativeDefiniteFilling.Domain.Pullback
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.NegativeDefiniteFilling.LoopSurgery.TubeFrame

/-!
# Structures on two pieces

Let two compact four-manifolds be mapped by injective smooth maps which preserve orientation onto
two pieces covering a four-manifold.  A field of endomorphisms whose readings on both pieces are
almost complex structures is one.

## Main definitions

* `FloerAnalysis.pushforwardJ j J`: a field of endomorphisms carried forward.

## Main results

* `FurtherProofs.DInvariant.FloerAnalysis.isAlmostComplexFamilyOn_of_pieces`: the structure on the
  union. -/

open scoped Manifold ContDiff Topology

open Set Filter Function Module

noncomputable section

namespace FurtherProofs.DInvariant.FloerAnalysis

open _root_.FloerAnalysis

@[reducible] private def E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {X Z Z' : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X] [TopologicalSpace Z] [ChartedSpace (EuclideanHalfSpace 4) Z]
  [IsManifold (𝓡∂ 4) ∞ Z] [TopologicalSpace Z'] [ChartedSpace (EuclideanHalfSpace 4) Z']
  [IsManifold (𝓡∂ 4) ∞ Z'] {oX : Manifold.Orientation (𝓡∂ 4) X}
  {oZ : Manifold.Orientation (𝓡∂ 4) Z} {oZ' : Manifold.Orientation (𝓡∂ 4) Z'}
  {j : Z → X} {j' : Z' → X}

/-- The endomorphism of the source at `z` seen at `j z`. -/
def pushforwardJ (j : Z → X) (J : ∀ z : Z, TangentSpace (𝓡∂ 4) z →L[ℝ] TangentSpace (𝓡∂ 4) z)
    (z : Z) : TangentSpace (𝓡∂ 4) (j z) →L[ℝ] TangentSpace (𝓡∂ 4) (j z) :=
  (mfderiv (𝓡∂ 4) (𝓡∂ 4) j z).comp ((J z).comp (mfderiv (𝓡∂ 4) (𝓡∂ 4) j z).inverse)

omit [T2Space X] in
/-- The differential carries the endomorphism forward. -/
theorem pushforwardJ_mfderiv (ho : oZ.Preserves oX j)
    (J : ∀ z : Z, TangentSpace (𝓡∂ 4) z →L[ℝ] TangentSpace (𝓡∂ 4) z) (z : Z)
    (v : TangentSpace (𝓡∂ 4) z) :
    pushforwardJ j J z (mfderiv (𝓡∂ 4) (𝓡∂ 4) j z v) = mfderiv (𝓡∂ 4) (𝓡∂ 4) j z (J z v) := by
  show mfderiv (𝓡∂ 4) (𝓡∂ 4) j z (J z ((mfderiv (𝓡∂ 4) (𝓡∂ 4) j z).inverse
    (mfderiv (𝓡∂ 4) (𝓡∂ 4) j z v))) = _
  rw [(isInvertible_mfderiv_of_preserves ho z).inverse_apply_self]

omit [T2Space X] in
/-- A structure carried by the differential is one. -/
private theorem structure_of_intertwined (ho : oZ.Preserves oX j) {z : Z}
    {J : TangentSpace (𝓡∂ 4) z →L[ℝ] TangentSpace (𝓡∂ 4) z}
    {K : TangentSpace (𝓡∂ 4) (j z) →L[ℝ] TangentSpace (𝓡∂ 4) (j z)}
    (hsq : ∀ v, J (J v) = -v) (hor : InducesOrientationAt oZ z J)
    (e : ∀ v, K (mfderiv (𝓡∂ 4) (𝓡∂ 4) j z v) = mfderiv (𝓡∂ 4) (𝓡∂ 4) j z (J v)) :
    (∀ v, K (K v) = -v) ∧ InducesOrientationAt oX (j z) K := by
  have : FiniteDimensional ℝ (TangentSpace (𝓡∂ 4) z) := inferInstanceAs (FiniteDimensional ℝ E4)
  obtain ⟨T, hT, hTo⟩ := Manifold.Orientation.preserves_iff_forall_preservesAt.1 ho z
  have hK : ∀ v, K (K v) = -v := fun v => by
    obtain ⟨w, rfl⟩ := T.surjective v
    rw [hT, e, e, hsq, map_neg]
  obtain ⟨b, h1, h3⟩ := exists_quadruple_basis
    (J := (J : TangentSpace (𝓡∂ 4) z →ₗ[ℝ] _)) finrank_euclideanSpace_fin hsq
  have hb := hor b h1 h3
  refine ⟨hK, (inducesOrientationAt_iff hK (b.map T) ?_ ?_).2 ?_⟩
  · simp only [Basis.map_apply, hT, h1, e]
    rfl
  · simp only [Basis.map_apply, hT, h3, e]
    rfl
  · rw [← hTo, ← hb]
    refine ((Manifold.reindex_map_orientation_eq_iff finrank_euclideanSpace_fin
      finrank_euclideanSpace_fin T.finrank_eq b (b.map T) T).2 ?_).symm
    rw [show (fun i => T (b i)) = b.map T from funext fun i => (b.map_apply T i).symm,
      Basis.det_self]
    exact one_pos

/-- Continuity on the part over one piece. -/
private theorem continuousWithinAt_piece [CompactSpace Z] (ho : oZ.Preserves oX j)
    (hj : ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ j) (hji : Injective j) {U : Set X}
    {J : ∀ x : X, TangentSpace (𝓡∂ 4) x →L[ℝ] TangentSpace (𝓡∂ 4) x}
    {J₁ : ∀ z : Z, TangentSpace (𝓡∂ 4) z →L[ℝ] TangentSpace (𝓡∂ 4) z}
    (hJ₁ : IsAlmostComplexFamilyOn oZ (j ⁻¹' U) fun _ => J₁)
    (e : ∀ z, j z ∈ U → ∀ v, J (j z) (mfderiv (𝓡∂ 4) (𝓡∂ 4) j z v) =
      mfderiv (𝓡∂ 4) (𝓡∂ 4) j z (J₁ z v))
    (q₀ : ℝ × TangentBundle (𝓡∂ 4) X)
    (hq₀ : q₀ ∈ Icc (0 : ℝ) 1 ×ˢ (Bundle.TotalSpace.proj ⁻¹' U)) :
    ContinuousWithinAt
      (fun q : ℝ × TangentBundle (𝓡∂ 4) X => (⟨q.2.1, J q.2.1 q.2.2⟩ : TangentBundle (𝓡∂ 4) X))
      (Icc 0 1 ×ˢ (Bundle.TotalSpace.proj ⁻¹' U) ∩ {q | q.2.1 ∈ range j}) q₀ := by
  have hproj : Continuous fun q : ℝ × TangentBundle (𝓡∂ 4) X => q.2.1 :=
    (FiberBundle.continuous_proj _ _).comp continuous_snd
  by_cases hr : q₀.2.1 ∈ range j
  · set D := Icc (0 : ℝ) 1 ×ˢ (Bundle.TotalSpace.proj ⁻¹' U : Set (TangentBundle (𝓡∂ 4) X)) ∩
      {q | q.2.1 ∈ range j}
    suffices ContinuousOn (fun q : ℝ × TangentBundle (𝓡∂ 4) X =>
        (⟨q.2.1, J q.2.1 q.2.2⟩ : TangentBundle (𝓡∂ 4) X)) D from this _ ⟨hq₀, hr⟩
    rw [continuousOn_iff_continuous_domRestrict]
    have hne : Nonempty Z := ⟨hr.choose⟩
    let g : D → Z := fun q => invFun j q.1.2.1
    have hgj : ∀ q : D, j (g q) = q.1.2.1 := fun q => invFun_eq q.2.2
    have hg : Continuous g := by
      rw [(hj.continuous.isClosedEmbedding hji).isEmbedding.continuous_iff]
      exact (hproj.comp continuous_subtype_val).congr fun q => (hgj q).symm
    let f : ∀ q : D, TangentSpace (𝓡∂ 4) (g q) := fun q =>
      (mfderiv (𝓡∂ 4) (𝓡∂ 4) j (g q)).inverse (q.1.2.2 : E4)
    have hdf : ∀ q : D, (mfderiv (𝓡∂ 4) (𝓡∂ 4) j (g q) (f q) : E4) = q.1.2.2 := fun q =>
      (isInvertible_mfderiv_of_preserves ho (g q)).self_apply_inverse _
    have hlift : Continuous fun q : D => (⟨g q, f q⟩ : TangentBundle (𝓡∂ 4) Z) := by
      refine continuous_iff_continuousAt.2 fun q => ?_
      rw [← continuousWithinAt_univ]
      refine continuousWithinAt_lift_mfderiv ho hj (hg.continuousWithinAt) ?_
      refine Continuous.continuousWithinAt ?_
      exact (continuous_snd.comp continuous_subtype_val).congr fun q' =>
        tangentBundle_mk_eq (hgj q').symm (hdf q').symm
    refine ((hj.continuous_tangentMap (by simp)).comp (hJ₁.1.comp_continuous
      ((continuous_fst.comp continuous_subtype_val).prodMk hlift)
      fun q => ⟨q.2.1.1, show j (g q) ∈ U by rw [hgj]; exact q.2.1.2⟩)).congr fun q => ?_
    refine tangentBundle_mk_eq (hgj q) ?_
    have key : ∀ x, x = q.1.2.1 → (J x : E4 →L[ℝ] E4) = J q.1.2.1 := fun x hx => by rw [hx]
    refine Eq.trans ?_ (congrArg (fun L : E4 →L[ℝ] E4 => L q.1.2.2) (key _ (hgj q)))
    show (mfderiv (𝓡∂ 4) (𝓡∂ 4) j (g q) (J₁ (g q) (f q)) : E4) = _
    rw [← e (g q) (by rw [hgj]; exact q.2.1.2) (f q)]
    exact congrArg (fun v : E4 => (J (j (g q)) : E4 →L[ℝ] E4) v) (hdf q)
  · refine continuousWithinAt_of_notMem_closure fun h => hr ?_
    exact ((isCompact_range hj.continuous).isClosed.preimage hproj).closure_subset
      (closure_mono inter_subset_right h)

/-- **A field which is an almost complex structure on each of two covering pieces is one.** -/
theorem isAlmostComplexFamilyOn_of_pieces [CompactSpace Z] [CompactSpace Z']
    (ho : oZ.Preserves oX j) (hj : ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ j) (hji : Injective j)
    (ho' : oZ'.Preserves oX j') (hj' : ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ j') (hji' : Injective j')
    (hcover : range j ∪ range j' = univ) {U : Set X}
    {J : ∀ x : X, TangentSpace (𝓡∂ 4) x →L[ℝ] TangentSpace (𝓡∂ 4) x}
    {J₁ : ∀ z : Z, TangentSpace (𝓡∂ 4) z →L[ℝ] TangentSpace (𝓡∂ 4) z}
    {J₂ : ∀ z : Z', TangentSpace (𝓡∂ 4) z →L[ℝ] TangentSpace (𝓡∂ 4) z}
    (hJ₁ : IsAlmostComplexFamilyOn oZ (j ⁻¹' U) fun _ => J₁)
    (hJ₂ : IsAlmostComplexFamilyOn oZ' (j' ⁻¹' U) fun _ => J₂)
    (e₁ : ∀ z, j z ∈ U → ∀ v, J (j z) (mfderiv (𝓡∂ 4) (𝓡∂ 4) j z v) =
      mfderiv (𝓡∂ 4) (𝓡∂ 4) j z (J₁ z v))
    (e₂ : ∀ z, j' z ∈ U → ∀ v, J (j' z) (mfderiv (𝓡∂ 4) (𝓡∂ 4) j' z v) =
      mfderiv (𝓡∂ 4) (𝓡∂ 4) j' z (J₂ z v)) :
    IsAlmostComplexFamilyOn oX U fun _ => J := by
  refine ⟨fun q hq => ?_, fun t ht x hx => ?_⟩
  · refine ((continuousWithinAt_piece ho hj hji hJ₁ e₁ q hq).union
      (continuousWithinAt_piece ho' hj' hji' hJ₂ e₂ q hq)).mono fun p hp => ?_
    rcases hcover.ge (mem_univ p.2.1) with h | h
    · exact Or.inl ⟨hp, h⟩
    · exact Or.inr ⟨hp, h⟩
  · rcases hcover.ge (mem_univ x) with ⟨z, rfl⟩ | ⟨z, rfl⟩
    · obtain ⟨h1, h2⟩ := hJ₁.2 t ht z hx
      exact structure_of_intertwined ho h1 h2 (e₁ z hx)
    · obtain ⟨h1, h2⟩ := hJ₂.2 t ht z hx
      exact structure_of_intertwined ho' h1 h2 (e₂ z hx)

end FurtherProofs.DInvariant.FloerAnalysis

end
