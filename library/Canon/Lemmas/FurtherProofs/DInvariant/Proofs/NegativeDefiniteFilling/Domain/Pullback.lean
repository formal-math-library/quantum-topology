import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.NegativeDefiniteFilling.ChernClass.Invariance

/-!
# Pairs on a domain

Let `j` be an injective smooth map of four-manifolds with boundary which preserves orientation,
as the inclusion of a closed domain does.  A pair `(J, P)` with no point of `P` on the image of
the boundary is pulled back to a pair, whose first Chern class is the pulled back class.

## Main definitions

* `FurtherProofs.DInvariant.FloerAnalysis.AlmostComplexPair.pullback`: the pair on the domain.

## Main results

* `FurtherProofs.DInvariant.FloerAnalysis.AlmostComplexPair.IsChernClass.pullback`: naturality of
  the first Chern class. -/

open scoped Manifold ContDiff Topology

open Set Filter Function Module AlgebraicTopology FurtherProofs.DInvariant.AlgebraicTopology

noncomputable section

namespace FurtherProofs.DInvariant.FloerAnalysis

open _root_.FloerAnalysis

open FurtherProofs.DInvariant

variable {X Y : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X] [TopologicalSpace Y] [ChartedSpace (EuclideanHalfSpace 4) Y]
  [IsManifold (𝓡∂ 4) ∞ Y] {oX : Manifold.Orientation (𝓡∂ 4) X}
  {oY : Manifold.Orientation (𝓡∂ 4) Y} {j : Y → X}

/-- The differential of a map which preserves orientation is invertible. -/
theorem isInvertible_mfderiv_of_preserves (ho : oY.Preserves oX j) (y : Y) :
    (mfderiv (𝓡∂ 4) (𝓡∂ 4) j y).IsInvertible := by
  obtain ⟨A, hA, -⟩ := Manifold.Orientation.preserves_iff_forall_preservesAt.1 ho y
  have : T2Space (TangentSpace (𝓡∂ 4) y) :=
    inferInstanceAs (T2Space (EuclideanSpace ℝ (Fin 4)))
  have : T2Space (TangentSpace (𝓡∂ 4) (j y)) :=
    inferInstanceAs (T2Space (EuclideanSpace ℝ (Fin 4)))
  have : FiniteDimensional ℝ (TangentSpace (𝓡∂ 4) y) :=
    inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 4)))
  exact ⟨A.toContinuousLinearEquiv, ContinuousLinearMap.ext fun v => hA v⟩

/-- The endomorphisms `J` of the tangent spaces of the target, read on the source. -/
def pullbackJ (j : Y → X) (J : ∀ x : X, TangentSpace (𝓡∂ 4) x →L[ℝ] TangentSpace (𝓡∂ 4) x)
    (y : Y) : TangentSpace (𝓡∂ 4) y →L[ℝ] TangentSpace (𝓡∂ 4) y :=
  (mfderiv (𝓡∂ 4) (𝓡∂ 4) j y).inverse ∘L J (j y) ∘L mfderiv (𝓡∂ 4) (𝓡∂ 4) j y

variable (ho : oY.Preserves oX j)

include ho

/-- The differential carries the endomorphism read on the source to the one of the target. -/
theorem mfderiv_pullbackJ (J : ∀ x : X, TangentSpace (𝓡∂ 4) x →L[ℝ] TangentSpace (𝓡∂ 4) x)
    (y : Y) (v : TangentSpace (𝓡∂ 4) y) :
    mfderiv (𝓡∂ 4) (𝓡∂ 4) j y (pullbackJ j J y v) = J (j y) (mfderiv (𝓡∂ 4) (𝓡∂ 4) j y v) :=
  (isInvertible_mfderiv_of_preserves ho y).self_apply_inverse _

/-- A lift of a continuous family of vectors by the differential is continuous. -/
theorem continuousWithinAt_lift_mfderiv (hj : ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ j) {Z : Type*}
    [TopologicalSpace Z] {b : Z → Y} {f : ∀ z, TangentSpace (𝓡∂ 4) (b z)} {s : Set Z} {z₀ : Z}
    (hb : ContinuousWithinAt b s z₀)
    (hf : ContinuousWithinAt (fun z => (⟨j (b z), mfderiv (𝓡∂ 4) (𝓡∂ 4) j (b z) (f z)⟩ :
      TangentBundle (𝓡∂ 4) X)) s z₀) :
    ContinuousWithinAt (fun z => (⟨b z, f z⟩ : TangentBundle (𝓡∂ 4) Y)) s z₀ := by
  obtain ⟨-, hf'⟩ := (FiberBundle.continuousWithinAt_totalSpace _ _).1 hf
  refine (FiberBundle.continuousWithinAt_totalSpace _ _).2 ⟨hb, ?_⟩
  set y₀ := b z₀
  set eY := trivializationAt (EuclideanSpace ℝ (Fin 4)) (TangentSpace (𝓡∂ 4) : Y → Type) y₀
  set eX := trivializationAt (EuclideanSpace ℝ (Fin 4)) (TangentSpace (𝓡∂ 4) : X → Type) (j y₀)
  set L := inTangentCoordinates (𝓡∂ 4) (𝓡∂ 4) id j (mfderiv (𝓡∂ 4) (𝓡∂ 4) j) y₀
  have hL : ContinuousAt L y₀ :=
    ((hj y₀).mfderiv_const (m := 0) (WithTop.coe_le_coe.2 le_top)).continuousAt
  have hy : y₀ ∈ eY.baseSet := FiberBundle.mem_baseSet_trivializationAt' _
  have hx : j y₀ ∈ eX.baseSet := FiberBundle.mem_baseSet_trivializationAt' _
  obtain ⟨A, hA⟩ := isInvertible_mfderiv_of_preserves ho y₀
  have hinv : ContinuousAt (fun y => (L y).inverse) y₀ := by
    have e : L y₀ = ((((eY.continuousLinearEquivAt ℝ y₀ hy).symm.trans A).trans
        (eX.continuousLinearEquivAt ℝ (j y₀) hx)) : _ →L[ℝ] _) := by
      refine (ContinuousLinearMap.inCoordinates_eq hy hx).trans (ContinuousLinearMap.ext fun v => ?_)
      simp [← hA]
      rfl
    show ContinuousAt (ContinuousLinearMap.inverse ∘ L) y₀
    refine ContinuousAt.comp ?_ hL
    rw [e]
    exact (contDiffAt_map_inverse (n := 0) _).continuousAt
  have key : ∀ z, b z ∈ eY.baseSet → j (b z) ∈ eX.baseSet →
      (eY ⟨b z, f z⟩).2 =
        (L (b z)).inverse (eX ⟨j (b z), mfderiv (𝓡∂ 4) (𝓡∂ 4) j (b z) (f z)⟩).2 := by
    intro z hzy hzx
    obtain ⟨B, hB⟩ := isInvertible_mfderiv_of_preserves ho (b z)
    have e : L (b z) = ((((eY.continuousLinearEquivAt ℝ (b z) hzy).symm.trans B).trans
        (eX.continuousLinearEquivAt ℝ (j (b z)) hzx)) : _ →L[ℝ] _) := by
      refine (ContinuousLinearMap.inCoordinates_eq hzy hzx).trans (ContinuousLinearMap.ext fun v => ?_)
      simp [← hB]
      rfl
    rw [e, ContinuousLinearMap.inverse_equiv]
    simp [← hB, eX.symm_apply_apply_mk hzx]
  refine ((hinv.comp_continuousWithinAt hb).clm_apply hf').congr_of_eventuallyEq ?_ ?_
  · filter_upwards [hb.preimage_mem_nhdsWithin (eY.open_baseSet.mem_nhds hy),
      hb.preimage_mem_nhdsWithin ((hj.continuous.continuousAt (x := y₀)).preimage_mem_nhds
        (eX.open_baseSet.mem_nhds hx))] with z hzy hzx
    exact key z hzy hzx
  · exact key z₀ hy hx

namespace AlmostComplexPair

open _root_.FloerAnalysis.AlmostComplexPair

/-- **The pair on a domain**: for an injective smooth map which preserves orientation and takes
no boundary point to the set `P`, the pair read on the source. -/
def pullback (S : AlmostComplexPair oX) (hji : Injective j) (hj : ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ j)
    (hP : ∀ y, j y ∈ S.punctures → (𝓡∂ 4).IsInteriorPoint y) : AlmostComplexPair oY where
  punctures := S.punctures.preimage j hji.injOn
  isInterior y hy := hP y (Finset.mem_preimage.1 hy)
  J := pullbackJ j S.J
  eq_zero y hy := by simp [pullbackJ, S.eq_zero _ (Finset.mem_preimage.1 hy)]
  isAlmostComplex := by
    refine ⟨?_, fun t ht y hy => ?_⟩
    · intro p hp
      refine continuousWithinAt_lift_mfderiv ho hj
        (b := fun q : ℝ × TangentBundle (𝓡∂ 4) Y => q.2.1)
        (FiberBundle.continuous_proj _ _ |>.comp continuous_snd).continuousWithinAt ?_
      simp only [mfderiv_pullbackJ ho]
      have h1 : ContinuousWithinAt (fun q : ℝ × TangentBundle (𝓡∂ 4) Y =>
          (q.1, tangentMap (𝓡∂ 4) (𝓡∂ 4) j q.2))
          (Icc 0 1 ×ˢ (Bundle.TotalSpace.proj ⁻¹' (↑(S.punctures.preimage j hji.injOn))ᶜ)) p :=
        (continuous_fst.prodMk
          ((hj.continuous_tangentMap (by simp)).comp continuous_snd)).continuousWithinAt
      exact Filter.Tendsto.comp (S.isAlmostComplex.1 (p.1, tangentMap (𝓡∂ 4) (𝓡∂ 4) j p.2)
          ⟨hp.1, fun h => hp.2 (Finset.mem_preimage.2 h)⟩)
        (tendsto_nhdsWithin_iff.2 ⟨h1.tendsto, eventually_nhdsWithin_of_forall
          fun q hq => ⟨hq.1, fun h => hq.2 (Finset.mem_preimage.2 h)⟩⟩)
    · have hx : j y ∉ S.punctures := fun h => hy (Finset.mem_preimage.2 h)
      obtain ⟨hsq, hor⟩ := S.isAlmostComplex.2 t ht (j y) hx
      have hd := mfderiv_pullbackJ ho S.J y
      have hinj := (isInvertible_mfderiv_of_preserves ho y).injective
      refine ⟨fun v => hinj ?_, fun b h1 h3 => ?_⟩
      · rw [hd, hd, hsq, map_neg]
      obtain ⟨A, hA, hAo⟩ := Manifold.Orientation.preserves_iff_forall_preservesAt.1 ho y
      have hb := hor (b.map A) (by simp [hA, h1, hd]) (by simp [hA, h3, hd])
      apply (_root_.Orientation.map (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 4)))) A).injective
      apply (_root_.Orientation.reindex ℝ (TangentSpace (𝓡∂ 4) (j y))
        (finCongr rfl : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 4))) ≃ _)).injective
      refine Eq.trans ?_ hAo.symm
      rw [← hb, finCongr_refl, _root_.Orientation.reindex_refl, Equiv.refl_apply,
        ← Basis.orientation_map]
      congr 1

variable {S : AlmostComplexPair oX} {hji : Injective j} {hj : ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ j}
  {hP : ∀ y, j y ∈ S.punctures → (𝓡∂ 4).IsInteriorPoint y}

/-- The first Chern class is natural for manifolds immersed in a Euclidean space. -/
theorem IsChernClass.pullback_of_immersion [SecondCountableTopology X] [SecondCountableTopology Y]
    {n : ℕ} {ι : X → EuclideanSpace ℝ (Fin n)} (hι : ContMDiff (𝓡∂ 4) (𝓡 n) ∞ ι)
    (hinj : ∀ x, Injective (mfderiv (𝓡∂ 4) (𝓡 n) ι x))
    {c : relativeCohomology ℤ X ℤ (∅ : Set X) 2} (hc : S.IsChernClass c) :
    (S.pullback ho hji hj hP).IsChernClass
      (relativeCohomology.map ℤ ℤ 2 ⟨j, hj.continuous⟩ (mapsTo_empty _ _) c) := by
  have hd : ∀ y, mfderiv (𝓡∂ 4) (𝓡 n) (ι ∘ j) y =
      mfderiv (𝓡∂ 4) (𝓡 n) ι (j y) ∘L mfderiv (𝓡∂ 4) (𝓡∂ 4) j y := fun y =>
    mfderiv_comp y (hι.mdifferentiableAt (by simp)) (hj.mdifferentiableAt (by simp))
  have hinj' : ∀ y, Injective (mfderiv (𝓡∂ 4) (𝓡 n) (ι ∘ j) y) := fun y => by
    rw [hd]
    exact (hinj (j y)).comp (isInvertible_mfderiv_of_preserves ho y).injective
  rw [isChernClass_iff _ (hι.comp hj) hinj']
  rw [isChernClass_iff _ hι hinj] at hc
  let r : C(↥((S.pullback ho hji hj hP).punctures : Set Y)ᶜ, ↥(S.punctures : Set X)ᶜ) :=
    ⟨fun y => ⟨j y.1, fun h => y.2 (show y.1 ∈ S.punctures.preimage j hji.injOn from
        Finset.mem_preimage.2 h)⟩,
      (hj.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have e : ((S.pullback ho hji hj hP).planeFamily (ι ∘ j) (hι.comp hj) hinj') =
      (S.planeFamily ι hι hinj).comap r := by
    refine PlaneFamily.eq_of_plane (funext fun y => ?_)
    show range (complexifiedDiff (ι ∘ j) (pullbackJ j S.J y.1)) =
      range (complexifiedDiff ι (S.J (j y.1)))
    have hcomp : (complexifiedDiff (ι ∘ j) (pullbackJ j S.J y.1) : _ → Fin n → ℂ) =
        complexifiedDiff ι (S.J (j y.1)) ∘ mfderiv (𝓡∂ 4) (𝓡∂ 4) j y.1 := by
      have key : ∀ w, mfderiv (𝓡∂ 4) (𝓡 n) (ι ∘ j) y.1 w =
          mfderiv (𝓡∂ 4) (𝓡 n) ι (j y.1) (mfderiv (𝓡∂ 4) (𝓡∂ 4) j y.1 w) := fun w => by
        rw [hd]
        rfl
      funext v i
      simp [complexifiedDiff, differentialAt]
      erw [key, key, mfderiv_pullbackJ ho]
      rfl
    rw [hcomp]
    exact (isInvertible_mfderiv_of_preserves ho y.1).surjective.range_comp _
  rw [e, PlaneFamily.chernClass_comap, ← hc, relativeCohomology.forget_map]
  rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp, ← LinearMap.comp_apply
    (singularCohomologyB.map ℤ ℤ 2 r), ← singularCohomologyB.map_comp]
  rfl

/-- **The first Chern class is natural.** -/
theorem IsChernClass.pullback [T2Space X] [CompactSpace X] [T2Space Y] [CompactSpace Y]
    {c : relativeCohomology ℤ X ℤ (∅ : Set X) 2} (hc : S.IsChernClass c) :
    (S.pullback ho hji hj hP).IsChernClass
      (relativeCohomology.map ℤ ℤ 2 ⟨j, hj.continuous⟩ (mapsTo_empty _ _) c) := by
  have : SecondCountableTopology (EuclideanHalfSpace 4) :=
    inferInstanceAs (SecondCountableTopology {x : EuclideanSpace ℝ (Fin 4) // 0 ≤ x 0})
  have : SecondCountableTopology X :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 4) X
  have : SecondCountableTopology Y :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 4) Y
  obtain ⟨n, ι, hι, -, hinj⟩ := exists_embedding_euclidean_of_compact (I := 𝓡∂ 4) (M := X)
  exact IsChernClass.pullback_of_immersion ho hι hinj hc

end AlmostComplexPair

end FurtherProofs.DInvariant.FloerAnalysis

end
