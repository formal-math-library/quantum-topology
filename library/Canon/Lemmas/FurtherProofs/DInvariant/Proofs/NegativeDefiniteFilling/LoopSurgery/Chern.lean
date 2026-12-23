import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.NegativeDefiniteFilling.ChernClass.ChernSquare
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.NegativeDefiniteFilling.PlaneFamily.Linking

/-!
# First Chern classes under partial local diffeomorphisms

A map `h : X → X'` which on an open set `U` off the punctures is a local diffeomorphism, and
carries a structure joined on `U` by a family to that of a pair of `X` to that of a pair of `X'`,
matches the first Chern classes of the pairs on `U`: under immersions of `X` and `X'` the graphs of
the differential link the two families of planes.  The rational images match with them.

## Main results

* `FurtherProofs.DInvariant.FloerAnalysis.AlmostComplexPair.map_isChernClass_eq`.
* `FurtherProofs.DInvariant.FloerAnalysis.AlmostComplexPair.map_isRationalImage_eq`.
-/

open scoped Manifold ContDiff Bundle

open Set TopologicalSpace AlgebraicTopology FurtherProofs.DInvariant.AlgebraicTopology

noncomputable section

namespace FurtherProofs.DInvariant.FloerAnalysis

open _root_.FloerAnalysis

open FurtherProofs.DInvariant

/-- Rational images of integral classes with equal pull-backs have equal pull-backs. -/
theorem IsRationalImage.map_eq_map {X X' Z : Type} [TopologicalSpace X] [TopologicalSpace X']
    [TopologicalSpace Z] {g : C(Z, X)} {f : C(Z, X')}
    {c : relativeCohomology ℤ X ℤ (∅ : Set X) 2} {c' : relativeCohomology ℤ X' ℤ (∅ : Set X') 2}
    {d : relativeCohomology ℚ X ℚ (∅ : Set X) 2} {d' : relativeCohomology ℚ X' ℚ (∅ : Set X') 2}
    (hd : IsRationalImage c d) (hd' : IsRationalImage c' d')
    (h : singularCohomologyB.map ℤ ℤ 2 g (relativeCohomology.forget ℤ X ℤ ∅ 2 c) =
      singularCohomologyB.map ℤ ℤ 2 f (relativeCohomology.forget ℤ X' ℤ ∅ 2 c')) :
    singularCohomologyB.map ℚ ℚ 2 g (relativeCohomology.forget ℚ X ℚ ∅ 2 d) =
      singularCohomologyB.map ℚ ℚ 2 f (relativeCohomology.forget ℚ X' ℚ ∅ 2 d') := by
  have e : relativeCohomology.map ℤ ℤ 2 g (mapsTo_empty _ _) c =
      relativeCohomology.map ℤ ℤ 2 f (mapsTo_empty (f : Z → X') (∅ : Set X')) c' :=
    relativeCohomology.forget_injective_of_eq_empty ℤ ℤ rfl 2
      (by rwa [relativeCohomology.forget_map, relativeCohomology.forget_map])
  have e' : relativeCohomology.map ℚ ℚ 2 g (mapsTo_empty _ _) d =
      relativeCohomology.map ℚ ℚ 2 f (mapsTo_empty (f : Z → X') (∅ : Set X')) d' :=
    (existsUnique_isRationalImage _).unique (hd.map g) (e ▸ hd'.map f)
  rw [← relativeCohomology.forget_map ℚ ℚ 2 g (mapsTo_empty _ (∅ : Set X)) d,
    ← relativeCohomology.forget_map ℚ ℚ 2 f (mapsTo_empty _ (∅ : Set X')) d', e']

namespace AlmostComplexPair

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X]
  {oX : Manifold.Orientation (𝓡∂ 4) X}
  {X' : Type} [TopologicalSpace X'] [T2Space X'] [CompactSpace X']
  [ChartedSpace (EuclideanHalfSpace 4) X'] [IsManifold (𝓡∂ 4) ∞ X']
  {oX' : Manifold.Orientation (𝓡∂ 4) X'}
  {S : AlmostComplexPair oX} {S' : AlmostComplexPair oX'} {h : X → X'} {U : Set X}
  {H : ℝ → ∀ x : X, TangentSpace (𝓡∂ 4) x →L[ℝ] TangentSpace (𝓡∂ 4) x}

/-- **A local diffeomorphism carrying a structure joined by a family to that of a pair to that of
another pair matches their first Chern classes** on an open set. -/
theorem map_isChernClass_eq (hU : IsOpen U)
    (hh : ∀ x ∈ U, IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ h x)
    (hP : ∀ x ∈ U, x ∉ S.punctures) (hP' : ∀ x ∈ U, h x ∉ S'.punctures)
    (hH : IsAlmostComplexFamilyOn oX U H) (hH₀ : ∀ x ∈ U, H 0 x = S.J x)
    (hH₁ : ∀ x ∈ U, ∀ v, mfderiv (𝓡∂ 4) (𝓡∂ 4) h x (H 1 x v) =
      S'.J (h x) (mfderiv (𝓡∂ 4) (𝓡∂ 4) h x v))
    {f : C(U, X')} (hf : ∀ x : U, f x = h x)
    {c : relativeCohomology ℤ X ℤ (∅ : Set X) 2} {c' : relativeCohomology ℤ X' ℤ (∅ : Set X') 2}
    (hc : S.IsChernClass c) (hc' : S'.IsChernClass c') :
    singularCohomologyB.map ℤ ℤ 2 (subsetInclusion U) (relativeCohomology.forget ℤ X ℤ ∅ 2 c) =
      singularCohomologyB.map ℤ ℤ 2 f (relativeCohomology.forget ℤ X' ℤ ∅ 2 c') := by
  have : SecondCountableTopology (EuclideanHalfSpace 4) :=
    inferInstanceAs (SecondCountableTopology {x : EuclideanSpace ℝ (Fin 4) // 0 ≤ x 0})
  have : SecondCountableTopology X :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 4) X
  have : SecondCountableTopology X' :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 4) X'
  obtain ⟨n, ι, hι, -, hinj⟩ := exists_embedding_euclidean_of_compact (I := 𝓡∂ 4) (M := X)
  obtain ⟨m, ι', hι', -, hinj'⟩ := exists_embedding_euclidean_of_compact (I := 𝓡∂ 4) (M := X')
  rw [S.isChernClass_iff hι hinj] at hc
  rw [S'.isChernClass_iff hι' hinj'] at hc'
  let r : C(↥U, ↥(S.punctures : Set X)ᶜ) := inclusionMap hP
  let r' : C(↥U, ↥(S'.punctures : Set X')ᶜ) :=
    ⟨fun x => ⟨h x, hP' x x.2⟩, (f.continuous.congr hf).subtype_mk _⟩
  have hf' : f =
      (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(S'.punctures : Set X')ᶜ, X')).comp r' :=
    ContinuousMap.ext hf
  have hr : subsetInclusion U =
      (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(S.punctures : Set X)ᶜ, X)).comp r := rfl
  -- the differential at a point of `U` is bijective and continuous in the vector
  have hbij : ∀ x ∈ U, Function.Bijective (mfderiv (𝓡∂ 4) (𝓡∂ 4) h x) := fun x hx =>
    ((hh x hx).mfderivToContinuousLinearEquiv (by simp)).bijective
  have hcm : ContMDiffOn (𝓡∂ 4) (𝓡∂ 4) 1 h U := fun x hx =>
    (((hh x hx).contMDiffAt).of_le (by simp)).contMDiffWithinAt
  have htm : ∀ p : TangentBundle (𝓡∂ 4) X, p.1 ∈ U →
      ContinuousAt (tangentMap (𝓡∂ 4) (𝓡∂ 4) h) p := fun p hp => by
    have hopen : IsOpen (Bundle.TotalSpace.proj ⁻¹' U : Set (TangentBundle (𝓡∂ 4) X)) :=
      hU.preimage (FiberBundle.continuous_proj _ _)
    refine ((hcm.continuousOn_tangentMapWithin le_rfl hU.uniqueMDiffOn).continuousAt
      (hopen.mem_nhds hp)).congr ?_
    filter_upwards [hopen.mem_nhds hp] with q hq
    simp only [tangentMapWithin, tangentMap, mfderivWithin_of_isOpen hU hq]
  let Γ : ↥U → Set ((Fin n → ℂ) × (Fin m → ℂ)) := fun x =>
    range fun v : TangentSpace (𝓡∂ 4) (x : X) =>
      (complexifiedDiff ι (H 1 x) v, S'.complexDiff ι' (h x) (mfderiv (𝓡∂ 4) (𝓡∂ 4) h x v))
  have hsq : ∀ (y : ↥U) v, H 1 y (H 1 y v) = -v := fun y =>
    (hH.2 1 (right_mem_Icc.2 zero_le_one) y y.2).1
  have hcont : ∀ (σ : ∀ y : ↥U, TangentSpace (𝓡∂ 4) (y : X)) (y : ↥U),
      ContinuousAt (fun y : ↥U => (⟨(y : X), σ y⟩ : TangentBundle (𝓡∂ 4) X)) y →
        ContinuousAt (fun y : ↥U => (⟨(y : X), H 1 y (σ y)⟩ : TangentBundle (𝓡∂ 4) X)) y :=
    fun _ _ => hH.continuousAt_apply continuous_const (fun _ => right_mem_Icc.2 zero_le_one)
      fun y : ↥U => y.2
  have key : singularCohomologyB.map ℤ ℤ 2 r ((S.planeFamily ι hι hinj).chernClass ℤ) =
      singularCohomologyB.map ℤ ℤ 2 r' ((S'.planeFamily ι' hι' hinj').chernClass ℤ) := by
    have e0 : hH.planeFamily 0 hι hinj = (S.planeFamily ι hι hinj).comap r :=
      PlaneFamily.eq_of_plane (funext fun x => by
        show range (complexifiedDiff ι (H ((0 : unitInterval) : ℝ) x)) =
          range (complexifiedDiff ι (S.J x))
        rw [Icc.coe_zero, hH₀ x x.2])
    rw [← PlaneFamily.chernClass_comap, ← PlaneFamily.chernClass_comap, ← e0,
      hH.chernClass_planeFamily hι hinj]
    refine PlaneFamily.chernClass_eq_of_linked _ _ Γ (fun x => ?_) (fun x => ?_) fun x => ?_
    · rw [← range_comp]
      show range (complexifiedDiff ι (H ((1 : unitInterval) : ℝ) x)) = _
      rw [Icc.coe_one]
      rfl
    · rw [← range_comp]
      exact ((hbij x x.2).2.range_comp (S'.complexDiff ι' (h x))).symm
    obtain ⟨V, s, s', hV, hxV, hs, hs', hne⟩ := exists_frame_fields
      (fun y : ↥U => H 1 y) hsq hcont continuous_subtype_val hι hinj x
    have hg : ∀ {σ : ∀ y : ↥U, TangentSpace (𝓡∂ 4) (y : X)} {y : ↥U},
        ContinuousAt (fun y : ↥U => (⟨(y : X), σ y⟩ : TangentBundle (𝓡∂ 4) X)) y →
          ContinuousAt (fun y : ↥U =>
            S'.complexDiff ι' (h y) (mfderiv (𝓡∂ 4) (𝓡∂ 4) h y (σ y))) y := fun {σ y} hσ =>
      S'.continuousAt_complexDiff hι' (b := fun y : ↥U => h y)
        (f := fun y => mfderiv (𝓡∂ 4) (𝓡∂ 4) h y (σ y)) (fun y => hP' y y.2)
        ((htm _ y.2).comp hσ)
    refine ⟨V, hV, hxV, fun y => complexifiedDiff ι (H 1 y) (s y),
      fun y => complexifiedDiff ι (H 1 y) (s' y),
      fun y => S'.complexDiff ι' (h y) (mfderiv (𝓡∂ 4) (𝓡∂ 4) h y (s y)),
      fun y => S'.complexDiff ι' (h y) (mfderiv (𝓡∂ 4) (𝓡∂ 4) h y (s' y)),
      ⟨fun y hy => (continuousAt_complexifiedDiff (J := fun y : ↥U => H 1 y) hι (hs y hy)
          (hcont _ _ (hs y hy))).continuousWithinAt,
        fun y hy => (continuousAt_complexifiedDiff (J := fun y : ↥U => H 1 y) hι (hs' y hy)
          (hcont _ _ (hs' y hy))).continuousWithinAt,
        fun y hy => (hg (hs y hy)).continuousWithinAt,
        fun y hy => (hg (hs' y hy)).continuousWithinAt⟩, fun y hy => ?_⟩
    have hcomb : ∀ z : ℂ × ℂ, S'.complexDiff ι' (h y)
        (mfderiv (𝓡∂ 4) (𝓡∂ 4) h y (combThrough (H 1 y) (s y) (s' y) z)) =
        z.1 • S'.complexDiff ι' (h y) (mfderiv (𝓡∂ 4) (𝓡∂ 4) h y (s y)) +
          z.2 • S'.complexDiff ι' (h y) (mfderiv (𝓡∂ 4) (𝓡∂ 4) h y (s' y)) := fun z => by
      rw [← S'.complexDiff_complexComb (hP' y y.2)]
      simp only [combThrough, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_smul, hH₁ y y.2]
    have hbc := bijective_combThrough (hsq y) (hne y hy)
    refine ⟨hne y hy, plucker_ne_zero_iff.2 fun a b hab => ?_, ?_⟩
    · rw [← hcomb (a, b)] at hab
      have h0 := (hbij y y.2).1 ((S'.complexDiff_injective hinj' _
        (hab.trans (map_zero _).symm)).trans
        (map_zero _).symm)
      exact Prod.ext_iff.1 (hbc.1 (h0.trans (map_zero _).symm))
    · refine (hbc.2.range_comp _).symm.trans (congrArg range (funext fun z => ?_))
      exact Prod.ext (complexifiedDiff_combThrough (hsq y) _ _ z) (hcomb z)
  rw [hr, hf', singularCohomologyB.map_comp, singularCohomologyB.map_comp, LinearMap.comp_apply,
    LinearMap.comp_apply, hc, hc']
  exact key

/-- **Their rational images match as well.** -/
theorem map_isRationalImage_eq (hU : IsOpen U)
    (hh : ∀ x ∈ U, IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ h x)
    (hP : ∀ x ∈ U, x ∉ S.punctures) (hP' : ∀ x ∈ U, h x ∉ S'.punctures)
    (hH : IsAlmostComplexFamilyOn oX U H) (hH₀ : ∀ x ∈ U, H 0 x = S.J x)
    (hH₁ : ∀ x ∈ U, ∀ v, mfderiv (𝓡∂ 4) (𝓡∂ 4) h x (H 1 x v) =
      S'.J (h x) (mfderiv (𝓡∂ 4) (𝓡∂ 4) h x v))
    {f : C(U, X')} (hf : ∀ x : U, f x = h x)
    {c : relativeCohomology ℤ X ℤ (∅ : Set X) 2} {c' : relativeCohomology ℤ X' ℤ (∅ : Set X') 2}
    (hc : S.IsChernClass c) (hc' : S'.IsChernClass c')
    {d : relativeCohomology ℚ X ℚ (∅ : Set X) 2} {d' : relativeCohomology ℚ X' ℚ (∅ : Set X') 2}
    (hd : IsRationalImage c d) (hd' : IsRationalImage c' d') :
    singularCohomologyB.map ℚ ℚ 2 (subsetInclusion U) (relativeCohomology.forget ℚ X ℚ ∅ 2 d) =
      singularCohomologyB.map ℚ ℚ 2 f (relativeCohomology.forget ℚ X' ℚ ∅ 2 d') :=
  hd.map_eq_map hd' (map_isChernClass_eq hU hh hP hP' hH hH₀ hH₁ hf hc hc')

end AlmostComplexPair

end FurtherProofs.DInvariant.FloerAnalysis

end
