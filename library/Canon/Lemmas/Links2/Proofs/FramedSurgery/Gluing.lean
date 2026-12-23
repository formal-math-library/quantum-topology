/-
Surgery on framed links: the gluings of the proofs and the official relation.
-/
import Canon.Bridge.Proofs.Clasper.GluingRegluing
import Canon.Lemmas.Manifold.Surgery.LocalDiffeomorph
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.ExchangeCircles

/-!
# Surgery on framed links in the two forms

Surgery on a framed link of an oriented manifold is a relation in both parts of the library.  The proofs use
`Canon.IsFramedSurgeryGluing`: the link is given by disjoint open tubes `τ i : S¹ × ℂ → M`, the
result by open tubes `σ i : S¹ × ℂ → N` and a map `ψ : M → N` of the complement of the link.  The
official `Clasper.IsFramedSurgery` has solid tori `κ i : ℝ × ℂ → M`, `ν i : ℝ × ℂ → N` on the unit
disc, with an angle as first coordinate.  This file reads the tubes on `ℝ × ℂ`, the new ones with
the angle run backwards, and compares the two relations for all families of tubes.

## Main results

* `Published2.Links.FramedSurgery.isFramedSurgeryGluing_iff`: the comparison.
-/

noncomputable section

open Set Topology Metric Filter Module
open scoped Manifold ContDiff

namespace Published2.Links.FramedSurgery

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {J : ModelWithCorners ℝ E H} {E' H' : Type*} [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [TopologicalSpace H'] {J' : ModelWithCorners ℝ E' H'}
  {M N : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold J ∞ M]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J' ∞ N] {ι : Type*}
  {o : Manifold.Orientation J M} {o' : Manifold.Orientation J' N}

/-- The angle and the disc coordinate as a local diffeomorphism onto the solid torus. -/
theorem isLocalDiffeomorphAt_expProd (q : ℝ × ℂ) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞
      (fun p : ℝ × ℂ => (Circle.exp p.1, p.2)) q := by
  have h : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞
      (Prod.map Circle.exp id) q :=
    (Knot.isLocalDiffeomorphAt_circleExp q.1).prodMap
      ((Diffeomorph.refl 𝓘(ℝ, ℂ) ℂ ∞).isLocalDiffeomorph q.2)
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
  exact h

omit [FiniteDimensional ℝ E] [IsManifold J ∞ M] in
/-- A map of the open solid torus is a local diffeomorphism at a point exactly when its form on
`ℝ × ℂ` is one at the angles of that point. -/
theorem isLocalDiffeomorphAt_solidTorusCover_iff {τ : Circle × ℂ → M} {q : ℝ × ℂ} :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) J ∞ (Canon.solidTorusCover τ) q ↔
      IsLocalDiffeomorphAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) J ∞ τ (Circle.exp q.1, q.2) :=
  ⟨fun h => Manifold.isLocalDiffeomorphAt_of_comp_right
      (j := fun p : ℝ × ℂ => (Circle.exp p.1, p.2)) (isLocalDiffeomorphAt_expProd q) h,
    fun h => (isLocalDiffeomorphAt_expProd q).comp J M h⟩

/-- The angle run backwards and the disc coordinate as a local diffeomorphism onto the solid
torus. -/
theorem isLocalDiffeomorphAt_expNegProd (q : ℝ × ℂ) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞
      (fun p : ℝ × ℂ => (Circle.exp (-p.1), p.2)) q :=
  (((ContinuousLinearEquiv.neg ℝ (M := ℝ)).prodCongr
    (ContinuousLinearEquiv.refl ℝ ℂ)).toDiffeomorph.isLocalDiffeomorph q).comp _ _
      (isLocalDiffeomorphAt_expProd _)

omit [FiniteDimensional ℝ E] [IsManifold J ∞ M] in
/-- A map of the open solid torus is a local diffeomorphism at a point exactly when its form on
`ℝ × ℂ` with the angle run backwards is one at the angles of that point. -/
theorem isLocalDiffeomorphAt_reversedCover_iff {τ : Circle × ℂ → M} {q : ℝ × ℂ} :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) J ∞ (Manifold3.reversedCover τ) q ↔
      IsLocalDiffeomorphAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) J ∞ τ (Circle.exp (-q.1), q.2) :=
  ⟨fun h => Manifold.isLocalDiffeomorphAt_of_comp_right
      (j := fun p : ℝ × ℂ => (Circle.exp (-p.1), p.2)) (isLocalDiffeomorphAt_expNegProd q) h,
    fun h => (isLocalDiffeomorphAt_expNegProd q).comp J M h⟩

/-- The condition on frames of `Canon.IsOrientedTube` says that the tube read on `ℝ × ℂ` preserves
orientation. -/
theorem exists_isPositiveFrame_iff {τ : Circle × ℂ → M}
    (hτ : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) J ∞ τ) (v : EuclideanSpace ℝ (Fin 3)) :
    (∃ h : finrank ℝ E = 3,
      Canon.IsPositiveFrame (o.toOther.orient (τ (Canon.solidTorusCoord v))) fun i =>
        Canon.differential (𝓡 3) J (τ ∘ Canon.solidTorusCoord) v
          (EuclideanSpace.single (Fin.cast h i) 1)) ↔
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex).PreservesAt o
        (Canon.solidTorusCover τ) (Knot.Tube.realComplexCoord v) := by
  set q := Knot.Tube.realComplexCoord v with hq
  have hloc : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) J ∞ (Canon.solidTorusCover τ) q :=
    isLocalDiffeomorphAt_solidTorusCover_iff.2 (hτ _)
  have hcomp : τ ∘ Canon.solidTorusCoord = Canon.solidTorusCover τ ∘ Knot.Tube.realComplexCoord :=
    funext fun w => by
      simp [Canon.solidTorusCoord, Canon.solidTorusCover, Knot.Tube.realComplexCoord_apply]
  have hstd : Canon.IsPositiveFrame Manifold3.stdOrientationRealComplex
      (Manifold3.realComplexBasis.reindex
        (finCongr Manifold3.finrank_real_prod_complex.symm)) := by
    rw [Manifold3.stdOrientationRealComplex_eq]
    exact Canon.isPositiveFrame_orientation_self _
  have hd : mfderiv (𝓡 3) J (Canon.solidTorusCover τ ∘ Knot.Tube.realComplexCoord) v =
      (mfderiv 𝓘(ℝ, ℝ × ℂ) J (Canon.solidTorusCover τ) q).comp
        (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℂ) Knot.Tube.realComplexCoord v) :=
    mfderiv_comp v (hloc.mdifferentiableAt (by simp))
      (Knot.Tube.realComplexCoord.contMDiff.contMDiffAt.mdifferentiableAt one_ne_zero)
  have hframe : ∀ (h : finrank ℝ E = 3) (i : Fin (finrank ℝ E)),
      Canon.differential (𝓡 3) J (τ ∘ Canon.solidTorusCoord) v
          (EuclideanSpace.single (Fin.cast h i) 1) =
        Canon.frameMap (Canon.differential 𝓘(ℝ, ℝ × ℂ) J (Canon.solidTorusCover τ) q).toLinearMap
          (h.trans Manifold3.finrank_real_prod_complex.symm)
          (Manifold3.realComplexBasis.reindex
            (finCongr Manifold3.finrank_real_prod_complex.symm)) i := by
    intro h i
    rw [hcomp]
    change mfderiv (𝓡 3) J (Canon.solidTorusCover τ ∘ Knot.Tube.realComplexCoord) v _ = _
    rw [hd, mfderiv_eq_fderiv, Knot.Tube.realComplexCoord.fderiv]
    refine congrArg (mfderiv 𝓘(ℝ, ℝ × ℂ) J (Canon.solidTorusCover τ) q) ?_
    simp only [Basis.reindex_apply, finCongr_symm, finCongr_apply, Fin.cast_cast]
    generalize Fin.cast _ i = j
    refine (Knot.Tube.realComplexCoord_apply _).trans ?_
    fin_cases j <;>
      simp [Manifold3.realComplexBasis_zero, Manifold3.realComplexBasis_one,
        Manifold3.realComplexBasis_two, Complex.ext_iff]
  have hpt : τ (Canon.solidTorusCoord v) = Canon.solidTorusCover τ q := congrFun hcomp v
  rw [Manifold.Orientation.preservesAt_iff_other]
  constructor
  · rintro ⟨h, hfr⟩
    rw [funext (hframe h), hpt] at hfr
    refine (Canon.preservesOrientation_or_neg (E := ℝ × ℂ) (F := E)
      (A := (Canon.differential 𝓘(ℝ, ℝ × ℂ) J (Canon.solidTorusCover τ) q).toLinearMap)
      (hloc.mfderivToContinuousLinearEquiv (by simp)).bijective _ _).resolve_right fun hneg => ?_
    exact hfr.not_neg ((hneg.2 _).1 hstd)
  · rintro ⟨h, hfr⟩
    refine ⟨h.trans Manifold3.finrank_real_prod_complex, ?_⟩
    rw [funext (hframe _), hpt]
    exact (hfr _).1 hstd

/-- An oriented tube read on `ℝ × ℂ` preserves orientation. -/
theorem preservesAt_solidTorusCover {K : Set M} {τ : Circle × ℂ → M}
    (h : Canon.IsOrientedTube o.toOther K τ) (q : ℝ × ℂ) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex).PreservesAt o
      (Canon.solidTorusCover τ) q := by
  have hq : Knot.Tube.realComplexCoord !₂[q.1, q.2.re, q.2.im] = q := by
    rw [Knot.Tube.realComplexCoord_apply]
    simp
  have h1 := (exists_isPositiveFrame_iff h.isLocalDiffeomorph !₂[q.1, q.2.re, q.2.im]).1
    (h.orientation _)
  rwa [hq] at h1

/-- A framed link given by tubes on the circle gives framed solid tori on `ℝ × ℂ`. -/
theorem isFramedTubes {τ : ι → Circle × ℂ → M} (h : Canon.IsFramedLinkTubes o.toOther τ) :
    Clasper.IsFramedTubes o fun i => Canon.solidTorusCover (τ i) := by
  refine ⟨h.finite, fun i q _ => (isLocalDiffeomorphAt_solidTorusCover_iff.2
    ((h.tube i).isLocalDiffeomorph _)).contMDiffAt.contMDiffWithinAt,
    fun i q _ => preservesAt_solidTorusCover (h.tube i) q, fun i j q _ q' _ => ⟨fun hq => ?_, ?_⟩⟩
  · have hij : i = j := by
      by_contra hne
      exact disjoint_left.1 (h.disjoint hne) ⟨_, rfl⟩ ⟨_, hq.symm⟩
    subst hij
    have hp := (h.tube i).isOpenEmbedding.injective hq
    exact ⟨rfl, (Prod.ext_iff.1 hp).2, (Canon.circleExp_eq_iff_cexp _ _).1 (Prod.ext_iff.1 hp).1⟩
  · rintro ⟨rfl, h2, he⟩
    exact congrArg (τ i) (Prod.ext ((Canon.circleExp_eq_iff_cexp _ _).2 he) h2)

/-- The exchange of the two circles, with the first one run backwards, read on `ℝ × ℂ` near the
point `(0, 1)`. -/
def exchangeCoord (q : ℝ × ℂ) : ℝ × ℂ :=
  ((Complex.log q.2).im, Complex.exp (((Complex.log q.2).re : ℂ) - q.1 * Complex.I))

/-- The local form of the exchange gives the exchanged point. -/
theorem expProd_exchangeCoord {q : ℝ × ℂ} (hq : q.2 ≠ 0) :
    ((Circle.exp (exchangeCoord q).1, (exchangeCoord q).2) : Circle × ℂ) =
      Canon.exchangeCircles (Circle.exp (-q.1), q.2) := by
  refine Prod.ext ?_ ?_
  · simp [exchangeCoord, Canon.exchangeCircles, Complex.log_im]
  · simp only [exchangeCoord, Canon.exchangeCircles, Complex.log_re, sub_eq_add_neg,
      Complex.exp_add, Circle.coe_exp, Complex.ofReal_neg, neg_mul]
    rw [← Complex.ofReal_exp, Real.exp_log (norm_pos_iff.2 hq)]

/-- The local form of the exchange is differentiable at `(0, 1)` with positive determinant. -/
theorem exists_hasFDerivAt_exchangeCoord : ∃ A : (ℝ × ℂ) →L[ℝ] ℝ × ℂ,
    HasFDerivAt exchangeCoord A ((0 : ℝ), (1 : ℂ)) ∧ 0 < A.det := by
  have hlog : HasFDerivAt (fun q : ℝ × ℂ => Complex.log q.2) (ContinuousLinearMap.snd ℝ ℝ ℂ)
      ((0 : ℝ), (1 : ℂ)) := by
    have h := ((Complex.hasStrictDerivAt_log (x := 1) (by simp)).hasDerivAt.hasFDerivAt
      |>.restrictScalars ℝ)
    exact (HasFDerivAt.comp (g := Complex.log) ((0 : ℝ), (1 : ℂ)) h
      (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℂ))).congr_fderiv
        (ContinuousLinearMap.ext fun v => by simp)
  have h1 := Complex.imCLM.hasFDerivAt.comp ((0 : ℝ), (1 : ℂ)) hlog
  have h2 := (Complex.ofRealCLM.hasFDerivAt.comp ((0 : ℝ), (1 : ℂ))
      (Complex.reCLM.hasFDerivAt.comp ((0 : ℝ), (1 : ℂ)) hlog)).sub
    ((Complex.ofRealCLM.hasFDerivAt.comp ((0 : ℝ), (1 : ℂ))
      (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℂ))).mul_const Complex.I)
  have h3 := h1.prodMk h2.cexp
  refine ⟨_, h3, ?_⟩
  rw [ContinuousLinearMap.det, Manifold3.det_eq_det_matrix]
  simp [Matrix.det_fin_three, Manifold3.realComplexBasis_zero, Manifold3.realComplexBasis_one,
    Manifold3.realComplexBasis_two, Manifold3.realComplexBasis_repr_zero,
    Manifold3.realComplexBasis_repr_one, Manifold3.realComplexBasis_repr_two]

/-- The local form of the exchange is differentiable at `(0, 1)`. -/
theorem differentiableAt_exchangeCoord : DifferentiableAt ℝ exchangeCoord ((0 : ℝ), (1 : ℂ)) :=
  exists_hasFDerivAt_exchangeCoord.choose_spec.1.differentiableAt

/-- The local form of the exchange preserves the orientation of `ℝ × ℂ` at `(0, 1)`. -/
theorem preservesAt_exchangeCoord :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex)
      exchangeCoord (0, 1) := by
  obtain ⟨A, hA, hpos⟩ := exists_hasFDerivAt_exchangeCoord
  exact Manifold.Orientation.preservesAt_ofModel_of_det_pos _ (by rwa [hA.fderiv])

variable {τ : ι → Circle × ℂ → M} {σ : ι → Circle × ℂ → N} {ψ : M → N}

/-- The points of a tube off its core are off all the cores. -/
theorem notMem_iUnion_coreCircle (h : Canon.IsFramedLinkTubes o.toOther τ) (i : ι)
    {p : Circle × ℂ} (hp : p.2 ≠ 0) : τ i p ∈ (⋃ j, Canon.coreCircle (τ j))ᶜ := by
  rw [mem_compl_iff, mem_iUnion]
  rintro ⟨j, hj⟩
  by_cases hij : i = j
  · exact hij ▸ (h.tube i).notMem hp <| hij ▸ hj
  · exact disjoint_left.1 (h.disjoint hij) (mem_range_self p)
      (Canon.coreCircle_subset_range _ hj)

/-- Off its core a tube has a neighbourhood without points of the link. -/
theorem eventually_notMem_coreCircle (h : Canon.IsFramedLinkTubes o.toOther τ) (i : ι)
    {p : Circle × ℂ} (hp : p.2 ≠ 0) :
    ∀ᶠ y in 𝓝 (τ i p), y ∈ (⋃ j, Canon.coreCircle (τ j))ᶜ := by
  have hopen : IsOpen (τ i '' {q | q.2 ≠ 0}) :=
    (h.tube i).isOpenEmbedding.isOpenMap _ (isOpen_ne.preimage continuous_snd)
  filter_upwards [hopen.mem_nhds (mem_image_of_mem _ hp)] with y hy
  obtain ⟨q, hq, rfl⟩ := hy
  exact notMem_iUnion_coreCircle h i hq

/-- A point of a new solid torus off its core is the image of a point of the old one. -/
theorem reversedCover_eq (g : Canon.IsFramedSurgeryGluing o.toOther o'.toOther τ σ ψ) (i : ι)
    {q : ℝ × ℂ} (hq : q.2 ≠ 0) : Manifold3.reversedCover (σ i) q =
      ψ (τ i (Canon.exchangeCircles (Circle.exp (-q.1), q.2))) := by
  have h := g.gluing i (Canon.exchangeCircles (Circle.exp (-q.1), q.2)).1 _
    (Canon.exchangeCircles_snd_ne_zero (p := (Circle.exp (-q.1), q.2)) hq)
  rw [Prod.mk.eta, Canon.exchangeCircles_exchangeCircles (p := (Circle.exp (-q.1), q.2)) hq] at h
  exact h.symm

/-- The new solid tori of a gluing, run backwards and read on `ℝ × ℂ`, preserve orientation. -/
theorem preservesAt_reversedCover (g : Canon.IsFramedSurgeryGluing o.toOther o'.toOther τ σ ψ)
    (i : ι) (q : ℝ × ℂ) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex).PreservesAt o'
      (Manifold3.reversedCover (σ i)) q := by
  refine Manifold.Orientation.PreservesAt.of_isPreconnected_of_isLocalDiffeomorphAt
    (n := ∞) (by simp) isPreconnected_univ
    (fun x _ => isLocalDiffeomorphAt_reversedCover_iff.2 (g.newTube_isLocalDiffeomorph i _))
    (mem_univ ((0 : ℝ), (1 : ℂ))) ?_ (mem_univ q)
  have e0 : exchangeCoord ((0 : ℝ), (1 : ℂ)) = (0, 1) := by simp [exchangeCoord]
  have hT : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) J ∞ (Canon.solidTorusCover (τ i))
      (exchangeCoord (0, 1)) :=
    isLocalDiffeomorphAt_solidTorusCover_iff.2 ((g.link.tube i).isLocalDiffeomorph _)
  have hne : ((Circle.exp (exchangeCoord ((0 : ℝ), (1 : ℂ))).1,
      (exchangeCoord ((0 : ℝ), (1 : ℂ))).2) : Circle × ℂ).2 ≠ 0 := by simp [e0]
  have hψ : MDifferentiableAt J J' ψ (Canon.solidTorusCover (τ i) (exchangeCoord (0, 1))) :=
    (g.contMDiffOn.contMDiffAt (eventually_notMem_coreCircle g.link i hne)).mdifferentiableAt
      (by simp)
  have hψo : o.PreservesAt o' ψ (Canon.solidTorusCover (τ i) (exchangeCoord (0, 1))) :=
    (o.preservesAt_iff_other o' ψ _).2 (g.orientation _ fun j hj =>
      notMem_iUnion_coreCircle g.link i hne (mem_iUnion.2 ⟨j, hj⟩))
  have p1 := Manifold.Orientation.PreservesAt.comp (g := Canon.solidTorusCover (τ i))
    (f := exchangeCoord) (preservesAt_solidTorusCover (g.link.tube i) _) preservesAt_exchangeCoord
    (hT.mdifferentiableAt (by simp)) differentiableAt_exchangeCoord.mdifferentiableAt
  have p2 := Manifold.Orientation.PreservesAt.comp (g := ψ)
    (f := Canon.solidTorusCover (τ i) ∘ exchangeCoord) hψo p1 hψ
    ((hT.mdifferentiableAt (by simp)).comp _ differentiableAt_exchangeCoord.mdifferentiableAt)
  refine p2.congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_ne_fun continuous_snd continuous_const).mem_nhds
    (show (((0 : ℝ), (1 : ℂ)) : ℝ × ℂ).2 ≠ 0 by simp)] with y hy
  rw [reversedCover_eq g i hy, ← expProd_exchangeCoord hy]
  rfl

omit [TopologicalSpace N] in
/-- The points of the core of a new solid torus, read on `ℝ × ℂ`. -/
theorem reversedCover_mem_coreCircle (i : ι) {q : ℝ × ℂ} (hq : q.2 = 0) :
    Manifold3.reversedCover (σ i) q ∈ Canon.coreCircle (σ i) :=
  ⟨Circle.exp (-q.1), by simp [Manifold3.reversedCover, hq]⟩

/-- Two points of the new solid tori of a gluing, read on `ℝ × ℂ`, agree exactly when they have the
same component and disc coordinate and their angles agree modulo `2π`. -/
theorem reversedCover_eq_iff (g : Canon.IsFramedSurgeryGluing o.toOther o'.toOther τ σ ψ) (i j : ι)
    (q q' : ℝ × ℂ) : Manifold3.reversedCover (σ i) q = Manifold3.reversedCover (σ j) q' ↔
      i = j ∧ q.2 = q'.2 ∧
        Complex.exp ((q.1 : ℂ) * Complex.I) = Complex.exp ((q'.1 : ℂ) * Complex.I) := by
  have himg : ∀ i (y : ℝ × ℂ), y.2 ≠ 0 →
      Manifold3.reversedCover (σ i) y ∈ (⋃ k, Canon.coreCircle (σ k))ᶜ := fun i y hy => by
    rw [reversedCover_eq g i hy, ← g.image_compl]
    exact mem_image_of_mem ψ (notMem_iUnion_coreCircle g.link i
      (Canon.exchangeCircles_snd_ne_zero (p := (Circle.exp (-y.1), y.2)) hy))
  constructor
  · intro hq
    have hij : i = j := by
      by_contra hne
      by_cases h : q.2 = 0
      · have h1 := reversedCover_mem_coreCircle (σ := σ) i h
        by_cases h' : q'.2 = 0
        · exact disjoint_left.1 (g.newTube_disjoint hne) h1
            (hq ▸ reversedCover_mem_coreCircle (σ := σ) j h')
        · exact himg j q' h' (mem_iUnion.2 ⟨i, hq ▸ h1⟩)
      · by_cases h' : q'.2 = 0
        · exact himg i q h (mem_iUnion.2 ⟨j, hq ▸ reversedCover_mem_coreCircle (σ := σ) j h'⟩)
        · rw [reversedCover_eq g i h, reversedCover_eq g j h'] at hq
          have h2 := g.injOn (notMem_iUnion_coreCircle g.link i
              (Canon.exchangeCircles_snd_ne_zero (p := (Circle.exp (-q.1), q.2)) h))
            (notMem_iUnion_coreCircle g.link j
              (Canon.exchangeCircles_snd_ne_zero (p := (Circle.exp (-q'.1), q'.2)) h')) hq
          exact disjoint_left.1 (g.link.disjoint hne) ⟨_, rfl⟩ ⟨_, h2.symm⟩
    subst hij
    have hp := (g.newTube_isOpenEmbedding i).injective hq
    exact ⟨rfl, (Prod.ext_iff.1 hp).2, (Canon.circleExp_eq_iff_cexp _ _).1
      (by simpa using (Prod.ext_iff.1 hp).1)⟩
  · rintro ⟨rfl, h2, he⟩
    exact congrArg (σ i) (Prod.ext
      (by rw [Circle.exp_neg, Circle.exp_neg, (Canon.circleExp_eq_iff_cexp _ _).2 he]) h2)

/-- The image of the complement of the link and the cores of the new solid tori cover the result
of a gluing. -/
theorem exists_reversedCover_eq (g : Canon.IsFramedSurgeryGluing o.toOther o'.toOther τ σ ψ)
    {y : N} (hy : y ∉ ψ '' (⋃ i, Canon.coreCircle (τ i))ᶜ) :
    ∃ (i : ι) (s : ℝ), Manifold3.reversedCover (σ i) (s, 0) = y := by
  rw [g.image_compl, notMem_compl_iff] at hy
  obtain ⟨i, z, rfl⟩ := mem_iUnion.1 hy
  exact ⟨i, -Complex.arg (z : ℂ), by simp [Manifold3.reversedCover, Circle.exp_arg]⟩

/-- The gluing formula in polar coordinates, with the new solid torus run backwards. -/
theorem gluing_polar (g : Canon.IsFramedSurgeryGluing o.toOther o'.toOther τ σ ψ) (i : ι)
    (t φ : ℝ) {r : ℝ} (hr : 0 < r) :
    ψ (τ i (Circle.exp t, (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))) =
      Manifold3.reversedCover (σ i) (-φ, (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) := by
  rw [g.gluing i _ _ (mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') (Complex.exp_ne_zero _)),
    Canon.exchangeCircles_exp _ _ _ hr, Manifold3.reversedCover, neg_neg]

/-- A gluing of surgery on a framed link presents an official framed surgery, with the same map
and with the new solid tori run backwards. -/
theorem isFramedSurgery (g : Canon.IsFramedSurgeryGluing o.toOther o'.toOther τ σ ψ) :
    Clasper.IsFramedSurgery o (fun i => Canon.solidTorusCover (τ i)) o' ψ
      fun i => Manifold3.reversedCover (σ i) := by
  refine ⟨isFramedTubes g.link, ?_⟩
  rw [Clasper.IsTubeRegluing, Canon.tubeCores_solidTorusCover]
  refine ⟨g.contMDiffOn, g.injOn, fun p hp => (o.preservesAt_iff_other o' ψ p).2
      (g.orientation p fun i hi => hp (mem_iUnion.2 ⟨i, hi⟩)),
    fun i q _ => (isLocalDiffeomorphAt_reversedCover_iff.2
      (g.newTube_isLocalDiffeomorph i _)).contMDiffAt.contMDiffWithinAt,
    fun i q _ => preservesAt_reversedCover g i q,
    fun i j q _ q' _ => reversedCover_eq_iff g i j q q', fun i s => ?_,
    eq_univ_of_forall fun y => or_iff_not_imp_left.2 fun hy => ?_,
    fun i t φ r hr => gluing_polar g i t φ hr.1⟩
  · rw [g.image_compl]
    exact fun hn => hn (mem_iUnion.2 ⟨i, reversedCover_mem_coreCircle i rfl⟩)
  · obtain ⟨i, s, rfl⟩ := exists_reversedCover_eq g hy
    exact mem_iUnion.2 ⟨i, (s, 0), ⟨mem_univ _, mem_ball_self one_pos⟩, rfl⟩

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- The value of an official surgery map at a point of a punctured solid torus. -/
theorem gluing_of_isFramedSurgery
    (h : Clasper.IsFramedSurgery o (fun i => Canon.solidTorusCover (τ i)) o' ψ
      fun i => Manifold3.reversedCover (σ i)) (i : ι) {p : Circle × ℂ} (h0 : p.2 ≠ 0)
    (h1 : ‖p.2‖ < 1) : ψ (τ i p) = σ i (Canon.exchangeCircles p) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hg⟩ := h
  have h2 := hg i (Complex.arg (p.1 : ℂ)) (Complex.arg p.2) ‖p.2‖ ⟨norm_pos_iff.2 h0, h1⟩
  rw [Complex.norm_mul_exp_arg_mul_I] at h2
  simp only [Canon.solidTorusCover, Manifold3.reversedCover, neg_neg, Circle.exp_arg] at h2
  rw [show p = (p.1, p.2) from rfl, h2, Canon.exchangeCircles]
  have h3 := Complex.norm_mul_exp_arg_mul_I (p.1 : ℂ)
  rw [Circle.norm_coe, Complex.ofReal_one, one_mul] at h3
  rw [h3]

/-- An official framed surgery along tubes on the circle is a gluing, if the gluing formula holds
outside the solid tori too and the map is open at boundary points. -/
theorem isFramedSurgeryGluing (hτ : Canon.IsFramedLinkTubes o.toOther τ)
    (h : Clasper.IsFramedSurgery o (fun i => Canon.solidTorusCover (τ i)) o' ψ
      fun i => Manifold3.reversedCover (σ i))
    (hout : ∀ i (p : Circle × ℂ), 1 ≤ ‖p.2‖ → ψ (τ i p) = σ i (Canon.exchangeCircles p))
    (hbd : ∀ p, (∀ i, p ∉ Canon.coreCircle (τ i)) → J.IsBoundaryPoint p → 𝓝 (ψ p) ≤ (𝓝 p).map ψ) :
    Canon.IsFramedSurgeryGluing o.toOther o'.toOther τ σ ψ := by
  have hglue : ∀ i (p : Circle × ℂ), p.2 ≠ 0 → ψ (τ i p) = σ i (Canon.exchangeCircles p) :=
    fun i p h0 => (lt_or_ge ‖p.2‖ 1).elim (gluing_of_isFramedSurgery h i h0) (hout i p)
  have hnew : ∀ i (p : Circle × ℂ), p.2 ≠ 0 → σ i p = ψ (τ i (Canon.exchangeCircles p)) :=
    fun i p h0 => by
      rw [hglue i _ (Canon.exchangeCircles_snd_ne_zero h0),
        Canon.exchangeCircles_exchangeCircles h0]
  obtain ⟨-, hre⟩ := h
  rw [Clasper.IsTubeRegluing, Canon.tubeCores_solidTorusCover] at hre
  obtain ⟨hsm, hinj, hor, hνs, hνo, hνi, hcore, hcover, -⟩ := hre
  have hσ0 : ∀ i (z : Circle), σ i (z, 0) =
      Manifold3.reversedCover (σ i) (-Complex.arg (z : ℂ), 0) := fun i z => by
    simp [Manifold3.reversedCover, Circle.exp_arg]
  have hσ0' : ∀ i (z : Circle), σ i (z, 0) ∉ ψ '' (⋃ j, Canon.coreCircle (τ j))ᶜ := fun i z => by
    rw [hσ0]
    exact hcore i _
  have hσ1 : ∀ i (p : Circle × ℂ), p.2 ≠ 0 → σ i p ∈ ψ '' (⋃ j, Canon.coreCircle (τ j))ᶜ :=
    fun i p h0 => by
      rw [hnew i p h0]
      exact mem_image_of_mem ψ
        (notMem_iUnion_coreCircle hτ i (Canon.exchangeCircles_snd_ne_zero h0))
  have hball : ((0 : ℂ)) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hσi : ∀ i j (z w : Circle), σ i (z, 0) = σ j (w, 0) → i = j ∧ z = w := by
    intro i j z w e
    rw [hσ0, hσ0] at e
    obtain ⟨hij, -, he⟩ := (hνi i j _ ⟨mem_univ _, hball⟩ _ ⟨mem_univ _, hball⟩).1 e
    refine ⟨hij, ?_⟩
    have := (Canon.circleExp_eq_iff_cexp _ _).2 he
    simpa [Circle.exp_neg, Circle.exp_arg] using this
  have hloc : ∀ i, IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) J' ∞ (σ i) := by
    rintro i ⟨z, w⟩
    by_cases hw : w = 0
    · subst hw
      have hU : (univ ×ˢ ball (0 : ℂ) 1 : Set (ℝ × ℂ)) ∈ 𝓝 (-Complex.arg (z : ℂ), (0 : ℂ)) :=
        (isOpen_univ.prod isOpen_ball).mem_nhds ⟨mem_univ _, hball⟩
      have h1 : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) J' ∞ (Manifold3.reversedCover (σ i))
          (-Complex.arg (z : ℂ), 0) :=
        (hνo i _ ⟨mem_univ _, hball⟩).isLocalDiffeomorphAt BoundarylessManifold.isInteriorPoint
          ((eventually_mem_nhds_iff.2 hU).mono fun y hy => (hνs i).contMDiffAt hy)
      have h2 := isLocalDiffeomorphAt_reversedCover_iff.1 h1
      simpa [Circle.exp_arg] using h2
    · have hex : IsLocalDiffeomorphAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) J ∞ (τ i ∘ Canon.exchangeCircles)
          (z, w) :=
        (Canon.isLocalDiffeomorphAt_exchangeCircles (p := (z, w)) hw).comp _ _
          ((hτ.tube i).isLocalDiffeomorph _)
      have hmem := eventually_notMem_coreCircle hτ i
        (Canon.exchangeCircles_snd_ne_zero (p := (z, w)) hw)
      have hψ : IsLocalDiffeomorphAt J J' ∞ ψ (τ i (Canon.exchangeCircles (z, w))) :=
        (hor _ hmem.self_of_nhds).isLocalDiffeomorphAt
          ((hex.isInteriorPoint_iff (by simp)).1 BoundarylessManifold.isInteriorPoint)
          ((eventually_mem_nhds_iff.2 hmem).mono fun y hy => hsm.contMDiffAt hy)
      refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
        (hex.comp J' N (g := ψ) hψ) ?_
      filter_upwards [(isOpen_ne.preimage continuous_snd).mem_nhds
        (show ((z, w) : Circle × ℂ).2 ≠ 0 from hw)] with y hy using (hnew i y hy).symm
  have hinjσ : ∀ i, Function.Injective (σ i) := by
    rintro i ⟨z, w⟩ ⟨z', w'⟩ e
    by_cases hw : w = 0
    · subst hw
      by_cases hw' : w' = 0
      · subst hw'
        rw [(hσi i i z z' e).2]
      · exact absurd (e ▸ hσ1 i (z', w') hw') (hσ0' i z)
    · by_cases hw' : w' = 0
      · subst hw'
        exact absurd (e ▸ hσ1 i (z, w) hw) (hσ0' i z')
      · rw [hnew i _ hw, hnew i _ hw'] at e
        have h1 := hinj (notMem_iUnion_coreCircle hτ i (Canon.exchangeCircles_snd_ne_zero hw))
          (notMem_iUnion_coreCircle hτ i (Canon.exchangeCircles_snd_ne_zero hw')) e
        have h2 := congrArg Canon.exchangeCircles ((hτ.tube i).isOpenEmbedding.injective h1)
        rwa [Canon.exchangeCircles_exchangeCircles hw,
          Canon.exchangeCircles_exchangeCircles hw'] at h2
  refine
    { link := hτ
      newTube_isOpenEmbedding := fun i => .of_continuous_injective_isOpenMap
        (hloc i).contMDiff.continuous (hinjσ i) (hloc i).isOpenMap
      newTube_isLocalDiffeomorph := hloc
      newTube_disjoint := fun i j hij => disjoint_left.2 ?_
      contMDiffOn := hsm
      injOn := hinj
      image_compl := Subset.antisymm ?_ fun y hy => ?_
      orientation := fun p hp => (o.preservesAt_iff_other o' ψ p).1
        (hor p fun hm => (mem_iUnion.1 hm).elim hp)
      gluing := fun i z x hx => hglue i (z, x) hx
      nhds_le_map := hbd }
  · rintro _ ⟨z, rfl⟩ ⟨w, hw⟩
    exact hij (hσi i j z w hw.symm).1
  · rintro y hy hy'
    obtain ⟨i, z, rfl⟩ := mem_iUnion.1 hy'
    exact hσ0' i z hy
  · rcases hcover.symm.subset (mem_univ y) with h | h
    · exact h
    · obtain ⟨i, q, -, rfl⟩ := mem_iUnion.1 h
      by_cases hq : q.2 = 0
      · exact (hy (mem_iUnion.2 ⟨i, Circle.exp (-q.1),
          by simp [Manifold3.reversedCover, hq]⟩)).elim
      · exact hσ1 i (Circle.exp (-q.1), q.2) hq

/-- **Surgery on a framed link: the two relations agree.**  `Canon.IsFramedSurgeryGluing` and the
official `Clasper.IsFramedSurgery` are compared for all oriented manifolds with corners, all
families `τ` of maps of the open solid torus `S¹ × ℂ` into the first one, all families `σ` into the
second one and all maps `ψ`.  The maps `σ`, `ψ` are a gluing for `τ` exactly when

* `τ` is a framed link in the sense of `Canon.IsFramedLinkTubes`;
* `ψ` and the `σ i`, run backwards, present the second manifold as the result of the official
  surgery along the `τ i`, both read on `ℝ × ℂ` with an angle as first coordinate;
* the gluing formula, which the official relation states for `0 < ‖x‖ < 1`, holds for `1 ≤ ‖x‖` too;
* `ψ` is open at boundary points of the first manifold, an empty condition if it has none. -/
theorem isFramedSurgeryGluing_iff (o : Manifold.Orientation J M) (o' : Manifold.Orientation J' N)
    (τ : ι → Circle × ℂ → M) (σ : ι → Circle × ℂ → N) (ψ : M → N) :
    Canon.IsFramedSurgeryGluing o.toOther o'.toOther τ σ ψ ↔
      Canon.IsFramedLinkTubes o.toOther τ ∧
      Clasper.IsFramedSurgery o (fun i => Canon.solidTorusCover (τ i)) o' ψ
        (fun i => Manifold3.reversedCover (σ i)) ∧
      (∀ i (p : Circle × ℂ), 1 ≤ ‖p.2‖ → ψ (τ i p) = σ i (Canon.exchangeCircles p)) ∧
      ∀ p, (∀ i, p ∉ Canon.coreCircle (τ i)) → J.IsBoundaryPoint p → 𝓝 (ψ p) ≤ (𝓝 p).map ψ :=
  ⟨fun g => ⟨g.link, isFramedSurgery g, fun i p hp => g.gluing i p.1 p.2
      (norm_pos_iff.1 (one_pos.trans_le hp)), g.nhds_le_map⟩,
    fun ⟨hτ, h, hout, hbd⟩ => isFramedSurgeryGluing hτ h hout hbd⟩

end Published2.Links.FramedSurgery
