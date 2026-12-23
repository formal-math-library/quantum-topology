/-
The Maslov index and the classes of Whitney disks under a diffeomorphism of two models of a
symmetric product.
-/
import Canon.HeegaardFloer.Holomorphic.LinkComplex
import Canon.Lemmas.HeegaardFloer.WhitneyTranslation
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-!
# Whitney disks under a diffeomorphism of the symmetric product

Let `q : S^d → X` and `q' : S^d → X'` be two models of the `d`-fold symmetric product of a
Riemann surface `S`, and let `Φ : X → X'` be a diffeomorphism of complex manifolds with
`Φ ∘ q = q'`.  Composition with `Φ` is a bijection from the Whitney disks in `X` to those in
`X'`, and it preserves the Maslov index.

* The Maslov index.  A trivialisation `Ψ` of the tangent bundle of `X` along a disk `u` gives
  the trivialisation `z ↦ Ψ z ∘ (dΦ)⁻¹` along `Φ ∘ u`.  It is continuous in the charts of
  `X'` by the chain rule: in the chart at `Φ (u z₀)` it is `Ψ`, written in the chart at
  `u z₀`, composed with the derivative of `Φ⁻¹` written in these two charts, which is
  continuous.  The determinants along the boundary arcs and the corner angles are the same for
  `q` and `q'`.
* The classes.  Homotopies through Whitney disks go to homotopies through Whitney disks, so the
  classes of Whitney disks from `x` to `y` correspond to those from `Φ x` to `Φ y`.

## Main results

* `HeegaardFloer.MaslovTransport.hasMaslovIndex_comp_iff`: the disks `u` and `Φ ∘ u` have the
  same Maslov indices.
* `HeegaardFloer.MaslovTransport.classEquiv`: the bijection between the classes of Whitney
  disks.
* `HeegaardFloer.MaslovTransport.hasClassMaslovIndex_classEquiv_iff`: a class and its image
  have the same Maslov indices.
* `HeegaardFloer.MaslovTransport.forall_hasClassMaslovIndex_iff`: a description of the Maslov
  indices of all the classes from `x` to `y` holds for all the classes from `Φ x` to `Φ y`.
-/

open scoped Manifold ContDiff Topology

namespace HeegaardFloer

namespace MaslovTransport

variable {d : ℕ}

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
  {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  {X' : Type*} [TopologicalSpace X'] [ChartedSpace (Fin d → ℂ) X']

omit [ChartedSpace (Fin d → ℂ) X] [ChartedSpace (Fin d → ℂ) X'] in
/-- The extension of the image of a disk under a continuous map is the image of the extension
of the disk. -/
theorem diskExtension_comp (f : C(X, X')) (u : C(Metric.closedBall (0 : ℂ) 1, X)) (z : ℂ) :
    diskExtension (f.comp u) z = f (diskExtension u z) := by
  unfold diskExtension
  split_ifs <;> rfl

omit [ChartedSpace (Fin d → ℂ) X] in
/-- The extension of a disk is continuous on the closed unit disk. -/
theorem continuousOn_diskExtension (u : C(Metric.closedBall (0 : ℂ) 1, X)) :
    ContinuousOn (diskExtension u) (Metric.closedBall 0 1) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have h : (Metric.closedBall (0 : ℂ) 1).domRestrict (diskExtension u) = u := by
    funext z
    simp only [Set.domRestrict_apply, diskExtension]
    rw [dif_pos z.2]
  rw [h]
  exact u.continuous

variable (Φ : X ≃ₘ^1⟮𝓘(ℂ, Fin d → ℂ), 𝓘(ℂ, Fin d → ℂ)⟯ X')

/-- The derivative of the inverse of a diffeomorphism undoes the derivative of the
diffeomorphism. -/
theorem mfderiv_symm_mfderiv {x : X} {x' : X'} (hx : x' = Φ x) (v : Fin d → ℂ) :
    mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) Φ.symm x'
      (mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) Φ x v) = v := by
  subst hx
  have h1 : MDifferentiableAt 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) Φ x :=
    Φ.mdifferentiable one_ne_zero x
  have h2 : MDifferentiableAt 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) Φ.symm (Φ x) :=
    Φ.symm.mdifferentiable one_ne_zero (Φ x)
  have h3 := mfderiv_comp x h2 h1
  have h4 : (Φ.symm ∘ Φ : X → X) = id := funext fun p => Φ.symm_apply_apply p
  rw [h4, mfderiv_id] at h3
  exact (congrArg (fun L : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ) => L v) h3).symm

/-- The derivative of the composite of a map into a manifold with a diffeomorphism of the
manifold is the composite of the derivatives, whether the map is differentiable or not. -/
theorem mfderiv_diffeomorph_comp {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℂ E' H'} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H' M] (f : M → X) (p : M) (v : TangentSpace I' p) :
    mfderiv I' 𝓘(ℂ, Fin d → ℂ) (Φ ∘ f) p v =
      mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) Φ (f p) (mfderiv I' 𝓘(ℂ, Fin d → ℂ) f p v) := by
  by_cases hf : MDifferentiableAt I' 𝓘(ℂ, Fin d → ℂ) f p
  · rw [mfderiv_comp p (Φ.mdifferentiable one_ne_zero (f p)) hf]
    rfl
  · have hf' : ¬ MDifferentiableAt I' 𝓘(ℂ, Fin d → ℂ) (Φ ∘ f) p := by
      intro h
      apply hf
      have h1 : MDifferentiableAt I' 𝓘(ℂ, Fin d → ℂ) (Φ.symm ∘ (Φ ∘ f)) p :=
        (Φ.symm.mdifferentiable one_ne_zero _).comp p h
      have h2 : (Φ.symm ∘ (Φ ∘ f) : M → X) = f := funext fun m => Φ.symm_apply_apply (f m)
      rwa [h2] at h1
    rw [mfderiv_zero_of_not_mdifferentiableAt hf, mfderiv_zero_of_not_mdifferentiableAt hf']
    simp

omit [ChartedSpace (Fin d → ℂ) X'] in
/-- The derivative of a map at two equal points, applied to a vector. -/
theorem mfderiv_apply_congr {f : X → X'} [ChartedSpace (Fin d → ℂ) X'] {x x' : X} (h : x = x')
    (v : Fin d → ℂ) :
    (mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) f x : (Fin d → ℂ) → Fin d → ℂ) v =
      (mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) f x' : (Fin d → ℂ) → Fin d → ℂ) v := by
  subst h
  rfl

variable [IsManifold 𝓘(ℂ, Fin d → ℂ) 1 X] [IsManifold 𝓘(ℂ, Fin d → ℂ) 1 X']

/-- The chain rule for the inverse of a diffeomorphism in two charts: the derivative of the
inverse, after the derivative of the inverse of a chart `c'` of the target, is the derivative
of the inverse of a chart `c` of the source after the derivative of the inverse written in
these charts. -/
theorem mfderiv_symm_mfderiv_chart_symm {c : OpenPartialHomeomorph X (Fin d → ℂ)}
    {c' : OpenPartialHomeomorph X' (Fin d → ℂ)} (hc : c ∈ atlas (Fin d → ℂ) X)
    (hc' : c' ∈ atlas (Fin d → ℂ) X') {p : X} (hp : p ∈ c.source) (hp' : Φ p ∈ c'.source)
    (v : Fin d → ℂ) :
    mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) Φ.symm (Φ p)
        (mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) c'.symm (c' (Φ p)) v) =
      mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) c.symm (c p)
        (fderiv ℂ (fun e => c (Φ.symm (c'.symm e))) (c' (Φ p)) v) := by
  have he' : c'.symm (c' (Φ p)) = Φ p := c'.left_inv hp'
  have hpt : Φ.symm (c'.symm (c' (Φ p))) = p := by rw [he', Φ.symm_apply_apply]
  have hTe : (fun e => c (Φ.symm (c'.symm e))) (c' (Φ p)) = c p := congrArg c hpt
  have hd1 : MDifferentiableAt 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) c'.symm (c' (Φ p)) :=
    mdifferentiableAt_atlas_symm hc' (c'.map_source hp')
  have hd2 : MDifferentiableAt 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) (Φ.symm ∘ c'.symm) (c' (Φ p)) :=
    (Φ.symm.mdifferentiable one_ne_zero _).comp _ hd1
  have hd3 : MDifferentiableAt 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) c
      (Φ.symm (c'.symm (c' (Φ p)))) := by
    rw [hpt]
    exact mdifferentiableAt_atlas hc hp
  have hd4 : MDifferentiableAt 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ)
      (fun e => c (Φ.symm (c'.symm e))) (c' (Φ p)) :=
    MDifferentiableAt.comp (c' (Φ p)) (f := Φ.symm ∘ c'.symm) hd3 hd2
  have hd5 : MDifferentiableAt 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) c.symm
      ((fun e => c (Φ.symm (c'.symm e))) (c' (Φ p))) := by
    rw [hTe]
    exact mdifferentiableAt_atlas_symm hc (c.map_source hp)
  have h1 := mfderiv_comp (c' (Φ p))
    (Φ.symm.mdifferentiable one_ne_zero (c'.symm (c' (Φ p)))) hd1
  have h2 := mfderiv_comp (c' (Φ p)) hd5 hd4
  have hEq : (Φ.symm ∘ c'.symm) =ᶠ[𝓝 (c' (Φ p))]
      (c.symm ∘ fun e => c (Φ.symm (c'.symm e))) := by
    have hcont : ContinuousAt (fun e => Φ.symm (c'.symm e)) (c' (Φ p)) :=
      Φ.symm.continuous.continuousAt.comp (c'.continuousAt_symm (c'.map_source hp'))
    have hmem : (fun e => Φ.symm (c'.symm e)) ⁻¹' c.source ∈ 𝓝 (c' (Φ p)) :=
      hcont.preimage_mem_nhds (c.open_source.mem_nhds (by rw [hpt]; exact hp))
    filter_upwards [hmem] with e he
    exact (c.left_inv he).symm
  have h3 := hEq.mfderiv_eq (I := 𝓘(ℂ, Fin d → ℂ)) (I' := 𝓘(ℂ, Fin d → ℂ))
  have e1 : (mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) Φ.symm (Φ p)
        (mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) c'.symm (c' (Φ p)) v) : Fin d → ℂ) =
      mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) (Φ.symm ∘ c'.symm) (c' (Φ p)) v := by
    rw [h1]
    exact (mfderiv_apply_congr he' _).symm
  have e2 : (mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ)
        (c.symm ∘ fun e => c (Φ.symm (c'.symm e))) (c' (Φ p)) v : Fin d → ℂ) =
      mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) c.symm (c p)
        (fderiv ℂ (fun e => c (Φ.symm (c'.symm e))) (c' (Φ p)) v) := by
    rw [h2, ← mfderiv_eq_fderiv]
    exact mfderiv_apply_congr hTe _
  rw [h3] at e1
  exact e1.trans e2

/-- A trivialisation of the tangent bundle along a disk is carried by a diffeomorphism to a
trivialisation along the image of the disk: compose with the derivative of the inverse. -/
theorem isTrivialization_comp {u : C(Metric.closedBall (0 : ℂ) 1, X)}
    {Ψ : ℂ → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)} (h : IsTrivialization u Ψ) :
    IsTrivialization ((Φ.toHomeomorph : C(X, X')).comp u) fun z =>
      (Ψ z).comp (mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) Φ.symm (Φ (diskExtension u z))) := by
  intro z₀ hz₀
  obtain ⟨⟨Φ₀, hΦ₀⟩, hcont⟩ := h z₀ hz₀
  have hext : diskExtension ((Φ.toHomeomorph : C(X, X')).comp u) =
      fun z => Φ (diskExtension u z) := funext fun z => diskExtension_comp _ u z
  refine ⟨⟨(mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) Φ (diskExtension u z₀)).comp Φ₀, ?_⟩, ?_⟩
  · ext1 v
    have h1 : Φ₀ (Ψ z₀ (mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) Φ.symm
        (Φ (diskExtension u z₀)) v)) =
        mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) Φ.symm (Φ (diskExtension u z₀)) v :=
      congrArg (fun L : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ) => L _) hΦ₀
    have h2 := mfderiv_symm_mfderiv Φ.symm (x := Φ (diskExtension u z₀))
      (x' := diskExtension u z₀) (Φ.symm_apply_apply _).symm v
    change mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) Φ (diskExtension u z₀)
      (Φ₀ (Ψ z₀ (mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) Φ.symm
        (Φ (diskExtension u z₀)) v))) = v
    rw [h1]
    exact h2
  · rw [hext]
    beta_reduce
    have hũ : ContinuousWithinAt (diskExtension u) (Metric.closedBall 0 1) z₀ :=
      continuousOn_diskExtension u z₀ hz₀
    have hΦũ : ContinuousWithinAt (fun z => Φ (diskExtension u z))
        (Metric.closedBall 0 1) z₀ :=
      Φ.continuous.continuousAt.comp_continuousWithinAt hũ
    have hc := chart_mem_atlas (Fin d → ℂ) (diskExtension u z₀)
    have hc' := chart_mem_atlas (Fin d → ℂ) (Φ (diskExtension u z₀))
    have hp₀ := mem_chart_source (Fin d → ℂ) (diskExtension u z₀)
    have hp₀' := mem_chart_source (Fin d → ℂ) (Φ (diskExtension u z₀))
    -- the inverse of the diffeomorphism in the two charts is continuously differentiable
    have hT : ContDiffAt ℂ 1
        (fun e => chartAt (Fin d → ℂ) (diskExtension u z₀)
          (Φ.symm ((chartAt (Fin d → ℂ) (Φ (diskExtension u z₀))).symm e)))
        (chartAt (Fin d → ℂ) (Φ (diskExtension u z₀)) (Φ (diskExtension u z₀))) := by
      rw [← contMDiffAt_iff_contDiffAt]
      have hpt : Φ.symm ((chartAt (Fin d → ℂ) (Φ (diskExtension u z₀))).symm
          (chartAt (Fin d → ℂ) (Φ (diskExtension u z₀)) (Φ (diskExtension u z₀)))) =
          diskExtension u z₀ := by
        rw [(chartAt (Fin d → ℂ) (Φ (diskExtension u z₀))).left_inv hp₀',
          Φ.symm_apply_apply]
      have h1 : ContMDiffAt 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) 1
          (chartAt (Fin d → ℂ) (Φ (diskExtension u z₀))).symm
          (chartAt (Fin d → ℂ) (Φ (diskExtension u z₀)) (Φ (diskExtension u z₀))) :=
        contMDiffOn_chart_symm.contMDiffAt
          ((chartAt (Fin d → ℂ) (Φ (diskExtension u z₀))).open_target.mem_nhds
            ((chartAt (Fin d → ℂ) (Φ (diskExtension u z₀))).map_source hp₀'))
      have h2 : ContMDiffAt 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) 1
          (Φ.symm ∘ (chartAt (Fin d → ℂ) (Φ (diskExtension u z₀))).symm)
          (chartAt (Fin d → ℂ) (Φ (diskExtension u z₀)) (Φ (diskExtension u z₀))) :=
        Φ.symm.contMDiffAt.comp _ h1
      have h3 : ContMDiffAt 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) 1
          (chartAt (Fin d → ℂ) (diskExtension u z₀))
          ((Φ.symm ∘ (chartAt (Fin d → ℂ) (Φ (diskExtension u z₀))).symm)
            (chartAt (Fin d → ℂ) (Φ (diskExtension u z₀)) (Φ (diskExtension u z₀)))) := by
        rw [Function.comp_apply, hpt]
        exact contMDiffOn_chart.contMDiffAt
          ((chartAt (Fin d → ℂ) (diskExtension u z₀)).open_source.mem_nhds hp₀)
      exact h3.comp _ h2
    have hcΦũ : ContinuousWithinAt (fun z => chartAt (Fin d → ℂ) (Φ (diskExtension u z₀))
        (Φ (diskExtension u z))) (Metric.closedBall 0 1) z₀ :=
      ContinuousAt.comp_continuousWithinAt (f := fun z => Φ (diskExtension u z)) (x := z₀)
        ((chartAt (Fin d → ℂ) (Φ (diskExtension u z₀))).continuousAt hp₀') hΦũ
    have hB : ContinuousWithinAt (fun z => fderiv ℂ
        (fun e => chartAt (Fin d → ℂ) (diskExtension u z₀)
          (Φ.symm ((chartAt (Fin d → ℂ) (Φ (diskExtension u z₀))).symm e)))
        (chartAt (Fin d → ℂ) (Φ (diskExtension u z₀)) (Φ (diskExtension u z)))) 
        (Metric.closedBall 0 1) z₀ :=
      ContinuousAt.comp_continuousWithinAt
        (f := fun z => chartAt (Fin d → ℂ) (Φ (diskExtension u z₀)) (Φ (diskExtension u z)))
        (x := z₀) (hT.continuousAt_fderiv one_ne_zero) hcΦũ
    have hA : ∀ᶠ z in 𝓝[Metric.closedBall 0 1] z₀,
        ((Ψ z).comp (mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) Φ.symm
            (Φ (diskExtension u z)))).comp
          (mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ)
            (chartAt (Fin d → ℂ) (Φ (diskExtension u z₀))).symm
            (chartAt (Fin d → ℂ) (Φ (diskExtension u z₀)) (Φ (diskExtension u z)))) =
        ((Ψ z).comp (mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ)
            (chartAt (Fin d → ℂ) (diskExtension u z₀)).symm
            (chartAt (Fin d → ℂ) (diskExtension u z₀) (diskExtension u z)))).comp
          (fderiv ℂ (fun e => chartAt (Fin d → ℂ) (diskExtension u z₀)
              (Φ.symm ((chartAt (Fin d → ℂ) (Φ (diskExtension u z₀))).symm e)))
            (chartAt (Fin d → ℂ) (Φ (diskExtension u z₀)) (Φ (diskExtension u z)))) := by
      have h1 : diskExtension u ⁻¹' (chartAt (Fin d → ℂ) (diskExtension u z₀)).source ∈
          𝓝[Metric.closedBall 0 1] z₀ :=
        hũ.preimage_mem_nhdsWithin
          ((chartAt (Fin d → ℂ) (diskExtension u z₀)).open_source.mem_nhds hp₀)
      have h2 : (fun z => Φ (diskExtension u z)) ⁻¹'
          (chartAt (Fin d → ℂ) (Φ (diskExtension u z₀))).source ∈
          𝓝[Metric.closedBall 0 1] z₀ :=
        hΦũ.preimage_mem_nhdsWithin
          ((chartAt (Fin d → ℂ) (Φ (diskExtension u z₀))).open_source.mem_nhds hp₀')
      filter_upwards [h1, h2] with z hz1 hz2
      ext1 v
      exact congrArg (Ψ z) (mfderiv_symm_mfderiv_chart_symm Φ hc hc' hz1 hz2 v)
    exact (hcont.clm_comp hB).congr_of_eventuallyEq hA
      (hA.self_of_nhdsWithin hz₀)

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) 1 X] [IsManifold 𝓘(ℂ, Fin d → ℂ) 1 X'] in
/-- A function that measures the rotation of the tangent spaces of a torus along a boundary arc
of a disk measures it along the image of the disk under a diffeomorphism, for the carried
trivialisation: the determinants are the same. -/
theorem isBoundaryAngle_comp {q : (Fin d → S) → X} {c : Fin d → Set S}
    {u : C(Metric.closedBall (0 : ℂ) 1, X)} {Ψ : ℂ → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)}
    {t₀ t₁ : ℝ} {ϑ : ℝ → ℝ} (h : IsBoundaryAngle q c u Ψ t₀ t₁ ϑ) :
    IsBoundaryAngle (Φ ∘ q) c ((Φ.toHomeomorph : C(X, X')).comp u)
      (fun z => (Ψ z).comp
        (mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) Φ.symm (Φ (diskExtension u z)))) t₀ t₁ ϑ := by
  obtain ⟨hcont, P, τ, D, hD⟩ := h
  refine ⟨hcont, P, τ, D, fun t ht => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := hD t ht
  refine ⟨(congrArg Φ h1).trans
    (diskExtension_comp (Φ.toHomeomorph : C(X, X')) u _).symm, h2, ?_, h4, h5⟩
  rw [h3]
  congr 1
  ext i k
  simp only [Matrix.of_apply]
  have e1 := mfderiv_diffeomorph_comp Φ q (P t)
    (I' := ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ)) (Pi.single k (τ t k))
  have e2 := mfderiv_symm_mfderiv Φ (x := q (P t))
    (x' := Φ (diskExtension u (Complex.exp (t * Complex.I)))) (congrArg Φ h1.symm)
    (mfderiv (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ)) 𝓘(ℂ, Fin d → ℂ) q (P t)
      (Pi.single k (τ t k)))
  change Ψ _ _ i = Ψ _ (mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) Φ.symm
    (Φ (diskExtension u (Complex.exp (t * Complex.I))))
    (mfderiv (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ)) 𝓘(ℂ, Fin d → ℂ) (Φ ∘ q) (P t)
      (Pi.single k (τ t k)))) i
  rw [e1, e2]

omit [ChartedSpace (Fin d → ℂ) X] [ChartedSpace (Fin d → ℂ) X'] [TopologicalSpace X]
  [TopologicalSpace X'] in
/-- A corner angle at a point is a corner angle at its image. -/
theorem isCornerAngle_comp (f : X → X') {q : (Fin d → S) → X} {a b : Fin d → Set S} {x : X}
    {Θ : ℝ} (h : IsCornerAngle q a b x Θ) : IsCornerAngle (f ∘ q) a b (f x) Θ := by
  obtain ⟨p, ta, tb, hp, hk, hΘ⟩ := h
  exact ⟨p, ta, tb, congrArg f hp, hk, hΘ⟩

/-- A diffeomorphism carries a disk of Maslov index `μ` to a disk of Maslov index `μ`, for the
composite of the quotient map with the diffeomorphism. -/
theorem hasMaslovIndex_comp {q : (Fin d → S) → X} {a b : Fin d → Set S} {x y : X}
    {u : C(Metric.closedBall (0 : ℂ) 1, X)} {μ : ℤ} (h : HasMaslovIndex q a b x y u μ) :
    HasMaslovIndex (Φ ∘ q) a b (Φ x) (Φ y) ((Φ.toHomeomorph : C(X, X')).comp u) μ := by
  obtain ⟨Ψ, ϑα, ϑβ, Θx, Θy, hΨ, hα, hβ, hx, hy, hμ⟩ := h
  exact ⟨_, ϑα, ϑβ, Θx, Θy, isTrivialization_comp Φ hΨ, isBoundaryAngle_comp Φ hα,
    isBoundaryAngle_comp Φ hβ, isCornerAngle_comp Φ hx, isCornerAngle_comp Φ hy, hμ⟩

/-- The Maslov index of a disk does not change under a diffeomorphism. -/
theorem hasMaslovIndex_comp_iff (q : (Fin d → S) → X) (a b : Fin d → Set S) (x y : X)
    (u : C(Metric.closedBall (0 : ℂ) 1, X)) (μ : ℤ) :
    HasMaslovIndex (Φ ∘ q) a b (Φ x) (Φ y) ((Φ.toHomeomorph : C(X, X')).comp u) μ ↔
      HasMaslovIndex q a b x y u μ := by
  refine ⟨fun h => ?_, hasMaslovIndex_comp Φ⟩
  have h' := hasMaslovIndex_comp Φ.symm h
  have hq : (Φ.symm ∘ (Φ ∘ q) : (Fin d → S) → X) = q :=
    funext fun p => Φ.symm_apply_apply (q p)
  have hu : (Φ.symm.toHomeomorph : C(X', X)).comp ((Φ.toHomeomorph : C(X, X')).comp u) = u :=
    ContinuousMap.ext fun z => Φ.symm_apply_apply (u z)
  rwa [hq, hu, Φ.symm_apply_apply, Φ.symm_apply_apply] at h'

omit [ChartedSpace (Fin d → ℂ) X] [ChartedSpace (Fin d → ℂ) X']
  [IsManifold 𝓘(ℂ, Fin d → ℂ) 1 X] [IsManifold 𝓘(ℂ, Fin d → ℂ) 1 X'] in
/-- The image of a Whitney disk under a continuous map is a Whitney disk between the images of
the two points, for subsets that contain the images of the two subsets. -/
theorem isWhitneyDisk_comp (f : C(X, X')) {A B : Set X} {A' B' : Set X'}
    (hA : Set.MapsTo f A A') (hB : Set.MapsTo f B B') {x y : X} {x' y' : X'} (hx : f x = x')
    (hy : f y = y') {u : C(Metric.closedBall (0 : ℂ) 1, X)} (h : IsWhitneyDisk A B x y u) :
    IsWhitneyDisk A' B' x' y' (f.comp u) :=
  ⟨fun z hz => (congrArg f (h.1 z hz)).trans hx, fun z hz => (congrArg f (h.2.1 z hz)).trans hy,
    fun z hz hre => hA (h.2.2.1 z hz hre), fun z hz hre => hB (h.2.2.2 z hz hre)⟩

omit [ChartedSpace (Fin d → ℂ) X] [ChartedSpace (Fin d → ℂ) X']
  [IsManifold 𝓘(ℂ, Fin d → ℂ) 1 X] [IsManifold 𝓘(ℂ, Fin d → ℂ) 1 X'] in
/-- Whitney disks that are homotopic through Whitney disks have images that are homotopic
through Whitney disks. -/
theorem homotopicWith_comp (f : C(X, X')) {A B : Set X} {A' B' : Set X'}
    (hA : Set.MapsTo f A A') (hB : Set.MapsTo f B B') {x y : X} {x' y' : X'} (hx : f x = x')
    (hy : f y = y') {u v : C(Metric.closedBall (0 : ℂ) 1, X)}
    (h : ContinuousMap.HomotopicWith u v (IsWhitneyDisk A B x y)) :
    ContinuousMap.HomotopicWith (f.comp u) (f.comp v) (IsWhitneyDisk A' B' x' y') := by
  obtain ⟨F⟩ := h
  exact ⟨{ toContinuousMap := f.comp F.toContinuousMap
           map_zero_left := fun z => congrArg f (F.map_zero_left z)
           map_one_left := fun z => congrArg f (F.map_one_left z)
           prop' := fun t => isWhitneyDisk_comp f hA hB hx hy (F.prop' t) }⟩

section Classes

omit [ChartedSpace (Fin d → ℂ) X] [ChartedSpace (Fin d → ℂ) X']
  [IsManifold 𝓘(ℂ, Fin d → ℂ) 1 X] [IsManifold 𝓘(ℂ, Fin d → ℂ) 1 X']

variable (e : X ≃ₜ X') {q : (Fin d → S) → X} {q' : (Fin d → S) → X'}
  (hq : ∀ p, e (q p) = q' p)

omit [TopologicalSpace S] [ChartedSpace ℂ S] in
include hq in
/-- A homeomorphism over the quotient maps sends a torus into the torus. -/
theorem mapsTo_torus (γ : Fin d → Set S) :
    Set.MapsTo e (torus.model q γ) (torus.model q' γ) := by
  rintro _ ⟨p, hp, rfl⟩
  exact ⟨p, hp, (hq p).symm⟩

omit [TopologicalSpace S] [ChartedSpace ℂ S] in
include hq in
/-- The inverse of a homeomorphism over the quotient maps sends a torus into the torus. -/
theorem mapsTo_symm_torus (γ : Fin d → Set S) :
    Set.MapsTo e.symm (torus.model q' γ) (torus.model q γ) := by
  rintro _ ⟨p, hp, rfl⟩
  exact ⟨p, hp, by rw [← hq p, e.symm_apply_apply]⟩

omit [TopologicalSpace S] [ChartedSpace ℂ S] in
/-- A homeomorphism of two models of the symmetric product over their quotient maps gives a
bijection between the classes of Whitney disks from `x` to `y` and the classes of Whitney disks
between the images of `x` and `y`: the class of a disk goes to the class of its image. -/
noncomputable def classEquiv (a b : Fin d → Set S) (x y : X) :
    WhitneyClass (torus.model q a) (torus.model q b) x y ≃
      WhitneyClass (torus.model q' a) (torus.model q' b) (e x) (e y) where
  toFun := Quot.map
    (fun u => ⟨(e : C(X, X')).comp u.1,
      isWhitneyDisk_comp _ (mapsTo_torus e hq a) (mapsTo_torus e hq b) rfl rfl u.2⟩)
    fun _ _ h => homotopicWith_comp _ (mapsTo_torus e hq a) (mapsTo_torus e hq b) rfl rfl h
  invFun := Quot.map
    (fun u => ⟨(e.symm : C(X', X)).comp u.1,
      isWhitneyDisk_comp _ (mapsTo_symm_torus e hq a) (mapsTo_symm_torus e hq b)
        (e.symm_apply_apply x) (e.symm_apply_apply y) u.2⟩)
    fun _ _ h => homotopicWith_comp _ (mapsTo_symm_torus e hq a) (mapsTo_symm_torus e hq b)
      (e.symm_apply_apply x) (e.symm_apply_apply y) h
  left_inv := by
    rintro ⟨u⟩
    exact congrArg (Quot.mk _) (Subtype.ext (ContinuousMap.ext fun z => e.symm_apply_apply _))
  right_inv := by
    rintro ⟨u⟩
    exact congrArg (Quot.mk _) (Subtype.ext (ContinuousMap.ext fun z => e.apply_symm_apply _))

end Classes

section ClassIndex

variable {q : (Fin d → S) → X} {q' : (Fin d → S) → X'} (hq : ∀ p, Φ (q p) = q' p)
  (a b : Fin d → Set S) {x y : X}

/-- A class of Whitney disks and its image under a diffeomorphism of two models of the
symmetric product over their quotient maps have the same Maslov indices. -/
theorem hasClassMaslovIndex_classEquiv_iff
    (φ : WhitneyClass (torus.model q a) (torus.model q b) x y) (μ : ℤ) :
    HasClassMaslovIndex q' a b (classEquiv Φ.toHomeomorph hq a b x y φ) μ ↔
      HasClassMaslovIndex q a b φ μ := by
  obtain rfl : q' = Φ ∘ q := funext fun p => (hq p).symm
  induction φ using Quot.ind with
  | _ u =>
    constructor
    · rintro ⟨v', hv', hvu, hμ⟩
      have hv : IsWhitneyDisk (torus.model q a) (torus.model q b) x y
          ((Φ.toHomeomorph.symm : C(X', X)).comp v') :=
        isWhitneyDisk_comp _ (mapsTo_symm_torus Φ.toHomeomorph hq a)
          (mapsTo_symm_torus Φ.toHomeomorph hq b) (Φ.symm_apply_apply x) (Φ.symm_apply_apply y)
          hv'
      refine ⟨_, hv, ?_, ?_⟩
      · exact (congrArg (classEquiv Φ.toHomeomorph hq a b x y).symm hvu).trans
          ((classEquiv Φ.toHomeomorph hq a b x y).symm_apply_apply _)
      · rw [← hasMaslovIndex_comp_iff Φ]
        have h2 : (Φ.toHomeomorph : C(X, X')).comp
            ((Φ.toHomeomorph.symm : C(X', X)).comp v') = v' :=
          ContinuousMap.ext fun z => Φ.apply_symm_apply (v' z)
        rw [h2]
        exact hμ
    · rintro ⟨v, hv, hvu, hμ⟩
      exact ⟨_, _, congrArg (classEquiv Φ.toHomeomorph hq a b x y) hvu,
        hasMaslovIndex_comp Φ hμ⟩

include hq in
/-- If the classes of Whitney disks from `x` to `y` are exactly those whose Maslov indices
satisfy `P`, then so are the classes between the images of `x` and `y` under a diffeomorphism
of two models of the symmetric product over their quotient maps. -/
theorem forall_hasClassMaslovIndex_iff {P : ℤ → Prop}
    (h : ∀ (φ : WhitneyClass (torus.model q a) (torus.model q b) x y) (μ : ℤ),
      HasClassMaslovIndex q a b φ μ ↔ P μ)
    {x' y' : X'} (hx : Φ x = x') (hy : Φ y = y')
    (φ' : WhitneyClass (torus.model q' a) (torus.model q' b) x' y') (μ : ℤ) :
    HasClassMaslovIndex q' a b φ' μ ↔ P μ := by
  subst hx hy
  obtain ⟨φ, rfl⟩ := (classEquiv Φ.toHomeomorph hq a b x y).surjective φ'
  exact (hasClassMaslovIndex_classEquiv_iff Φ hq a b φ μ).trans (h φ μ)

include hq in
/-- If the classes of Whitney disks between any two common points of the two tori are exactly
those whose Maslov indices satisfy `P`, then so are the classes between any two common points
of the tori of a diffeomorphic model of the symmetric product. -/
theorem forall_mem_hasClassMaslovIndex_iff {P : ℤ → Prop}
    (h : ∀ x y : X, x ∈ torus.model q a ∩ torus.model q b →
      y ∈ torus.model q a ∩ torus.model q b →
      ∀ (φ : WhitneyClass (torus.model q a) (torus.model q b) x y) (μ : ℤ),
        HasClassMaslovIndex q a b φ μ ↔ P μ)
    {x' y' : X'} (hx : x' ∈ torus.model q' a ∩ torus.model q' b)
    (hy : y' ∈ torus.model q' a ∩ torus.model q' b)
    (φ' : WhitneyClass (torus.model q' a) (torus.model q' b) x' y') (μ : ℤ) :
    HasClassMaslovIndex q' a b φ' μ ↔ P μ :=
  forall_hasClassMaslovIndex_iff Φ hq a b
    (h (Φ.symm x') (Φ.symm y')
      ⟨mapsTo_symm_torus Φ.toHomeomorph hq a hx.1, mapsTo_symm_torus Φ.toHomeomorph hq b hx.2⟩
      ⟨mapsTo_symm_torus Φ.toHomeomorph hq a hy.1, mapsTo_symm_torus Φ.toHomeomorph hq b hy.2⟩)
    (Φ.apply_symm_apply x') (Φ.apply_symm_apply y') φ' μ

include hq in
/-- A class of Whitney disks from `x` to `y` of Maslov index `μ` gives a class of Maslov index
`μ` between the images of `x` and `y` under a diffeomorphism of two models of the symmetric
product over their quotient maps. -/
theorem exists_hasClassMaslovIndex {μ : ℤ}
    (h : ∃ φ : WhitneyClass (torus.model q a) (torus.model q b) x y,
      HasClassMaslovIndex q a b φ μ)
    {x' y' : X'} (hx : Φ x = x') (hy : Φ y = y') :
    ∃ φ' : WhitneyClass (torus.model q' a) (torus.model q' b) x' y',
      HasClassMaslovIndex q' a b φ' μ := by
  subst hx hy
  obtain ⟨φ, hφ⟩ := h
  exact ⟨classEquiv Φ.toHomeomorph hq a b x y φ,
    (hasClassMaslovIndex_classEquiv_iff Φ hq a b φ μ).mpr hφ⟩

include hq in
/-- A class of Whitney disks from `x` to `y` whose Maslov indices are exactly the integers that
satisfy `P` gives such a class between the images of `x` and `y` under a diffeomorphism of two
models of the symmetric product over their quotient maps. -/
theorem exists_forall_hasClassMaslovIndex_iff {P : ℤ → Prop}
    (h : ∃ φ : WhitneyClass (torus.model q a) (torus.model q b) x y,
      ∀ μ, HasClassMaslovIndex q a b φ μ ↔ P μ)
    {x' y' : X'} (hx : Φ x = x') (hy : Φ y = y') :
    ∃ φ' : WhitneyClass (torus.model q' a) (torus.model q' b) x' y',
      ∀ μ, HasClassMaslovIndex q' a b φ' μ ↔ P μ := by
  subst hx hy
  obtain ⟨φ, hφ⟩ := h
  exact ⟨classEquiv Φ.toHomeomorph hq a b x y φ, fun μ =>
    (hasClassMaslovIndex_classEquiv_iff Φ hq a b φ μ).trans (hφ μ)⟩

end ClassIndex

end MaslovTransport

end HeegaardFloer
