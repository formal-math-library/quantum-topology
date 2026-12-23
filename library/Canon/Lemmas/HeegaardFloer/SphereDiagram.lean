/-
The Riemann sphere as the Heegaard surface of the diagram of genus zero of the unknot.
-/
import Canon.HeegaardFloer.Holomorphic.HeegaardSurface
import Canon.Knot.Sphere
import Canon.Knot.Standard
import Canon.Lemmas.HeegaardFloer.GenusZero
import Canon.Lemmas.HeegaardFloer.SphereEmbedding
import Canon.Lemmas.HeegaardFloer.SphereSmooth
import Canon.Lemmas.Knot.Sphere
import Canon.Lemmas.Manifold3.CrossingFrame
import Canon.Lemmas.Manifold3.HeegaardCode
import Canon.Lemmas.Manifold3.UnknotDiagram
import Canon.Lemmas.RiemannSurface.SphereCharts
import Canon.Manifold.Orientation.Sphere
import Canon.Manifold3.KnotDiagram

/-!
# The diagram of genus zero of the unknot on the Riemann sphere

The unit sphere of `ℝ⁴` is split into the hemispheres `0 ≤ x₁` and `x₁ ≤ 0`, and the great
circle `t ↦ (cos t, sin t, 0, 0)`, the unknot, crosses the equatorial 2-sphere `x₁ = 0` at the
points `(-1, 0, 0, 0)` and `(1, 0, 0, 0)`.  The inverse of the stereographic projection from the
second point embeds the Riemann sphere `ℂ ∪ {∞}` onto the equatorial sphere, with `0` going to
the first point and `∞` to the second: the embedding `HeegaardFloer.SphereDiagram.embed`.

## Main results

* `HeegaardFloer.SphereDiagram.isKnotDiagram`: the two hemispheres and the two points form a
  Heegaard diagram of genus zero compatible with the unknot `Knot.unknot.toSphere`.
* `HeegaardFloer.SphereDiagram.pos_of_isHeegaardCrossing`: two curves of the Riemann sphere
  whose images cross with sign `ε` have velocities `v`, `v'` with `ε Im (conj v * v') > 0`.
* `HeegaardFloer.SphereDiagram.isComplexHeegaardDiagram`: with the Riemann sphere it is a
  Heegaard diagram with a complex structure.
* `HeegaardFloer.SphereDiagram.isSymmetricProduct_q₀`: the one-point space is the zero-fold
  symmetric product of a Riemann surface.
-/

noncomputable section

namespace HeegaardFloer

namespace SphereDiagram

open Set Metric Topology Filter OnePoint Manifold3 Manifold3.UnknotDiagram
open Canon.Models.RiemannSphereOnePoint

open scoped Manifold ContDiff

attribute [local instance] Canon.Models.RiemannSphereOnePoint.sphereChartedSpace
  Canon.Models.RiemannSphereOnePoint.sphere_isManifold

/-! ### The orientation of the Riemann sphere -/

/-- The velocity in `ℝ⁴` of the image of a closed curve of the Riemann sphere, at a parameter
where the curve has a non-zero velocity and around which the embedding is, in the chart at the
point `X + i Y`, the stereographic parametrisation with the sign `σ`. -/
theorem hasDerivAt_embed_comp {c : Circle → OnePoint ℂ} (hc : Continuous c) {s : Circle}
    (hv : velocity c s ≠ 0) {σ X Y : ℝ}
    (hform : ∀ w : ℂ, ((embed ((chartAt ℂ (c s)).symm w) :
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) =
      !₂[σ * (w.re ^ 2 + w.im ^ 2 - 1) / (w.re ^ 2 + w.im ^ 2 + 1), 0,
        2 * w.re / (w.re ^ 2 + w.im ^ 2 + 1), σ * (2 * w.im) / (w.re ^ 2 + w.im ^ 2 + 1)])
    (hX : (chartAt ℂ (c s) (c s)).re = X) (hY : (chartAt ℂ (c s) (c s)).im = Y) :
    HasDerivAt (fun θ : ℝ => ((embed (c (s * Circle.exp θ)) :
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)))
      !₂[σ * (4 * (X * (velocity c s).re + Y * (velocity c s).im)) / (X ^ 2 + Y ^ 2 + 1) ^ 2, 0,
        2 * (velocity c s).re / (X ^ 2 + Y ^ 2 + 1) -
          4 * X * (X * (velocity c s).re + Y * (velocity c s).im) / (X ^ 2 + Y ^ 2 + 1) ^ 2,
        σ * (2 * (velocity c s).im / (X ^ 2 + Y ^ 2 + 1) -
          4 * Y * (X * (velocity c s).re + Y * (velocity c s).im) / (X ^ 2 + Y ^ 2 + 1) ^ 2)]
      0 := by
  set Z : ℝ → ℂ := fun θ => chartAt ℂ (c s) (c (s * Circle.exp θ)) with hZdef
  have hZ : HasDerivAt Z (velocity c s) 0 := (differentiableAt_of_deriv_ne_zero hv).hasDerivAt
  have hZ0 : Z 0 = chartAt ℂ (c s) (c s) := by
    simp only [hZdef, Circle.exp_zero, mul_one]
  have hre : HasDerivAt (fun θ => (Z θ).re) (velocity c s).re 0 :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hZ
  have him : HasDerivAt (fun θ => (Z θ).im) (velocity c s).im 0 :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hZ
  have hst := hasDerivAt_stereographic σ hre him
  simp only [hZ0, hX, hY] at hst
  refine hst.congr_of_eventuallyEq ?_
  filter_upwards [eventually_eq_chartAt_symm (H := ℂ) hc s] with θ hθ
  exact (congrArg (fun p : OnePoint ℂ => ((embed p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    EuclideanSpace ℝ (Fin 4))) hθ).trans (hform (Z θ))

/-- **Crossings on the equatorial sphere.** If the images of two closed curves `c` and `c'` of
the Riemann sphere cross with sign `ε` for the splitting of the 3-sphere into the hemispheres
`0 ≤ x₁` and `x₁ ≤ 0`, and the curves have non-zero velocities `v` and `v'` there, then
`ε Im (conj v * v') > 0`: the orientation of the Riemann sphere as a complex curve is that of
the equatorial sphere as the boundary of the first hemisphere. -/
theorem pos_of_isHeegaardCrossing {c c' : Circle → OnePoint ℂ} {s t : Circle} {ε : ℤˣ}
    (hv : velocity c s ≠ 0) (hv' : velocity c' t ≠ 0)
    (h : IsHeegaardCrossing (Manifold.sphereOrientation 3) lower upper (embed ∘ c) (embed ∘ c')
      s t ε) :
    0 < ((ε : ℤ) : ℝ) * ((starRingEnd ℂ) (velocity c s) * velocity c' t).im := by
  have hc : Continuous c := isEmbedding_embed.continuous_iff.2 h.2.1.continuous
  have hc' : Continuous c' := isEmbedding_embed.continuous_iff.2 h.2.2.1.continuous
  have hst : c' t = c s := (isEmbedding_embed.injective h.eq).symm
  have h₁ : ∀ p ∈ lower, 0 ≤ (p : EuclideanSpace ℝ (Fin 4)) 1 := fun p hp =>
    (mem_lower_iff p).1 hp
  have h₂ : ∀ p ∈ upper, (p : EuclideanSpace ℝ (Fin 4)) 1 ≤ 0 := fun p hp =>
    (mem_upper_iff p).1 hp
  rw [im_conj_mul]
  obtain hP | ⟨z₀, hP⟩ : c s = (∞ : OnePoint ℂ) ∨ ∃ z₀ : ℂ, c s = (z₀ : OnePoint ℂ) := by
    induction hcs : c s using OnePoint.rec with
    | infty => exact Or.inl rfl
    | coe z => exact Or.inr ⟨z, rfl⟩
  · have hform : ∀ (P : OnePoint ℂ), P = (∞ : OnePoint ℂ) → ∀ w : ℂ,
        ((embed ((chartAt ℂ P).symm w) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
          EuclideanSpace ℝ (Fin 4)) =
        !₂[-1 * (w.re ^ 2 + w.im ^ 2 - 1) / (w.re ^ 2 + w.im ^ 2 + 1), 0,
          2 * w.re / (w.re ^ 2 + w.im ^ 2 + 1),
          -1 * (2 * w.im) / (w.re ^ 2 + w.im ^ 2 + 1)] := by
      rintro _ rfl w
      exact coe_embed_sphereInv w
    have hzero : ∀ (P : OnePoint ℂ), P = (∞ : OnePoint ℂ) → chartAt ℂ P P = 0 := by
      rintro _ rfl
      change chartZero (sphereInv ∞) = 0
      rw [sphereInv_infty, chartZero_coe]
    have hp : ((embed (c s) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
        EuclideanSpace ℝ (Fin 4)) =
        !₂[-1 * ((0 : ℝ) ^ 2 + (0 : ℝ) ^ 2 - 1) / ((0 : ℝ) ^ 2 + (0 : ℝ) ^ 2 + 1), 0,
          2 * (0 : ℝ) / ((0 : ℝ) ^ 2 + (0 : ℝ) ^ 2 + 1),
          -1 * (2 * (0 : ℝ)) / ((0 : ℝ) ^ 2 + (0 : ℝ) ^ 2 + 1)] := by
      rw [hP, embed_infty, coe_zPt]
      norm_num
    exact h.pos_of_equator h₁ h₂ (by norm_num) hp
      (hasDerivAt_embed_comp hc hv (hform _ hP) (by rw [hzero _ hP]; rfl)
        (by rw [hzero _ hP]; rfl))
      (hasDerivAt_embed_comp hc' hv' (hform _ (hst.trans hP))
        (by rw [hzero _ (hst.trans hP)]; rfl) (by rw [hzero _ (hst.trans hP)]; rfl))
      (re_ne_zero_or_im_ne_zero hv) (re_ne_zero_or_im_ne_zero hv')
  · have hform : ∀ (P : OnePoint ℂ), P = (z₀ : OnePoint ℂ) → ∀ w : ℂ,
        ((embed ((chartAt ℂ P).symm w) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
          EuclideanSpace ℝ (Fin 4)) =
        !₂[1 * (w.re ^ 2 + w.im ^ 2 - 1) / (w.re ^ 2 + w.im ^ 2 + 1), 0,
          2 * w.re / (w.re ^ 2 + w.im ^ 2 + 1),
          1 * (2 * w.im) / (w.re ^ 2 + w.im ^ 2 + 1)] := by
      rintro _ rfl w
      exact (coe_embed_coe w).trans (planeVec_eq w)
    have hzero : ∀ (P : OnePoint ℂ), P = (z₀ : OnePoint ℂ) → chartAt ℂ P P = z₀ := by
      rintro _ rfl
      exact chartZero_coe z₀
    have hp : ((embed (c s) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
        EuclideanSpace ℝ (Fin 4)) =
        !₂[1 * (z₀.re ^ 2 + z₀.im ^ 2 - 1) / (z₀.re ^ 2 + z₀.im ^ 2 + 1), 0,
          2 * z₀.re / (z₀.re ^ 2 + z₀.im ^ 2 + 1),
          1 * (2 * z₀.im) / (z₀.re ^ 2 + z₀.im ^ 2 + 1)] := by
      rw [hP]
      exact (coe_embed_coe z₀).trans (planeVec_eq z₀)
    exact h.pos_of_equator h₁ h₂ (by norm_num) hp
      (hasDerivAt_embed_comp hc hv (hform _ hP) (by rw [hzero _ hP]) (by rw [hzero _ hP]))
      (hasDerivAt_embed_comp hc' hv' (hform _ (hst.trans hP))
        (by rw [hzero _ (hst.trans hP)]) (by rw [hzero _ (hst.trans hP)]))
      (re_ne_zero_or_im_ne_zero hv) (re_ne_zero_or_im_ne_zero hv')

/-! ### The diagram of genus zero -/

/-- The great circle `t ↦ (cos t, sin t, 0, 0)` is the standard unknot, seen in the 3-sphere. -/
theorem unknot_eq : unknot = Knot.unknot.toSphere :=
  Knot.Link.ext fun i t => Subtype.ext (by
    rw [Subsingleton.elim i 0, coe_unknot, Knot.Link.coe_unknot_toSphere_apply])

/-- The two hemispheres, without circles, with the images of `0` and `∞` as basepoints of the
first and of the second kind, form a Heegaard diagram of genus zero compatible with the
unknot. -/
theorem isKnotDiagram (α β : Fin (0 + 1 - 1) → Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    IsKnotDiagram 0 1 lower upper α β ![embed ((0 : ℂ) : OnePoint ℂ)] ![embed ∞]
      Knot.unknot.toSphere := by
  rw [embed_zero, embed_infty, ← unknot_eq]
  refine ⟨⟨isPointedHeegaardDiagram α β wPt_mem, isPointedHeegaardDiagram α β zPt_mem⟩,
    fun i => ?_, ?_, ?_, lower_arcs α fun i => Fin.elim0 i, upper_arcs β fun i => Fin.elim0 i⟩
  · rw [Matrix.cons_val_fin_one, Matrix.cons_val_fin_one]
    exact crosses
  · simpa using wPt_ne_zPt
  · rw [carrier_inter]
    ext x
    simp [or_comm]

/-- With the Riemann sphere embedded onto the equatorial sphere, the diagram of genus zero is a
Heegaard diagram with a complex structure. -/
theorem isComplexHeegaardDiagram
    (α β : Fin (0 + 1 - 1) → Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    IsComplexHeegaardDiagram (Manifold.sphereOrientation 3) 0 1 lower upper α β
      ![embed ((0 : ℂ) : OnePoint ℂ)] embed := by
  have hd : IsPointedHeegaardDiagram 0 1 lower upper α β ![embed ((0 : ℂ) : OnePoint ℂ)] := by
    rw [embed_zero]
    exact isPointedHeegaardDiagram α β wPt_mem
  exact ⟨hd, ⟨hd.isHeegaardSplitting, isEmbedding_embed,
      contMDiff_and_injective_mfderiv_embed.1, contMDiff_and_injective_mfderiv_embed.2,
      range_embed, fun c c' s t ε hv hv' h => pos_of_isHeegaardCrossing hv hv' h⟩,
    fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩

/-- The Riemann sphere with the points `0` and `∞` is the Heegaard surface, with its two
basepoints, of a Heegaard diagram of genus zero of the unknot with a complex structure. -/
theorem exists_diagram (a b : Fin 0 → Set (OnePoint ℂ)) :
    ∃ (H₁ H₂ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
      (α β : Fin 0 → Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (ι : OnePoint ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      IsKnotDiagram 0 1 H₁ H₂ α β ![ι ((0 : ℂ) : OnePoint ℂ)] ![ι ∞] Knot.unknot.toSphere ∧
        IsComplexHeegaardDiagram (Manifold.sphereOrientation 3) 0 1 H₁ H₂ α β
          ![ι ((0 : ℂ) : OnePoint ℂ)] ι ∧
        (∀ k, a k = ι ⁻¹' range (α k)) ∧ ∀ k, b k = ι ⁻¹' range (β k) :=
  ⟨lower, upper, fun k => k.elim0, fun k => k.elim0, embed,
    isKnotDiagram _ _, isComplexHeegaardDiagram _ _, fun k => k.elim0, fun k => k.elim0⟩

/-! ### The symmetric product of dimension zero -/

/-- The one-point space is the zero-fold symmetric product of every Riemann surface. -/
theorem isSymmetricProduct_q₀ (S : Type*) [TopologicalSpace S] [ChartedSpace ℂ S]
    [IsManifold 𝓘(ℂ) ω S] : IsSymmetricProduct (GenusZero.q₀ S) := by
  refine ⟨inferInstance, inferInstance, inferInstance, mdifferentiable_const, ?_, fun p p' => ?_⟩
  · refine IsOpenMap.isQuotientMap (fun s _ => isOpen_discrete _) continuous_const
      fun y => ⟨fun k => k.elim0, Subsingleton.elim _ _⟩
  · exact ⟨fun _ => ⟨1, Subsingleton.elim _ _⟩, fun _ => Subsingleton.elim _ _⟩

end SphereDiagram

end HeegaardFloer
