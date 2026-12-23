/-
Charts of 3-manifolds on the circle times the plane.
-/
import Canon.Lemmas.TopologicalTheories.Excision.StandardPieces
import Canon.Lemmas.TopologicalTheories.Excision.TorusExample
import Canon.Lemmas.Manifold.Orientation.Sum
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Lemmas.Manifold.Surgery.LocalDiffeomorph
import Canon.Lemmas.Manifold3.SolidTorusOrientation
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.RingTheory.Complex

/-!
# Charts on the circle times the plane

Parts of oriented 3-manifolds are described by maps of the circle times an open set of the plane
that are smooth and preserve orientation.  Such a map gives collars of the tori over circles in the
plane, and two such maps give a map from one part to the other.

## Main definitions and results

* `SingularDetection.IsSolidChart`: these maps.
* `SingularDetection.IsSolidChart.isCollar`: the collars.
* `SingularDetection.IsSolidChart.of_eventually_eq`: maps from one part to another.
-/

open Manifold3 Set Filter Topology FarTopology.Excision
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.SingularDetection

/-- The orientation of `ℝ × ℂ`. -/
abbrev solidOrientation : Manifold.Orientation 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ) :=
  .ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex

/-- A map of the second coordinate preserves orientation where its Jacobian is positive. -/
theorem preservesAt_prodMap {g : ℂ → ℂ} {q : ℝ × ℂ} (hg : DifferentiableAt ℝ g q.2)
    (h : 0 < (fderiv ℝ g q.2).det) :
    solidOrientation.PreservesAt solidOrientation (Prod.map id g) q := by
  refine Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_
  have h1 : HasFDerivAt (Prod.map id g) ((ContinuousLinearMap.id ℝ ℝ).prodMap (fderiv ℝ g q.2)) q :=
    (hasFDerivAt_id q.1).prodMap q hg.hasFDerivAt
  rwa [h1.fderiv, ContinuousLinearMap.det, ContinuousLinearMap.coe_prodMap, LinearMap.det_prodMap,
    ContinuousLinearMap.coe_id, LinearMap.det_id, one_mul]

/-- The Jacobian of a holomorphic map is positive where its derivative is not zero. -/
theorem det_fderiv_pos_of_hasDerivAt {g : ℂ → ℂ} {c z : ℂ} (hg : HasDerivAt g c z) (hc : c ≠ 0) :
    0 < (fderiv ℝ g z).det := by
  have h1 : fderiv ℝ g z = (ContinuousLinearMap.toSpanSingleton ℂ c).restrictScalars ℝ :=
    (hg.hasFDerivAt.restrictScalars ℝ).fderiv
  have h2 : ((fderiv ℝ g z : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) = Algebra.lmul ℝ ℂ c := by
    rw [h1]
    ext
    all_goals simp [mul_comm]
  rw [ContinuousLinearMap.det, h2]
  show 0 < Algebra.norm ℝ c
  rw [Algebra.norm_complex_apply]
  exact Complex.normSq_pos.2 hc

/-- The exponential of the second coordinate is smooth. -/
theorem contDiff_prodMap_exp : ContDiff ℝ ∞ (Prod.map id Complex.exp : ℝ × ℂ → ℝ × ℂ) :=
  contDiff_id.prodMap Complex.contDiff_exp

/-- The exponential of the second coordinate preserves orientation. -/
theorem preserves_prodMap_exp :
    solidOrientation.Preserves solidOrientation (Prod.map id Complex.exp) := fun q =>
  preservesAt_prodMap ((Complex.hasDerivAt_exp q.2).differentiableAt.restrictScalars ℝ)
    (det_fderiv_pos_of_hasDerivAt (Complex.hasDerivAt_exp q.2) (Complex.exp_ne_zero q.2))

/-- A map of space to `ℝ × ℂ` preserves orientation where its Jacobian is positive. -/
theorem preservesAt_of_det_pos {f : EuclideanSpace ℝ (Fin 3) → ℝ × ℂ} {q : EuclideanSpace ℝ (Fin 3)}
    {D : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℂ} (hf : HasFDerivAt f D q)
    (h : 0 < realComplexBasis.det fun j => D (EuclideanSpace.single j 1)) :
    TorusModel.spaceOrientation.PreservesAt solidOrientation f q := by
  have hb := (realComplexBasis.is_basis_iff_det (v := fun j => D (EuclideanSpace.single j 1))).2
    h.ne'.isUnit
  let b : Module.Basis (Fin 3) ℝ (ℝ × ℂ) := .mk hb.1 hb.2.ge
  let A : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] ℝ × ℂ :=
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.equiv b (Equiv.refl _)
  have hA : (A : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ × ℂ) = D := by
    refine (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.ext fun j => ?_
    refine ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.equiv_apply j b (Equiv.refl _)).trans ?_
    simp [b]
  have ho (e : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = Module.finrank ℝ (ℝ × ℂ)) :
      Orientation.reindex ℝ (ℝ × ℂ) (finCongr e) (Orientation.map _ A
        TorusModel.stdFrame.orientation) = stdOrientationRealComplex := by
    rw [← Module.Basis.orientation_map, ← Module.Basis.orientation_reindex,
      stdOrientationRealComplex_eq]
    refine ((Module.Basis.orientation_eq_iff_det_pos _ _).2 ?_).symm
    rw [Module.Basis.det_reindex]
    refine h.trans_eq (congrArg _ (funext fun j => ?_))
    rw [Function.comp_apply, Module.Basis.reindex_apply, Module.Basis.map_apply,
      TorusModel.stdFrame_apply]
    exact (congrArg (fun L : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ × ℂ =>
      L (EuclideanSpace.single j 1)) hA).symm
  refine ⟨A, fun v => ?_, ho _⟩
  rw [mfderiv_eq_fderiv, hf.fderiv]
  exact congrArg (fun L : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ × ℂ => L v) hA

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y]

/-- The map `Ψ` of the circle times the plane is smooth and preserves orientation over `U`. -/
def IsSolidChart (o : Manifold.Orientation (𝓡 3) Y) (Ψ : Circle → ℂ → Y) (U : Set ℂ) : Prop :=
  ∀ s : ℝ, ∀ z ∈ U,
    ContMDiffAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (fun q : ℝ × ℂ => Ψ (Circle.exp q.1) q.2) (s, z) ∧
      solidOrientation.PreservesAt o (fun q : ℝ × ℂ => Ψ (Circle.exp q.1) q.2) (s, z)

namespace IsSolidChart

variable {o : Manifold.Orientation (𝓡 3) Y} {Ψ : Circle → ℂ → Y} {U V : Set ℂ}

/-- A part of a chart is a chart. -/
theorem mono (h : IsSolidChart o Ψ U) (hV : V ⊆ U) : IsSolidChart o Ψ V :=
  fun s z hz => h s z (hV hz)

/-- A change of the complex coordinate with positive Jacobian. -/
theorem comp (h : IsSolidChart o Ψ U) {g : ℂ → ℂ} (hg : ∀ z ∈ V, ContDiffAt ℝ ∞ g z)
    (hg' : ∀ z ∈ V, 0 < (fderiv ℝ g z).det) (hgU : MapsTo g V U) :
    IsSolidChart o (fun p z => Ψ p (g z)) V := fun s z hz => by
  obtain ⟨h1, h2⟩ := h s (g z) (hgU hz)
  have h3 : ContMDiffAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) ∞ (Prod.map id g) (s, z) :=
    (contDiffAt_id.prodMap' (p := (s, z)) (hg z hz)).contMDiffAt
  exact ⟨ContMDiffAt.comp (f := Prod.map id g) (s, z) h1 h3,
    Manifold.Orientation.PreservesAt.comp (f := Prod.map id g) h2
      (preservesAt_prodMap ((hg z hz).differentiableAt (by simp)) (hg' z hz))
      (h1.mdifferentiableAt (by simp)) (h3.mdifferentiableAt (by simp))⟩

/-- A change of the complex coordinate by an entire function without critical points. -/
theorem comp_of_hasDerivAt (h : IsSolidChart o Ψ U) {g g' : ℂ → ℂ}
    (hg : ∀ z, HasDerivAt g (g' z) z) (hg' : ∀ z, g' z ≠ 0) (hgU : MapsTo g V U) :
    IsSolidChart o (fun p z => Ψ p (g z)) V := by
  have h1 : Differentiable ℂ g := fun z => (hg z).differentiableAt
  exact h.comp (fun z _ => (h1.contDiff.restrict_scalars ℝ).contDiffAt)
    (fun z _ => det_fderiv_pos_of_hasDerivAt (hg z) (hg' z)) hgU

/-- The chart as the opposite point of the circle is used. -/
theorem neg (h : IsSolidChart o Ψ U) : IsSolidChart o (fun p => Ψ (-p)) U := fun s z hz => by
  obtain ⟨h1, h2⟩ := h (s + Real.pi) z hz
  let f : ℝ × ℂ → ℝ × ℂ := fun q => q + (Real.pi, 0)
  have hf : ContDiff ℝ ∞ f := contDiff_id.add contDiff_const
  have hfs : f (s, z) = (s + Real.pi, z) := by simp [f]
  have he : (fun q : ℝ × ℂ => Ψ (-Circle.exp q.1) q.2) =
      (fun q : ℝ × ℂ => Ψ (Circle.exp q.1) q.2) ∘ f := funext fun q => by
    have h3 : Circle.exp (q.1 + Real.pi) = -Circle.exp q.1 := Circle.ext (by
      rw [Circle.exp_add, Circle.coe_mul, Circle.coe_exp Real.pi, Complex.exp_pi_mul_I]
      simp)
    simp [f, h3]
  have h3 : solidOrientation.PreservesAt solidOrientation f (s, z) :=
    Manifold.Orientation.preservesAt_ofModel_of_det_pos _ (by
      rw [show fderiv ℝ f (s, z) = .id ℝ _ from ((hasFDerivAt_id _).add_const _).fderiv]
      simp [ContinuousLinearMap.det])
  rw [← hfs] at h1 h2
  rw [he]
  exact ⟨ContMDiffAt.comp (s, z) h1 hf.contMDiff.contMDiffAt,
    h2.comp h3 (h1.mdifferentiableAt (by simp)) (hf.contMDiff.mdifferentiableAt (by simp))⟩

variable {Y' : Type} [TopologicalSpace Y'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y']
  [IsManifold (𝓡 3) ∞ Y'] {o' : Manifold.Orientation (𝓡 3) Y'} {Ψ' : Circle → ℂ → Y'}

/-- A chart followed by a smooth map that preserves orientation. -/
theorem postcomp (h : IsSolidChart o Ψ U) {f : Y → Y'} (hf : ContMDiff (𝓡 3) (𝓡 3) ∞ f)
    (ho : o.Preserves o' f) : IsSolidChart o' (fun p z => f (Ψ p z)) U := fun s z hz => by
  obtain ⟨h1, h2⟩ := h s z hz
  exact ⟨(hf _).comp (s, z) h1, (ho _).comp h2 ((hf _).mdifferentiableAt (by simp))
    (h1.mdifferentiableAt (by simp))⟩

/-- A chart is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt (h : IsSolidChart o Ψ U) (hU : IsOpen U) (s : ℝ) {z : ℂ}
    (hz : z ∈ U) : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞
      (fun q : ℝ × ℂ => Ψ (Circle.exp q.1) q.2) (s, z) :=
  (h s z hz).2.isLocalDiffeomorphAt BoundarylessManifold.isInteriorPoint (by
    filter_upwards [continuous_snd.continuousAt.eventually (hU.mem_nhds hz)] with q hq
    exact (h q.1 q.2 hq).1)

/-- A map that carries one chart to another is a local diffeomorphism and preserves orientation. -/
theorem of_eventually_eq (h : IsSolidChart o Ψ U) (h' : IsSolidChart o' Ψ' U) (hU : IsOpen U)
    {f : Y → Y'} {z : ℂ} (hz : z ∈ U) (hf : ∀ᶠ w in 𝓝 z, ∀ p, f (Ψ p w) = Ψ' p w) (p : Circle) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f (Ψ p z) ∧ o.PreservesAt o' f (Ψ p z) := by
  obtain ⟨s, rfl⟩ := Circle.exp_surjective p
  have he : ∀ᶠ q : ℝ × ℂ in 𝓝 (s, z), f (Ψ (Circle.exp q.1) q.2) = Ψ' (Circle.exp q.1) q.2 := by
    filter_upwards [continuous_snd.continuousAt.eventually hf] with q hq
    exact hq _
  have h1 := Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq
    (h.isLocalDiffeomorphAt hU s hz) (h'.isLocalDiffeomorphAt hU s hz) he
  exact ⟨h1, (h s z hz).2.of_comp_right ((h' s z hz).2.congr_of_eventuallyEq
      (he.mono fun q hq => hq.symm)) (h1.contMDiffAt.mdifferentiableAt (by simp))
    ((h s z hz).1.mdifferentiableAt (by simp))⟩

/-- **The collar** of the torus over the unit circle of the plane. -/
theorem isCollar {X : TwistedLink} {Ψ : Circle → ℂ → X.Y} (h : IsSolidChart X.orientation Ψ U)
    {k : ℝ → ℝ} (hk : ContDiff ℝ ∞ k) (hk' : ∀ s, 0 < deriv k s)
    (hU : ∀ s (b : Circle), (Real.exp (-k s) : ℂ) * b ∈ U)
    (hinj : ∀ p q z w, z ∈ U → w ∈ U → Ψ p z = Ψ q w → p = q ∧ z = w) {c : TorusLine → X.Y}
    (hc : ∀ q, c q = Ψ q.1.1 (Real.exp (-k q.2) * q.1.2)) :
    IsOpenEmbedding c ∧ ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ c ∧
      IsPositiveCollar X c := by
  let κ : EuclideanSpace ℝ (Fin 3) → ℝ × ℂ := fun q =>
    (q 0, Complex.exp (-k (q 2) + q 1 * Complex.I))
  have hp (j : Fin 3) : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) => q j :=
    contDiff_piLp_apply 2
  have hκ : ContDiff ℝ ∞ κ := (hp 0).prodMk (Complex.contDiff_exp.comp
    ((Complex.ofRealCLM.contDiff.comp (hk.comp (hp 2))).neg.add
      ((Complex.ofRealCLM.contDiff.comp (hp 1)).mul contDiff_const)))
  have hκo (q) : TorusModel.spaceOrientation.PreservesAt solidOrientation κ q := by
    have hP (j : Fin 3) : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) => q j)
        (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) q :=
      (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
    have h2 := ((hk.differentiable (by simp) (q 2)).hasDerivAt.comp_hasFDerivAt q (hP 2))
    have h3 : HasFDerivAt κ _ q := (hP 0).prodMk
      ((((Complex.ofRealCLM.hasFDerivAt.comp q h2).neg).add
        ((Complex.ofRealCLM.hasFDerivAt.comp q (hP 1)).mul_const Complex.I)).cexp)
    refine preservesAt_of_det_pos h3 ?_
    rw [Module.Basis.det_apply, Matrix.det_fin_three]
    simp only [Module.Basis.toMatrix_apply, realComplexBasis_repr_zero, realComplexBasis_repr_one,
      realComplexBasis_repr_two]
    have hw := Complex.normSq_pos.2 (Complex.exp_ne_zero (-k (q 2) + q 1 * Complex.I))
    rw [Complex.normSq_apply] at hw
    simp
    nlinarith [mul_pos hw (hk' (q 2))]
  have hκ2 (q) : (κ q).2 = (Real.exp (-k (q 2)) : ℂ) * Circle.exp (q 1) := by
    rw [Circle.coe_exp, Complex.ofReal_exp, Complex.ofReal_neg, ← Complex.exp_add]
  have hcκ (q) : (c ∘ torusCoord) q = ((fun q : ℝ × ℂ => Ψ (Circle.exp q.1) q.2) ∘ κ) q := by
    rw [Function.comp_apply, Function.comp_apply, hκ2, hc]
    rfl
  have hκU (q) : (κ q).2 ∈ U := hκ2 q ▸ hU (q 2) (Circle.exp (q 1))
  have hs : ContMDiff (𝓡 3) (𝓡 3) ∞ (c ∘ torusCoord) := fun q => by
    rw [funext hcκ]
    exact (h _ _ (hκU q)).1.comp q hκ.contMDiff.contMDiffAt
  have ho (q) : TorusModel.spaceOrientation.PreservesAt X.orientation (c ∘ torusCoord) q := by
    rw [funext hcκ]
    exact Manifold.Orientation.PreservesAt.comp (f := κ) (h _ _ (hκU q)).2 (hκo q)
      ((h _ _ (hκU q)).1.mdifferentiableAt (by simp)) (hκ.contMDiff.mdifferentiableAt (by simp))
  have hloc : IsLocalDiffeomorph (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ c := by
    rintro ⟨⟨a, b⟩, s⟩
    obtain ⟨u, rfl⟩ := Circle.exp_surjective a
    obtain ⟨v, rfl⟩ := Circle.exp_surjective b
    exact Manifold.isLocalDiffeomorphAt_of_comp_right (j := torusCoord)
      (w := WithLp.toLp 2 ![u, v, s]) (isLocalDiffeomorph_torusCoord _)
      ((ho _).isLocalDiffeomorphAt BoundarylessManifold.isInteriorPoint (.of_forall fun q => hs q))
  refine ⟨.of_continuous_injective_isOpenMap hloc.contMDiff.continuous ?_ hloc.isOpenMap,
    hloc.contMDiff, TorusModel.isPositiveCollar_collar (fun _ => rfl) ho⟩
  rintro ⟨⟨a, b⟩, s⟩ ⟨⟨a', b'⟩, s'⟩ e
  rw [hc, hc] at e
  obtain ⟨rfl, h1⟩ := hinj _ _ _ _ (hU s b) (hU s' b') e
  have h2 := congrArg norm h1
  simp only [norm_mul, Circle.norm_coe, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    mul_one] at h2
  obtain rfl := (strictMono_of_deriv_pos hk').injective (neg_injective (Real.exp_injective h2))
  exact Prod.ext (Prod.ext rfl (Circle.ext (mul_left_cancel₀ (by simp) h1))) rfl

end IsSolidChart

end FurtherProofs.SingularDetection
