/-
Lemmas only: the complex structure of the first symmetric product pulled back by a diffeomorphism.
-/
import Canon.FloerAnalysis.Domain
import Canon.HeegaardFloer.Holomorphic.GenericPath
import Canon.Lemmas.FloerApplications.Sutured.RepPushforward
import Canon.Lemmas.HeegaardFloer.ComplexStructurePath
import Canon.Lemmas.HeegaardFloer.Conjugation.SymmetricProduct
import Canon.Lemmas.HeegaardFloer.FirstPower
import Canon.Lemmas.HeegaardFloer.ModuliTransport

/-!
# Complex structures pulled back by a diffeomorphism of the surface

An orientation-preserving diffeomorphism `Φ` of a Riemann surface gives a diffeomorphism of its
first symmetric product.  The complex structure pulled back by it is a path of almost complex
structures that tames every Kähler form, is the complex structure where `Φ` is the identity, and
has as holomorphic disks the preimages of the holomorphic ones; domains go with the points.

## Main definitions and results

* `FloerTheory.SuturedShellSigns.PointPath.symDiffeo`: the diffeomorphism of `Sym¹`.
* `FloerTheory.SuturedShellSigns.PointPath.pullPath`: the pulled-back structure.
* `FloerTheory.SuturedShellSigns.PointPath.isNearlySymmetricPathFor_pullPath`: it is nearly
  symmetric.
* `FloerTheory.SuturedShellSigns.PointPath.isDomain_image`: domains of image classes.
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter HeegaardFloer HeegaardFloer.ModuliTransport

noncomputable section

namespace FloerTheory.SuturedShellSigns.PointPath

attribute [local instance 50] FirstPower.chartedSpace
attribute [local instance] FirstPower.isManifold

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]

/-- The unordered tuple of one point. -/
def single (z : S) : SymmetricProductSpace S 1 := SymmetricProductSpace.mk fun _ => z

/-- The point of an unordered tuple of one point. -/
def entry (s : SymmetricProductSpace S 1) : S := (FirstPower.symmDiffeomorph S).symm s 0

omit [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] in
theorem eq_const (p : Fin 1 → S) : (fun _ : Fin 1 => p 0) = p :=
  funext fun k => by rw [Subsingleton.elim k 0]

omit [RiemannSurface S] [Nonempty S] in
/-- The projection of the first power is holomorphic. -/
theorem contMDiff_eval : ContMDiff 𝓘(ℂ, Fin 1 → ℂ) 𝓘(ℂ) ω fun p : Fin 1 → S => p 0 := fun p => by
  rw [contMDiffAt_iff]
  refine ⟨(continuous_apply 0).continuousAt, ?_⟩
  have hev : (extChartAt 𝓘(ℂ) (p 0) ∘ (fun p' : Fin 1 → S => p' 0) ∘
      (extChartAt 𝓘(ℂ, Fin 1 → ℂ) p).symm) =ᶠ[𝓝 (extChartAt 𝓘(ℂ, Fin 1 → ℂ) p p)]
      fun e : Fin 1 → ℂ => e 0 := by
    filter_upwards [(chartAt (Fin 1 → ℂ) p).open_target.mem_nhds
      ((chartAt (Fin 1 → ℂ) p).map_source (mem_chart_source _ p))] with e he
    exact (chartAt ℂ (p 0)).right_inv (he 0 (mem_univ 0))
  exact ((contDiff_apply ℂ ℂ (0 : Fin 1)).contDiffAt.congr_of_eventuallyEq hev).contDiffWithinAt

/-- The tuple of one point is holomorphic in the point. -/
theorem contMDiff_single : ContMDiff 𝓘(ℂ) 𝓘(ℂ, Fin 1 → ℂ) ω (single (S := S)) := fun z =>
  (FirstPower.contMDiff_mk _).comp z (FirstPower.contMDiffAt_const_pi contMDiffAt_id)

omit [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] in
theorem mk_eq_single (p : Fin 1 → S) : SymmetricProductSpace.mk p = single (p 0) :=
  congrArg SymmetricProductSpace.mk (eq_const p).symm

theorem entry_single (z : S) : entry (single z) = z :=
  congrFun ((FirstPower.symmDiffeomorph S).symm_apply_apply fun _ => z) 0

theorem single_entry (s : SymmetricProductSpace S 1) : single (entry s) = s := by
  rw [entry, single, eq_const]
  exact (FirstPower.symmDiffeomorph S).apply_symm_apply s

/-- The first symmetric product is the surface, as real manifolds. -/
def singleDiffeo :
    S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, Fin 1 → ℂ)⟯ SymmetricProductSpace S 1 where
  toFun := single
  invFun := entry
  left_inv := entry_single
  right_inv := single_entry
  contMDiff_toFun z :=
    ⟨(contMDiff_single z).1, ((contMDiff_single z).2.restrict_scalars ℝ).of_le le_top⟩
  contMDiff_invFun s := by
    have h : ContMDiffAt 𝓘(ℂ, Fin 1 → ℂ) 𝓘(ℂ) ω (entry (S := S)) s :=
      (contMDiff_eval _).comp s (FirstPower.symmDiffeomorph S).symm.contMDiff.contMDiffAt
    exact ⟨h.1, (h.2.restrict_scalars ℝ).of_le le_top⟩

/-- The derivative of the tuple of one point, on the model spaces. -/
def singleDeriv (z : S) : ℂ →L[ℝ] (Fin 1 → ℂ) :=
  mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin 1 → ℂ) (single (S := S)) z

/-- The derivative of the tuple of one point commutes with multiplication by `i`. -/
theorem singleDeriv_mul_I (z : S) (a : ℂ) :
    singleDeriv z (Complex.I * a) = Complex.I • singleDeriv z a := by
  have hc := ((contMDiff_single (S := S)).mdifferentiable (by simp) z).hasMFDerivAt
  set D : ℂ →L[ℂ] (Fin 1 → ℂ) := mfderiv 𝓘(ℂ) 𝓘(ℂ, Fin 1 → ℂ) (single (S := S)) z
  have h2 : HasFDerivWithinAt (writtenInExtChartAt 𝓘(ℂ) 𝓘(ℂ, Fin 1 → ℂ) z (single (S := S))) D
      (Set.range 𝓘(ℂ)) (extChartAt 𝓘(ℂ) z z) := hc.2
  have hr : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin 1 → ℂ) (single (S := S)) z (D.restrictScalars ℝ) :=
    ⟨hc.1, h2.restrictScalars ℝ⟩
  rw [singleDeriv, hr.mfderiv]
  exact D.map_smul Complex.I a

/-- The derivative of the quotient map reads the one entry. -/
theorem mfderiv_mk_apply (p : Fin 1 → S) (w : Fin 1 → ℂ) :
    mfderiv (ModelWithCorners.pi fun _ : Fin 1 => 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin 1 → ℂ)
        (SymmetricProductSpace.mk : (Fin 1 → S) → SymmetricProductSpace S 1) p w =
      singleDeriv (p 0) (w 0) := by
  have he : HasMFDerivAt (ModelWithCorners.pi fun _ : Fin 1 => 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ)
      (fun q : Fin 1 → S => q 0) p (ContinuousLinearMap.proj 0) := by
    refine ⟨(continuous_apply 0).continuousAt, ?_⟩
    have hev : writtenInExtChartAt (ModelWithCorners.pi fun _ : Fin 1 => 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) p
        (fun q : Fin 1 → S => q 0) =ᶠ[𝓝 (extChartAt
          (ModelWithCorners.pi fun _ : Fin 1 => 𝓘(ℝ, ℂ)) p p)] fun e => e 0 := by
      filter_upwards [((chartAt ℂ (p 0)).open_target.preimage (continuous_apply 0)).mem_nhds
        ((chartAt ℂ (p 0)).map_source (mem_chart_source ℂ (p 0)))] with e he
      exact (chartAt ℂ (p 0)).right_inv he
    exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℂ) 0).hasFDerivAt
      |>.congr_of_eventuallyEq hev).hasFDerivWithinAt
  have hs : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin 1 → ℂ) (single (S := S)) (p 0) :=
    (singleDiffeo (S := S)).mdifferentiable (by simp) (p 0)
  exact DFunLike.congr_fun ((hs.hasMFDerivAt.comp p he).congr_of_eventuallyEq
    (Eventually.of_forall fun q => mk_eq_single q)).mfderiv w

variable (Φ : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S)

/-- The diffeomorphism of the first symmetric product. -/
def symDiffeo :
    SymmetricProductSpace S 1 ≃ₘ^∞⟮𝓘(ℝ, Fin 1 → ℂ), 𝓘(ℝ, Fin 1 → ℂ)⟯
      SymmetricProductSpace S 1 :=
  (singleDiffeo.symm.trans Φ).trans singleDiffeo

theorem symDiffeo_single (z : S) : symDiffeo Φ (single z) = single (Φ z) :=
  congrArg (fun x => single (Φ x)) (entry_single z)

theorem symDiffeo_mk (p : Fin 1 → S) :
    symDiffeo Φ (SymmetricProductSpace.mk p) = SymmetricProductSpace.mk fun k => Φ (p k) := by
  rw [mk_eq_single, symDiffeo_single, mk_eq_single]

/-- The derivative of the diffeomorphism of the product, on the model space. -/
def symDeriv (x : SymmetricProductSpace S 1) : (Fin 1 → ℂ) ≃L[ℝ] (Fin 1 → ℂ) :=
  (symDiffeo Φ).mfderivToContinuousLinearEquiv (by simp) x

/-- The complex structure pulled back by the diffeomorphism, as a constant path. -/
def pullPath : EndomorphismPath 𝓘(ℝ, Fin 1 → ℂ) (SymmetricProductSpace S 1) := fun _ x =>
  ((symDeriv Φ x).symm : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)).comp
    (((Complex.I • ContinuousLinearMap.id ℂ (Fin 1 → ℂ)).restrictScalars ℝ).comp
      (symDeriv Φ x : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)))

/-- The diffeomorphism carries the pulled-back structure to the complex structure. -/
theorem intertwines_pullPath :
    Intertwines (symDiffeo Φ) (pullPath Φ)
      (fun _ _ => ((Complex.I • ContinuousLinearMap.id ℂ (Fin 1 → ℂ)).restrictScalars ℝ :
        (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ))) := fun _ x _ =>
  (symDeriv Φ x).apply_symm_apply _

/-- The pulled-back structure is a smooth path of almost complex structures. -/
theorem isAlmostComplexPath_pullPath :
    IsAlmostComplexPath 𝓘(ℝ, Fin 1 → ℂ) (pullPath Φ) :=
  (isAlmostComplexPath_iff (intertwines_pullPath Φ)).1
    ComplexStructurePath.isAlmostComplexPath_smul_I

/-- Where the diffeomorphism is the identity the structure is the complex structure. -/
theorem pullPath_of_eq {O : Set S} (hO : IsOpen O) (hΦ : ∀ z ∈ O, Φ z = z) (s : ℝ)
    {x : SymmetricProductSpace S 1} (hx : entry x ∈ O) (v : Fin 1 → ℂ) :
    pullPath Φ s x v = Complex.I • v := by
  have hev : (symDiffeo Φ : _ → SymmetricProductSpace S 1) =ᶠ[𝓝 x] id := by
    filter_upwards [(hO.preimage singleDiffeo.symm.continuous).mem_nhds hx] with y hy
    show single (Φ (entry y)) = y
    rw [hΦ (entry y) hy, single_entry]
  have hd : mfderiv 𝓘(ℝ, Fin 1 → ℂ) 𝓘(ℝ, Fin 1 → ℂ) (symDiffeo Φ) x =
      ContinuousLinearMap.id ℝ (Fin 1 → ℂ) := by rw [hev.mfderiv_eq, mfderiv_id]; rfl
  have h := intertwines_pullPath Φ s x v
  rw [hd] at h
  exact h

omit [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] in
/-- An invertible real map scales the oriented area by its determinant. -/
theorem im_conj_mul_map (L : ℂ →L[ℝ] ℂ) (a b : ℂ) :
    (starRingEnd ℂ (L a) * L b).im = L.det * (starRingEnd ℂ a * b).im := by
  have h : ∀ z : ℂ, L z = z.re • L 1 + z.im • L Complex.I := fun z => by
    conv_lhs => rw [← Complex.re_add_im z]
    rw [map_add, show ((z.re : ℝ) : ℂ) = z.re • (1 : ℂ) by simp [Complex.real_smul],
      show ((z.im : ℝ) : ℂ) * Complex.I = z.im • Complex.I by simp [Complex.real_smul],
      map_smul, map_smul]
  rw [h a, h b, ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI,
    Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, Complex.basisOneI, Complex.real_smul]
  ring

/-- **The pulled-back structure is nearly symmetric** for an orientation-preserving
diffeomorphism, on every open set over which it is the identity and for every Hermitian metric. -/
theorem isNearlySymmetricPathFor_pullPath
    (hdet : ∀ z, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ z : ℂ →L[ℝ] ℂ).det) {O : Set S} (hO : IsOpen O)
    (hΦ : ∀ z ∈ O, Φ z = z)
    {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
    (hg : ∀ (p : S) (v w : ℂ),
      g.inner p (Complex.I * v) (Complex.I * w) = g.inner p v w) :
    IsNearlySymmetricPathFor
      (SymmetricProductSpace.mk : (Fin 1 → S) → SymmetricProductSpace S 1) (entry ⁻¹' O) g
      (pullPath Φ) := by
  refine ⟨isAlmostComplexPath_pullPath Φ, fun s _ x hx v => pullPath_of_eq Φ hO hΦ s hx v,
    fun s _ p _ v w hv hw => ?_⟩
  set z := p 0
  set L : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ z
  have hsd : ∀ y : S, MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin 1 → ℂ) (single (S := S)) y := fun y =>
    (singleDiffeo (S := S)).mdifferentiable (by simp) y
  have hch : ∀ a : ℂ,
      symDeriv Φ (single z) (singleDeriv z a) = singleDeriv (Φ z) (L a) := fun a => by
    have e : (symDiffeo Φ : _ → SymmetricProductSpace S 1) ∘ single = single ∘ Φ :=
      funext (symDiffeo_single Φ)
    have h1 := mfderiv_comp z ((symDiffeo Φ).mdifferentiable (by simp) (single z)) (hsd z)
    have h2 := mfderiv_comp z (hsd (Φ z)) (Φ.mdifferentiable (by simp) z)
    have h3 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin 1 → ℂ)
        ((symDiffeo Φ : _ → SymmetricProductSpace S 1) ∘ single) z =
          mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin 1 → ℂ) (single ∘ Φ) z := by rw [e]
    exact DFunLike.congr_fun (h1.symm.trans (h3.trans h2)) a
  have hEinj : Function.Injective (singleDeriv (Φ z)) :=
    ((singleDiffeo (S := S)).mfderivToContinuousLinearEquiv (by simp) (Φ z)).injective
  rw [mfderiv_mk_apply, mfderiv_mk_apply, mk_eq_single] at hw
  have h : symDeriv Φ (single z) (singleDeriv z (w 0)) =
      Complex.I • symDeriv Φ (single z) (singleDeriv z (v 0)) := by
    refine (congrArg (symDeriv Φ (single z)) hw).trans ?_
    exact (symDeriv Φ (single z)).apply_symm_apply _
  have hb : L (w 0) = Complex.I * L (v 0) := hEinj (by
    rw [singleDeriv_mul_I, ← hch, ← hch]
    exact h)
  set a := v 0 with ha
  set b := w 0
  have ha0 : a ≠ 0 := fun h0 => hv (funext fun k => by rw [Subsingleton.elim k 0]; exact h0)
  have hLa : L a ≠ 0 := fun h0 => ha0 ((LinearMap.equivOfDetNeZero (L : ℂ →ₗ[ℝ] ℂ)
    (hdet z).ne').injective (h0.trans (map_zero L).symm))
  have hpos : 0 < (starRingEnd ℂ a * b).im := by
    have h1 := im_conj_mul_map L a b
    rw [hb, ← mul_assoc, mul_comm (starRingEnd ℂ (L a)) Complex.I, mul_assoc,
      ← Complex.normSq_eq_conj_mul_self, Complex.I_mul_im, Complex.ofReal_re] at h1
    have h2 := Complex.normSq_pos.2 hLa
    rw [h1] at h2
    exact (pos_iff_pos_of_mul_pos h2).1 (hdet z)
  rw [Fin.sum_univ_one]
  set G : ℂ →L[ℝ] ℂ →L[ℝ] ℝ := g.inner z
  show 0 < G (Complex.I * a) b
  have hdec : b = ((starRingEnd ℂ a * b).re / Complex.normSq a) • a +
      ((starRingEnd ℂ a * b).im / Complex.normSq a) • (Complex.I * a) := by
    have h3 := (Complex.normSq_pos.2 ha0).ne'
    apply Complex.ext <;>
      simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, Complex.mul_re,
        Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.I_re, Complex.I_im,
        smul_eq_mul] <;>
    · field_simp
      rw [Complex.normSq_apply]
      ring
  have hzero : G (Complex.I * a) a = 0 := by
    have h4 : G (Complex.I * (Complex.I * a)) (Complex.I * a) = G (Complex.I * a) a :=
      hg z (Complex.I * a) a
    rw [← mul_assoc, Complex.I_mul_I, neg_one_mul, map_neg, neg_apply,
      show G a (Complex.I * a) = G (Complex.I * a) a from g.symm z a (Complex.I * a)] at h4
    linarith
  rw [hdec, map_add, map_smul, map_smul, hzero, smul_zero, zero_add, smul_eq_mul]
  have key : ∀ u : ℂ, u ≠ 0 → 0 < G u u := fun u hu => g.pos z u hu
  exact mul_pos (div_pos hpos (Complex.normSq_pos.2 ha0))
    (key _ (mul_ne_zero Complex.I_ne_zero ha0))

variable {a b a' b' : Fin 1 → Set S} {x y : SymmetricProductSpace S 1}
  (hdet : ∀ z, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ z : ℂ →L[ℝ] ℂ).det)

include hdet in
/-- Multiplicities go with the points. -/
theorem hasMultiplicity_image {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S 1)} {p : S}
    {n : ℤ} (h : HasMultiplicity SymmetricProductSpace.mk p u n) :
    HasMultiplicity SymmetricProductSpace.mk (Φ p) (compEquiv (symDiffeo Φ) u) n := by
  obtain ⟨Z, ε, hZ, hc, hn⟩ := h
  have hext : ∀ z, z ∈ closedBall (0 : ℂ) 1 →
      diskExtension (compEquiv (symDiffeo Φ) u) z = symDiffeo Φ (diskExtension u z) :=
    fun z hz => by simp [diskExtension, hz]
  refine ⟨Z, ε, fun z hz => ?_, fun z hz => ⟨(hc z hz).1, ?_⟩, hn⟩
  · rw [hext z hz, ← hZ z hz]
    constructor
    · rintro ⟨q, hq, k, hk⟩
      refine ⟨fun i => Φ.symm (q i), (symDiffeo Φ).toEquiv.injective ?_, k, by simp [hk]⟩
      show symDiffeo Φ _ = symDiffeo Φ _
      rw [symDiffeo_mk, ← hq]
      simp
    · rintro ⟨q, hq, k, hk⟩
      exact ⟨fun i => Φ (q i), by rw [← symDiffeo_mk, hq], k, by simp [hk]⟩
  · obtain ⟨hz1, -, r, L, hr0, hrc, hev, hrd, hε, hL⟩ := hc z hz
    refine ⟨fun q hq => ?_, Φ ∘ r, ?_⟩
    · obtain ⟨q', hq', k, hk⟩ := (hZ z (mem_closedBall_zero_iff.2 hz1.le)).2 hz
      refine ⟨0, ?_, fun k _ => Subsingleton.elim k 0⟩
      rw [hext z (mem_closedBall_zero_iff.2 hz1.le), ← hq', symDiffeo_mk] at hq
      rw [congrFun (FirstPower.mk_injective hq) 0, Subsingleton.elim (0 : Fin 1) k, hk]
    set T : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ p
    have hT : HasFDerivAt (fun e => chartAt ℂ (Φ p) (Φ ((chartAt ℂ p).symm e))) T
        (chartAt ℂ p (r z)) := by
      have := (Φ.mdifferentiable (by simp) p).hasMFDerivAt.2
      simp [writtenInExtChartAt, hr0, Function.comp_def] at this ⊢
      exact hasFDerivWithinAt_univ.1 this
    refine ⟨T.comp L, congrArg Φ hr0, Φ.continuous.continuousAt.comp hrc, ?_, ?_, hε, ?_⟩
    · filter_upwards [hev, isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hz1)] with e he he1
      obtain ⟨q, hq, k, hk⟩ := he
      refine ⟨fun i => Φ (q i), ?_, k, by simp [hk]⟩
      rw [← symDiffeo_mk, hq, hext e (ball_subset_closedBall he1)]
    · refine (hT.comp z hrd).congr_of_eventuallyEq ?_
      filter_upwards [hrc.preimage_mem_nhds
        ((chartAt ℂ p).open_source.mem_nhds (hr0 ▸ mem_chart_source ℂ p))] with e he
      simp [(chartAt ℂ p).left_inv he]
    · have hdet' : (T.comp L).det = T.det * L.det := LinearMap.det_comp _ _
      rw [hdet', mul_left_comm]
      exact mul_pos (hdet p) hL

omit [RiemannSurface S] [Nonempty S] in
include hdet in
/-- A diffeomorphism inverse to an orientation-preserving one preserves the orientation. -/
theorem det_symm_pos (z : S) :
    0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ.symm z : ℂ →L[ℝ] ℂ).det := by
  set A : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ (Φ.symm z)
  set B : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ.symm z
  have h : A.det * B.det = 1 := by
    have h1 : A.comp B = ContinuousLinearMap.id ℝ ℂ :=
      ContinuousLinearMap.ext fun w => mfderiv_mfderiv_symm Φ z w
    rw [← (LinearMap.det_comp (A : ℂ →ₗ[ℝ] ℂ) (B : ℂ →ₗ[ℝ] ℂ))]
    exact (congrArg ContinuousLinearMap.det h1).trans LinearMap.det_id
  exact (pos_iff_pos_of_mul_pos (h.symm ▸ one_pos)).1 (hdet _)

omit [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] in
/-- A point on the curve of a family of one curve. -/
theorem mk_mem_torus {p : Fin 1 → S} :
    SymmetricProductSpace.mk p ∈ torus a ↔ p 0 ∈ a 0 := by
  refine ⟨fun ⟨q, hq, he⟩ => ?_, fun h => ⟨p, fun k => by rwa [Subsingleton.elim k 0], rfl⟩⟩
  rw [← congrFun (FirstPower.mk_injective he) 0]
  exact hq 0

/-- The torus of the image of a curve is the image of the torus. -/
theorem image_torus (h : ∀ z, z ∈ a 0 ↔ Φ z ∈ a' 0) : symDiffeo Φ '' torus a = torus a' := by
  ext t
  obtain ⟨q, rfl⟩ := SymmetricProductSpace.mk_surjective t
  have e : SymmetricProductSpace.mk q = symDiffeo Φ (SymmetricProductSpace.mk
      fun k => Φ.symm (q k)) := by simp [symDiffeo_mk]
  have hinj : Function.Injective (symDiffeo Φ) := (symDiffeo Φ).toEquiv.injective
  rw [e, hinj.mem_set_image, mk_mem_torus, h, ← e, mk_mem_torus]
  simp

include hdet in
/-- **Domains of image classes.** -/
theorem isDomain_image (hla : ∀ z, z ∈ a 0 ↔ Φ z ∈ a' 0) (hlb : ∀ z, z ∈ b 0 ↔ Φ z ∈ b' 0)
    {φ : WhitneyClass (torus a) (torus b) x y} {f : S → ℤ}
    (hf : FloerAnalysis.IsDomain a b φ f) :
    FloerAnalysis.IsDomain a' b'
      (FarFloer.Sutured.classImage (image_torus Φ hla) (image_torus Φ hlb) rfl rfl φ)
      (f ∘ Φ.symm) := by
  intro q hq n
  obtain ⟨p, rfl⟩ : ∃ p, Φ p = q := ⟨_, Φ.apply_symm_apply q⟩
  have hp : p ∈ FloerAnalysis.offCurves a b := by
    intro h
    refine hq (h.imp ?_ ?_) <;> intro h' <;> obtain ⟨k, hk⟩ := mem_iUnion.1 h' <;>
      rw [Subsingleton.elim k 0] at hk
    · exact mem_iUnion.2 ⟨0, (hla p).1 hk⟩
    · exact mem_iUnion.2 ⟨0, (hlb p).1 hk⟩
  rw [Function.comp_apply, Φ.symm_apply_apply, ← hf p hp n]
  constructor
  · rintro ⟨u', hu', he, hm⟩
    obtain ⟨u, rfl⟩ := (compEquiv (symDiffeo Φ)).surjective u'
    have hu : IsWhitneyDisk (torus a) (torus b) x y u := by
      have h' := hu'
      refine ⟨fun z hz => (symDiffeo Φ).injective (h'.1 z hz),
        fun z hz => (symDiffeo Φ).injective (h'.2.1 z hz), fun z hz hre => ?_, fun z hz hre => ?_⟩
      · have h₀ : symDiffeo Φ (u z) ∈ symDiffeo Φ '' torus a :=
          (image_torus Φ hla).symm ▸ h'.2.2.1 z hz hre
        obtain ⟨t, ht, e⟩ := h₀
        rwa [← (symDiffeo Φ).toEquiv.injective e]
      · have h₀ : symDiffeo Φ (u z) ∈ symDiffeo Φ '' torus b :=
          (image_torus Φ hlb).symm ▸ h'.2.2.2 z hz hre
        obtain ⟨t, ht, e⟩ := h₀
        rwa [← (symDiffeo Φ).toEquiv.injective e]
    refine ⟨u, hu, (FarFloer.Sutured.classImage (image_torus Φ hla) (image_torus Φ hlb) rfl
      rfl).injective (Eq.trans ?_ he), ?_⟩
    · rfl
    · have h := hasMultiplicity_image Φ.symm (det_symm_pos Φ hdet) hm
      rw [Φ.symm_apply_apply] at h
      have e : compEquiv (symDiffeo Φ.symm) (compEquiv (symDiffeo Φ) u) = u :=
        ContinuousMap.ext fun z => by
          obtain ⟨q, hq⟩ := SymmetricProductSpace.mk_surjective (u z)
          simp [← hq, symDiffeo_mk]
      rwa [e] at h
  · rintro ⟨u, hu, rfl, hm⟩
    have hW : IsWhitneyDisk (torus a') (torus b') (symDiffeo Φ x) (symDiffeo Φ y)
        (compEquiv (symDiffeo Φ) u) :=
      MaslovTransport.isWhitneyDisk_comp
        ((symDiffeo Φ).toHomeomorph : C(SymmetricProductSpace S 1, SymmetricProductSpace S 1))
        (mapsTo_iff_image_subset.2 (image_torus Φ hla).le)
        (mapsTo_iff_image_subset.2 (image_torus Φ hlb).le) rfl rfl hu
    exact ⟨compEquiv (symDiffeo Φ) u, hW, rfl, hasMultiplicity_image Φ hdet hm⟩

end FloerTheory.SuturedShellSigns.PointPath
