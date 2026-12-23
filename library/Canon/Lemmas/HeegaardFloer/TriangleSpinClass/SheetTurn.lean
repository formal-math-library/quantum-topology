/-
The turns of tangent vectors along the loops of a sheet.
-/
import Canon.Lemmas.ComparisonTheorems.FramingNumber.FrameCoordinates
import Canon.Lemmas.ComparisonTheorems.QuadraticLinking.Characteristic.RootedChange
import Canon.Lemmas.FloerAnalysis.SpinClass.DiscTurning
import Canon.Lemmas.FloerAnalysis.SpinPairing.SurfaceReading
import Canon.Lemmas.HeegaardFloer.TriangleSpinClass.Sheet

/-!
# Turns along the loops of a sheet

On a sheet of an almost complex four-manifold the positive normal and a vector made from its spinor
are a section by pairs, and so give a primitive of the first Chern cocycle.  Let two sheets have a
loop in common and a tangent vector `y` along it, with the two normals on one side of a plane that
contains `y`.  Then the primitives differ on the loop by the difference of the turns of the normal
coordinate of `y` on the two sheets.

## Main definitions

* `FloerAnalysis.TriangleSpinClass.IsSheet.section`: the section by pairs of a sheet.
* `FloerAnalysis.TriangleSpinClass.IsSheet.pairAlong`: the normal and a tangent vector along a loop.

## Main results

* `FloerAnalysis.TriangleSpinClass.IsSheet.coboundary`: the primitive of a sheet.
* `FloerAnalysis.TriangleSpinClass.IsSheet.loopValue_sub`: the difference on a common loop.
-/

open scoped Manifold ContDiff Real ComplexConjugate
open Set Function Bundle Module AlgebraicTopology FloerAnalysis.SpinClass PoleDegree
  FloerTheory.NegativeDefinite EulerVect

noncomputable section

namespace FloerAnalysis.TriangleSpinClass

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X] {oX : Manifold.Orientation (𝓡∂ 4) X} {S : AlmostComplexPair oX}

/-- The complex coordinates of a continuous field in two independent ones are continuous. -/
theorem exists_complexComb_eq {A : Type} [TopologicalSpace A] {p : A → X}
    {u v w : ∀ a, TangentSpace (𝓡∂ 4) (p a)}
    (hu : Continuous fun a => (⟨p a, u a⟩ : TangentBundle (𝓡∂ 4) X))
    (hv : Continuous fun a => (⟨p a, v a⟩ : TangentBundle (𝓡∂ 4) X))
    (hw : Continuous fun a => (⟨p a, w a⟩ : TangentBundle (𝓡∂ 4) X))
    (hp : ∀ a, p a ∉ S.punctures) (hi : ∀ a, Injective (S.complexComb (u a) (v a))) :
    ∃ z : A → ℂ × ℂ, Continuous z ∧ ∀ a, S.complexComb (u a) (v a) (z a) = w a := by
  have hfin : ∀ a, FiniteDimensional ℝ (TangentSpace (𝓡∂ 4) (p a)) := fun a =>
    inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 4)))
  let g : ∀ a, (ℂ × ℂ) ≃ₗ[ℝ] TangentSpace (𝓡∂ 4) (p a) := fun a =>
    LinearMap.linearEquivOfInjective (S.complexComb (u a) (v a)) (hi a) (by
      show finrank ℝ (ℂ × ℂ) = finrank ℝ (EuclideanSpace ℝ (Fin 4))
      simp [Module.finrank_prod])
  refine ⟨fun a => (g a).symm (w a), continuous_iff_continuousAt.2 fun a =>
    ComparisonTheorems.FramingNumber.continuousAt_symm_apply g (fun z => ?_) hw.continuousAt,
    fun a => (g a).apply_symm_apply (w a)⟩
  have hJ : ∀ {f : ∀ a, TangentSpace (𝓡∂ 4) (p a)},
      Continuous (fun a => (⟨p a, f a⟩ : TangentBundle (𝓡∂ 4) X)) → ∀ c : ℂ,
        ContinuousAt (fun a => (⟨p a, c.re • f a + c.im • S.J (p a) (f a)⟩ :
          TangentBundle (𝓡∂ 4) X)) a := fun hf c =>
    continuousAt_tangent_add (continuousAt_tangent_smul continuousAt_const hf.continuousAt)
      (continuousAt_tangent_smul continuousAt_const (continuous_J hf hp).continuousAt)
  refine (continuousAt_tangent_add (hJ hu z.1) (hJ hv z.2)).congr (.of_forall fun a => ?_)
  exact congrArg (TotalSpace.mk' _ (p a)) (add_assoc _ _ _).symm

/-- A closed loop in the plane slit along the negative numbers does not turn. -/
theorem winds_of_mem_slitPlane {g : ℝ → ℂ} (hg : Continuous g) (h : ∀ θ, g θ ∈ Complex.slitPlane)
    (hp : g (2 * π) = g 0) : Winds g 0 :=
  ⟨fun θ => Complex.log (g θ), hg.clog h,
    fun θ => Complex.exp_log (Complex.slitPlane_ne_zero (h θ)), by simp [hp]⟩

section Linear

variable {x : X} {ℓ : ℝ × ℂ →L[ℝ] TangentSpace (𝓡∂ 4) x} {n m y w : ℝ × ℂ} {s z : ℂ × ℂ}

/-- A vector of a frame is a complex combination of two others when `J` carries a vector of their
plane to the frame. -/
theorem J_apply_of_complexComb_eq (h : S.complexComb (ℓ n) (ℓ y) z = ℓ w) :
    S.J x (ℓ (z.1.im • n + z.2.im • y)) = ℓ (w - z.1.re • n - z.2.re • y) := by
  have e : z.1.re • ℓ n + z.1.im • S.J x (ℓ n) + z.2.re • ℓ y + z.2.im • S.J x (ℓ y) = ℓ w := h
  simp only [map_add, map_sub, map_smul, ← e]
  abel

/-- The coefficients of a vector of a frame in a positive normal and a vector that is no multiple of
it: they are real, or the imaginary part of the second has the sign of the determinant. -/
theorem IsNormal.coefficients (hℓ : Injective ℓ) (h : IsNormal (S.J x) ℓ n)
    (hy : ∀ r : ℝ, y ≠ r • n) (hz : S.complexComb (ℓ n) (ℓ y) z = ℓ w) :
    z.1.im = 0 ∧ z.2.im = 0 ∧ w = z.1.re • n + z.2.re • y ∨ 0 < z.2.im * triple n y w := by
  have hJ := J_apply_of_complexComb_eq hz
  by_cases hv : z.1.im • n + z.2.im • y = 0
  · have hn : n ≠ 0 := fun e => h.1 0 (by rw [e, map_zero, map_zero])
    have h2 : z.2.im = 0 := by
      by_contra h2
      refine hy (-(z.1.im / z.2.im)) (smul_right_injective _ h2 ?_)
      simp only [smul_smul]
      rw [show z.2.im * -(z.1.im / z.2.im) = -z.1.im by field_simp, neg_smul]
      exact eq_neg_of_add_eq_zero_right hv
    have h1 : z.1.im = 0 := (smul_eq_zero.1 (by simpa [h2] using hv)).resolve_right hn
    rw [hv, map_zero, map_zero] at hJ
    refine Or.inl ⟨h1, h2, ?_⟩
    have := hℓ (hJ.symm.trans (map_zero ℓ).symm)
    rw [sub_sub, sub_eq_zero] at this
    exact this
  · refine Or.inr ((h.2 _ _ hJ hv).trans_eq ?_)
    simp [triple]
    ring

/-- A positive normal and a vector that is no multiple of it are independent over `J`. -/
theorem IsNormal.injective_complexComb (hℓ : Injective ℓ) (h : IsNormal (S.J x) ℓ n)
    (hy : ∀ r : ℝ, y ≠ r • n) : Injective (S.complexComb (ℓ n) (ℓ y)) := by
  refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
  rcases h.coefficients hℓ hy (hz.trans (map_zero ℓ).symm) with ⟨h1, h2, h3⟩ | h3
  · have hn : n ≠ 0 := fun e => h.1 0 (by rw [e, map_zero, map_zero])
    have h4 : z.2.re = 0 := by
      by_contra h4
      refine hy (-(z.1.re / z.2.re)) (smul_right_injective _ h4 ?_)
      simp only [smul_smul]
      rw [show z.2.re * -(z.1.re / z.2.re) = -z.1.re by field_simp, neg_smul]
      exact eq_neg_of_add_eq_zero_right h3.symm
    have h5 : z.1.re = 0 := (smul_eq_zero.1 (by simpa [h4] using h3.symm)).resolve_right hn
    exact Prod.ext (Complex.ext h5 h1) (Complex.ext h4 h2)
  · simp [triple] at h3

/-- The second coefficient of a vector with a positive normal coordinate turns against the normal
coordinate of the second vector. -/
theorem IsNormal.mul_snd_mem_slitPlane (hℓ : Injective ℓ) (h : IsNormal (S.J x) ℓ n)
    (hs : IsSpinor n s ∧ s ≠ 0) (hy : ∀ r : ℝ, y ≠ r • n) {r : ℝ} (hr : 0 < r)
    (hw : normal s w = r) (hz : S.complexComb (ℓ n) (ℓ y) z = ℓ w) :
    normal s y * z.2 ∈ Complex.slitPlane := by
  have hn : n ≠ 0 := fun e => h.1 0 (by rw [e, map_zero, map_zero])
  rcases h.coefficients hℓ hy hz with ⟨-, h2, h3⟩ | h3
  · rw [h3, normal_add, normal_smul, normal_smul, normal_eq_zero hs.1, mul_zero, zero_add,
      show (z.2.re : ℂ) = z.2 from Complex.ext rfl h2.symm, mul_comm] at hw
    exact hw ▸ Complex.ofReal_mem_slitPlane.2 hr
  · have h4 := SpinPairing.normal_det_pos hn hs.1 hs.2 (a := y) (b := z.2.im • w) (τ := 1) (by
      refine h3.trans_eq ?_
      simp [triple]
      ring)
    rw [normal_smul, hw] at h4
    by_contra hc
    obtain ⟨h5, h6⟩ := not_or.1 (Complex.mem_slitPlane_iff.not.1 hc)
    rw [not_not, Complex.mul_im] at h6
    rw [Complex.mul_re] at h5
    have h7 : (conj (normal s y) * (z.2.im * r)).im = -(normal s y).im * z.2.im * r := by
      simp
      ring
    rw [h7, Int.cast_one, one_mul] at h4
    have h8 := pos_of_mul_pos_left h4 hr.le
    have h9 : z.2.im ≠ 0 := fun e => by simp [e] at h8
    refine h5 (pos_of_mul_pos_left (b := z.2.im ^ 2) ?_ (sq_nonneg _))
    rw [show ((normal s y).re * z.2.re - (normal s y).im * z.2.im) * z.2.im ^ 2 =
      -(normal s y).im * z.2.im * (z.2.re ^ 2 + z.2.im ^ 2) by
        linear_combination z.2.re * z.2.im * h6]
    positivity

/-- The first coefficient of another positive normal, on the same side of a plane that contains the
second vector, does not turn. -/
theorem IsNormal.fst_mem_slitPlane (hℓ : Injective ℓ) (h : IsNormal (S.J x) ℓ n)
    (hm : IsNormal (S.J x) ℓ m) (hy : ∀ r : ℝ, y ≠ r • n) {f : ℝ × ℂ →ₗ[ℝ] ℝ} (hfy : f y = 0)
    (hfn : 0 < f n) (hfm : 0 < f m) (hz : S.complexComb (ℓ n) (ℓ y) z = ℓ m) :
    z.1 ∈ Complex.slitPlane := by
  by_cases h1 : z.1.im = 0
  · refine Or.inl ?_
    rcases h.coefficients hℓ hy hz with ⟨-, -, h3⟩ | h3
    · have := congrArg f h3
      rw [map_add, map_smul, map_smul, hfy, smul_zero, add_zero, smul_eq_mul] at this
      exact pos_of_mul_pos_left (this ▸ hfm) hfn.le
    · have h2 : z.2.im ≠ 0 := fun e => by simp [e] at h3
      have hy0 : y ≠ 0 := fun e => hy 0 (by rw [e, zero_smul])
      have h4 := hm.2 _ _ (J_apply_of_complexComb_eq hz) (by simp [h1, h2, hy0])
      refine pos_of_mul_pos_left (h4.trans_eq ?_) h3.le
      simp [triple, h1]
      ring
  · exact Or.inr h1

end Linear

/-- The normal coordinate of the vector that a spinor makes of the second axis. -/
theorem normal_spinorRotation (s : ℂ × ℂ) : normal s (spinorRotation s (0, 1)) =
    (((Complex.normSq s.1 + Complex.normSq s.2) ^ 2 : ℝ) : ℂ) := by
  rw [normal, spinorRotation_conj]
  simp [Complex.real_smul]

/-- It is positive. -/
theorem normal_spinorRotation_pos {s : ℂ × ℂ} (hs : s ≠ 0) :
    0 < (Complex.normSq s.1 + Complex.normSq s.2) ^ 2 :=
  pow_pos (normSq_add_pos hs) 2

variable {A : Type} [TopologicalSpace A] {p : A → X}
  {ℓ : ∀ a, ℝ × ℂ →L[ℝ] TangentSpace (𝓡∂ 4) (p a)} {n : A → ℝ × ℂ} {s : A → ℂ × ℂ}
  {ψ : singularCochain X ℚ 2} {η : singularCochain S.Pairs ℚ 1}

/-- The vectors of continuous coordinates in the frames of a sheet are continuous. -/
theorem IsSheet.continuous_apply (h : IsSheet S p ℓ n s) {Z : Type} [TopologicalSpace Z] {α : Z → A}
    (hα : Continuous α) {y : Z → ℝ × ℂ} (hy : Continuous y) :
    Continuous fun z => (⟨p (α z), ℓ (α z) (y z)⟩ : TangentBundle (𝓡∂ 4) X) := by
  refine continuous_iff_continuousAt.2 fun z => ?_
  have hc : ∀ {c : Z → ℝ} (_ : Continuous c) (e : ℝ × ℂ),
      ContinuousAt (fun z => (⟨p (α z), c z • ℓ (α z) e⟩ : TangentBundle (𝓡∂ 4) X)) z := fun hc e =>
    continuousAt_tangent_smul hc.continuousAt ((h.continuous_frame e).comp hα).continuousAt
  refine (continuousAt_tangent_add (continuousAt_tangent_add (hc (c := fun z => (y z).1)
    (by fun_prop) (1, 0)) (hc (c := fun z => (y z).2.re) (by fun_prop) (0, 1)))
      (hc (c := fun z => (y z).2.im) (by fun_prop) (0, Complex.I))).congr (.of_forall fun z => ?_)
  refine congrArg (TotalSpace.mk' _ (p (α z))) ?_
  simp only [← map_smul, ← map_add]
  refine congrArg (ℓ (α z)) (Prod.ext (by simp) ?_)
  simp

/-- The vector that the lift makes of the second axis is continuous. -/
theorem IsSheet.continuous_spinorRotation (h : IsSheet S p ℓ n s) :
    Continuous fun a => spinorRotation (s a) (0, 1) := by
  have := h.continuous_lift
  simp only [spinorRotation_apply]
  fun_prop

/-- The normal and the vector of the spinor, a section by pairs over a sheet. -/
def IsSheet.section (h : IsSheet S p ℓ n s) : C(A, S.Pairs) :=
  pairSection S (u := fun a => ℓ a (n a)) (w := fun a => ℓ a (spinorRotation (s a) (0, 1)))
    (h.continuous_apply continuous_id h.continuous_normal)
    (h.continuous_apply continuous_id h.continuous_spinorRotation) h.notMem_punctures

/-- The two vectors of the section are independent over `J`. -/
theorem IsSheet.section_mem (h : IsSheet S p ℓ n s) (a : A) : h.section a ∈ S.independentPairs :=
  (ComparisonTheorems.QuadraticLinking.mem_independentPairs_iff_injective S _).2
    ((h.isNormal a).injective_complexComb (h.injective a) fun r e => by
      have h1 := congrArg (normal (s a)) e
      rw [normal_smul, normal_eq_zero (h.isSpinor a).1, mul_zero, normal_spinorRotation] at h1
      exact (normal_spinorRotation_pos (h.isSpinor a).2).ne' (Complex.ofReal_eq_zero.1 h1))

/-- The points of a sheet are continuous. -/
theorem IsSheet.continuous (h : IsSheet S p ℓ n s) : Continuous p :=
  (FiberBundle.continuous_proj _ _).comp (h.continuous_frame 0)

/-- The primitive of a sheet. -/
theorem IsSheet.coboundary (h : IsSheet S p ℓ n s) (hη : IsPairPrimitive S ψ η) :
    singularCoboundary ℚ A ℚ 1 (singularCochainMap ℚ ℚ 1 h.section η) =
      singularCochainMap ℚ ℚ 2 ⟨p, h.continuous⟩ ψ :=
  hη.coboundary h.section h.section_mem

/-- The pairs of the normal and a tangent vector along a loop of a sheet. -/
def IsSheet.pairAlong (h : IsSheet S p ℓ n s) (α : C(Circle, A)) {y : Circle → ℝ × ℂ}
    (hy : Continuous y) : C(Circle, S.Pairs) :=
  pairSection S (u := fun z => ℓ (α z) (n (α z))) (w := fun z => ℓ (α z) (y z))
    (h.continuous_apply α.continuous (h.continuous_normal.comp α.continuous))
    (h.continuous_apply α.continuous hy) fun _ => h.notMem_punctures _

/-- A tangent vector whose normal coordinate turns along a loop is no multiple of the normal. -/
theorem IsSheet.ne_smul_of_winds (h : IsSheet S p ℓ n s) {α : Circle → A} {y : Circle → ℝ × ℂ}
    {k : ℤ} (hk : Winds (fun θ => normal (s (α (Circle.exp θ))) (y (Circle.exp θ))) k) (z : Circle)
    (r : ℝ) : y z ≠ r • n (α z) := fun e => by
  obtain ⟨l, -, hl, -⟩ := hk
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
  refine Complex.exp_ne_zero (l θ) ((hl θ).trans ?_)
  show normal (s _) (y _) = 0
  rw [e, normal_smul, normal_eq_zero (h.isSpinor _).1, mul_zero]

/-- **The primitive of a sheet along a loop**, from the turns of a tangent vector. -/
theorem IsSheet.loopValue_section (h : IsSheet S p ℓ n s) (hη : IsPairPrimitive S ψ η)
    (α : C(Circle, A)) {y : Circle → ℝ × ℂ} (hy : Continuous y) {k : ℤ}
    (hk : Winds (fun θ => normal (s (α (Circle.exp θ))) (y (Circle.exp θ))) k) :
    loopValue η (h.section.comp α) = loopValue η (h.pairAlong α hy) + k := by
  have hyn := h.ne_smul_of_winds hk
  have hi : ∀ z, Injective (S.complexComb (ℓ (α z) (n (α z))) (ℓ (α z) (y z))) := fun z =>
    (h.isNormal _).injective_complexComb (h.injective _) (hyn z)
  have hr := h.continuous_lift.comp α.continuous
  obtain ⟨c, hc, hcz⟩ := exists_complexComb_eq (h.continuous_apply α.continuous
    (h.continuous_normal.comp α.continuous)) (h.continuous_apply α.continuous hy)
    (w := fun z => ℓ (α z) (spinorRotation (s (α z)) (0, 1)))
    ((h.continuous_apply continuous_id h.continuous_spinorRotation).comp α.continuous)
    (fun _ => h.notMem_punctures _) hi
  have hw : Winds (fun θ => (c (Circle.exp θ)).2) (-k) := by
    obtain ⟨l, hl, hle, hln⟩ := hk
    obtain ⟨l', hl', hle', hln'⟩ := winds_of_mem_slitPlane
      (g := fun θ => normal (s (α (Circle.exp θ))) (y (Circle.exp θ)) * (c (Circle.exp θ)).2)
      (by
        have h1 := (SpinClass.continuous_normal.comp (hr.prodMk hy)).comp Circle.exp.continuous
        have h2 := (continuous_snd.comp hc).comp Circle.exp.continuous
        exact h1.mul h2) (fun θ => (h.isNormal _).mul_snd_mem_slitPlane (h.injective _)
        (h.isSpinor _) (hyn _) (normal_spinorRotation_pos (h.isSpinor _).2)
        (normal_spinorRotation _) (hcz _)) (by simp)
    refine ⟨fun θ => l' θ - l θ, hl'.sub hl, fun θ => ?_, ?_⟩
    · rw [Complex.exp_sub, hle', div_eq_iff (Complex.exp_ne_zero _), hle]
      exact mul_comm _ _
    · push_cast
      linear_combination hln' - hln
  have := hη.turn (h.pairAlong α hy) (h.section.comp α) (fun z =>
    (ComparisonTheorems.QuadraticLinking.mem_independentPairs_iff_injective S _).2 (hi z))
    (fun θ => ((1, 0), c (Circle.exp θ))) (fun θ => ?_) (-k) (by simpa [coordDet] using hw)
  · push_cast at this
    linarith
  · refine TotalSpace.ext rfl (heq_of_eq (Prod.ext ?_ (hcz _).symm))
    show ℓ (α (Circle.exp θ)) _ = S.complexComb _ _ ((1 : ℂ), (0 : ℂ))
    simp [combThrough, pairAlong, pairSection]

variable {A' : Type} [TopologicalSpace A'] {p' : A' → X}
  {ℓ' : ∀ a, ℝ × ℂ →L[ℝ] TangentSpace (𝓡∂ 4) (p' a)} {n' : A' → ℝ × ℂ} {s' : A' → ℂ × ℂ}

omit [IsManifold (𝓡∂ 4) ∞ X] in
/-- Pairs of equal vectors are equal. -/
theorem mk_pair_eq {x x' : X} {v w : TangentSpace (𝓡∂ 4) x} {v' w' : TangentSpace (𝓡∂ 4) x'}
    (hv : (⟨x, v⟩ : TangentBundle (𝓡∂ 4) X) = ⟨x', v'⟩)
    (hw : (⟨x, w⟩ : TangentBundle (𝓡∂ 4) X) = ⟨x', w'⟩) :
    (⟨x', (v', w')⟩ : TotalSpace (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4))
      fun x : X => TangentSpace (𝓡∂ 4) x × TangentSpace (𝓡∂ 4) x) = ⟨x, (v, w)⟩ := by
  cases hv
  cases hw
  rfl

/-- **Matched vectors** make with the normals of two sheets pairs with the same value. -/
theorem IsSheet.loopValue_pairAlong_eq (h : IsSheet S p ℓ n s) (h' : IsSheet S p' ℓ' n' s')
    (hη : IsPairPrimitive S ψ η) (α : C(Circle, A)) (α' : C(Circle, A')) {y y' : Circle → ℝ × ℂ}
    (hy : Continuous y) (hy' : Continuous y') (hyn : ∀ z (r : ℝ), y z ≠ r • n (α z))
    (hm : ∀ z, IsMatched (S.J (p (α z))) (ℓ (α z)) (n (α z)) (y z) (ℓ' (α' z)) (n' (α' z))
      (y' z)) : loopValue η (h'.pairAlong α' hy') = loopValue η (h.pairAlong α hy) := by
  choose m f hmy hmn hmJ hfy hfn hfm using hm
  have hi : ∀ z, Injective (S.complexComb (ℓ (α z) (n (α z))) (ℓ (α z) (y z))) := fun z =>
    (h.isNormal _).injective_complexComb (h.injective _) (hyn z)
  obtain ⟨c, hc, hcz⟩ := exists_complexComb_eq (h.continuous_apply α.continuous
    (h.continuous_normal.comp α.continuous)) (h.continuous_apply α.continuous hy)
    (w := fun z => ℓ (α z) (m z)) (((h'.continuous_apply α'.continuous
      (h'.continuous_normal.comp α'.continuous))).congr fun z => (hmn z).symm)
    (fun _ => h.notMem_punctures _) hi
  have hw : Winds (fun θ => (c (Circle.exp θ)).1) 0 := winds_of_mem_slitPlane
    ((continuous_fst.comp hc).comp Circle.exp.continuous) (fun θ =>
      (h.isNormal _).fst_mem_slitPlane (h.injective _) (hmJ _) (hyn _) (hfy _) (hfn _) (hfm _)
        (hcz _)) (by simp)
  have := hη.turn (h.pairAlong α hy) (h'.pairAlong α' hy') (fun z =>
    (ComparisonTheorems.QuadraticLinking.mem_independentPairs_iff_injective S _).2 (hi z))
    (fun θ => (c (Circle.exp θ), (0, 1))) (fun θ => ?_) 0 (by simpa [coordDet] using hw)
  · simpa [sub_eq_zero] using this
  · refine (mk_pair_eq (hmn _) (hmy _)).trans (TotalSpace.ext rfl (heq_of_eq (Prod.ext
      (hcz _).symm ?_)))
    show ℓ (α (Circle.exp θ)) _ = S.complexComb _ _ ((0 : ℂ), (1 : ℂ))
    simp [combThrough, pairAlong, pairSection]

/-- **The values of the primitives of two sheets** along a loop in both differ by the difference of
the turns of a common tangent vector. -/
theorem IsSheet.loopValue_sub (h : IsSheet S p ℓ n s) (h' : IsSheet S p' ℓ' n' s')
    (hη : IsPairPrimitive S ψ η) (α : C(Circle, A)) (α' : C(Circle, A')) {y y' : Circle → ℝ × ℂ}
    (hy : Continuous y) (hy' : Continuous y')
    (hm : ∀ z, IsMatched (S.J (p (α z))) (ℓ (α z)) (n (α z)) (y z) (ℓ' (α' z)) (n' (α' z))
      (y' z)) {k k' : ℤ}
    (hk : Winds (fun θ => normal (s (α (Circle.exp θ))) (y (Circle.exp θ))) k)
    (hk' : Winds (fun θ => normal (s' (α' (Circle.exp θ))) (y' (Circle.exp θ))) k') :
    loopValue (singularCochainMap ℚ ℚ 1 h.section η) α -
      loopValue (singularCochainMap ℚ ℚ 1 h'.section η) α' = k - k' := by
  rw [loopValue_map, loopValue_map, h.loopValue_section hη α hy hk,
    h'.loopValue_section hη α' hy' hk',
    h.loopValue_pairAlong_eq h' hη α α' hy hy' (h.ne_smul_of_winds hk) hm]
  ring

end FloerAnalysis.TriangleSpinClass

end
