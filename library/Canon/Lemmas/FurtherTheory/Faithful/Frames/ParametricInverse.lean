/-
Inverses of smooth families of elliptic operators, up to finitely many functions.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Frames.Evaluation
import Canon.Lemmas.FurtherTheory.Faithful.Frames.OperatorNorm
import Canon.Lemmas.FloerAnalysis.CR.SemiFredholm
import Canon.Lemmas.GaugeAnalysis.WebElliptic.SmoothRange

/-!
# Inverses of smooth families of elliptic operators

Let `T y` be a smooth family of elliptic operators on a closed manifold that are their own formal
adjoints.  Adding to `T y` the finite rank operator of finitely many smooth functions gives an
operator that is invertible on the smooth functions for all `y` near `y₀` as soon as it is
injective for `y = y₀`, and its inverse keeps smooth families smooth.

## Main results

* `FurtherTheory.Faithful.bijective_add_finiteRank`: injective operators are bijective.
* `FurtherTheory.Faithful.IsSmoothOperatorFamily.eventually_injective`: so are their neighbours.
* `FurtherTheory.Faithful.IsSmoothOperatorFamily.isSmoothFamily_of_apply_eq`: the solutions are
  smooth.
-/

open Bundle Set Filter EllipticPatch Manifold MeasureTheory
open scoped Manifold ContDiff Topology
open ContinuousLinearMap (IsFredholm)

noncomputable section

namespace FurtherTheory.Faithful

section Banach

variable {𝕜 : Type*} [RCLike 𝕜] {X Y : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- An injective compact perturbation of a Fredholm operator of index zero is bijective. -/
theorem bijective_add_of_injective [CompleteSpace X] [CompleteSpace Y] {u K : X →L[𝕜] Y}
    (hu : IsFredholm u) (h0 : u.toLinearMap.index = 0) (hK : IsCompactOperator K)
    (hi : Function.Injective (u + K)) : Function.Bijective (u + K) := by
  obtain ⟨h1, h2⟩ := FloerAnalysis.isFredholm_add_compact hu hK
  have := h1.finite_coker
  have h3 := LinearMap.index_of_injective (f := (u + K).toLinearMap) hi
  rw [h2, h0] at h3
  exact ⟨hi, LinearMap.range_eq_top.1 (Submodule.Quotient.subsingleton_iff.1
    ((Module.finrank_zero_iff (R := 𝕜)).1 (by omega)))⟩

/-- An operator of rank one is compact. -/
theorem isCompactOperator_smulRight (f : X →L[𝕜] 𝕜) (y : Y) :
    IsCompactOperator (f.smulRight y) :=
  (isCompactOperator_of_locallyCompactSpace_dom f).clm_comp
    (ContinuousLinearMap.toSpanSingleton 𝕜 y)

end Banach

universe u v

variable {n : ℕ} {M : Type v} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x))
  {𝕜 : Type u} [RCLike 𝕜]

/-- The pairing with a smooth function on the model of the Sobolev space. -/
def modelPairing (k : ℕ) (t : contMDiffSections (𝓡 n) 𝕜 𝕜 (Bundle.Trivial M 𝕜)) :
    SobolevModel g 𝕜 k →L[𝕜] 𝕜 :=
  sobolevPairing g k t ∘L (modelEquiv g 𝕜 k : SobolevModel g 𝕜 k →L[𝕜] _)

/-- The pairing of two smooth functions. -/
@[simp]
theorem modelPairing_toModel (k : ℕ)
    (t s : contMDiffSections (𝓡 n) 𝕜 𝕜 (Bundle.Trivial M 𝕜)) :
    modelPairing g k t (toModel g k s) = sectionInner g t s := by
  simp [modelPairing, sobolevPairing_toSobolevSections]

/-- The finite rank operator of smooth functions `κ i`, from a Sobolev space to another. -/
def modelFiniteRank {N : ℕ} (κ : Fin N → contMDiffSections (𝓡 n) 𝕜 𝕜 (Bundle.Trivial M 𝕜))
    (k l : ℕ) : SobolevModel g 𝕜 k →L[𝕜] SobolevModel g 𝕜 l :=
  ∑ i, (modelPairing g k (κ i)).smulRight (toModel g l (κ i))

/-- The finite rank operator of smooth functions `κ i`. -/
def finiteRank {N : ℕ} (κ : Fin N → contMDiffSections (𝓡 n) 𝕜 𝕜 (Bundle.Trivial M 𝕜)) :
    contMDiffSections (𝓡 n) 𝕜 𝕜 (Bundle.Trivial M 𝕜) →ₗ[𝕜]
      contMDiffSections (𝓡 n) 𝕜 𝕜 (Bundle.Trivial M 𝕜) where
  toFun s := ∑ i, sectionInner g (κ i) s • κ i
  map_add' s t := by simp only [sectionInner_add_right, add_smul, Finset.sum_add_distrib]
  map_smul' c s := by
    simp only [sectionInner_smul_right, mul_smul, Finset.smul_sum, RingHom.id_apply]

/-- The finite rank operator on smooth functions. -/
@[simp]
theorem modelFiniteRank_toModel {N : ℕ}
    (κ : Fin N → contMDiffSections (𝓡 n) 𝕜 𝕜 (Bundle.Trivial M 𝕜)) (k l : ℕ)
    (s : contMDiffSections (𝓡 n) 𝕜 𝕜 (Bundle.Trivial M 𝕜)) :
    modelFiniteRank g κ k l (toModel g k s) = toModel g l (finiteRank g κ s) := by
  simp [modelFiniteRank, finiteRank]

variable {m : ℕ} {D D' : contMDiffSections (𝓡 n) 𝕜 𝕜 (Bundle.Trivial M 𝕜) →ₗ[𝕜]
  contMDiffSections (𝓡 n) 𝕜 𝕜 (Bundle.Trivial M 𝕜)}

/-- Elliptic regularity: solutions of an elliptic equation with smooth right hand side are
smooth. -/
theorem exists_toModel_eq_of_modelExtension_eq (hm : 1 ≤ m) (hD : IsEllipticOperator m D)
    (hadj : IsFormalAdjoint g D D') (k : ℕ) {u : SobolevModel g 𝕜 (k + m)}
    {t : contMDiffSections (𝓡 n) 𝕜 𝕜 (Bundle.Trivial M 𝕜)}
    (h : modelExtension g k hD.1 u = toModel g k t) : ∃ s, toModel g (k + m) s = u := by
  have hp := hD.sobolevExtension_properties hm hadj k
  have hker := hp.2.1
  have hrange := hp.2.2.1
  have h' : sobolevExtension g k hD.1 (modelEquiv g 𝕜 (k + m) u) = toSobolevSections g k t := by
    have := congrArg (modelEquiv g 𝕜 k) h
    simpa [modelExtension] using this
  have ht : toSobolevSections g k t ∈ sobolevAnnihilator g k (LinearMap.ker D') := by
    rw [← hrange]
    exact ⟨_, h'⟩
  have hpair : ∀ v ∈ LinearMap.ker D', sectionInner g v t = 0 := fun v hv => by
    have h1 := (mem_sobolevAnnihilator g).1 ht v hv
    rwa [sobolevPairing_toSobolevSections] at h1
  obtain ⟨s₀, hs₀⟩ := GaugeAnalysis.exists_apply_eq_of_isEllipticOperator hm hD hadj t hpair
  have h0 : sobolevExtension g k hD.1 (toSobolevSections g (k + m) s₀) =
      toSobolevSections g k t := by rw [sobolevExtension_toSobolevSections, hs₀]
  have hk : sobolevExtension g k hD.1
      (modelEquiv g 𝕜 (k + m) u - toSobolevSections g (k + m) s₀) = 0 :=
    ((sobolevExtension g k hD.1).map_sub _ _).trans (sub_eq_zero.2 (h'.trans h0.symm))
  obtain ⟨s₁, -, hs₁⟩ := hker.le hk
  refine ⟨s₁ + s₀, (modelEquiv g 𝕜 (k + m)).injective ?_⟩
  exact (modelEquiv_toModel g (k + m) _).trans (((toSobolevSections g (k + m)).map_add s₁ s₀).trans
    (eq_sub_iff_add_eq.1 hs₁))

/-- The finite rank operators are compact. -/
theorem isCompactOperator_modelFiniteRank {N : ℕ}
    (κ : Fin N → contMDiffSections (𝓡 n) 𝕜 𝕜 (Bundle.Trivial M 𝕜)) (k l : ℕ) :
    IsCompactOperator (modelFiniteRank g κ k l) :=
  (compactOperator (RingHom.id 𝕜) (SobolevModel g 𝕜 k) (SobolevModel g 𝕜 l)).sum_mem
    fun _ _ => isCompactOperator_smulRight _ _

/-- The extensions of an elliptic operator that is its own formal adjoint are Fredholm operators
of index zero. -/
theorem isFredholm_modelExtension (hm : 1 ≤ m) (hD : IsEllipticOperator m D)
    (hadj : IsFormalAdjoint g D D) (k : ℕ) :
    IsFredholm (modelExtension g k hD.1) ∧ (modelExtension g k hD.1).toLinearMap.index = 0 := by
  obtain ⟨h1, -, -, h2⟩ := hD.sobolevExtension_properties hm hadj k
  obtain ⟨h3, h4, -⟩ := EllipticFredholm.isFredholm_conj h1 (modelEquiv g 𝕜 (k + m)).symm
    (modelEquiv g 𝕜 k).symm
  exact ⟨h3, h4.trans (h2.trans (sub_self _))⟩

/-- A point of the Sobolev space that an elliptic operator and a finite rank operator send to a
smooth function is smooth. -/
theorem exists_toModel_eq_of_add_eq (hm : 1 ≤ m) (hD : IsEllipticOperator m D)
    (hadj : IsFormalAdjoint g D D) {N : ℕ}
    {κ : Fin N → contMDiffSections (𝓡 n) 𝕜 𝕜 (Bundle.Trivial M 𝕜)} {k : ℕ}
    {u : SobolevModel g 𝕜 (k + m)} {t : contMDiffSections (𝓡 n) 𝕜 𝕜 (Bundle.Trivial M 𝕜)}
    (h : (modelExtension g k hD.1 + modelFiniteRank g κ (k + m) k) u = toModel g k t) :
    ∃ s, toModel g (k + m) s = u ∧ (D + finiteRank g κ) s = t := by
  have h1 : modelExtension g k hD.1 u =
      toModel g k (t - ∑ i, modelPairing g (k + m) (κ i) u • κ i) := by
    rw [map_sub, ← h]
    simp [modelFiniteRank]
  obtain ⟨s, rfl⟩ := exists_toModel_eq_of_modelExtension_eq g hm hD hadj k h1
  refine ⟨s, rfl, toModel_injective g k ?_⟩
  rw [← h]
  simp

/-- If an elliptic operator that is its own formal adjoint and a finite rank operator together are
injective on smooth functions, then they are bijective on every Sobolev space. -/
theorem bijective_modelExtension_add (hm : 1 ≤ m) (hD : IsEllipticOperator m D)
    (hadj : IsFormalAdjoint g D D) {N : ℕ}
    {κ : Fin N → contMDiffSections (𝓡 n) 𝕜 𝕜 (Bundle.Trivial M 𝕜)}
    (hi : Function.Injective (D + finiteRank g κ)) (k : ℕ) :
    Function.Bijective (modelExtension g k hD.1 + modelFiniteRank g κ (k + m) k) := by
  obtain ⟨hF, h0⟩ := isFredholm_modelExtension g hm hD hadj k
  refine bijective_add_of_injective hF h0 (isCompactOperator_modelFiniteRank g κ _ _)
    ((injective_iff_map_eq_zero _).2 fun u hu => ?_)
  obtain ⟨s, rfl, hs⟩ := exists_toModel_eq_of_add_eq g hm hD hadj (hu.trans (map_zero _).symm)
  rw [hi (hs.trans (map_zero _).symm), map_zero]

/-- If an elliptic operator that is its own formal adjoint and a finite rank operator together are
injective on smooth functions, then they are bijective there. -/
theorem bijective_add_finiteRank (hm : 1 ≤ m) (hD : IsEllipticOperator m D)
    (hadj : IsFormalAdjoint g D D) {N : ℕ}
    {κ : Fin N → contMDiffSections (𝓡 n) 𝕜 𝕜 (Bundle.Trivial M 𝕜)}
    (hi : Function.Injective (D + finiteRank g κ)) :
    Function.Bijective (D + finiteRank g κ) := by
  refine ⟨hi, fun t => ?_⟩
  obtain ⟨u, hu⟩ := (bijective_modelExtension_add g hm hD hadj hi 0).2 (toModel g 0 t)
  obtain ⟨s, -, hs⟩ := exists_toModel_eq_of_add_eq g hm hD hadj hu
  exact ⟨s, hs⟩

variable {Y : Type u} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] {O : Set Y}
  {T : Y → contMDiffSections (𝓡 n) 𝕜 𝕜 (Bundle.Trivial M 𝕜) →ₗ[𝕜]
    contMDiffSections (𝓡 n) 𝕜 𝕜 (Bundle.Trivial M 𝕜)}
  {N : ℕ} {κ : Fin N → contMDiffSections (𝓡 n) 𝕜 𝕜 (Bundle.Trivial M 𝕜)}

variable (O T κ) in
/-- A family of differential operators plus a finite rank operator, on the Sobolev spaces. -/
def shiftedFamily (k m : ℕ) (h : ∀ y ∈ O, IsDifferentialOperator m (T y)) (y : Y) :
    SobolevModel g 𝕜 (k + m) →L[ℝ] SobolevModel g 𝕜 k :=
  familyExtension g O T k m h y + (modelFiniteRank g κ (k + m) k).restrictScalars ℝ

omit [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] in
/-- The family on smooth functions. -/
theorem shiftedFamily_toModel (k : ℕ) (h : ∀ y ∈ O, IsDifferentialOperator m (T y)) {y : Y}
    (hy : y ∈ O) (s : contMDiffSections (𝓡 n) 𝕜 𝕜 (Bundle.Trivial M 𝕜)) :
    shiftedFamily g O T κ k m h y (toModel g (k + m) s) =
      toModel g k ((T y + finiteRank g κ) s) := by
  rw [shiftedFamily, add_apply, familyExtension_toModel g k h hy, LinearMap.add_apply, map_add,
    ← modelFiniteRank_toModel g κ (k + m) k]
  rfl

omit [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] in
/-- Where the operator is injective on smooth functions it is invertible on the Sobolev spaces. -/
theorem exists_equiv_shiftedFamily (hm : 1 ≤ m) (hell : ∀ y ∈ O, IsEllipticOperator m (T y))
    (hadj : ∀ y ∈ O, IsFormalAdjoint g (T y) (T y)) (k : ℕ)
    (h : ∀ y ∈ O, IsDifferentialOperator m (T y)) {y : Y} (hy : y ∈ O)
    (hi : Function.Injective (T y + finiteRank g κ)) :
    ∃ e : SobolevModel g 𝕜 (k + m) ≃L[ℝ] SobolevModel g 𝕜 k,
      (e : SobolevModel g 𝕜 (k + m) →L[ℝ] _) = shiftedFamily g O T κ k m h y := by
  have hb := bijective_modelExtension_add g hm (hell y hy) (hadj y hy) hi k
  have he : ⇑(shiftedFamily g O T κ k m h y) =
      ⇑(modelExtension g k (hell y hy).1 + modelFiniteRank g κ (k + m) k) := by
    ext1 u
    simp [shiftedFamily, familyExtension, hy]
  rw [← he] at hb
  exact ⟨.ofBijective _ (LinearMap.ker_eq_bot.2 hb.1) (LinearMap.range_eq_top.2 hb.2),
    ContinuousLinearEquiv.coe_ofBijective _ _ _⟩

/-- The shifted family is smooth in the operator norm. -/
theorem IsSmoothOperatorFamily.contDiffOn_shiftedFamily (hO : IsOpen O)
    (hT : IsSmoothOperatorFamily m O T) (k : ℕ) :
    ContDiffOn ℝ ∞ (shiftedFamily g O T κ k m hT.isDifferentialOperator) O :=
  (hT.contDiffOn_familyExtension g hO k).add contDiffOn_const

/-- If a member of a smooth family of elliptic operators and a finite rank operator together are
injective, then so are the members near it. -/
theorem IsSmoothOperatorFamily.eventually_injective (hO : IsOpen O)
    (hT : IsSmoothOperatorFamily m O T) (hm : 1 ≤ m) (hell : ∀ y ∈ O, IsEllipticOperator m (T y))
    (hadj : ∀ y ∈ O, IsFormalAdjoint g (T y) (T y)) {y₀ : Y} (hy₀ : y₀ ∈ O)
    (hi : Function.Injective (T y₀ + finiteRank g κ)) :
    ∀ᶠ y in 𝓝 y₀, Function.Injective (T y + finiteRank g κ) := by
  obtain ⟨e, he⟩ := exists_equiv_shiftedFamily g hm hell hadj 0 hT.isDifferentialOperator hy₀ hi
  have hc := (hT.contDiffOn_shiftedFamily (κ := κ) g hO 0).continuousOn.continuousAt
    (hO.mem_nhds hy₀)
  have hev := hc.eventually (he ▸ ContinuousLinearEquiv.nhds e)
  filter_upwards [hev, hO.mem_nhds hy₀] with y ⟨e', he'⟩ hy
  refine (injective_iff_map_eq_zero _).2 fun s hs => toModel_injective g (0 + m) (e'.injective ?_)
  have h1 := shiftedFamily_toModel (κ := κ) g 0 hT.isDifferentialOperator hy s
  rw [← he', hs, map_zero] at h1
  exact h1.trans (by simp)

/-- The solutions of the shifted equations with smooth right hand sides form a smooth family. -/
theorem IsSmoothOperatorFamily.isSmoothFamily_of_apply_eq (hO : IsOpen O)
    (hT : IsSmoothOperatorFamily m O T) (hm : 1 ≤ m) (hell : ∀ y ∈ O, IsEllipticOperator m (T y))
    (hadj : ∀ y ∈ O, IsFormalAdjoint g (T y) (T y))
    (hi : ∀ y ∈ O, Function.Injective (T y + finiteRank g κ))
    {f h : Y → contMDiffSections (𝓡 n) 𝕜 𝕜 (Bundle.Trivial M 𝕜)}
    (hh : IsSmoothFamily (M := M) (W := 𝕜) n O fun y => (h y).1)
    (hf : ∀ y ∈ O, (T y + finiteRank g κ) (f y) = h y) :
    IsSmoothFamily (M := M) (W := 𝕜) n O fun y => (f y).1 := by
  refine isSmoothFamily_of_contDiffOn_toModel g hO fun k => ?_
  have hid : IsDifferentialOperator m (LinearMap.id : contMDiffSections (𝓡 n) 𝕜 𝕜
      (Bundle.Trivial M 𝕜) →ₗ[𝕜] _) := isDifferentialOperator_id.mono (Nat.zero_le m)
  have h1 : ContDiffOn ℝ ∞ (fun y => toModel g (k + m) (f y)) O := fun y₀ hy₀ => by
    obtain ⟨e, he⟩ := exists_equiv_shiftedFamily g hm hell hadj k hT.isDifferentialOperator hy₀
      (hi y₀ hy₀)
    have hinv : ContDiffAt ℝ ∞ (fun y => ContinuousLinearMap.inverse
        (shiftedFamily g O T κ k m hT.isDifferentialOperator y) (toModel g k (h y))) y₀ := by
      refine ContDiffAt.clm_apply ?_ ((hh.contDiffOn_toModel g hO k).contDiffAt (hO.mem_nhds hy₀))
      exact (he ▸ contDiffAt_map_inverse e).comp y₀
        ((hT.contDiffOn_shiftedFamily g hO k).contDiffAt (hO.mem_nhds hy₀))
    refine (hinv.congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [hO.mem_nhds hy₀] with y hy
    obtain ⟨e', he'⟩ := exists_equiv_shiftedFamily g hm hell hadj k hT.isDifferentialOperator hy
      (hi y hy)
    have h2 := shiftedFamily_toModel (κ := κ) g k hT.isDifferentialOperator hy (f y)
    rw [← he', hf y hy] at h2
    rw [← he', ContinuousLinearMap.inverse_equiv, ← h2]
    exact (e'.symm_apply_apply _).symm
  refine (((modelExtension g k hid).restrictScalars ℝ).contDiff.comp_contDiffOn h1).congr
    fun y _ => ?_
  exact (modelExtension_toModel g k hid (f y)).symm

end FurtherTheory.Faithful

end
