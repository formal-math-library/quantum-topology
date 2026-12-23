/-
The forms of surfaces and curves for fields of connections.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.BivectorDivergence
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.ConnectionField
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.SurfaceClass

/-!
# The forms of surfaces and curves for fields of connections

A field of connections is a connection on the universal bundle.  The square of its curvature is
multiplied by a form `β` with compact support in the set of the field and integrated over the
manifold.  For a form `β` of degree `n - 2` this is the two-form of the dual surface, and for a form
of degree `n - 1` it is the three-form of the dual curve.  The exterior derivative of the form of a
surface is the form of its boundary.

## Main definitions

* `FurtherProofs.InstantonKnot.QuaternionBundle.ConnectionField.surfaceForm`: the two-form of a
  surface.
* `FurtherProofs.InstantonKnot.QuaternionBundle.ConnectionField.curveForm`: the three-form of a
  curve.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.ConnectionField.isExtDeriv_surfaceForm`: the
  exterior derivative of the form of a surface.
* `FurtherProofs.InstantonKnot.QuaternionBundle.ConnectionField.isSurfacePrimitive`: the form of a
  closed surface belongs to the surface.
* `FurtherProofs.InstantonKnot.QuaternionBundle.ConnectionField.isBasic_surfaceForm`: the form of
  a surface is basic.
* `FurtherProofs.InstantonKnot.QuaternionBundle.ConnectionField.isBasic_curveForm`: the form of a
  curve is basic.
-/

open scoped Manifold ContDiff Topology Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n}

namespace ConnectionField

variable {F : QuaternionBundle T} {𝒟 : Set (M → PiLp 2 fun _ : Fin n => ℍ[ℝ])} {O : Set M}
  (θ : F.ConnectionField 𝒟 O) {A b : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {x : M}

/-- The horizontal part of a tangent vector at a point. -/
def horizontal (A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) (x : M) :
    (M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) →ₗ[ℝ] PiLp 2 fun _ : Fin n => ℍ[ℝ] :=
  linearize fun b => F.smoothPart b x - F.covForm A (fun y => (θ.toFun y).form A (F.smoothPart b)) x

theorem horizontal_apply (hA : A ∈ 𝒟) (hx : x ∈ O) (hb : F.IsConnection b) :
    θ.horizontal A x b = b x - F.covForm A (fun y => (θ.toFun y).form A b) x := by
  have hs (b) := (θ.isSmoothAt hA (F.isConnection_smoothPart b) hx).isDiffAt
  refine (linearize_apply ⟨fun b c => ?_, fun r b => ?_⟩ b).trans (by rw [smoothPart_apply hb])
  · ext i : 1
    simp only [map_add, PiLp.sub_apply, PiLp.add_apply, Pi.add_apply, covForm_apply,
      MetricBundle.deriv_add (hs b) (hs c), Ring.lie_def]
    noncomm_ring
  · ext i : 1
    simp only [map_smul, PiLp.sub_apply, PiLp.smul_apply, Pi.smul_apply, covForm_apply,
      MetricBundle.deriv_const_smul (hs b), Ring.lie_def, mul_smul_comm, smul_mul_assoc, smul_sub,
      smul_add]

section Horizontal

omit [FiniteDimensional ℝ E] in
private theorem covForm_congr {ξ η : M → ℍ[ℝ]} (h : ξ =ᶠ[𝓝 x] η) :
    F.covForm A ξ x = F.covForm A η x := by
  ext i : 1
  rw [covForm_apply, covForm_apply, MetricBundle.deriv_congr_of_eventuallyEq h, h.eq_of_nhds]

variable (hO : IsOpen O) (hA : A ∈ 𝒟) (hx : x ∈ O)
include hO hA hx

theorem horizontal_gaugeTransform [I.Boundaryless] [T2Space M] {u : M → ℍ[ℝ]}
    (hA' : F.gaugeTransform u A ∈ 𝒟) (hu : u ∈ F.gaugeGroup) (hb : F.IsConnection b) (i : Fin n) :
    θ.horizontal (F.gaugeTransform u A) x (conjForm u b) i =
      (u x)⁻¹ * θ.horizontal A x b i * u x := by
  have h1 := covForm_gaugeTransform (A := A) (hu.1.isSmoothAt x) (ne_zero_of_mem_gaugeGroup hu x)
    (θ.isSmoothAt hA hb hx).isDiffAt i
  rw [θ.horizontal_apply hA hx hb, θ.horizontal_apply hA' hx (hb.conjForm hu), PiLp.sub_apply,
    covForm_congr (Filter.eventually_of_mem (hO.mem_nhds hx) fun y hy =>
      (θ.toFun y).form_gaugeTransform ⟨hA, hy⟩ (θ.isConnection hA) hu hb), h1]
  simp [conjForm, mul_sub, sub_mul]

theorem horizontal_covForm {ξ : M → ℍ[ℝ]} (hξ : F.IsSmooth ξ) (hξ' : ∀ x, (ξ x).re = 0) :
    θ.horizontal A x (F.covForm A ξ) = 0 := by
  have hA' := θ.isConnection hA
  rw [θ.horizontal_apply hA hx (isConnection_covForm hA' hξ hξ'), sub_eq_zero]
  exact covForm_congr (Filter.eventually_of_mem (hO.mem_nhds hx) fun y hy =>
    ((θ.toFun y).form_covForm ⟨hA, hy⟩ hA' hξ hξ').symm)

end Horizontal

/-- The component of a form. -/
private def coord (i : Fin n) : (PiLp 2 fun _ : Fin n => ℍ[ℝ]) →ₗ[ℝ] ℍ[ℝ] :=
  LinearMap.proj i ∘ₗ (WithLp.linearEquiv 2 ℝ _).toLinearMap

private theorem curvaturePairing_apply
    {β : M → PiLp 2 fun _ : Fin n => PiLp 2 fun _ : Fin n => ℝ}
    (A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) (x : M) (q : ℍ[ℝ]) :
    (∑ i, ∑ j, β x i j • innerₗ ℍ[ℝ] (F.curvature A i j x)) q =
      ∑ i, ∑ j, β x i j * ⟪q, F.curvature A i j x⟫ := by
  simp [real_inner_comm]

variable {θ} in
private theorem value_apply {β : M → PiLp 2 fun _ : Fin n => PiLp 2 fun _ : Fin n => ℝ}
    (A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) (x : M)
    (b : Fin 2 → M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) :
    ((∑ i, ∑ j, β x i j • innerₗ ℍ[ℝ] (F.curvature A i j x)).compAlternatingMap
      ((θ.toFun x).curvature A) - alternate (∑ i, ∑ j, β x i j • (innerₗ ℍ[ℝ]).compl₁₂
        (coord i ∘ₗ θ.horizontal A x) (coord j ∘ₗ θ.horizontal A x))) b =
      ∑ i, ∑ j, β x i j * ⟪(θ.toFun x).curvature A b, F.curvature A i j x⟫ -
        (∑ i, ∑ j, β x i j * ⟪θ.horizontal A x (b 0) i, θ.horizontal A x (b 1) j⟫ -
          ∑ i, ∑ j, β x i j * ⟪θ.horizontal A x (b 1) i, θ.horizontal A x (b 0) j⟫) := by
  rw [AlternatingMap.sub_apply, LinearMap.compAlternatingMap_apply, curvaturePairing_apply,
    alternate_apply]
  simp [coord]

/-- The product of a two-form and a one-form. -/
private def pairHorizontal {W : Type*} [AddCommGroup W] [Module ℝ W] (K : W [⋀^Fin 2]→ₗ[ℝ] ℍ[ℝ])
    (h : W →ₗ[ℝ] ℍ[ℝ]) : W [⋀^Fin 3]→ₗ[ℝ] ℝ :=
  .alternatizeUncurryFin
    { toFun w := (innerₗ ℍ[ℝ] (h w)).compAlternatingMap K
      map_add' v w := by ext; simp
      map_smul' c w := by ext; simp }

private theorem pairHorizontal_apply {W : Type*} [AddCommGroup W] [Module ℝ W]
    (K : W [⋀^Fin 2]→ₗ[ℝ] ℍ[ℝ]) (h : W →ₗ[ℝ] ℍ[ℝ]) (a : Fin 3 → W) : pairHorizontal K h a =
      ⟪K ![a 1, a 2], h (a 0)⟫ - ⟪K ![a 0, a 2], h (a 1)⟫ + ⟪K ![a 0, a 1], h (a 2)⟫ := by
  have h1 (i : Fin 3) (v : Fin 2 → W) (hv : ∀ j, i.removeNth a j = v j) :
      (innerₗ ℍ[ℝ] (h (a i))).compAlternatingMap K (i.removeNth a) = ⟪K v, h (a i)⟫ := by
    rw [funext hv, LinearMap.compAlternatingMap_apply, innerₗ_apply_apply, real_inner_comm]
  rw [pairHorizontal, AlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_three]
  refine (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg ((-1) ^ _ • ·) (h1 0 ![a 1, a 2] ?_))
    (congrArg ((-1) ^ _ • ·) (h1 1 ![a 0, a 2] ?_))) (congrArg ((-1) ^ _ • ·)
      (h1 2 ![a 0, a 1] ?_))).trans ?_
  · exact Fin.forall_fin_two.2 ⟨rfl, rfl⟩
  · exact Fin.forall_fin_two.2 ⟨rfl, rfl⟩
  · exact Fin.forall_fin_two.2 ⟨rfl, rfl⟩
  · simp [sub_eq_add_neg]

variable {θ} in
private theorem curveValue_apply {γ : M → PiLp 2 fun _ : Fin n => ℝ}
    (A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) (x : M)
    (b : Fin 3 → M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) :
    pairHorizontal ((θ.toFun x).curvature A) (∑ i, γ x i • coord i ∘ₗ θ.horizontal A x) b =
      ∑ j, γ x j * (⟪(θ.toFun x).curvature A ![b 1, b 2], θ.horizontal A x (b 0) j⟫ -
        ⟪(θ.toFun x).curvature A ![b 0, b 2], θ.horizontal A x (b 1) j⟫ +
          ⟪(θ.toFun x).curvature A ![b 0, b 1], θ.horizontal A x (b 2) j⟫) := by
  have h (a : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) (q : ℍ[ℝ]) :
      ⟪q, (∑ i, γ x i • coord i ∘ₗ θ.horizontal A x) a⟫ =
        ∑ i, γ x i * ⟪q, θ.horizontal A x a i⟫ := by
    simp [inner_sum, inner_smul_right, coord]
  simp only [pairHorizontal_apply, h, mul_add, mul_sub, Finset.sum_add_distrib,
    Finset.sum_sub_distrib]

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  (β : M → PiLp 2 fun _ : Fin n => PiLp 2 fun _ : Fin n => ℝ)

/-- The integral of the product of `β` with the pairing of the vertical part and the curvature. -/
def surfacePrimitive : SectionForm M (PiLp 2 fun _ : Fin n => ℍ[ℝ]) 1 :=
  .ofLinear fun A => linearIntegral T.volume ∘ₗ LinearMap.pi fun x =>
    (∑ i, ∑ j, β x i j • innerₗ ℍ[ℝ] (F.curvature A i j x)) ∘ₗ (θ.toFun x).form A

/-- The two-form of the surface which is dual to `β`. -/
def surfaceForm : SectionForm M (PiLp 2 fun _ : Fin n => ℍ[ℝ]) 2 :=
  .integral T.volume fun x A =>
    (∑ i, ∑ j, β x i j • innerₗ ℍ[ℝ] (F.curvature A i j x)).compAlternatingMap
      ((θ.toFun x).curvature A) - alternate (∑ i, ∑ j, β x i j • (innerₗ ℍ[ℝ]).compl₁₂
        (coord i ∘ₗ θ.horizontal A x) (coord j ∘ₗ θ.horizontal A x))

/-- The three-form of the curve which is dual to `γ`: the integral of the product of `γ` with the
pairing of the curvature and the horizontal part. -/
def curveForm (γ : M → PiLp 2 fun _ : Fin n => ℝ) :
    SectionForm M (PiLp 2 fun _ : Fin n => ℍ[ℝ]) 3 :=
  .integral T.volume fun x A => pairHorizontal ((θ.toFun x).curvature A)
    (∑ i, γ x i • coord i ∘ₗ θ.horizontal A x)

variable {θ} in
/-- The form of a curve depends only on the curvature and the horizontal parts along the curve. -/
theorem curveForm_congr {γ : M → PiLp 2 fun _ : Fin n => ℝ} {A' : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]}
    {a a' : Fin 3 → M → PiLp 2 fun _ : Fin n => ℍ[ℝ]}
    (h : ∀ x ∈ tsupport γ, ∀ i j k l,
      ⟪(θ.toFun x).curvature A ![a i, a j], θ.horizontal A x (a k) l⟫ =
        ⟪(θ.toFun x).curvature A' ![a' i, a' j], θ.horizontal A' x (a' k) l⟫) :
    θ.curveForm γ A a = θ.curveForm γ A' a' :=
  congrArg (linearIntegral _) <| funext fun x => by
    refine (curveValue_apply _ _ _).trans (Eq.trans ?_ (curveValue_apply _ _ _).symm)
    by_cases hx : γ x = 0
    · simp [hx]
    · simp only [h x (subset_tsupport γ hx)]

variable {θ β} [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [I.Boundaryless] in
/-- The vertical parts for a family of connections, extended to the whole manifold. -/
theorem exists_family (hO : IsOpen O) {K : Set M} (hK : IsCompact K) (hKO : K ⊆ O) :
    ∃ χ : M → ℝ, (∀ x ∈ K, χ =ᶠ[𝓝 x] 1) ∧ ∀ {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
      [FiniteDimensional ℝ P] {U : Set P} {B : P → M → PiLp 2 fun _ : Fin n => ℍ[ℝ]}, IsOpen U →
        F.forms.IsSmoothFamily U B → MapsTo B U 𝒟 → ∀ v, F.IsSmoothFamily U fun p x =>
          (χ x • parameterForm (θ.toFun x).form B p) v := by
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  obtain ⟨L, hL, hKL, hLO⟩ := exists_compact_between hK hO hKO
  obtain ⟨χ, hχ1, hχ0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior I (n := ⊤) hK.isClosed
    hKL
  refine ⟨χ, fun x hx => ?_, fun {P _ _ _ U B} hU hB hB' v => ?_⟩
  · exact Filter.Eventually.filter_mono (nhds_le_nhdsSet hx) hχ1
  · refine (MetricBundle.isSmoothFamily_iff_forall hU).2 fun p hp x => ?_
    by_cases hx : x ∈ O
    · exact (θ.isSmoothFamilyAt hU hB hB' p hp x hx v).smul (χ.contMDiff x)
    · refine MetricBundle.IsSmoothFamilyAt.congr_of_eventuallyEq
        ((MetricBundle.isSmoothFamily_iff_forall hU).1 MetricBundle.isSmooth_zero.isSmoothFamily
          p hp x) ?_
      have h1 : ∀ᶠ y in 𝓝 x, y ∉ L :=
        hL.isClosed.isOpen_compl.mem_nhds fun h => hx (hLO h)
      filter_upwards [continuousAt_snd.eventually h1] with z hz
      rw [hχ0 _ hz, zero_smul]
      rfl

section Families

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {U : Set P}
  {B : P → M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {Θ : P → M → P →L[ℝ] ℍ[ℝ]} {K : Set M} {p : P}

variable (θ K U B Θ) in
/-- Over `K` the one-form `Θ` on the parameters of the family `B` is given by the field. -/
private structure IsLift : Prop where
  isSmoothFamily (v : P) : F.IsSmoothFamily U fun p x => Θ p x v
  form_variation {x : M} (hx : x ∈ K) (p v : P) :
    (θ.toFun x).form (B p) (variation B p v) = Θ p x v
  horizontal_variation {x : M} (hx : x ∈ K) {p : P} (hp : p ∈ U) (v : P) :
    θ.horizontal (B p) x (variation B p v) = F.mixedCurvature B Θ p v x
  curvature_variation {x : M} (hx : x ∈ K) {p : P} (hp : p ∈ U) (v w : P) :
    (θ.toFun x).curvature (B p) ![variation B p v, variation B p w] =
      localCurvature (fun q => Θ q x) univ p v w

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [I.Boundaryless] in
private theorem exists_isLift (hO : IsOpen O) (hK : IsCompact K) (hKO : K ⊆ O) (hU : IsOpen U)
    (hB : F.forms.IsSmoothFamily U B) (hB' : MapsTo B U 𝒟) : ∃ Θ, IsLift θ U B Θ K := by
  obtain ⟨χ, hχ, hΘ⟩ := exists_family (θ := θ) hO hK hKO
  let Θ (p : P) (x : M) : P →L[ℝ] ℍ[ℝ] := χ x • parameterForm (θ.toFun x).form B p
  have hΘ1 (p : P) {x : M} (hx : χ x = 1) : Θ p x = parameterForm (θ.toFun x).form B p := by
    show χ x • parameterForm (θ.toFun x).form B p = _
    rw [hx, one_smul]
  refine ⟨Θ, hΘ hU hB hB', fun {x} hx p v => congrArg (· v) (hΘ1 p (hχ x hx).eq_of_nhds).symm,
    fun {x} hx {p} hp v => ?_, fun {x} hx {p} hp v w => ?_⟩
  · refine (θ.horizontal_apply (hB' hp) (hKO hx) (isConnection_fderiv hU hB
      (fun _ hp => (θ.isConnection (hB' hp)).2) hp v)).trans ?_
    refine congrArg (fderiv ℝ (fun q => B q x) p v - ·) (covForm_congr ?_)
    filter_upwards [hχ x hx] with y hy
    exact congrArg (· v) (hΘ1 p hy).symm
  · simp only [hΘ1 _ (hχ x hx).eq_of_nhds]
    refine Eq.trans (congrArg _ ?_) ((θ.toFun x).curvature_eq hU hB
      (fun q hq => ⟨hB' hq, hKO hx⟩) p hp ![v, w])
    exact funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)

omit [SigmaCompactSpace M] in
/-- The two-form of a surface for a family. -/
private theorem surfaceForm_variation (hβ : IsBivector T β) (hU : IsOpen U)
    (hB : F.forms.IsSmoothFamily U B) (h : IsLift θ U B Θ (tsupport β)) (hp : p ∈ U) (v w : P) :
    θ.surfaceForm β (B p) ![variation B p v, variation B p w] = F.slantForm β B Θ p v w := by
  have hm (v : P) := (isSmoothFamily_mixedCurvature hU hB h.isSmoothFamily v).isSmooth hp
  have hc := (F.isParallelPairing_innerForm.forms.isSmooth
    ((isSmoothFamily_localCurvature hU h.isSmoothFamily v w).isSmooth hp)
      ((isSmoothFamily_curvatureForm hU hB).isSmooth hp)).sub
        ((F.isParallelPairing_innerForm.flip.forms.isSmooth (hm w) (hm v)).const_smul 2)
  have h1 : Integrable (fun x => ∑ i, ∑ j, β x i j *
      (⟪localCurvature (fun q => Θ q x) univ p v w, F.curvature (B p) i j x⟫ -
        2 * ⟪F.mixedCurvature B Θ p v x i, F.mixedCurvature B Θ p w x j⟫)) T.volume := by
    have h1 := hβ.isSmooth.integrable_inner hβ.hasCompactSupport hc
    simp only [inner_eq_sum_mul] at h1
    exact h1
  have h2 (x : M) : ((∑ i, ∑ j, β x i j • innerₗ ℍ[ℝ] (F.curvature (B p) i j
      x)).compAlternatingMap ((θ.toFun x).curvature (B p)) - alternate (∑ i, ∑ j, β x i j •
        (innerₗ ℍ[ℝ]).compl₁₂ (coord i ∘ₗ θ.horizontal (B p) x)
          (coord j ∘ₗ θ.horizontal (B p) x))) ![variation B p v, variation B p w] =
      ∑ i, ∑ j, β x i j * (⟪localCurvature (fun q => Θ q x) univ p v w, F.curvature (B p) i j x⟫ -
        2 * ⟪F.mixedCurvature B Θ p v x i, F.mixedCurvature B Θ p w x j⟫) := by
    refine (value_apply (B p) x _).trans ?_
    by_cases hx : β x = 0
    · simp [hx]
    replace hx := subset_tsupport β hx
    have h3 := hβ.sum_mul_swap x fun i j =>
      ⟪F.mixedCurvature B Θ p v x i, F.mixedCurvature B Θ p w x j⟫
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, h.horizontal_variation hx hp,
      h.curvature_variation hx hp, mul_sub, mul_add, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, mul_left_comm _ (2 : ℝ), ← Finset.mul_sum,
      real_inner_comm (F.mixedCurvature B Θ p v x _)] at h3 ⊢
    linear_combination h3
  exact (SectionForm.integral_apply (h1.congr (ae_of_all _ fun x => (h2 x).symm))).trans
    (integral_congr_ae (ae_of_all _ h2))

omit [SigmaCompactSpace M] in
/-- The three-form of a curve for a family. -/
private theorem curveForm_variation {γ : M → PiLp 2 fun _ : Fin n => ℝ}
    (hγ : (MetricBundle.trivial T ℝ).forms.IsSmooth γ) (hγ' : HasCompactSupport γ)
    (hγK : tsupport γ ⊆ K) (hU : IsOpen U) (hB : F.forms.IsSmoothFamily U B) (h : IsLift θ U B Θ K)
    (hp : p ∈ U) (u v w : P) : θ.curveForm γ (B p) ![variation B p u, variation B p v,
      variation B p w] = ∫ x, ∑ j, γ x j *
        (⟪localCurvature (fun q => Θ q x) univ p v w, F.mixedCurvature B Θ p u x j⟫ -
          ⟪localCurvature (fun q => Θ q x) univ p u w, F.mixedCurvature B Θ p v x j⟫ +
            ⟪localCurvature (fun q => Θ q x) univ p u v, F.mixedCurvature B Θ p w x j⟫)
              ∂T.volume := by
  have hm (v : P) := (isSmoothFamily_mixedCurvature hU hB h.isSmoothFamily v).isSmooth hp
  have hK (v w : P) := (isSmoothFamily_localCurvature hU h.isSmoothFamily v w).isSmooth hp
  have hc (u v w : P) := F.isParallelPairing_innerForm.isSmooth (hK v w) (hm u)
  have h1 : Integrable (fun x => ∑ j, γ x j *
      (⟪localCurvature (fun q => Θ q x) univ p v w, F.mixedCurvature B Θ p u x j⟫ -
        ⟪localCurvature (fun q => Θ q x) univ p u w, F.mixedCurvature B Θ p v x j⟫ +
          ⟪localCurvature (fun q => Θ q x) univ p u v, F.mixedCurvature B Θ p w x j⟫)) T.volume :=
    (hγ.integrable_inner hγ' (((hc u v w).sub (hc v u w)).add (hc w u v))).congr
      (ae_of_all _ fun x => (real_inner_comm _ _).trans (PiLp.inner_apply _ _))
  have h2 (x : M) : pairHorizontal ((θ.toFun x).curvature (B p))
      (∑ i, γ x i • coord i ∘ₗ θ.horizontal (B p) x) ![variation B p u, variation B p v,
        variation B p w] = ∑ j, γ x j *
      (⟪localCurvature (fun q => Θ q x) univ p v w, F.mixedCurvature B Θ p u x j⟫ -
        ⟪localCurvature (fun q => Θ q x) univ p u w, F.mixedCurvature B Θ p v x j⟫ +
          ⟪localCurvature (fun q => Θ q x) univ p u v, F.mixedCurvature B Θ p w x j⟫) := by
    refine (curveValue_apply _ _ _).trans ?_
    by_cases hx : γ x = 0
    · simp [hx]
    replace hx := hγK (subset_tsupport γ hx)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      h.curvature_variation hx hp, h.horizontal_variation hx hp]
  exact (SectionForm.integral_apply (h1.congr (ae_of_all _ fun x => (h2 x).symm))).trans
    (integral_congr_ae (ae_of_all _ h2))

end Families

/-- **The exterior derivative of the form of a surface** is a multiple of the form of its boundary,
which is dual to the divergence. -/
theorem isExtDeriv_surfaceForm (hO : IsOpen O) (hβO : tsupport β ⊆ O) (hβ : IsBivector T β) :
    F.forms.IsExtDeriv 𝒟 (θ.surfaceForm β)
      ((-2 : ℝ) • θ.curveForm ((MetricBundle.trivial T ℝ).forms.divergence β)) :=
  MetricBundle.isExtDeriv_of_apply fun {P _ _ _ U B} hU hB hB' => by
    obtain ⟨Θ, h⟩ := exists_isLift (θ := θ) hO hβ.hasCompactSupport hβO hU hB hB'
    have h1 {p : P} (hp : p ∈ U) (v : Fin 2 → P) : (θ.surfaceForm β).pullback B p v =
        F.slantForm β B Θ p (v 0) (v 1) := by
      rw [← surfaceForm_variation hβ hU hB h hp, SectionForm.pullback_apply]
      exact congrArg _ (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))
    refine ⟨fun v => (contDiffOn_slantForm hβ hU hB h.isSmoothFamily _ _).congr fun p hp => h1 hp v,
      fun p hp v => ?_⟩
    have h2 (v : Fin 2 → P) : fderiv ℝ (fun q => (θ.surfaceForm β).pullback B q v) p =
        fderiv ℝ (fun q => F.slantForm β B Θ q (v 0) (v 1)) p :=
      Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem (hU.mem_nhds hp) fun q hq => h1 hq v)
    have h3 := fderiv_slantForm hβ hU hB h.isSmoothFamily hp (v 0) (v 1) (v 2)
    let G := (MetricBundle.trivial T ℝ).forms
    have h4 : tsupport (G.divergence β) ⊆ tsupport β := by
      refine closure_minimal (fun x hx => by_contra fun hx' => hx ?_) (isClosed_tsupport β)
      exact (congrArg traceForm (MetricBundle.gradient_eq_zero_of_notMem_tsupport hx')).trans
        (map_zero traceForm)
    have h5 := curveForm_variation (θ := θ) (G.isParallel_traceForm.isSmooth
      (MetricBundle.isSmooth_gradient hβ.isSmooth)) (hβ.hasCompactSupport.of_isClosed_subset
        (isClosed_tsupport _) h4) h4 hU hB h hp (v 0) (v 1) (v 2)
    have h6 : (fun i => variation B p (v i)) =
        ![variation B p (v 0), variation B p (v 1), variation B p (v 2)] :=
      funext (Fin.forall_fin_succ.2 ⟨rfl, Fin.forall_fin_two.2 ⟨rfl, rfl⟩⟩)
    rw [Fin.sum_univ_three]
    simp only [h2]
    refine Eq.trans ?_ (h3.trans (congrArg (-2 * ·) ((congrArg _ h6).trans h5).symm))
    rw [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, neg_one_sq, one_smul, one_smul,
      neg_one_smul, ← sub_eq_add_neg]
    rfl

variable (hO : IsOpen O) (hβO : tsupport β ⊆ O) (hβ : IsClosedBivector T β)
include hO hβO hβ

/-- **The exterior derivative** of the pairing of the vertical part with the curvature. -/
theorem isExtDeriv_surfacePrimitive : F.forms.IsExtDeriv 𝒟 (θ.surfacePrimitive β)
    (θ.surfaceForm β + (2 : ℝ) • pairForm T β) := by
  refine MetricBundle.isExtDeriv_ofLinear fun {P _ _ _ U B} hU hB hB' => ?_
  obtain ⟨Θ, h⟩ := exists_isLift (θ := θ) hO hβ.hasCompactSupport hβO hU hB hB'
  have hF := isSmoothFamily_curvatureForm hU hB
  have hq := F.isParallelPairing_innerForm.forms
  refine ⟨fun w p => F.slantPrimitive β B Θ p w, fun w p hp => ?_, fun w => ?_, fun p hp v w => ?_⟩
  · have h1 := hβ.integrable (hq.isSmooth ((h.isSmoothFamily w).isSmooth hp) (hF.isSmooth hp))
    refine (congrArg (linearIntegral T.volume) (funext fun x => ?_)).trans (linearIntegral_apply h1)
    refine (curvaturePairing_apply (B p) x _).trans ?_
    by_cases hx : β x = 0
    · simp [hx]
    · exact congrArg (fun q => ∑ i, ∑ j, β x i j * ⟪q, F.curvature (B p) i j x⟫)
        (h.form_variation (subset_tsupport β hx) p w)
  · have h := (hq.isSmoothFamily (h.isSmoothFamily w) hF).contDiffOn_integral_inner hU hβ.isSmooth
      hβ.hasCompactSupport
    simp only [inner_eq_sum_mul] at h
    exact h
  · have h1 := surfaceForm_variation hβ.isBivector hU hB h hp v w
    have h2 : pairForm T β (B p) ![variation B p v, variation B p w] = _ :=
      pairForm_apply hβ ((hB.fderiv hU v).isSmooth hp) ((hB.fderiv hU w).isSmooth hp) (B p)
    rw [slantForm_eq hβ hU hB h.isSmoothFamily hp v w] at h1
    show _ = θ.surfaceForm β (B p) _ + 2 * pairForm T β (B p) _
    rw [h1, h2]
    ring

/-- **The form of a surface without boundary is closed.** -/
theorem isExtDeriv_surfaceForm_of_isClosedBivector :
    F.forms.IsExtDeriv 𝒟 (θ.surfaceForm β) 0 := by
  have h := (isExtDeriv_surfacePrimitive (θ := θ) hO hβO hβ).closed.add
    (((isExtDeriv_pairForm (F := F) hβ).mono (subset_univ _)).const_smul (-2))
  simpa using h

/-- **The two-form belongs to the surface** which is dual to `β`. -/
theorem isSurfacePrimitive : F.IsSurfacePrimitive 𝒟 (fun c => ∫ x, ∑ i, ∑ j, β x i j * c x i j
    ∂T.volume) (θ.surfaceForm β) (θ.surfacePrimitive β) where
  exists_isExtDeriv := ⟨pairForm T β, isExtDeriv_surfacePrimitive hO hβO hβ, fun A _ _ hb hc =>
    pairForm_apply hβ hb hc A⟩
  apply_gaugeTransform {A u a} hA hA' hu ha := congrArg (linearIntegral _) <| funext fun x => by
    have h0 := ne_zero_of_mem_gaugeGroup hu x
    refine (curvaturePairing_apply _ _ _).trans (Eq.trans ?_ (curvaturePairing_apply _ _ _).symm)
    by_cases hx : β x = 0
    · simp [hx]
    simp only [(θ.toFun x).form_gaugeTransform ⟨hA, hβO (subset_tsupport β hx)⟩ hA' hu (ha 0),
      curvature_gaugeTransform (hA'.1.isDiffAt x) (hu.1.isSmoothAt x) h0, inner_conj h0]
  apply_covForm {A ξ a} hA hA' hξ hξ' ha := by
    have h1 := hβ.integrable (F.isParallelPairing_innerForm.forms.isSmooth hξ
      (isSmooth_curvatureForm hA'.1))
    refine (congrArg (linearIntegral T.volume) (funext fun x => ?_)).trans (linearIntegral_apply h1)
    refine (curvaturePairing_apply _ _ _).trans ?_
    by_cases hx : β x = 0
    · simp [hx]
    rw [ha, (θ.toFun x).form_covForm ⟨hA, hβO (subset_tsupport β hx)⟩ hA' hξ hξ']
    rfl

omit [SigmaCompactSpace M] hβ in
/-- **The form of a surface is basic.** -/
theorem isBasic_surfaceForm (h𝒟 : ∀ A ∈ 𝒟, ∀ u ∈ F.gaugeGroup, F.gaugeTransform u A ∈ 𝒟) :
    F.IsBasic 𝒟 (θ.surfaceForm β) where
  apply_gaugeTransform {A u a} hA hA' hu ha := congrArg (linearIntegral _) <| funext fun x => by
    refine (value_apply _ _ _).trans (Eq.trans ?_ (value_apply _ _ _).symm)
    by_cases hx : β x = 0
    · simp [hx]
    have hx' := hβO (subset_tsupport β hx)
    have h0 := ne_zero_of_mem_gaugeGroup hu x
    have h1 := (θ.toFun x).curvature_gaugeTransform ⟨hA, hx'⟩ hA' hu ha
    have h2 (i j) := θ.horizontal_gaugeTransform hO hA hx' (h𝒟 A hA u hu) hu (ha i) j
    simp only [h1, h2, curvature_gaugeTransform (hA'.1.isDiffAt x) (hu.1.isSmoothAt x) h0,
      inner_conj h0]
  apply_eq_zero {A ξ a i} hA hA' hξ hξ' ha := by
    refine (congrArg (linearIntegral T.volume) (funext fun x => ?_)).trans (map_zero _)
    refine (value_apply _ _ _).trans ?_
    by_cases hx : β x = 0
    · simp [hx]
    have hx' := hβO (subset_tsupport β hx)
    have h1 : θ.horizontal A x (a i) = 0 :=
      (congrArg _ ha).trans (θ.horizontal_covForm hO hA hx' hξ hξ')
    have h2 (j k : Fin n) : ⟪θ.horizontal A x (a 0) j, θ.horizontal A x (a 1) k⟫ = 0 ∧
        ⟪θ.horizontal A x (a 1) j, θ.horizontal A x (a 0) k⟫ = 0 := by
      match i, h1 with
      | 0, h1 => simp [h1]
      | 1, h1 => simp [h1]
    rw [(θ.toFun x).curvature_eq_zero ⟨hA, hx'⟩ hA' hξ hξ' ha]
    simp [h2]

omit [SigmaCompactSpace M] hβO hβ in
/-- **The form of a curve is basic.** -/
theorem isBasic_curveForm {γ : M → PiLp 2 fun _ : Fin n => ℝ} (hγO : tsupport γ ⊆ O)
    (h𝒟 : ∀ A ∈ 𝒟, ∀ u ∈ F.gaugeGroup, F.gaugeTransform u A ∈ 𝒟) :
    F.IsBasic 𝒟 (θ.curveForm γ) where
  apply_gaugeTransform {A u a} hA hA' hu ha := curveForm_congr fun x hx i j k l => by
    have h1 : (θ.toFun x).curvature (F.gaugeTransform u A) ![conjForm u (a i), conjForm u (a j)] =
        (u x)⁻¹ * (θ.toFun x).curvature A ![a i, a j] * u x := by
      refine Eq.trans (congrArg _ ?_) ((θ.toFun x).curvature_gaugeTransform ⟨hA, hγO hx⟩ hA' hu
        (b := ![a i, a j]) (Fin.forall_fin_two.2 ⟨ha i, ha j⟩))
      exact funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
    rw [h1, θ.horizontal_gaugeTransform hO hA (hγO hx) (h𝒟 A hA u hu) hu (ha k) l,
      inner_conj (ne_zero_of_mem_gaugeGroup hu x)]
  apply_eq_zero {A ξ a i} hA hA' hξ hξ' ha := by
    refine (congrArg (linearIntegral T.volume) (funext fun x => ?_)).trans (map_zero _)
    refine (curveValue_apply _ _ _).trans ?_
    by_cases hx : γ x = 0
    · simp [hx]
    have hx' := hγO (subset_tsupport γ hx)
    have h1 : θ.horizontal A x (a i) = 0 :=
      (congrArg _ ha).trans (θ.horizontal_covForm hO hA hx' hξ hξ')
    have h2 (b) : (θ.toFun x).curvature A ![a i, b] = 0 :=
      (θ.toFun x).curvature_eq_zero ⟨hA, hx'⟩ hA' hξ hξ' (i := 0) ha
    have h3 (b) : (θ.toFun x).curvature A ![b, a i] = 0 :=
      (θ.toFun x).curvature_eq_zero ⟨hA, hx'⟩ hA' hξ hξ' (i := 1) ha
    match i, h1, h2, h3 with
    | 0, h1, h2, _ => simp [h1, h2]
    | 1, h1, h2, h3 => simp [h1, h2, h3]
    | 2, h1, _, h3 => simp [h1, h3]

end ConnectionField

end FurtherProofs.InstantonKnot.QuaternionBundle
