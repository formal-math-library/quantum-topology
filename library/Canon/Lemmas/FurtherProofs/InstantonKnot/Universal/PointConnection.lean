/-
Connections on the bundle over the connections modulo gauge which belongs to a point.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.BasicForm
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.PointFormChange

/-!
# Connections at a point

The fibre of a bundle at a point is the fibre of a bundle over the space of connections modulo
gauge.  A connection on the latter has a curvature, and this gives a closed four-form.

## Main definitions

* `FurtherProofs.InstantonKnot.QuaternionBundle.PointConnection F 𝒟 x`: connections at `x` over
  the connections in `𝒟`.
* `FurtherProofs.InstantonKnot.QuaternionBundle.PointConnection.fourForm`: the four-form.

## Main results

* `FurtherProofs.InstantonKnot.sum_fderiv_pointForm`: the four-form of a connection on a vector
  space is closed.
* `FurtherProofs.InstantonKnot.QuaternionBundle.PointConnection.isExtDeriv_fourForm`,
  `FurtherProofs.InstantonKnot.QuaternionBundle.PointConnection.isBasic_fourForm`: the four-form
  is closed and basic.
-/

open scoped Manifold ContDiff Topology Quaternion RealInnerProductSpace
open Set Manifold

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.InstantonKnot

section Parameters

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {θ : P → P →L[ℝ] ℍ[ℝ]}

/-- The four-form of a connection on a vector space is closed. -/
theorem sum_fderiv_pointForm {p : P} (hθ : ContDiffAt ℝ 2 θ p) (r s t u v : P) :
    fderiv ℝ (fun q => pointForm θ q s t u v) p r - fderiv ℝ (fun q => pointForm θ q r t u v) p s +
        fderiv ℝ (fun q => pointForm θ q r s u v) p t -
        fderiv ℝ (fun q => pointForm θ q r s t v) p u +
        fderiv ℝ (fun q => pointForm θ q r s t u) p v = 0 := by
  have hd (r s t u v : P) : fderiv ℝ (fun q => pointForm θ q s t u v) p r =
      (⟪localCurvature θ univ p s t, fderiv ℝ (fun q => localCurvature θ univ q u v) p r⟫ +
        ⟪localCurvature θ univ p u v, fderiv ℝ (fun q => localCurvature θ univ q s t) p r⟫) -
      (⟪localCurvature θ univ p s u, fderiv ℝ (fun q => localCurvature θ univ q t v) p r⟫ +
        ⟪localCurvature θ univ p t v, fderiv ℝ (fun q => localCurvature θ univ q s u) p r⟫) +
      (⟪localCurvature θ univ p s v, fderiv ℝ (fun q => localCurvature θ univ q t u) p r⟫ +
        ⟪localCurvature θ univ p t u, fderiv ℝ (fun q => localCurvature θ univ q s v) p r⟫) := by
    have h (s t u v : P) := (differentiableAt_localCurvature hθ s t).hasFDerivAt.inner ℝ
      (differentiableAt_localCurvature hθ u v).hasFDerivAt
    rw [real_inner_comm _ (localCurvature θ univ p u v),
      real_inner_comm _ (localCurvature θ univ p t v),
      real_inner_comm _ (localCurvature θ univ p t u)]
    exact congrArg (· r) (((h s t u v).sub (h s u t v)).add (h s v t u)).fderiv
  have hb (r s t u v : P) :
      ⟪localCurvature θ univ p u v, fderiv ℝ (fun q => localCurvature θ univ q s t) p r⟫ -
        ⟪localCurvature θ univ p u v, fderiv ℝ (fun q => localCurvature θ univ q r t) p s⟫ +
        ⟪localCurvature θ univ p u v, fderiv ℝ (fun q => localCurvature θ univ q r s) p t⟫ =
      ⟪localCurvature θ univ p s t, ⁅θ p r, localCurvature θ univ p u v⁆⟫ -
        ⟪localCurvature θ univ p r t, ⁅θ p s, localCurvature θ univ p u v⁆⟫ +
        ⟪localCurvature θ univ p r s, ⁅θ p t, localCurvature θ univ p u v⁆⟫ := by
    have h := congrArg (fun x => ⟪localCurvature θ univ p u v, x⟫)
      (fderiv_localCurvature_add hθ r s t)
    simp only [inner_add_right, inner_sub_right, inner_zero_right,
      real_inner_comm ⁅_, _⁆ (localCurvature θ univ p u v), inner_lie_left] at h
    linear_combination h
  have hl (r s t u v : P) : ⟪localCurvature θ univ p s t, ⁅θ p r, localCurvature θ univ p u v⁆⟫ =
      -⟪localCurvature θ univ p u v, ⁅θ p r, localCurvature θ univ p s t⁆⟫ := by
    rw [← inner_lie_left, real_inner_comm]
  rw [hd, hd, hd, hd, hd]
  linear_combination hb r s t u v - hb r s u t v + hb r s v t u + hb r t u s v - hb r t v s u +
    hb r u v s t - hb s t u r v + hb s t v r u - hb s u v r t + hb t u v r s +
    hl r s t u v - hl r s u t v + hl r s v t u - hl s r t u v + hl s r u t v - hl s r v t u +
    hl t r s u v - hl t r u s v + hl t r v s u - hl u r s t v + hl u r t s v - hl u r v s t +
    hl v r s t u - hl v r t s u + hl v r u s t

theorem contDiffOn_localCurvature {U : Set P} (hU : IsOpen U) (hθ : ContDiffOn ℝ ∞ θ U) (s t : P) :
    ContDiffOn ℝ ∞ (fun p => localCurvature θ univ p s t) U := by
  have h1 (s : P) : ContDiffOn ℝ ∞ (fun p => θ p s) U := hθ.clm_apply contDiffOn_const
  have h2 (s t : P) : ContDiffOn ℝ ∞ (fun p => fderiv ℝ θ p s t) U :=
    ((hθ.fderiv_of_isOpen hU (m := ∞) (by simp)).clm_apply contDiffOn_const).clm_apply
      contDiffOn_const
  simp only [localCurvature, fderivWithin_univ]
  exact ((h2 s t).sub (h2 t s)).add (((h1 s).mul (h1 t)).sub ((h1 t).mul (h1 s)))

theorem contDiffOn_pointForm {U : Set P} (hU : IsOpen U) (hθ : ContDiffOn ℝ ∞ θ U) (s t u v : P) :
    ContDiffOn ℝ ∞ (fun p => pointForm θ p s t u v) U := by
  have h := contDiffOn_localCurvature hU hθ
  exact (((h s t).inner ℝ (h u v)).sub ((h s u).inner ℝ (h t v))).add ((h s v).inner ℝ (h t u))

end Parameters

namespace QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n}

/-- The one-form on the parameters of a family of connections which belongs to a function `form` on
the variations. -/
def parameterForm {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    (form : (M → V) → (M → V) →ₗ[ℝ] ℍ[ℝ]) (B : P → M → V) (p : P) : P →L[ℝ] ℍ[ℝ] :=
  (form (B p) ∘ₗ variation B p).toContinuousLinearMap

/-- A connection on the fibre at `x` over the connections in `𝒟` modulo gauge, with its
curvature.  It sees the connections only on the set `support`. -/
structure PointConnection (F : QuaternionBundle T) (𝒟 : Set (M → PiLp 2 fun _ : Fin n => ℍ[ℝ]))
    (x : M) where
  /-- The connection. -/
  form : (M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) → (M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) →ₗ[ℝ] ℍ[ℝ]
  /-- The curvature. -/
  curvature : (M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) →
    (M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) [⋀^Fin 2]→ₗ[ℝ] ℍ[ℝ]
  /-- The part of the manifold on which the connections are seen. -/
  support : Set M
  contDiffOn {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {U : Set P}
    {B : P → M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} : IsOpen U → F.forms.IsSmoothFamily U B →
      MapsTo B U 𝒟 → ContDiffOn ℝ ∞ (parameterForm form B) U
  curvature_eq {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    {U : Set P} {B : P → M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} : IsOpen U →
      F.forms.IsSmoothFamily U B → MapsTo B U 𝒟 → ∀ p ∈ U, ∀ v : Fin 2 → P,
        curvature (B p) (fun i => variation B p (v i)) =
          localCurvature (parameterForm form B) univ p (v 0) (v 1)
  form_gaugeTransform {A b : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {u : M → ℍ[ℝ]} : A ∈ 𝒟 →
    F.IsConnection A → u ∈ F.gaugeGroup → F.IsConnection b →
      form (F.gaugeTransform u A) (conjForm u b) = (u x)⁻¹ * form A b * u x
  curvature_gaugeTransform {A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {u : M → ℍ[ℝ]}
    {b : Fin 2 → M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} : A ∈ 𝒟 → F.IsConnection A →
      u ∈ F.gaugeGroup → (∀ i, F.IsConnection (b i)) →
        curvature (F.gaugeTransform u A) (fun i => conjForm u (b i)) =
          (u x)⁻¹ * curvature A b * u x
  form_covForm {A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {ξ : M → ℍ[ℝ]} : A ∈ 𝒟 → F.IsConnection A →
    F.IsSmooth ξ → (∀ x, (ξ x).re = 0) → form A (F.covForm A ξ) = ξ x
  curvature_eq_zero {A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {ξ : M → ℍ[ℝ]}
    {b : Fin 2 → M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {i : Fin 2} : A ∈ 𝒟 → F.IsConnection A →
      F.IsSmooth ξ → (∀ x, (ξ x).re = 0) → b i = F.covForm A ξ → curvature A b = 0
  form_congr {A A' b b' : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} : EqOn A A' support →
    EqOn b b' support → form A b = form A' b'
  curvature_congr {A A' : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]}
    {b b' : Fin 2 → M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} : EqOn A A' support →
      (∀ i, EqOn (b i) (b' i) support) → curvature A b = curvature A' b'

namespace PointConnection

variable {F : QuaternionBundle T} {𝒟 : Set (M → PiLp 2 fun _ : Fin n => ℍ[ℝ])} {x : M}

/-- The four-form `⟪K ∧ K⟫ / 2` of the curvature `K`. -/
def fourForm (θ : F.PointConnection 𝒟 x) : SectionForm M (PiLp 2 fun _ : Fin n => ℍ[ℝ]) 4 :=
  let K c : SectionForm M (PiLp 2 fun _ : Fin n => ℍ[ℝ]) 2 := fun A =>
    (innerₗ ℍ[ℝ] (stdOrthonormalBasis ℝ ℍ[ℝ] c)).compAlternatingMap (θ.curvature A)
  (1 / 2 : ℝ) • ∑ c, (K c).wedge (K c)

variable (θ : F.PointConnection 𝒟 x)

theorem fourForm_apply (A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ])
    (b : Fin 4 → M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) : θ.fourForm A b =
      ⟪θ.curvature A ![b 0, b 1], θ.curvature A ![b 2, b 3]⟫ -
        ⟪θ.curvature A ![b 0, b 2], θ.curvature A ![b 1, b 3]⟫ +
          ⟪θ.curvature A ![b 0, b 3], θ.curvature A ![b 1, b 2]⟫ := by
  let e := stdOrthonormalBasis ℝ ℍ[ℝ]
  have hs (v w : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) :
      θ.curvature A ![w, v] = -θ.curvature A ![v, w] := by
    rw [← (θ.curvature A).map_swap ![v, w] zero_ne_one]
    exact congrArg _ (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))
  have h3 (g : Equiv.Perm (Fin 4) → ℝ) : ∑ σ, g σ = ∑ i : Fin 4, ∑ j : Fin 3, ∑ k : Fin 2,
      g (Equiv.swap (0 : Fin 4) i * Equiv.swap (1 : Fin 4) (![1, 2, 3] j : Fin 4) *
        Equiv.swap (2 : Fin 4) (![2, 3] k : Fin 4)) := by
    have h4 : Function.Bijective fun p : Fin 4 × Fin 3 × Fin 2 =>
        (Equiv.swap (0 : Fin 4) p.1 * Equiv.swap (1 : Fin 4) (![1, 2, 3] p.2.1 : Fin 4) *
          Equiv.swap (2 : Fin 4) (![2, 3] p.2.2 : Fin 4) : Equiv.Perm (Fin 4)) := by
      decide +kernel
    refine (h4.sum_comp g).symm.trans ?_
    simp only [Fintype.sum_prod_type]
  have h1 (c) : SectionForm.wedge
      (fun A => (innerₗ ℍ[ℝ] (e c)).compAlternatingMap (θ.curvature A))
      (fun A => (innerₗ ℍ[ℝ] (e c)).compAlternatingMap (θ.curvature A)) A b =
        2 * (⟪θ.curvature A ![b 0, b 1], e c⟫ * ⟪e c, θ.curvature A ![b 2, b 3]⟫ -
          ⟪θ.curvature A ![b 0, b 2], e c⟫ * ⟪e c, θ.curvature A ![b 1, b 3]⟫ +
            ⟪θ.curvature A ![b 0, b 3], e c⟫ * ⟪e c, θ.curvature A ![b 1, b 2]⟫) := by
    have h2 (a : Fin 4 → M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) :
        (innerₗ ℍ[ℝ] (e c)).compAlternatingMap (θ.curvature A) (a ∘ Fin.castAdd 2) *
          (innerₗ ℍ[ℝ] (e c)).compAlternatingMap (θ.curvature A) (a ∘ Fin.natAdd 2) =
            ⟪e c, θ.curvature A ![a 0, a 1]⟫ * ⟪e c, θ.curvature A ![a 2, a 3]⟫ :=
      congrArg₂ (fun v w => ⟪e c, θ.curvature A v⟫ * ⟪e c, θ.curvature A w⟫)
        (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)) (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))
    obtain ⟨q, hq⟩ : ∃ q : (M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) →
        (M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) → ℝ,
        ∀ v w, ⟪e c, θ.curvature A ![v, w]⟫ = q v w :=
      ⟨fun v w => ⟪e c, θ.curvature A ![v, w]⟫, fun _ _ => rfl⟩
    have hq' (v w) : q w v = -q v w := by
      rw [← hq w v, ← hq v w, hs v w, inner_neg_right]
    rw [SectionForm.wedge_apply, WedgeAlgebra.altSum]
    simp only [h2]
    simp only [real_inner_comm (e c), hq]
    refine (congrArg _ (h3 _)).trans ?_
    simp only [Fin.sum_univ_four, Fin.sum_univ_three, Fin.sum_univ_two]
    norm_num [Nat.factorial, Equiv.swap_apply_def, Equiv.Perm.sign_swap']
    simp [hq' (b 0) (b 1), hq' (b 0) (b 2), hq' (b 0) (b 3), hq' (b 1) (b 2), hq' (b 1) (b 3),
      hq' (b 2) (b 3)]
    ring
  have h2 := Finset.sum_congr rfl fun c (_ : c ∈ Finset.univ) => h1 c
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    e.sum_inner_mul_inner, e.sum_inner_mul_inner, e.sum_inner_mul_inner] at h2
  refine (congrArg ((1 / 2 : ℝ) * ·) ((map_sum (AddMonoidHom.mk'
    (fun Ω : SectionForm M (PiLp 2 fun _ : Fin n => ℍ[ℝ]) 4 => Ω A b) fun _ _ => rfl) _ _).trans
      h2)).trans ?_
  ring

/-- The pull-back of the four-form is that of the pull-back of the connection. -/
theorem pullback_fourForm {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] {U : Set P} {B : P → M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} (hU : IsOpen U)
    (hB : F.forms.IsSmoothFamily U B) (h𝒟 : MapsTo B U 𝒟) {p : P} (hp : p ∈ U) (w : Fin 4 → P) :
    θ.fourForm.pullback B p w =
      pointForm (parameterForm θ.form B) p (w 0) (w 1) (w 2) (w 3) := by
  have h (i j) : θ.curvature (B p) ![variation B p (w i), variation B p (w j)] =
      localCurvature (parameterForm θ.form B) univ p (w i) (w j) := by
    refine Eq.trans (congrArg _ ?_) (θ.curvature_eq hU hB h𝒟 p hp ![w i, w j])
    exact funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
  rw [SectionForm.pullback_apply, fourForm_apply]
  simp only [h, pointForm]

/-- **The four-form is closed.** -/
theorem isExtDeriv_fourForm : F.forms.IsExtDeriv 𝒟 θ.fourForm 0 :=
  MetricBundle.isExtDeriv_of_apply fun {P _ _ _ U B} hU hB h𝒟 => by
    have hΘ := θ.contDiffOn hU hB h𝒟
    refine ⟨fun w => (contDiffOn_pointForm hU hΘ _ _ _ _).congr fun p hp =>
      θ.pullback_fourForm hU hB h𝒟 hp w, fun p hp v => ?_⟩
    have h2 (w : Fin 4 → P) : (fun q => θ.fourForm.pullback B q w) =ᶠ[𝓝 p]
        fun q => pointForm (parameterForm θ.form B) q (w 0) (w 1) (w 2) (w 3) :=
      Filter.eventually_of_mem (hU.mem_nhds hp) fun q hq => θ.pullback_fourForm hU hB h𝒟 hq w
    have h3 := sum_fderiv_pointForm ((hΘ.contDiffAt (hU.mem_nhds hp)).of_le
      ENat.LEInfty.out) (v 0) (v 1) (v 2) (v 3) (v 4)
    simp only [(h2 _).fderiv_eq]
    refine (Fin.sum_univ_five _).trans (Eq.trans ?_ h3)
    norm_num [Fin.removeNth, sub_eq_add_neg]
    rfl

theorem isBasic_fourForm : F.IsBasic 𝒟 θ.fourForm where
  apply_gaugeTransform {A u a} hA hA' hu ha := by
    have h (i j) : θ.curvature (F.gaugeTransform u A) ![conjForm u (a i), conjForm u (a j)] =
        (u x)⁻¹ * θ.curvature A ![a i, a j] * u x := by
      rw [← θ.curvature_gaugeTransform (b := ![a i, a j]) hA hA' hu
        (Fin.forall_fin_two.2 ⟨ha i, ha j⟩)]
      exact congrArg _ (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))
    simp only [fourForm_apply, h, inner_conj (ne_zero_of_mem_gaugeGroup hu x)]
  apply_eq_zero {A ξ a i} hA hA' hξ hξ' ha := by
    have h (j) : θ.curvature A ![a i, a j] = 0 :=
      θ.curvature_eq_zero (b := ![a i, a j]) (i := 0) hA hA' hξ hξ' ha
    have h' (j) : θ.curvature A ![a j, a i] = 0 :=
      θ.curvature_eq_zero (b := ![a j, a i]) (i := 1) hA hA' hξ hξ' ha
    rw [fourForm_apply]
    match i, h, h' with
    | 0, h, h' => simp [h]
    | 1, h, h' => simp [h, h']
    | 2, h, h' => simp [h, h']
    | 3, h, h' => simp [h']

theorem seesOnly_fourForm : θ.fourForm.SeesOnly θ.support := fun A A' a a' hA ha => by
  have h (i j) : θ.curvature A ![a i, a j] = θ.curvature A' ![a' i, a' j] :=
    θ.curvature_congr (b := ![a i, a j]) (b' := ![a' i, a' j]) hA
      (Fin.forall_fin_two.2 ⟨ha i, ha j⟩)
  simp only [fourForm_apply, h]

end PointConnection

end QuaternionBundle

end FurtherProofs.InstantonKnot
