/-
The three-form which compares two connections at a point.
-/
import Canon.Lemmas.Gauge.AxelrodSinger.Kernel.WedgePairing
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.FormAverage
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.HorizontalMap
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.PointConnection

/-!
# The change of the four-form of a point

Two connections at a point over the space of connections modulo gauge have four-forms which differ
by the exterior derivative of a basic three-form.  The forms depend smoothly on further parameters
if the connections do.

## Main definitions

* `FurtherProofs.InstantonKnot.QuaternionBundle.PointConnection.transgression`: the three-form.
* `FurtherProofs.InstantonKnot.QuaternionBundle.PointConnection.IsSmoothOn`: families of
  connections at a point which depend smoothly on a parameter.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.PointConnection.isExtDeriv_transgression`: the
  difference of the four-forms is exact.
* `FurtherProofs.InstantonKnot.QuaternionBundle.PointConnection.isBasic_transgression`: the
  three-form is basic.
-/

open scoped Manifold ContDiff Topology Quaternion RealInnerProductSpace
open Set Manifold

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The product of a one-form and a two-form. -/
theorem SectionForm.wedge_ofLinear_apply {M V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : (M → V) → (M → V) →ₗ[ℝ] ℝ) (Ω : SectionForm M V 2) (A : M → V) (b : Fin 3 → M → V) :
    (SectionForm.ofLinear f).wedge Ω A b =
      f A (b 0) * Ω A ![b 1, b 2] - f A (b 1) * Ω A ![b 0, b 2] + f A (b 2) * Ω A ![b 0, b 1] := by
  have hs (v w : M → V) : Ω A ![w, v] = -Ω A ![v, w] := by
    rw [← (Ω A).map_swap ![v, w] zero_ne_one]
    exact congrArg _ (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))
  have h1 (σ : Equiv.Perm (Fin 3)) : (b ∘ σ) ∘ Fin.natAdd 1 = ![b (σ 1), b (σ 2)] :=
    funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
  have h2 (σ : Equiv.Perm (Fin 3)) :
      SectionForm.ofLinear f A ((b ∘ σ) ∘ Fin.castAdd 2) = f A (b (σ 0)) := rfl
  rw [SectionForm.wedge_apply, WedgeAlgebra.altSum, Gauge.AxelrodSinger.sum_perm_three]
  simp only [h1, h2]
  simp [Equiv.swap_apply_def, hs (b 1) (b 2), hs (b 0) (b 2), hs (b 0) (b 1)]
  ring

/-- The three-form for two connections on a vector space, with the mean of their curvatures. -/
theorem pointTransgression_eq {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {θ θ' : P → P →L[ℝ] ℍ[ℝ]} {p : P} (hθ : DifferentiableAt ℝ θ p) (hθ' : DifferentiableAt ℝ θ' p)
    {m : P → P → ℍ[ℝ]} (hm : ∀ s t, m s t =
      (1 / 2 : ℝ) • (localCurvature θ univ p s t + localCurvature θ' univ p s t) -
        (1 / 6 : ℝ) • ⁅(θ' - θ) p s, (θ' - θ) p t⁆) (s t u : P) :
    pointTransgression θ θ' p s t u =
      ⟪(θ' - θ) p s, m t u⟫ - ⟪(θ' - θ) p t, m s u⟫ + ⟪(θ' - θ) p u, m s t⟫ := by
  obtain ⟨a, rfl⟩ : ∃ a, θ' = θ + a := ⟨θ' - θ, (add_sub_cancel _ _).symm⟩
  have ha : DifferentiableAt ℝ a p := by simpa using hθ'.sub hθ
  have e1 : (1 / 2 : ℝ) • (θ + (θ + a)) = θ + (1 / 2 : ℝ) • a := by module
  have e2 : θ + a = θ + (1 : ℝ) • a := by rw [one_smul]
  have h1 (s t : P) := localCurvature_add_smul hθ ha 1 s t
  have h2 (s t : P) := localCurvature_add_smul hθ ha (1 / 2) s t
  rw [← e2] at h1
  rw [← e1] at h2
  simp only [pointTransgression, curvatureProduct, hm, h1, h2, add_sub_cancel_left,
    inner_add_right, inner_sub_right, real_inner_smul_right]
  ring

theorem contDiffOn_pointTransgression {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {θ θ' : P → P →L[ℝ] ℍ[ℝ]} {U : Set P} (hU : IsOpen U) (hθ : ContDiffOn ℝ ∞ θ U)
    (hθ' : ContDiffOn ℝ ∞ θ' U) (s t u : P) :
    ContDiffOn ℝ ∞ (fun p => pointTransgression θ θ' p s t u) U := by
  have h {η : P → P →L[ℝ] ℍ[ℝ]} (hη : ContDiffOn ℝ ∞ η U) :
      ContDiffOn ℝ ∞ (fun p => curvatureProduct η (θ' - θ) p s t u) U := by
    have h1 (s t u : P) := ((hθ'.sub hθ).clm_apply (contDiffOn_const (c := s))).inner ℝ
      (contDiffOn_localCurvature hU hη t u)
    exact ((h1 s t u).sub (h1 t s u)).add (h1 u s t)
  exact contDiffOn_const.mul (((h hθ).add (contDiffOn_const.mul
    (h ((hθ.add hθ').const_smul (1 / 2 : ℝ))))).add (h hθ'))

section Smooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q]
  [IsManifold J ∞ Q] {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {Θ Θ' : P × Q → P →L[ℝ] ℍ[ℝ]} {S : Set (P × Q)}

omit [IsManifold J ∞ Q] in
private theorem contMDiffOn_inner {f g : P × Q → ℍ[ℝ]}
    (hf : ContMDiffOn (𝓘(ℝ, P).prod J) 𝓘(ℝ, ℍ[ℝ]) ∞ f S)
    (hg : ContMDiffOn (𝓘(ℝ, P).prod J) 𝓘(ℝ, ℍ[ℝ]) ∞ g S) :
    ContMDiffOn (𝓘(ℝ, P).prod J) 𝓘(ℝ) ∞ (fun z => ⟪f z, g z⟫) S :=
  (contDiff_fst.inner ℝ contDiff_snd : ContDiff ℝ ∞ fun z : ℍ[ℝ] × ℍ[ℝ] =>
    ⟪z.1, z.2⟫).contMDiff.comp_contMDiffOn (hf.prodMk_space hg)

/-- The curvature depends smoothly on further parameters. -/
theorem contMDiffOn_localCurvature (hS : IsOpen S)
    (h : ContMDiffOn (𝓘(ℝ, P).prod J) 𝓘(ℝ, P →L[ℝ] ℍ[ℝ]) ∞ Θ S) (s t : P) :
    ContMDiffOn (𝓘(ℝ, P).prod J) 𝓘(ℝ, ℍ[ℝ]) ∞
      (fun z => localCurvature (fun p => Θ (p, z.2)) univ z.1 s t) S := by
  have h1 (s : P) : ContMDiffOn (𝓘(ℝ, P).prod J) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun z => Θ z s) S :=
    h.clm_apply contMDiffOn_const
  have h2 (s t : P) : ContMDiffOn (𝓘(ℝ, P).prod J) 𝓘(ℝ, ℍ[ℝ]) ∞
      (fun z => fderiv ℝ (fun p => Θ (p, z.2)) z.1 s t) S :=
    (contMDiffOn_fderiv_fst hS (h1 t) s).congr fun z hz => by
      have h3 : DifferentiableAt ℝ (fun p => Θ (p, z.2)) z.1 :=
        (ContMDiffAt.comp (g := Θ) (f := fun p => (p, z.2)) z.1 (h.contMDiffAt (hS.mem_nhds hz))
          (contMDiffAt_id.prodMk contMDiffAt_const)).contDiffAt.differentiableAt (by simp)
      rw [fderiv_clm_apply h3 (differentiableAt_const t)]
      simp
  have h3 (s t : P) : ContMDiffOn (𝓘(ℝ, P).prod J) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun z => Θ z s * Θ z t) S :=
    (contDiff_fst.mul contDiff_snd : ContDiff ℝ ∞ fun z : ℍ[ℝ] × ℍ[ℝ] =>
      z.1 * z.2).contMDiff.comp_contMDiffOn ((h1 s).prodMk_space (h1 t))
  simp only [localCurvature, fderivWithin_univ]
  exact ((h2 s t).sub (h2 t s)).add ((h3 s t).sub (h3 t s))

/-- The three-form for two connections depends smoothly on further parameters. -/
theorem contMDiffOn_pointTransgression (hS : IsOpen S)
    (h : ContMDiffOn (𝓘(ℝ, P).prod J) 𝓘(ℝ, P →L[ℝ] ℍ[ℝ]) ∞ Θ S)
    (h' : ContMDiffOn (𝓘(ℝ, P).prod J) 𝓘(ℝ, P →L[ℝ] ℍ[ℝ]) ∞ Θ' S) (s t u : P) :
    ContMDiffOn (𝓘(ℝ, P).prod J) 𝓘(ℝ) ∞ (fun z =>
      pointTransgression (fun p => Θ (p, z.2)) (fun p => Θ' (p, z.2)) z.1 s t u) S := by
  have h1 {Ξ : P × Q → P →L[ℝ] ℍ[ℝ]}
      (hΞ : ContMDiffOn (𝓘(ℝ, P).prod J) 𝓘(ℝ, P →L[ℝ] ℍ[ℝ]) ∞ Ξ S) :
      ContMDiffOn (𝓘(ℝ, P).prod J) 𝓘(ℝ) ∞ (fun z => curvatureProduct (fun p => Ξ (p, z.2))
        ((fun p => Θ' (p, z.2)) - fun p => Θ (p, z.2)) z.1 s t u) S := by
    have h2 (s t u : P) := contMDiffOn_inner ((h'.sub h).clm_apply (contMDiffOn_const (c := s)))
      (contMDiffOn_localCurvature hS hΞ t u)
    exact ((h2 s t u).sub (h2 t s u)).add (h2 u s t)
  have h2 (c : ℝ) : ContMDiffOn (𝓘(ℝ, P).prod J) 𝓘(ℝ) ∞ (fun _ => c) S := contMDiffOn_const
  exact (h2 _).smul (((h1 h).add ((h2 _).smul (h1 ((h2 (1 / 2)).smul (h.add h'))))).add (h1 h'))

end Smooth

namespace QuaternionBundle.PointConnection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n}
  {F : QuaternionBundle T} {𝒟 : Set (M → PiLp 2 fun _ : Fin n => ℍ[ℝ])} {x : M}

/-- The three-form which compares the connections `θ` and `θ'`: for `a = θ' - θ` the product of `a`
with `(K + K') / 2 - [a, a] / 6`. -/
def transgression (θ θ' : F.PointConnection 𝒟 x) :
    SectionForm M (PiLp 2 fun _ : Fin n => ℍ[ℝ]) 3 :=
  let a (A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) := θ'.form A - θ.form A
  ∑ c, SectionForm.wedge (.ofLinear fun A => innerₗ ℍ[ℝ] (stdOrthonormalBasis ℝ ℍ[ℝ] c) ∘ₗ a A)
    fun A => (innerₗ ℍ[ℝ] (stdOrthonormalBasis ℝ ℍ[ℝ] c)).compAlternatingMap
      ((1 / 2 : ℝ) • (θ.curvature A + θ'.curvature A) -
        (1 / 6 : ℝ) • alternate ((LinearMap.mul ℝ ℍ[ℝ]).compl₁₂ (a A) (a A)))

/-- The mean of the curvatures on the segment from `θ` to `θ'`, with the weights of the
three-form. -/
def mean (θ θ' : F.PointConnection 𝒟 x) (A b c : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) : ℍ[ℝ] :=
  (1 / 2 : ℝ) • (θ.curvature A ![b, c] + θ'.curvature A ![b, c]) -
    (1 / 6 : ℝ) • ⁅(θ'.form A - θ.form A) b, (θ'.form A - θ.form A) c⁆

variable (θ θ' : F.PointConnection 𝒟 x)

theorem transgression_apply (A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ])
    (b : Fin 3 → M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) : transgression θ θ' A b =
      ⟪(θ'.form A - θ.form A) (b 0), mean θ θ' A (b 1) (b 2)⟫ -
        ⟪(θ'.form A - θ.form A) (b 1), mean θ θ' A (b 0) (b 2)⟫ +
          ⟪(θ'.form A - θ.form A) (b 2), mean θ θ' A (b 0) (b 1)⟫ := by
  let e := stdOrthonormalBasis ℝ ℍ[ℝ]
  have h1 (x y : ℍ[ℝ]) : ∑ c, ⟪e c, x⟫ * ⟪e c, y⟫ = ⟪x, y⟫ := by
    simp only [real_inner_comm x, e.sum_inner_mul_inner]
  let a (A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) := θ'.form A - θ.form A
  let X (A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) :=
    (1 / 2 : ℝ) • (θ.curvature A + θ'.curvature A) -
      (1 / 6 : ℝ) • alternate ((LinearMap.mul ℝ ℍ[ℝ]).compl₁₂ (a A) (a A))
  have h2 (v w : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) : X A ![v, w] = mean θ θ' A v w := by
    rw [AlternatingMap.sub_apply, AlternatingMap.smul_apply, AlternatingMap.smul_apply,
      alternate_apply]
    rfl
  have h3 (c) : SectionForm.wedge (.ofLinear fun A => innerₗ ℍ[ℝ] (e c) ∘ₗ a A)
      (fun A => (innerₗ ℍ[ℝ] (e c)).compAlternatingMap (X A)) A b =
        ⟪e c, a A (b 0)⟫ * ⟪e c, X A ![b 1, b 2]⟫ - ⟪e c, a A (b 1)⟫ * ⟪e c, X A ![b 0, b 2]⟫ +
          ⟪e c, a A (b 2)⟫ * ⟪e c, X A ![b 0, b 1]⟫ := SectionForm.wedge_ofLinear_apply _ _ _ _
  have h4 := Finset.sum_congr rfl fun c (_ : c ∈ Finset.univ) => h3 c
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, h1, h1, h1, h2, h2, h2] at h4
  exact (map_sum (AddMonoidHom.mk' (fun Ω : SectionForm M (PiLp 2 fun _ : Fin n => ℍ[ℝ]) 3 =>
    Ω A b) fun _ _ => rfl) _ _).trans h4

/-- The pull-back of the three-form is that of the pull-backs of the connections. -/
theorem pullback_transgression {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] {U : Set P} {B : P → M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} (hU : IsOpen U)
    (hB : F.forms.IsSmoothFamily U B) (h𝒟 : MapsTo B U 𝒟) {p : P} (hp : p ∈ U) (w : Fin 3 → P) :
    (transgression θ θ').pullback B p w = pointTransgression (parameterForm θ.form B)
      (parameterForm θ'.form B) p (w 0) (w 1) (w 2) := by
  have hd (θ : F.PointConnection 𝒟 x) : DifferentiableAt ℝ (parameterForm θ.form B) p :=
    ((θ.contDiffOn hU hB h𝒟).contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)
  have hc (θ : F.PointConnection 𝒟 x) (s t : P) : θ.curvature (B p)
      ![variation B p s, variation B p t] = localCurvature (parameterForm θ.form B) univ p s t := by
    refine Eq.trans (congrArg _ ?_) (θ.curvature_eq hU hB h𝒟 p hp ![s, t])
    exact funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
  rw [SectionForm.pullback_apply, transgression_apply, pointTransgression_eq (hd θ) (hd θ')
    (m := fun s t => mean θ θ' (B p) (variation B p s) (variation B p t)) fun s t => by
      rw [mean, hc, hc]
      rfl]
  rfl

/-- **The difference of the four-forms is exact.** -/
theorem isExtDeriv_transgression :
    F.forms.IsExtDeriv 𝒟 (transgression θ θ') (θ'.fourForm - θ.fourForm) :=
  MetricBundle.isExtDeriv_of_apply fun {P _ _ _ U B} hU hB h𝒟 => by
    have hΘ := θ.contDiffOn hU hB h𝒟
    have hΘ' := θ'.contDiffOn hU hB h𝒟
    refine ⟨fun w => (contDiffOn_pointTransgression hU hΘ hΘ' _ _ _).congr fun p hp =>
      pullback_transgression θ θ' hU hB h𝒟 hp w, fun p hp v => ?_⟩
    have h2 (w : Fin 3 → P) : (fun q => (transgression θ θ').pullback B q w) =ᶠ[𝓝 p] fun q =>
        pointTransgression (parameterForm θ.form B) (parameterForm θ'.form B) q (w 0) (w 1) (w 2) :=
      Filter.eventually_of_mem (hU.mem_nhds hp) fun q hq =>
        pullback_transgression θ θ' hU hB h𝒟 hq w
    have h3 := sum_fderiv_pointTransgression ((hΘ.contDiffAt (hU.mem_nhds hp)).of_le
      ENat.LEInfty.out) ((hΘ'.contDiffAt (hU.mem_nhds hp)).of_le ENat.LEInfty.out)
        (v 0) (v 1) (v 2) (v 3)
    rw [← θ.pullback_fourForm hU hB h𝒟 hp, ← θ'.pullback_fourForm hU hB h𝒟 hp] at h3
    simp only [(h2 _).fderiv_eq]
    refine (Fin.sum_univ_four _).trans (Eq.trans ?_ h3)
    norm_num [Fin.removeNth, sub_eq_add_neg]
    rfl

theorem isBasic_transgression : F.IsBasic 𝒟 (transgression θ θ') where
  apply_gaugeTransform {A u a} hA hA' hu ha := by
    have h0 := ne_zero_of_mem_gaugeGroup hu x
    have h1 (i) : (θ'.form (F.gaugeTransform u A) - θ.form (F.gaugeTransform u A))
        (conjForm u (a i)) = (u x)⁻¹ * (θ'.form A - θ.form A) (a i) * u x := by
      rw [LinearMap.sub_apply, θ.form_gaugeTransform hA hA' hu (ha i),
        θ'.form_gaugeTransform hA hA' hu (ha i), LinearMap.sub_apply, mul_sub, sub_mul]
    have h2 (θ : F.PointConnection 𝒟 x) (i j) :
        θ.curvature (F.gaugeTransform u A) ![conjForm u (a i), conjForm u (a j)] =
          (u x)⁻¹ * θ.curvature A ![a i, a j] * u x := by
      rw [← θ.curvature_gaugeTransform (b := ![a i, a j]) hA hA' hu
        (Fin.forall_fin_two.2 ⟨ha i, ha j⟩)]
      exact congrArg _ (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))
    have h3 (i j) : mean θ θ' (F.gaugeTransform u A) (conjForm u (a i)) (conjForm u (a j)) =
        (u x)⁻¹ * mean θ θ' A (a i) (a j) * u x := by
      have h4 (a b : ℍ[ℝ]) : ⁅(u x)⁻¹ * a * u x, (u x)⁻¹ * b * u x⁆ = (u x)⁻¹ * ⁅a, b⁆ * u x := by
        simp only [Ring.lie_def, mul_assoc, mul_inv_cancel_left₀ h0, mul_sub, sub_mul]
      rw [mean, mean, h1, h1, h2, h2, h4]
      simp only [mul_add, add_mul, mul_sub, sub_mul, smul_add, mul_smul_comm, smul_mul_assoc]
    simp only [transgression_apply, h1, h3, inner_conj h0]
  apply_eq_zero {A ξ a i} hA hA' hξ hξ' ha := by
    have h0 : (θ'.form A - θ.form A) (a i) = 0 := by
      rw [ha, LinearMap.sub_apply, θ.form_covForm hA hA' hξ hξ', θ'.form_covForm hA hA' hξ hξ',
        sub_self]
    have h1 (j) : mean θ θ' A (a i) (a j) = 0 := by
      rw [mean, h0, θ.curvature_eq_zero (b := ![a i, a j]) (i := 0) hA hA' hξ hξ' ha,
        θ'.curvature_eq_zero (b := ![a i, a j]) (i := 0) hA hA' hξ hξ' ha]
      simp [Ring.lie_def]
    have h2 (j) : mean θ θ' A (a j) (a i) = 0 := by
      rw [mean, h0, θ.curvature_eq_zero (b := ![a j, a i]) (i := 1) hA hA' hξ hξ' ha,
        θ'.curvature_eq_zero (b := ![a j, a i]) (i := 1) hA hA' hξ hξ' ha]
      simp [Ring.lie_def]
    rw [transgression_apply]
    match i, h0, h1, h2 with
    | 0, h0, h1, h2 => simp [h0, h1]
    | 1, h0, h1, h2 => simp [h0, h1, h2]
    | 2, h0, h1, h2 => simp [h0, h2]

theorem seesOnly_transgression : (transgression θ θ').SeesOnly (θ.support ∪ θ'.support) :=
    fun A A' a a' hA ha => by
  have h1 (i) : (θ'.form A - θ.form A) (a i) = (θ'.form A' - θ.form A') (a' i) :=
    congrArg₂ (· - ·) (θ'.form_congr (hA.mono subset_union_right) ((ha i).mono subset_union_right))
      (θ.form_congr (hA.mono subset_union_left) ((ha i).mono subset_union_left))
  have h2 (i j) : mean θ θ' A (a i) (a j) = mean θ θ' A' (a' i) (a' j) := by
    rw [mean, mean, h1, h1, θ.curvature_congr (b := ![a i, a j]) (b' := ![a' i, a' j])
      (hA.mono subset_union_left) (Fin.forall_fin_two.2 ⟨(ha i).mono subset_union_left,
        (ha j).mono subset_union_left⟩), θ'.curvature_congr (b := ![a i, a j])
          (b' := ![a' i, a' j]) (hA.mono subset_union_right) (Fin.forall_fin_two.2
            ⟨(ha i).mono subset_union_right, (ha j).mono subset_union_right⟩)]
  simp only [transgression_apply, h1, h2]

section Family

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  (J : ModelWithCorners ℝ E' H') {Q : Type*} [TopologicalSpace Q] [ChartedSpace H' Q]
  [IsManifold J ∞ Q]

/-- The connections `θ q` depend smoothly on the point `q` in `O`. -/
def IsSmoothOn (O : Set Q) (θ : Q → F.PointConnection 𝒟 x) : Prop :=
  ∀ {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {U : Set P}
    {B : P → M → PiLp 2 fun _ : Fin n => ℍ[ℝ]}, IsOpen U → F.forms.IsSmoothFamily U B →
      MapsTo B U 𝒟 → ContMDiffOn (𝓘(ℝ, P).prod J) 𝓘(ℝ, P →L[ℝ] ℍ[ℝ]) ∞
        (fun z : P × Q => parameterForm (θ z.2).form B z.1) (U ×ˢ O)

variable {J} {O : Set Q} {θ θ' : Q → F.PointConnection 𝒟 x}

theorem IsSmoothOn.fourForm (hO : IsOpen O) (h : IsSmoothOn J O θ) :
    F.forms.IsSmoothForm J 𝒟 O fun q => (θ q).fourForm :=
  fun hU hB h𝒟 v => by
    have h1 := contMDiffOn_localCurvature (hU.prod hO) (h hU hB h𝒟)
    exact (((contMDiffOn_inner (h1 _ _) (h1 _ _)).sub (contMDiffOn_inner (h1 _ _) (h1 _ _))).add
      (contMDiffOn_inner (h1 _ _) (h1 _ _))).congr fun z hz =>
        (θ z.2).pullback_fourForm hU hB h𝒟 hz.1 v

theorem IsSmoothOn.transgression (hO : IsOpen O) (h : IsSmoothOn J O θ) (h' : IsSmoothOn J O θ') :
    F.forms.IsSmoothForm J 𝒟 O fun q => PointConnection.transgression (θ q) (θ' q) :=
  fun hU hB h𝒟 v => (contMDiffOn_pointTransgression (hU.prod hO) (h hU hB h𝒟) (h' hU hB h𝒟)
    _ _ _).congr fun z hz => pullback_transgression (θ z.2) (θ' z.2) hU hB h𝒟 hz.1 v

end Family

end QuaternionBundle.PointConnection

end FurtherProofs.InstantonKnot
