import Canon.Lemmas.FurtherTheory.Faithful.Operator.Frame

/-!
# The equation of Hitchin's operator in holomorphic coordinates

On an open set of the space of coordinates a form of type `(1, 1)`, a family of complex structures
to first order and two auxiliary objects give an operator of order two on the sections of the powers
of a line bundle with the form as curvature. On holomorphic sections it solves the equation that
makes it the connection of the bundle of holomorphic sections.

## Main definitions

* `FurtherTheory.Faithful.IsHitchinDatum`: what is asked of the data.

## Main results

* `FurtherTheory.Faithful.IsHitchinDatum.deformation`: the equation.
-/

open Filter Disproofs
open scoped Topology ContDiff ComplexConjugate

noncomputable section

namespace FurtherTheory.Faithful

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

section Datum

variable (B : (κ → ℂ) → (κ → ℂ) →L[ℝ] (κ → ℂ) →L[ℝ] ℝ) (G : Matrix κ κ ((κ → ℂ) → ℂ))
  (φ : (κ → ℂ) → ℝ)

/-- The matrix of the form `B` at the point `x`. -/
def metricMatrix (x : κ → ℂ) : Matrix κ κ ℂ := hermitianMatrix fun v w => B x v w

/-- The matrix of the variation of the complex structure that the tensor `G` gives. -/
def variationMatrix (x : κ → ℂ) : Matrix κ κ ℂ := fun a d => ∑ c, metricMatrix B x c a * G c d x

/-- The part of type `(1, 0)` of the connection form of the density `exp φ` times the volume form
of the metric. -/
def densityForm (a : κ) (x : κ → ℂ) : ℂ :=
  ∑ b, ∑ c, (metricMatrix B x)⁻¹ b c *
    typePart (-Complex.I) (fderiv ℝ (fun x => metricMatrix B x c b) x) (Pi.single a 1) +
      typePart (-Complex.I) (fun v => (fderiv ℝ φ x v : ℂ)) (Pi.single a 1)

/-- On the open set `U` of the space of coordinates the form `B`, the tensor `G` and the functions
`φ` and `ψ` give Hitchin's operators: `B` is of type `(1, 1)` and nondegenerate, `G` is symmetric
and holomorphic, the curvature of the density `exp φ` times the volume form is `l B`, and `ψ` solves
an equation of type `(0, 1)`. -/
structure IsHitchinDatum (l : ℕ) (U : Set (κ → ℂ)) (ψ : (κ → ℂ) → ℂ) : Prop where
  isOpen : IsOpen U
  contDiffOn_density : ContDiffOn ℝ ∞ φ U
  contDiffOn_function : ContDiffOn ℝ ∞ ψ U
  contDiffOn_tensor : ∀ a b, ContDiffOn ℝ ∞ (G a b) U
  invariant : ∀ x ∈ U, ∀ v w, B x (Complex.I • v) (Complex.I • w) = B x v w
  nondegenerate : ∀ x ∈ U, ∀ v, (∀ w, B x v w = 0) → v = 0
  tensor_symm : ∀ a b, G a b = G b a
  holomorphic : ∀ x ∈ U, ∀ a b c, typePart Complex.I (fderiv ℝ (G a b) x) (Pi.single c 1) = 0
  ricci : ∀ x ∈ U, ∀ a c, typePart Complex.I (fderiv ℝ (densityForm B φ a) x) (Pi.single c 1) =
    2 * Complex.I * l * metricMatrix B x a c
  dbar_function : ∀ x ∈ U, ∀ c, typePart Complex.I (fderiv ℝ ψ x) (Pi.single c 1) =
    -Complex.I * ∑ a, (typePart (-Complex.I) (fderiv ℝ (fun x => variationMatrix B G x c a) x)
      (Pi.single a 1) + densityForm B φ a x * variationMatrix B G x c a)

end Datum

open smoothGerm

variable {W ι : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [Fintype ι] {l : ℕ}
  {U : Set (κ → ℂ)} {B : (κ → ℂ) → (κ → ℂ) →L[ℝ] (κ → ℂ) →L[ℝ] ℝ} {φ : (κ → ℂ) → ℝ}
  {ψ : (κ → ℂ) → ℂ} {G : Matrix κ κ ((κ → ℂ) → ℂ)} (hd : IsHitchinDatum B G φ l U ψ)
  {y : W × (κ → ℂ)}
  (hy : y.2 ∈ U) {ϑ : W × (κ → ℂ) → W × (κ → ℂ) →L[ℝ] ℝ} (hϑ : ContDiffAt ℝ ∞ ϑ y) (k : ℕ)
  (hB : ∀ᶠ z in 𝓝 y, ∀ v w,
    fderiv ℝ ϑ z (0, v) (0, w) - fderiv ℝ ϑ z (0, w) (0, v) = -B z.2 v w)

/-- The germ of the curvature form. -/
def curvatureGerm (v w : κ → ℂ) : smoothGerm y :=
  -(deriv (0, v) (form hϑ (0, w)) - deriv (0, w) (form hϑ (0, v)))

omit [DecidableEq κ] in
include hB in
/-- The germ of the curvature form is its germ. -/
theorem isGermOf_curvatureGerm (v w : κ → ℂ) :
    IsGermOf (curvatureGerm hϑ v w) fun z => (B z.2 v w : ℂ) := by
  refine ((IsGermOf.deriv_form hϑ (0, v) (0, w)).sub
    (IsGermOf.deriv_form hϑ (0, w) (0, v))).neg.congr ?_
  filter_upwards [hB] with z hz
  rw [← Complex.ofReal_sub, hz v w, Complex.ofReal_neg, neg_neg]

/-- The germ of the matrix of the curvature form. -/
def hermitianGerm : Matrix κ κ (smoothGerm y) := fun a c =>
  (2⁻¹ : ℂ) • (curvatureGerm hϑ (Pi.single a 1) (Pi.single c 1) +
    Complex.I • curvatureGerm hϑ (Pi.single a 1) (Complex.I • Pi.single c 1))

include hB in
/-- The germ of the matrix is its germ. -/
theorem isGermOf_hermitianGerm (a c : κ) :
    IsGermOf (hermitianGerm hϑ a c) fun z => metricMatrix B z.2 a c :=
  ((isGermOf_curvatureGerm hϑ hB _ _).add ((isGermOf_curvatureGerm hϑ hB _ _).smul _)).smul _

include hd hy hB in
/-- The germ of the matrix is invertible. -/
theorem isUnit_det_hermitianGerm : IsUnit (hermitianGerm hϑ).det := by
  refine isUnit_of_value_ne_zero ?_
  rw [AlgHom.map_det]
  have h : (value y).mapMatrix (hermitianGerm hϑ) = metricMatrix B y.2 := by
    ext a c
    exact (isGermOf_hermitianGerm hϑ hB a c).value_eq
  rw [h]
  exact det_hermitianMatrix_ne_zero (hd.invariant _ hy) (hd.nondegenerate _ hy)

include hd hy hB in
/-- The inverse of the germ is the germ of the inverse. -/
theorem isGermOf_inv_hermitianGerm (a c : κ) :
    IsGermOf ((hermitianGerm hϑ)⁻¹ a c) fun z =>
      (metricMatrix B z.2)⁻¹ a c := by
  have h1 := Matrix.mul_nonsing_inv _ (isUnit_det_hermitianGerm hd hy hϑ hB)
  choose f hf hfe using fun a c => exists_eq_mk ((hermitianGerm hϑ)⁻¹ a c)
  have h2 : ∀ a c, IsGermOf ((hermitianGerm hϑ)⁻¹ a c) (f a c) := fun a c => by
    rw [hfe]
    exact isGermOf_mk _
  refine (h2 a c).congr ?_
  have h3 : ∀ a c, ∀ᶠ z in 𝓝 y, ∑ b, metricMatrix B z.2 a b * f b c z =
      (1 : Matrix κ κ ℂ) a c := fun a c => by
    have h4 := IsGermOf.sum fun b (_ : b ∈ Finset.univ) =>
      (isGermOf_hermitianGerm hϑ hB a b).mul (h2 b c)
    rw [← Matrix.mul_apply, h1] at h4
    refine h4.eventuallyEq ?_
    rw [Matrix.one_apply, Matrix.one_apply]
    split_ifs
    · exact isGermOf_mk contDiffAt_const
    · exact isGermOf_mk contDiffAt_const
  filter_upwards [eventually_all.2 fun a => eventually_all.2 (h3 a)] with z hz
  have h5 : (metricMatrix B z.2) * (Matrix.of fun a c => f a c z) = 1 := by
    ext a c
    rw [Matrix.mul_apply]
    exact hz a c
  rw [Matrix.inv_eq_right_inv h5, Matrix.of_apply]

variable {H : ι → (κ → ℂ) → ℝ} {X Y : ι → (κ → ℂ) → κ → ℂ} {T : (κ → ℂ) → (κ → ℂ) → κ → ℂ}
  (hH : ∀ i, ContDiffAt ℝ ∞ (H i) y.2) (hX : ∀ i a, ContDiffAt ℝ ∞ (fun x => X i x a) y.2)
  (hY : ∀ i a, ContDiffAt ℝ ∞ (fun x => Y i x a) y.2)
  (hXH : ∀ᶠ x in 𝓝 y.2, ∀ i v, B x (X i x) v = fderiv ℝ (H i) x v)
  (hYH : ∀ᶠ x in 𝓝 y.2, ∀ v, ∑ i, fderiv ℝ (H i) x v • Y i x = v)
  (hT : ∀ᶠ x in 𝓝 y.2, ∀ v d, T x v d = ∑ a, conj (v a) * variationMatrix B G x a d)
  {σ υ : W × (κ → ℂ) → ℂ} {β : ι → W × (κ → ℂ) → ℂ} (hσ : ContDiffAt ℝ ∞ σ y)
  (hσh : ∀ᶠ z in 𝓝 y, ∀ v, frameCov ϑ k σ z (0, Complex.I • v) =
    Complex.I * frameCov ϑ k σ z (0, v))
  (hβ : ∀ᶠ z in 𝓝 y, ∀ i, β i z =
    typePart (-Complex.I) (fun v => frameCov ϑ k σ z (0, v)) (T z.2 (Y i z.2)))
  (hυ : ∀ᶠ z in 𝓝 y, υ z = -(4 * (k + l) : ℂ)⁻¹ * (∑ i, (frameCov ϑ k (β i) z (0, X i z.2) +
    (fderiv ℝ φ z.2 (X i z.2) : ℂ) * β i z) + k * ψ z.2 * σ z))

include hd hy hϑ hB hH hX hY hXH hYH hT hσ hσh hβ hυ in
/-- **The equation of Hitchin's operator** in holomorphic coordinates. -/
theorem IsHitchinDatum.deformation (hk : k + l ≠ 0) (v : κ → ℂ) :
    frameCov ϑ k σ y (0, T y.2 v) + frameCov ϑ k υ y (0, Complex.I • v) -
      Complex.I * frameCov ϑ k υ y (0, v) = 0 := by
  have hU : ∀ᶠ z : W × (κ → ℂ) in 𝓝 y, z.2 ∈ U :=
    continuousAt_snd.eventually (hd.isOpen.mem_nhds hy)
  have hev : ∀ {p : (κ → ℂ) → Prop}, (∀ᶠ x in 𝓝 y.2, p x) → ∀ᶠ z : W × (κ → ℂ) in 𝓝 y, p z.2 :=
    fun h => continuousAt_snd.eventually h
  have hreal : ∀ {f : (κ → ℂ) → ℝ}, ContDiffAt ℝ ∞ f y.2 → ContDiffAt ℝ ∞ (fun x => (f x : ℂ)) y.2 ∧
      ∀ᶠ x in 𝓝 y.2, ⇑(fderiv ℝ (fun x => (f x : ℂ)) x) = fun v => (fderiv ℝ f x v : ℂ) :=
    fun hf => by
      refine ⟨Complex.ofRealCLM.contDiff.contDiffAt.comp _ hf, ?_⟩
      filter_upwards [(hf.of_le (m := 1) (by simp)).eventually (by simp)] with x hx
      have h1 := Complex.ofRealCLM.hasFDerivAt.comp x (hx.differentiableAt (by simp)).hasFDerivAt
      exact funext fun v => congrArg (fun L : (κ → ℂ) →L[ℝ] ℂ => L v) h1.fderiv
  -- the germs
  obtain ⟨s, hs⟩ : ∃ s : smoothGerm y, IsGermOf s σ := ⟨_, isGermOf_mk hσ⟩
  have hG0 : ∀ a b, ∃ γ : smoothGerm y, IsGermOf γ fun z => G a b z.2 := fun a b =>
    ⟨_, isGermOf_ofSnd ((hd.contDiffOn_tensor a b).contDiffAt (hd.isOpen.mem_nhds hy))⟩
  choose g hg using hG0
  obtain ⟨p, hp⟩ : ∃ p : smoothGerm y, IsGermOf p fun z => ψ z.2 :=
    ⟨_, isGermOf_ofSnd (hd.contDiffOn_function.contDiffAt (hd.isOpen.mem_nhds hy))⟩
  have hφ := hreal (hd.contDiffOn_density.contDiffAt (hd.isOpen.mem_nhds hy))
  obtain ⟨w, hw⟩ : ∃ w : smoothGerm y, IsGermOf w fun z => (φ z.2 : ℂ) :=
    ⟨_, isGermOf_ofSnd (f := fun x => (φ x : ℂ)) hφ.1⟩
  have hH0 : ∀ i, ∃ γ : smoothGerm y, IsGermOf γ fun z => (H i z.2 : ℂ) := fun i =>
    ⟨_, isGermOf_ofSnd (f := fun x => (H i x : ℂ)) (hreal (hH i)).1⟩
  choose r hr using hH0
  have hX0 : ∀ i a, ∃ γ : smoothGerm y, IsGermOf γ fun z => X i z.2 a := fun i a =>
    ⟨_, isGermOf_ofSnd (hX i a)⟩
  choose ξ hξ using hX0
  have hX1 : ∀ i a, ∃ γ : smoothGerm y, IsGermOf γ fun z => conj (X i z.2 a) := fun i a =>
    ⟨_, isGermOf_ofSnd (f := fun x => conj (X i x a))
      (Complex.conjCLE.contDiff.contDiffAt.comp _ (hX i a))⟩
  choose ξ' hξ' using hX1
  have hY0 : ∀ i a, ∃ γ : smoothGerm y, IsGermOf γ fun z => conj (Y i z.2 a) := fun i a =>
    ⟨_, isGermOf_ofSnd (f := fun x => conj (Y i x a))
      (Complex.conjCLE.contDiff.contDiffAt.comp _ (hY i a))⟩
  choose ν hν using hY0
  have h0 : IsGermOf (0 : smoothGerm y) fun _ => 0 := rfl
  -- the curvature
  have hJ : ∀ v w, curvatureGerm hϑ (Complex.I • v) (Complex.I • w) = curvatureGerm hϑ v w :=
    fun v w => (isGermOf_curvatureGerm hϑ hB _ _).ext (isGermOf_curvatureGerm hϑ hB _ _)
      (hU.mono fun z hz => congrArg Complex.ofReal (hd.invariant _ hz v w))
  have hneg : ∀ v w, curvatureGerm hϑ (Complex.I • v) w = -curvatureGerm hϑ v (Complex.I • w) :=
    fun v w => (isGermOf_curvatureGerm hϑ hB _ _).ext (isGermOf_curvatureGerm hϑ hB _ _).neg
      (hU.mono fun z hz => (congrArg Complex.ofReal (apply_I_smul (hd.invariant _ hz) v w)).trans
        (Complex.ofReal_neg _))
  have hb : ∀ v w, deriv (0, v) (form hϑ (0, w)) - deriv (0, w) (form hϑ (0, v)) =
    -curvatureGerm hϑ v w := fun v w => (neg_neg _).symm
  have hcl : ∀ a b c, wderiv (-Complex.I) (Pi.single c 1) (hermitianGerm hϑ a b) =
      wderiv (-Complex.I) (Pi.single a 1) (hermitianGerm hϑ c b) := fun a b c =>
    wderiv_curvature hϑ hb hJ hneg _ _ _
  have hcomm : ∀ a c f, wcov hϑ k Complex.I (Pi.single c 1)
      (wcov hϑ k (-Complex.I) (Pi.single a 1) f) =
      wcov hϑ k (-Complex.I) (Pi.single a 1) (wcov hϑ k Complex.I (Pi.single c 1) f) +
        algebraMap ℂ _ (k * Complex.I) * hermitianGerm hϑ a c * f := fun a c f => by
    rw [wcov_wcov hϑ k hb hJ hneg, Algebra.smul_def]
    rfl
  have hP := Matrix.mul_nonsing_inv _ (isUnit_det_hermitianGerm hd hy hϑ hB)
  -- the tensor
  let j : Matrix κ κ (smoothGerm y) := fun a b => ∑ c, hermitianGerm hϑ c a * g c b
  have hj : ∀ a d, IsGermOf (j a d) fun z => variationMatrix B G z.2 a d := fun a d =>
    IsGermOf.sum fun c _ => (isGermOf_hermitianGerm hϑ hB c a).mul (hg c d)
  have hgs : ∀ a b, g a b = g b a := fun a b =>
    (hg a b).ext (hg b a) (.of_forall fun z => congrFun (hd.tensor_symm a b) z.2)
  have hgh : ∀ a b c, wderiv Complex.I (Pi.single c 1) (g a b) = 0 := fun a b c =>
    ((hg a b).wderiv_snd _ _).ext h0 (hU.mono fun z hz => hd.holomorphic _ hz a b c)
  -- the density
  let δ : κ → Derivation ℂ (smoothGerm y) (smoothGerm y) := fun a =>
    wderiv (-Complex.I) (Pi.single a 1)
  let n : κ → smoothGerm y := fun a => -δ a w
  have hwδ : ∀ (c : ℂ) a, IsGermOf (wderiv c (Pi.single a 1) w) fun z =>
      typePart c (fun v => (fderiv ℝ φ z.2 v : ℂ)) (Pi.single a 1) := fun c a =>
    (IsGermOf.wderiv_snd (f := fun x => (φ x : ℂ)) hw _ _).congr
      ((hev hφ.2).mono fun z hz => by simp only [hz])
  have hA : ∀ a, IsGermOf (ricciForm δ (hermitianGerm hϑ) (hermitianGerm hϑ)⁻¹ n a) fun z =>
      densityForm B φ a z.2 := fun a =>
    ((IsGermOf.sum fun b _ => IsGermOf.sum fun c _ =>
      (isGermOf_inv_hermitianGerm hd hy hϑ hB b c).mul
        (IsGermOf.wderiv_snd (f := fun x => metricMatrix B x c b)
          (isGermOf_hermitianGerm hϑ hB c b) _ _)).sub (hwδ _ a).neg).congr
            (.of_forall fun z => sub_neg_eq_add _ _)
  have hR : ∀ a c, wderiv Complex.I (Pi.single c 1) (ricciForm δ (hermitianGerm hϑ)
      (hermitianGerm hϑ)⁻¹ n a) = algebraMap ℂ _ (2 * Complex.I * l) * hermitianGerm hϑ a c :=
    fun a c => by
      rw [← Algebra.smul_def]
      exact (IsGermOf.wderiv_snd (hA a) _ _).ext ((isGermOf_hermitianGerm hϑ hB a c).smul _)
        (hU.mono fun z hz => hd.ricci _ hz a c)
  have hψ : ∀ c, wderiv Complex.I (Pi.single c 1) ((k : ℂ) • p) =
      -algebraMap ℂ _ (k * Complex.I) * ∑ a, (δ a (j c a) +
        ricciForm δ (hermitianGerm hϑ) (hermitianGerm hϑ)⁻¹ n a * j c a) := fun c => by
    rw [← map_neg, ← Algebra.smul_def, Derivation.map_smul]
    refine ((IsGermOf.wderiv_snd hp _ _).smul _).ext ((IsGermOf.sum fun a _ =>
      (IsGermOf.wderiv_snd (f := fun x => variationMatrix B G x c a) (hj c a) _ _).add
        ((hA a).mul (hj c a))).smul _) (hU.mono fun z hz => ?_)
    exact (congrArg (fun t : ℂ => (k : ℂ) * t) (hd.dbar_function _ hz c)).trans (by ring)
  have hDs : ∀ c, wcov hϑ k Complex.I (Pi.single c 1) s = 0 := fun c =>
    (hs.wcov hϑ k _ _).ext h0 (hσh.mono fun z hz => by
      simp only [typePart, hz]
      linear_combination 2⁻¹ * frameCov ϑ k σ z (0, Pi.single c 1) * Complex.I_mul_I)
  -- the vector fields
  have hdH : ∀ᶠ x in 𝓝 y.2, ∀ i, ⇑(fderiv ℝ (fun x => (H i x : ℂ)) x) =
      fun v => (fderiv ℝ (H i) x v : ℂ) := eventually_all.2 fun i => (hreal (hH i)).2
  have hν1 : ∀ a b, ∑ i, wderiv Complex.I (Pi.single b 1) (r i) * ν i a = if a = b then 1 else 0 :=
    fun a b => by
      have h2 : IsGermOf (if a = b then (1 : smoothGerm y) else 0)
          fun _ => if a = b then 1 else 0 := by
        split_ifs <;> rfl
      refine (IsGermOf.sum fun i _ => (IsGermOf.wderiv_snd (f := fun x => (H i x : ℂ)) (hr i)
        _ _).mul (hν i a)).ext h2 ?_
      filter_upwards [hev hYH, hev hdH] with z hz hz'
      simp only [hz', (sum_typePart_mul_conj hz a b).1]
  have hν0 : ∀ a b, ∑ i, δ b (r i) * ν i a = 0 := fun a b => by
    refine (IsGermOf.sum fun i _ => (IsGermOf.wderiv_snd (f := fun x => (H i x : ℂ)) (hr i) _ _).mul
      (hν i a)).ext h0 ?_
    filter_upwards [hev hYH, hev hdH] with z hz hz'
    simp only [hz', (sum_typePart_mul_conj hz a b).2]
  have hξh : ∀ i b, ∑ a, ξ i a * hermitianGerm hϑ a b = wderiv Complex.I (Pi.single b 1) (r i) :=
    fun i b => by
      refine (IsGermOf.sum fun a _ => (hξ i a).mul (isGermOf_hermitianGerm hϑ hB a b)).ext
        (IsGermOf.wderiv_snd (f := fun x => (H i x : ℂ)) (hr i) _ _) ?_
      filter_upwards [hU, hev hXH, hev hdH] with z hz hz' hz''
      simp only [metricMatrix, sum_mul_hermitianMatrix (hd.invariant _ hz), hz', hz'']
  have hξh' : ∀ i b, ∑ a, ξ' i a * hermitianGerm hϑ b a = -δ b (r i) := fun i b => by
    refine (IsGermOf.sum fun a _ => (hξ' i a).mul (isGermOf_hermitianGerm hϑ hB b a)).ext
      (IsGermOf.wderiv_snd (f := fun x => (H i x : ℂ)) (hr i) _ _).neg ?_
    filter_upwards [hU, hev hXH, hev hdH, hB] with z hz hz' hz'' hz3
    have hs : ∀ v w, B z.2 v w = -B z.2 w v := fun v w => by
      linarith [hz3 v w, hz3 w v]
    simp only [metricMatrix, sum_conj_mul_hermitianMatrix (hd.invariant _ hz) hs, hz', hz'']
  -- the operator
  let F : (W × (κ → ℂ) → ℂ) → W × (κ → ℂ) → (κ → ℂ) →ₗ[ℝ] ℂ := fun f z =>
    ((frameCov ϑ k f z).comp (ContinuousLinearMap.inr ℝ W (κ → ℂ))).toLinearMap
  let t : κ → smoothGerm y := fun a => ∑ d, j a d * wcov hϑ k (-Complex.I) (Pi.single d 1) s
  have htG : ∀ a, IsGermOf (t a) fun z => ∑ d, variationMatrix B G z.2 a d *
      typePart (-Complex.I) (fun v => frameCov ϑ k σ z (0, v)) (Pi.single d 1) := fun a =>
    IsGermOf.sum fun d _ => (hj a d).mul (hs.wcov hϑ k _ _)
  have hbG : ∀ i, IsGermOf (∑ a, ν i a * t a) (β i) := fun i => by
    refine (IsGermOf.sum fun a _ => (hν i a).mul (htG a)).congr ?_
    filter_upwards [hev hT, hβ] with z hz hz'
    rw [hz']
    refine Eq.trans ?_ (typePart_eq_sum (F σ z) _).1.symm
    simp only [hz (Y i z.2), Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun a _ => (mul_assoc _ _ _).symm
  let n' : κ → smoothGerm y := fun a => -wderiv Complex.I (Pi.single a 1) w
  obtain ⟨u, hu⟩ : ∃ u : smoothGerm y, u = (-(4 * (k + l) : ℂ)⁻¹) • (∑ i, (∑ c,
    (ξ i c * wcov hϑ k (-Complex.I) (Pi.single c 1) (∑ a, ν i a * t a) +
      ξ' i c * wcov hϑ k Complex.I (Pi.single c 1) (∑ a, ν i a * t a)) -
        (∑ c, (ξ i c * n c + ξ' i c * n' c)) * ∑ a, ν i a * t a) + (k : ℂ) • p * s) := ⟨_, rfl⟩
  have huG : IsGermOf u υ := by
    rw [hu]
    refine (((IsGermOf.sum fun i _ => (IsGermOf.sum fun c _ => ((hξ i c).mul
      ((hbG i).wcov hϑ k _ _)).add ((hξ' i c).mul ((hbG i).wcov hϑ k _ _))).sub
        ((IsGermOf.sum fun c _ => ((hξ i c).mul (hwδ _ c).neg).add
          ((hξ' i c).mul (hwδ _ c).neg)).mul (hbG i))).add ((hp.smul _).mul hs)).smul _).congr ?_
    filter_upwards [hυ] with z hz
    rw [hz]
    refine congrArg (fun x : ℂ => -(4 * (k + l) : ℂ)⁻¹ * x) (congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun i _ => ?_) rfl)
    rw [sub_eq_add_neg, ← neg_mul]
    refine congrArg₂ (· + ·) ?_ (congrArg (· * β i z) ?_)
    · exact (eq_sum_typePart (F (β i) z) (X i z.2)).symm
    · rw [← Finset.sum_neg_distrib]
      refine Eq.trans (Finset.sum_congr rfl fun c _ => ?_)
        (eq_sum_typePart (Complex.ofRealCLM.comp (fderiv ℝ φ z.2)).toLinearMap _).symm
      rw [neg_add, mul_neg, mul_neg, neg_neg, neg_neg]
      rfl
  have hδ : ∀ (c c' : ℂ) (a b : κ) (f : smoothGerm y), wderiv c (Pi.single a 1)
      (wderiv c' (Pi.single b 1) f) = wderiv c' (Pi.single b 1) (wderiv c (Pi.single a 1) f) :=
    fun c c' a b f => wderiv_comm _ _ _ _ _
  have h2 : IsUnit (2 : smoothGerm y) := by
    refine isUnit_of_value_ne_zero ?_
    rw [map_ofNat]
    exact two_ne_zero
  have hDu : ∀ c, wcov hϑ k Complex.I (Pi.single c 1) u = (-Complex.I / 2) • t c := fun c => by
    have e1 := sum_cov_family (η := n) (fun a => isCovariant_wcov hϑ k (-Complex.I) (Pi.single a 1))
      (fun a => isCovariant_wcov hϑ k Complex.I (Pi.single a 1)) (hδ _ _) (hδ _ _) (hδ _ _) h2 hν1
      hν0 hξh hξh' hP n' t
    have e2 := conjCov_operator (fun a => isCovariant_wcov hϑ k (-Complex.I) (Pi.single a 1))
      (fun a => isCovariant_wcov hϑ k Complex.I (Pi.single a 1)) hcl hP (fun _ _ => rfl) hcomm
      (fun a => Derivation.map_algebraMap _ _) hgs hgh hR hψ hDs c
    have e3 : ∀ (a : ℂ) (f : smoothGerm y), wcov hϑ k Complex.I (Pi.single c 1) (a • f) =
        a • wcov hϑ k Complex.I (Pi.single c 1) f := fun a f => by
      rw [Algebra.smul_def, isCovariant_wcov hϑ k Complex.I (Pi.single c 1),
        Derivation.map_algebraMap, zero_mul, zero_add, ← Algebra.smul_def]
    have hkl : (k + l : ℂ) ≠ 0 := by exact_mod_cast hk
    rw [hu, e3, e1]
    refine (congrArg (fun x => (-(4 * (k + l) : ℂ)⁻¹) • x) e2).trans ?_
    rw [← map_ofNat (algebraMap ℂ (smoothGerm y)) 2, ← map_mul, ← map_add, ← Algebra.smul_def,
      smul_smul]
    congr 1
    field_simp
    ring
  have hσy := hσh.self_of_nhds
  have hB0 : typePart Complex.I (F σ y) (T y.2 v) = 0 := by
    change typePart Complex.I (fun v => frameCov ϑ k σ y (0, v)) (T y.2 v) = 0
    simp only [typePart, hσy]
    linear_combination 2⁻¹ * frameCov ϑ k σ y (0, T y.2 v) * Complex.I_mul_I
  have e4 : ∀ a, typePart Complex.I (F υ y) (Pi.single a 1) = -Complex.I / 2 *
      ∑ d, variationMatrix B G y.2 a d * typePart (-Complex.I) (F σ y) (Pi.single d 1) :=
    fun a => by
      have e5 := (huG.wcov hϑ k Complex.I (Pi.single a 1)).value_eq
      rw [hDu, ((htG a).smul _).value_eq] at e5
      exact e5.symm
  have e6 : frameCov ϑ k σ y (0, T y.2 v) = typePart (-Complex.I) (F σ y) (T y.2 v) := by
    rw [← add_zero (typePart (-Complex.I) (F σ y) (T y.2 v)), ← hB0]
    exact (typePart_add_typePart (F σ y) _).symm
  have e7 : frameCov ϑ k υ y (0, Complex.I • v) - Complex.I * frameCov ϑ k υ y (0, v) =
      -2 * Complex.I * typePart Complex.I (F υ y) v := by
    change F υ y (Complex.I • v) - Complex.I * F υ y v = _
    rw [typePart]
    linear_combination F υ y (Complex.I • v) * Complex.I_mul_I
  rw [add_sub_assoc, e7, e6, (typePart_eq_sum (F σ y) _).1, (typePart_eq_sum (F υ y) _).2]
  simp only [e4, hT.self_of_nhds v, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun d _ => ?_
  linear_combination conj (v a) * variationMatrix B G y.2 a d *
    typePart (-Complex.I) (F σ y) (Pi.single d 1) * Complex.I_mul_I

end FurtherTheory.Faithful
