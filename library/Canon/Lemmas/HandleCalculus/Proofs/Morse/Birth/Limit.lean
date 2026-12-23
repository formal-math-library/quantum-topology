/-
The scaling limit at a birth in any dimension.
-/
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.BirthLimit
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Birth.Model

/-!
# The scaling limit at a birth in dimension `n + 1`

At a birth in normal linear coordinates the family `h (t, x)`, read at the time `d ^ 4 τ` and at
the point `(d ^ 2 u, d ^ 3 v)` and divided by `d ^ 6`, tends with its first two derivatives to
`u ^ 3 / 3 + τ u + ∑ s i vᵢ ^ 2`. So for a small scale `d` it, and its blends with the model, have
no degenerate critical points in a given ball in which the models have none.

## Main definitions

* `BirthModel.scale`, `BirthModel.rescaled`: the substitution and the rescaled family;
* `BirthModel.IsNormalBirth`: the normal linear coordinates;
* `BirthModel.blend`: the blends with the models.

## Main results

* `BirthModel.IsNormalBirth.eventually_forall_blend`: the blends near the models are Morse in a
  ball.
-/

noncomputable section

open Set Filter Function Metric Canon.BirthJet
open scoped ContDiff Topology

namespace HandleCalculus.BirthModel

variable {n : ℕ}

/-- The standard vectors. -/
abbrev basisVector (i : Fin (n + 1)) : Space n := EuclideanSpace.single i 1

/-- A family of linear maps on the model space tends to one if it does on the standard basis. -/
theorem tendsto_of_tendsto_basisVector {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {α : Type*} {l : Filter α} {B : α → Space n →L[ℝ] F} {B₀ : Space n →L[ℝ] F}
    (h : ∀ i, Tendsto (fun x => B x (basisVector i)) l (𝓝 (B₀ (basisVector i)))) :
    Tendsto B l (𝓝 B₀) := by
  have e : ∀ C : Space n →L[ℝ] F, C = ∑ i, ContinuousLinearMap.smulRightL ℝ (Space n) F
      (EuclideanSpace.proj i : Space n →L[ℝ] ℝ) (C (basisVector i)) := fun C => by
    ext p
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).sum_repr p]
    simp
  rw [e B₀, funext fun x => e (B x)]
  exact tendsto_finsetSum _ fun i _ =>
    ((ContinuousLinearMap.smulRightL ℝ (Space n) F _).continuous.tendsto _).comp (h i)

/-- The weights of the coordinates: two for the first and three for the others. -/
def weight : Fin (n + 1) → ℕ := Fin.cons 2 fun _ => 3

@[simp]
theorem weight_zero : weight (n := n) 0 = 2 := rfl

@[simp]
theorem weight_succ (i : Fin n) : weight i.succ = 3 := rfl

/-- The diagonal of the second derivative of a normal form, with `u` for the first entry. -/
def diag (s : Fin n → ℝ) (u : ℝ) : Fin (n + 1) → ℝ := Fin.cons u fun i => 2 * s i

@[simp]
theorem diag_zero (s : Fin n → ℝ) (u : ℝ) : diag s u 0 = u := rfl

@[simp]
theorem diag_succ (s : Fin n → ℝ) (u : ℝ) (i : Fin n) : diag s u i.succ = 2 * s i := rfl

/-- The substitution `(u, v) ↦ (d ^ 2 u, d ^ 3 v)`. -/
def scale (d : ℝ) : Space n →L[ℝ] Space n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => WithLp.toLp 2 fun i => d ^ weight i * p i
      map_add' := fun p q => by ext i; simp [mul_add]
      map_smul' := fun a p => by ext i; simp; ring }

@[simp]
theorem scale_apply (d : ℝ) (p : Space n) (i : Fin (n + 1)) :
    scale d p i = d ^ weight i * p i := rfl

theorem scale_basisVector (d : ℝ) (i : Fin (n + 1)) :
    scale d (basisVector i) = d ^ weight i • (basisVector i) := by
  ext j
  rcases eq_or_ne j i with rfl | h
  · simp
  · simp [h]

theorem scale_zero (p : Space n) : scale 0 p = 0 := by
  ext i
  exact Fin.cases (by simp) (fun i => by simp) i

theorem continuous_scale_apply : Continuous fun x : ℝ × Space n => scale x.1 x.2 := by
  refine (PiLp.continuous_toLp 2 fun _ => ℝ).comp (continuous_pi fun i => ?_)
  fun_prop

/-- The substitution as a homeomorphism. -/
def scaleHomeomorph {d : ℝ} (hd : d ≠ 0) : Space n ≃ₜ Space n where
  toFun := scale d⁻¹
  invFun := scale d
  left_inv p := by ext i; simp [hd]
  right_inv p := by ext i; simp [hd]
  continuous_toFun := (scale d⁻¹).continuous
  continuous_invFun := (scale d).continuous

/-- The family at the time `d ^ 4 τ` and the scaled point, less its value at the origin, divided
by `d ^ 6`. -/
def rescaled (h : ℝ × Space n → ℝ) (d τ : ℝ) (p : Space n) : ℝ :=
  (d ^ 6)⁻¹ * (h (d ^ 4 * τ, scale d p) - h (d ^ 4 * τ, 0))

/-- The limit of the rescaled family. -/
def cubic (s : Fin n → ℝ) (τ : ℝ) (p : Space n) : ℝ :=
  p 0 ^ 3 / 3 + τ * p 0 + transForm s p

/-- The differential of the limit. -/
def cubicD (s : Fin n → ℝ) (τ : ℝ) (p : Space n) : Space n →L[ℝ] ℝ :=
  (p 0 ^ 2 + τ) • (EuclideanSpace.proj 0 : Space n →L[ℝ] ℝ) + transFormD s p

theorem hasFDerivAt_cubic (s : Fin n → ℝ) (τ : ℝ) (p : Space n) :
    HasFDerivAt (cubic s τ) (cubicD s τ p) p := by
  have h := (EuclideanSpace.proj 0 : Space n →L[ℝ] ℝ).hasFDerivAt (x := p)
  refine (((h.pow 3).mul_const (3 : ℝ)⁻¹).add (h.const_mul τ) |>.add
    (hasFDerivAt_transForm s p)).congr_fderiv ?_ |>.congr_of_eventuallyEq ?_
  · ext q; simp [cubicD]; ring
  · exact Eventually.of_forall fun q => by simp [cubic, div_eq_mul_inv]

theorem contDiff_cubic (s : Fin n → ℝ) (τ : ℝ) : ContDiff ℝ ∞ (cubic s τ) := by
  have := contDiff_transForm s
  unfold cubic; fun_prop

theorem cubicD_basisVector_zero (s : Fin n → ℝ) (τ : ℝ) (p : Space n) :
    cubicD s τ p (basisVector 0) = p 0 ^ 2 + τ := by
  simp [cubicD, transFormD_apply]

theorem cubicD_basisVector_succ (s : Fin n → ℝ) (τ : ℝ) (p : Space n) (j : Fin n) :
    cubicD s τ p (basisVector j.succ) = 2 * s j * p j.succ := by
  simp [cubicD, transFormD_apply]

/-- The second derivative of the limit on the standard basis. -/
theorem fderiv_fderiv_cubic (s : Fin n → ℝ) (τ : ℝ) (p : Space n) (i j : Fin (n + 1)) :
    fderiv ℝ (fderiv ℝ (cubic s τ)) p (basisVector i) (basisVector j) =
      if i = j then diag s (2 * p 0) i else 0 := by
  let P : Fin (n + 1) → Space n →L[ℝ] ℝ := fun i => EuclideanSpace.proj i
  have h := fun i => (P i).hasFDerivAt (x := p)
  have hD : HasFDerivAt (cubicD s τ) _ p :=
    ((((h 0).pow 2).add_const τ).smul_const (P 0)).add
      (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ =>
        ((h (Fin.succ i)).const_mul (2 * s i)).smul_const (P i.succ))
  rw [show fderiv ℝ (cubic s τ) = cubicD s τ from
    funext fun q => (hasFDerivAt_cubic s τ q).fderiv, hD.fderiv]
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
    simp [P, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm, eq_comm]

/-- Linear coordinates in which a birth at the origin at time zero is normal. -/
structure IsNormalBirth (h : ℝ × Space n → ℝ) (T : Set (Space n)) (s : Fin n → ℝ) : Prop where
  /-- The domain is open. -/
  isOpen : IsOpen T
  /-- The domain has the origin in it. -/
  zero_mem : (0 : Space n) ∈ T
  /-- The family is smooth. -/
  smooth : ContDiffOn ℝ ∞ h (univ ×ˢ T)
  /-- The origin is critical. -/
  critical : spaceD h (0, 0) = 0
  /-- The second derivative is diagonal. -/
  hessian : ∀ i j : Fin (n + 1), spaceD (dir (basisVector j) h) (0, 0) (basisVector i) =
    if i = j then diag s 0 i else 0
  /-- The third derivative along the kernel. -/
  third : dir (basisVector 0) (dir (basisVector 0) (dir (basisVector 0) h)) (0, 0) = 2
  /-- The speed of the differential. -/
  time : timeD (dir (basisVector 0) h) (0, 0) = 1

variable {h : ℝ × Space n → ℝ} {T : Set (Space n)} {s : Fin n → ℝ}

/-- The filter of a small positive scale, a time and a point. -/
def smallScale (τ : ℝ) (p : Space n) : Filter (ℝ × ℝ × Space n) := 𝓝[>] (0 : ℝ) ×ˢ 𝓝 (τ, p)

theorem smallScale_le (τ : ℝ) (p : Space n) : smallScale τ p ≤ 𝓝 (0, τ, p) :=
  (Filter.prod_mono nhdsWithin_le_nhds le_rfl).trans nhds_prod_eq.ge

theorem eventually_pos_smallScale (τ : ℝ) (p : Space n) :
    ∀ᶠ x in smallScale τ p, 0 < x.1 :=
  tendsto_fst.eventually self_mem_nhdsWithin

theorem tendsto_smallScale {β : Type*} [TopologicalSpace β] {f : ℝ × ℝ × Space n → β}
    (hf : Continuous f) (τ : ℝ) (p : Space n) :
    Tendsto f (smallScale τ p) (𝓝 (f (0, τ, p))) :=
  (hf.tendsto _).mono_left (smallScale_le τ p)

namespace IsNormalBirth

variable (hh : IsNormalBirth h T s)
include hh

theorem isOpen_domain : IsOpen ((univ : Set ℝ) ×ˢ T) := isOpen_univ.prod hh.isOpen

theorem eventually_segment_mem (τ : ℝ) (p : Space n) :
    ∀ᶠ x in smallScale τ p, ∀ r ∈ Icc (0 : ℝ) 1, scale x.1 (r • x.2.2) ∈ T := by
  obtain ⟨ρ, hρ, hρT⟩ := Metric.isOpen_iff.1 hh.isOpen 0 hh.zero_mem
  have h0 : Tendsto (fun x : ℝ × ℝ × Space n => ‖scale x.1 x.2.2‖) (smallScale τ p) (𝓝 0) := by
    simpa [scale_zero] using tendsto_smallScale
      (continuous_scale_apply.comp (continuous_fst.prodMk continuous_snd.snd)).norm τ p
  filter_upwards [h0.eventually (eventually_lt_nhds hρ)] with x hx r hr
  refine hρT (mem_ball_zero_iff.2 ?_)
  rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) hr.2).trans_lt hx

theorem eventually_mem (τ : ℝ) (p : Space n) :
    ∀ᶠ x in smallScale τ p, scale x.1 x.2.2 ∈ T :=
  (hh.eventually_segment_mem τ p).mono fun x hx => by
    simpa using hx 1 (right_mem_Icc.2 zero_le_one)

theorem hasFDerivAt_slice {t : ℝ} {y : Space n} (hy : y ∈ T) {H : ℝ × Space n → ℝ}
    (hH : ContDiffOn ℝ ∞ H (univ ×ˢ T)) :
    HasFDerivAt (fun w => H (t, w)) (spaceD H (t, y)) y :=
  HasFDerivAt.comp (g := H) y
    (differentiableAt_of_mem hh.isOpen_domain hH ⟨trivial, hy⟩).hasFDerivAt
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) t y)

/-- The differential of the rescaled family. -/
theorem hasFDerivAt_rescaled {d τ : ℝ} {p : Space n} (hp : scale d p ∈ T) :
    HasFDerivAt (rescaled h d τ)
      ((d ^ 6)⁻¹ • (spaceD h (d ^ 4 * τ, scale d p)).comp (scale d)) p :=
  (((hh.hasFDerivAt_slice hp hh.smooth).comp p (scale d).hasFDerivAt).sub_const _).const_mul _

theorem contDiffAt_rescaled {d τ : ℝ} {p : Space n} (hp : scale d p ∈ T) :
    ContDiffAt ℝ ∞ (rescaled h d τ) p :=
  (((hh.smooth.contDiffAt (hh.isOpen_domain.mem_nhds ⟨trivial, hp⟩)).comp p
    (contDiffAt_const.prodMk (scale d).contDiff.contDiffAt)).sub contDiffAt_const).const_smul
      (d ^ 6)⁻¹

theorem fderiv_rescaled_basisVector {d τ : ℝ} {p : Space n} (hp : scale d p ∈ T)
    (j : Fin (n + 1)) : fderiv ℝ (rescaled h d τ) p (basisVector j) =
      (d ^ 6)⁻¹ * d ^ weight j * dir (basisVector j) h (d ^ 4 * τ, scale d p) := by
  rw [(hh.hasFDerivAt_rescaled hp).fderiv]
  simp [scale_basisVector, dir, mul_assoc]

theorem fderiv_fderiv_rescaled_basisVector {d τ : ℝ} {p : Space n} (hp : scale d p ∈ T)
    (i j : Fin (n + 1)) :
    fderiv ℝ (fderiv ℝ (rescaled h d τ)) p (basisVector i) (basisVector j) =
      (d ^ 6)⁻¹ * d ^ weight j * d ^ weight i *
        spaceD (dir (basisVector j) h) (d ^ 4 * τ, scale d p) (basisVector i) := by
  have hd : DifferentiableAt ℝ (fderiv ℝ (rescaled h d τ)) p :=
    (((hh.contDiffAt_rescaled hp).of_le (show (2 : WithTop ℕ∞) ≤ ∞ from
      WithTop.coe_le_coe.2 le_top)).fderiv_right (m := 1) le_rfl).differentiableAt (by simp)
  have hev : (fun w => fderiv ℝ (rescaled h d τ) w (basisVector j)) =ᶠ[𝓝 p]
      fun w => (d ^ 6)⁻¹ * d ^ weight j * dir (basisVector j) h (d ^ 4 * τ, scale d w) :=
    ((scale d).continuous.continuousAt.eventually (hh.isOpen.mem_nhds hp)).mono
      fun w hw => hh.fderiv_rescaled_basisVector hw j
  have h1 := ((hh.hasFDerivAt_slice hp (contDiffOn_dir hh.isOpen_domain hh.smooth (basisVector j))
    (t := d ^ 4 * τ)).comp p (scale d).hasFDerivAt).const_mul ((d ^ 6)⁻¹ * d ^ weight j)
  have h2 := (fderiv_clm_apply hd (differentiableAt_const (basisVector j))).symm.trans
    (hev.fderiv_eq.trans h1.fderiv)
  have := DFunLike.congr_fun h2 (basisVector i)
  simpa [scale_basisVector, mul_assoc] using this

/-- The rate of a function vanishing at the origin along a curve of scaled points. -/
theorem tendsto_rate {H : ℝ × Space n → ℝ} (hH : ContDiffOn ℝ ∞ H (univ ×ˢ T))
    (h0 : H (0, 0) = 0) {α : Type*} {l : Filter α} {ξ : α → ℝ × Space n} {c : α → ℝ}
    {v : ℝ × Space n} (hξ : Tendsto ξ l (𝓝 0)) (hc : Tendsto (fun x => c x • ξ x) l (𝓝 v)) :
    Tendsto (fun x => c x * H (ξ x)) l (𝓝 (v.1 * timeD H (0, 0) + spaceD H (0, 0) v.2)) := by
  have hd := (differentiableAt_of_mem hh.isOpen_domain hH (z := (0, 0))
    ⟨trivial, hh.zero_mem⟩).hasFDerivAt
  have hv : fderiv ℝ H (0, 0) v = v.1 * timeD H (0, 0) + spaceD H (0, 0) v.2 := by
    conv_lhs => rw [show v = v.1 • ((1 : ℝ), (0 : Space n)) + (0, v.2) from by simp]
    rw [map_add, map_smul]
    simp [timeD, spaceD]
  rw [← hv]
  simpa [show H 0 = 0 from h0, Prod.mk_zero_zero] using
    hd.hasFDerivWithinAt.lim (s := univ) hξ (Eventually.of_forall fun _ => trivial) hc

/-- The second derivative of the rescaled family tends to that of the limit. -/
theorem tendsto_fderiv_fderiv (τ : ℝ) (p : Space n) :
    Tendsto (fun x : ℝ × ℝ × Space n => fderiv ℝ (fderiv ℝ (rescaled h x.1 x.2.1)) x.2.2)
      (smallScale τ p) (𝓝 (fderiv ℝ (fderiv ℝ (cubic s τ)) p)) := by
  set ξ : ℝ × ℝ × Space n → ℝ × Space n := fun x => (x.1 ^ 4 * x.2.1, scale x.1 x.2.2)
  have hξc : Continuous ξ := (((continuous_fst.pow 4).mul continuous_snd.fst)).prodMk
    (continuous_scale_apply.comp (continuous_fst.prodMk continuous_snd.snd))
  have hξ : Tendsto ξ (smallScale τ p) (𝓝 0) := by
    have h1 : ξ (0, τ, p) = 0 := Prod.ext (by simp [ξ]) (scale_zero p)
    exact h1 ▸ tendsto_smallScale hξc τ p
  have hcs : ∀ (k : ℕ) (a : Fin (n + 1) → ℕ) (b : ℕ), (∀ i, k + a i = weight i) → k + b = 4 →
      Tendsto (fun x => (x.1 ^ k)⁻¹ • ξ x) (smallScale τ p)
        (𝓝 (((0 : ℝ) ^ b * τ, WithLp.toLp 2 fun i => (0 : ℝ) ^ a i * p i) : ℝ × Space n)) := by
    intro k a b ha hb
    refine (tendsto_smallScale (f := fun x => (x.1 ^ b * x.2.1,
      WithLp.toLp 2 fun i => x.1 ^ a i * x.2.2 i)) ?_ τ p).congr' ?_
    · refine (by fun_prop : Continuous fun x : ℝ × ℝ × Space n => x.1 ^ b * x.2.1).prodMk
        ((PiLp.continuous_toLp 2 fun _ => ℝ).comp (continuous_pi fun i => ?_))
      fun_prop
    · filter_upwards [eventually_pos_smallScale τ p] with x hx
      refine Prod.ext ?_ ?_
      · simp only [ξ, Prod.smul_fst, smul_eq_mul, ← hb, pow_add]
        field_simp
      · ext i
        simp only [ξ, Prod.smul_snd, PiLp.smul_apply, scale_apply, smul_eq_mul, ← ha i, pow_add]
        field_simp
  have hU := hh.isOpen_domain
  have hD := fun j => contDiffOn_dir hU hh.smooth (basisVector j)
  have hDD : ∀ i j : Fin (n + 1),
      ContDiffOn ℝ ∞ (fun z => spaceD (dir (basisVector j) h) z (basisVector i)) (univ ×ˢ T) :=
    fun i j => (contDiffOn_spaceD hU (hD j)).clm_apply contDiffOn_const
  have hz : ((0 : ℝ), (0 : Space n)) ∈ (univ : Set ℝ) ×ˢ T := ⟨trivial, hh.zero_mem⟩
  have hWW : ∀ i j : Fin (n + 1), weight j + weight i = 6 →
      Tendsto (fun x => (x.1 ^ 6)⁻¹ * x.1 ^ weight j * x.1 ^ weight i *
        spaceD (dir (basisVector j) h) (ξ x) (basisVector i)) (smallScale τ p)
        (𝓝 (spaceD (dir (basisVector j) h) (0, 0) (basisVector i))) := by
    intro i j hij
    refine (((hDD i j).continuousOn.continuousAt (hU.mem_nhds hz)).tendsto.comp hξ).congr' ?_
    filter_upwards [eventually_pos_smallScale τ p] with x hx
    rw [mul_assoc _ (x.1 ^ weight j), ← pow_add, hij]
    simp [ξ, hx.ne']
  have huW : ∀ i j : Fin (n + 1), weight j + weight i = 5 → i ≠ j →
      Tendsto (fun x => (x.1 ^ 6)⁻¹ * x.1 ^ weight j * x.1 ^ weight i *
        spaceD (dir (basisVector j) h) (ξ x) (basisVector i)) (smallScale τ p) (𝓝 0) := by
    intro i j hij hne
    have h0 : spaceD (dir (basisVector j) h) (0, 0) (basisVector i) = 0 := by
      rw [hh.hessian i j, if_neg hne]
    set a : Fin (n + 1) → ℕ := Fin.cons 1 fun _ => 2
    have hlim : (((0 : ℝ) ^ 3 * τ, WithLp.toLp 2 fun l => (0 : ℝ) ^ a l * p l) :
        ℝ × Space n) = 0 := Prod.ext (by simp)
      (by ext l; refine Fin.cases ?_ (fun l => ?_) l <;> simp [a])
    have := hh.tendsto_rate (hDD i j) h0 hξ
      (hlim ▸ hcs 1 a 3 (fun l => Fin.cases rfl (fun _ => rfl) l) rfl)
    simp only [Prod.fst_zero, Prod.snd_zero, zero_mul, map_zero, add_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_pos_smallScale τ p] with x hx
    rw [mul_assoc _ (x.1 ^ weight j), ← pow_add, hij]
    field_simp
  have huu : Tendsto (fun x => (x.1 ^ 6)⁻¹ * x.1 ^ weight (n := n) 0 * x.1 ^ weight (n := n) 0 *
        spaceD (dir (basisVector 0) h) (ξ x) (basisVector 0)) (smallScale τ p) (𝓝 (2 * p 0)) := by
    have h0 : spaceD (dir (basisVector 0) h) (0, 0) (basisVector 0) = 0 := by simp [hh.hessian 0 0]
    set a : Fin (n + 1) → ℕ := Fin.cons 0 fun _ => 1
    have hlim : (((0 : ℝ) ^ 2 * τ, WithLp.toLp 2 fun l => (0 : ℝ) ^ a l * p l) :
        ℝ × Space n) = (0, p 0 • (basisVector 0)) :=
      Prod.ext (by simp) (by ext l; refine Fin.cases ?_ (fun l => ?_) l <;> simp [a])
    have := hh.tendsto_rate (hDD 0 0) h0 hξ
      (hlim ▸ hcs 2 a 2 (fun l => Fin.cases rfl (fun _ => rfl) l) rfl)
    have h3 : spaceD (fun z => spaceD (dir (basisVector 0) h) z (basisVector 0)) (0, 0)
        (p 0 • (basisVector 0)) = 2 * p 0 := by
      rw [map_smul, smul_eq_mul, mul_comm]
      exact congrArg (· * p 0) hh.third
    simp only [h3, zero_mul, zero_add] at this
    refine this.congr' ?_
    filter_upwards [eventually_pos_smallScale τ p] with x hx
    simp only [weight_zero]
    field_simp
  refine tendsto_of_tendsto_basisVector fun i => tendsto_of_tendsto_basisVector fun j => ?_
  rw [fderiv_fderiv_cubic]
  have hev : ∀ᶠ x in smallScale τ p,
      _ = fderiv ℝ (fderiv ℝ (rescaled h x.1 x.2.1)) x.2.2 (basisVector i)
      (basisVector j) := (hh.eventually_mem τ p).mono fun x hx =>
    (hh.fderiv_fderiv_rescaled_basisVector hx i j).symm
  refine Tendsto.congr' hev ?_
  revert i j
  intro i j _
  refine Fin.cases ?_ (fun a => ?_) i <;> refine Fin.cases ?_ (fun b => ?_) j
  · simpa using huu
  · simpa [(Fin.succ_ne_zero b).symm] using
      huW 0 b.succ (by simp) (Fin.succ_ne_zero b).symm
  · simpa [Fin.succ_ne_zero a] using huW a.succ 0 (by simp) (Fin.succ_ne_zero a)
  · simpa [hh.hessian a.succ b.succ, ξ] using hWW a.succ b.succ (by simp)

/-- The differential of the rescaled family at the origin tends to that of the limit. -/
theorem tendsto_fderiv_zero (τ : ℝ) (p : Space n) :
    Tendsto (fun x : ℝ × ℝ × Space n => fderiv ℝ (rescaled h x.1 x.2.1) 0)
      (smallScale τ p) (𝓝 (cubicD s τ 0)) := by
  set ξ : ℝ × ℝ × Space n → ℝ × Space n := fun x => (x.1 ^ 4 * x.2.1, 0)
  have hξ : Tendsto ξ (smallScale τ p) (𝓝 0) := by
    simpa [ξ, Prod.mk_zero_zero] using tendsto_smallScale (f := ξ) (by fun_prop) τ p
  refine tendsto_of_tendsto_basisVector fun j => ?_
  have hj : dir (basisVector j) h (0, 0) = 0 := by simp [dir, hh.critical]
  have hc : ∀ k b : ℕ, k + b = 4 → Tendsto (fun x => (x.1 ^ k)⁻¹ • ξ x) (smallScale τ p)
      (𝓝 (((0 : ℝ) ^ b * τ, 0) : ℝ × Space n)) := by
    intro k b hb
    refine (tendsto_smallScale (f := fun x => (x.1 ^ b * x.2.1, 0)) (by fun_prop) τ p).congr' ?_
    filter_upwards [eventually_pos_smallScale τ p] with x hx
    refine Prod.ext ?_ (by simp [ξ])
    simp only [ξ, Prod.smul_fst, smul_eq_mul, ← hb, pow_add]
    field_simp
  have hev : ∀ᶠ x in smallScale τ p, (x.1 ^ 6)⁻¹ * x.1 ^ weight j * dir (basisVector j) h (ξ x) =
      fderiv ℝ (rescaled h x.1 x.2.1) 0 (basisVector j) := Eventually.of_forall fun x => by
    rw [hh.fderiv_rescaled_basisVector (by simpa using hh.zero_mem)]
    simp [ξ]
  refine Tendsto.congr' hev ?_
  revert j
  intro j hj _
  induction j using Fin.cases with
  | zero =>
    have hD := contDiffOn_dir hh.isOpen_domain hh.smooth (basisVector (0 : Fin (n + 1)))
    have := hh.tendsto_rate hD hj hξ (hc 4 0 rfl)
    simp only [pow_zero, one_mul, map_zero, add_zero, hh.time] at this
    rw [cubicD_basisVector_zero]
    simp only [PiLp.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
    refine (by simpa using this : Tendsto _ _ (𝓝 τ)).congr' ?_
    filter_upwards [eventually_pos_smallScale τ p] with x hx
    simp only [weight_zero]
    field_simp
  | succ j =>
    have hD := contDiffOn_dir hh.isOpen_domain hh.smooth (basisVector j.succ)
    have := hh.tendsto_rate hD hj hξ (hc 3 1 rfl)
    simp only [pow_one, zero_mul, map_zero, add_zero] at this
    rw [cubicD_basisVector_succ]
    refine Tendsto.congr' ?_ (by simpa using this)
    filter_upwards [eventually_pos_smallScale τ p] with x hx
    simp only [weight_succ]
    field_simp

/-- The differential of the rescaled family tends to that of the limit. -/
theorem tendsto_fderiv (τ : ℝ) (p : Space n) :
    Tendsto (fun x : ℝ × ℝ × Space n => fderiv ℝ (rescaled h x.1 x.2.1) x.2.2)
      (smallScale τ p) (𝓝 (cubicD s τ p)) := by
  have hu : Tendsto (fun x : ℝ × ℝ × Space n => x.2.2) (smallScale τ p) (𝓝 p) :=
    tendsto_smallScale (f := fun x => x.2.2) (by fun_prop) τ p
  have hf : fderiv ℝ (cubic s τ) = cubicD s τ :=
    funext fun q => (hasFDerivAt_cubic s τ q).fderiv
  have := Canon.BirthModel.tendsto_sub_of_tendsto_fderiv (l := smallScale τ p)
    (f := fun x => fderiv ℝ (rescaled h x.1 x.2.1)) (g := cubicD s τ) (u := fun x => x.2.2)
    (hf ▸ (contDiff_cubic s τ).fderiv_right (m := 1) (WithTop.coe_le_coe.2 le_top)) hu
    ((hh.eventually_segment_mem τ p).mono fun x hx r hr =>
      (((hh.contDiffAt_rescaled (hx r hr)).of_le (show (2 : WithTop ℕ∞) ≤ ∞ from
        WithTop.coe_le_coe.2 le_top)).fderiv_right (m := 1) le_rfl).differentiableAt (by simp))
    fun r _ => by
      have hmap : Tendsto (fun x : (ℝ × ℝ × Space n) × ℝ => (x.1.1, x.1.2.1, x.2 • x.1.2.2))
          (smallScale τ p ×ˢ 𝓝 r) (smallScale τ (r • p)) := by
        refine (tendsto_fst.comp tendsto_fst).prodMk ?_
        exact ((tendsto_smallScale (f := fun x => x.2.1) (by fun_prop) τ p).comp
          tendsto_fst).prodMk_nhds (tendsto_snd.smul (hu.comp tendsto_fst))
      rw [← hf]
      exact (hh.tendsto_fderiv_fderiv τ (r • p)).comp hmap
  simpa using this.add (hh.tendsto_fderiv_zero τ p)

/-- The rescaled family tends to the limit. -/
theorem tendsto_rescaled (τ : ℝ) (p : Space n) :
    Tendsto (fun x : ℝ × ℝ × Space n => rescaled h x.1 x.2.1 x.2.2)
      (smallScale τ p) (𝓝 (cubic s τ p)) := by
  have hu : Tendsto (fun x : ℝ × ℝ × Space n => x.2.2) (smallScale τ p) (𝓝 p) :=
    tendsto_smallScale (f := fun x => x.2.2) (by fun_prop) τ p
  have := Canon.BirthModel.tendsto_sub_of_tendsto_fderiv (l := smallScale τ p)
    (f := fun x => rescaled h x.1 x.2.1) (g := cubic s τ) (u := fun x => x.2.2)
    ((contDiff_cubic s τ).of_le (WithTop.coe_le_coe.2 le_top)) hu
    ((hh.eventually_segment_mem τ p).mono fun x hx r hr =>
      (hh.hasFDerivAt_rescaled (hx r hr)).differentiableAt)
    fun r _ => by
      have hmap : Tendsto (fun x : (ℝ × ℝ × Space n) × ℝ => (x.1.1, x.1.2.1, x.2 • x.1.2.2))
          (smallScale τ p ×ˢ 𝓝 r) (smallScale τ (r • p)) := by
        refine (tendsto_fst.comp tendsto_fst).prodMk ?_
        exact ((tendsto_smallScale (f := fun x => x.2.1) (by fun_prop) τ p).comp
          tendsto_fst).prodMk_nhds (tendsto_snd.smul (hu.comp tendsto_fst))
      rw [(hasFDerivAt_cubic s τ (r • p)).fderiv]
      exact (hh.tendsto_fderiv τ (r • p)).comp hmap
  simpa [rescaled, cubic, transForm] using this

end IsNormalBirth

/-- The regular function is the limit at the time one. -/
theorem flat_eq_cubic (s : Fin n → ℝ) : flat s = cubic s 1 :=
  funext fun p => by simp [flat, cubic]

/-- The bump of the birth. -/
def birthBump (p : Space n) : ℝ := cutoff p * p 0

theorem contDiff_birthBump : ContDiff ℝ ∞ (birthBump (n := n)) := by
  have := contDiff_cutoff (n := n)
  unfold birthBump
  fun_prop

/-- The cut-off of the blends: `1` in the ball of radius `256`, `0` outside that of radius
`368`. -/
def blendCutoff (p : Space n) : ℝ := cutoff ((8 : ℝ)⁻¹ • p)

theorem contDiff_blendCutoff : ContDiff ℝ ∞ (blendCutoff (n := n)) :=
  contDiff_cutoff.comp (contDiff_id.const_smul (8 : ℝ)⁻¹)

theorem blendCutoff_eq_one {p : Space n} (hp : ‖p‖ ≤ 256) : blendCutoff p = 1 :=
  cutoff_eq_one (by rw [norm_smul]; norm_num; nlinarith [norm_nonneg p])

theorem blendCutoff_eq_zero {p : Space n} (hp : 368 ≤ ‖p‖) : blendCutoff p = 0 :=
  cutoff_eq_zero (by rw [norm_smul]; norm_num; nlinarith [norm_nonneg p])

/-- `H` blended by `μ` into the regular function, less `ν` times the bump of the birth. -/
def blend (s : Fin n → ℝ) (μ ν : ℝ) (H : Space n → ℝ) (p : Space n) : ℝ :=
  H p + μ * (blendCutoff p * (flat s p - H p)) - 2 * ν * birthBump p

/-- The limit blend of the three parameters is one of the models. -/
def IsModel (s : Fin n → ℝ) (q : ℝ × ℝ × ℝ) : Prop :=
  blend s q.1 q.2.1 (cubic s q.2.2) = flat s ∨
    ∃ m ∈ Icc (0 : ℝ) 1, blend s q.1 q.2.1 (cubic s q.2.2) = height s m

/-- Blending the limit at the time one changes nothing. -/
theorem isModel_flat (s : Fin n → ℝ) (μ : ℝ) : IsModel s (μ, 0, 1) :=
  .inl (funext fun p => by simp [blend, flat_eq_cubic])

/-- With the bump of the birth the limit at the time one is the member zero. -/
theorem isModel_height_zero (s : Fin n → ℝ) (μ : ℝ) : IsModel s (μ, 1, 1) :=
  .inr ⟨0, left_mem_Icc.2 zero_le_one, funext fun p => by
    simp [blend, flat_eq_cubic, height, coeff, birthBump, cubic]; ring⟩

/-- The members are limits at the times from one to minus one. -/
theorem isModel_height {m : ℝ} (s : Fin n → ℝ) (hm : m ∈ Icc (0 : ℝ) 1) :
    IsModel s (0, 1 - m, 1 - 2 * m) :=
  .inr ⟨m, hm, funext fun p => by
    simp [blend, height, coeff, birthBump, cubic]; ring⟩

/-- The models have no degenerate critical points and no critical points far out. -/
theorem IsModel.regular {s : Fin n → ℝ} {q : ℝ × ℝ × ℝ} (hq : IsModel s q)
    (hs : ∀ i, s i ^ 2 = 1) (p : Space n) :
    fderiv ℝ (blend s q.1 q.2.1 (cubic s q.2.2)) p ≠ 0 ∨ ‖p‖ < 256 ∧
      Injective (fderiv ℝ (fderiv ℝ (blend s q.1 q.2.1 (cubic s q.2.2))) p) := by
  rcases hq with e | ⟨m, hm, e⟩ <;> rw [e]
  · refine .inl fun h0 => ?_
    have := DFunLike.congr_fun h0 (basisVector 0)
    rw [flat_eq_cubic, (hasFDerivAt_cubic s 1 p).fderiv, cubicD_basisVector_zero] at this
    simp at this
    nlinarith [sq_nonneg (p 0)]
  by_cases hp : p = axisPoint n 1 ∨ p = axisPoint n (-1)
  swap
  · push Not at hp
    refine .inl fun h0 => ?_
    have := fderiv_height_field_pos hs hm hp.1 hp.2
    simp [h0] at this
  have key : ∀ u : ℝ, u ^ 2 = 1 → p = axisPoint n u → ‖p‖ < 256 ∧
      Injective (fderiv ℝ (fderiv ℝ (height s m)) p) := by
    rintro u hu rfl
    refine ⟨?_, (injective_iff_map_eq_zero _).2 fun a ha => ?_⟩
    · have hn : ‖axisPoint n u‖ ^ 2 = 1 := by
        rw [norm_sq_eq]
        simp [transSq, hu]
      nlinarith [norm_nonneg (axisPoint n u)]
    · have hu0 : u ≠ 0 := by rintro rfl; simp at hu
      have h := fun b =>
        ((fderiv_height_point s m hu).2 a b).symm.trans (DFunLike.congr_fun ha b)
      ext i
      refine Fin.cases ?_ (fun i => ?_) i
      · simpa [hu0, Pi.single_apply, Fin.succ_ne_zero] using h (basisVector 0)
      · have hs0 : s i ≠ 0 := fun h0 => by simpa [h0] using hs i
        simpa [hs0, Pi.single_apply, (Fin.succ_ne_zero i).symm] using h (basisVector i.succ)
  exact .inr (hp.elim (key 1 (one_pow 2)) (key (-1) (by norm_num)))

/-- The differential of a blend, from the value and differential of the blended function. -/
def blendD (s : Fin n → ℝ) (μ ν : ℝ) (p : Space n) (z : ℝ × (Space n →L[ℝ] ℝ)) :
    Space n →L[ℝ] ℝ :=
  z.2 + μ • (blendCutoff p • (cubicD s 1 p - z.2) +
    (flat s p - z.1) • fderiv ℝ blendCutoff p) - (2 * ν) • fderiv ℝ birthBump p

theorem hasFDerivAt_blend {s : Fin n → ℝ} {μ ν : ℝ} {H : Space n → ℝ} {p : Space n}
    {D : Space n →L[ℝ] ℝ} (hH : HasFDerivAt H D p) :
    HasFDerivAt (blend s μ ν H) (blendD s μ ν p (H p, D)) p := by
  have hf : HasFDerivAt (flat s) (cubicD s 1 p) p :=
    flat_eq_cubic s ▸ hasFDerivAt_cubic s 1 p
  exact (hH.add (((contDiff_blendCutoff.differentiable (by simp) p).hasFDerivAt.mul
    (hf.sub hH)).const_mul μ)).sub
    ((contDiff_birthBump.differentiable (by simp) p).hasFDerivAt.const_mul (2 * ν))

/-- The second derivative of a blend where the cut-off is one, from that of the blended
function. -/
def blendD2 (s : Fin n → ℝ) (μ ν : ℝ) (p : Space n) (B : Space n →L[ℝ] Space n →L[ℝ] ℝ) :
    Space n →L[ℝ] Space n →L[ℝ] ℝ :=
  (1 - μ) • B + μ • fderiv ℝ (fderiv ℝ (flat s)) p -
    (2 * ν) • fderiv ℝ (fderiv ℝ birthBump) p

theorem fderiv_fderiv_blend {s : Fin n → ℝ} {μ ν : ℝ} {H : Space n → ℝ} {p : Space n}
    (hH : ContDiffAt ℝ ∞ H p) (hp : ‖p‖ < 256) :
    fderiv ℝ (fderiv ℝ (blend s μ ν H)) p = blendD2 s μ ν p (fderiv ℝ (fderiv ℝ H) p) := by
  have h2 : (2 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.2 le_top
  have hd : ∀ f : Space n → ℝ, ContDiffAt ℝ ∞ f p →
      HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) p) p := fun f hf =>
    (((hf.of_le h2).fderiv_right (m := 1) le_rfl).differentiableAt (by simp)).hasFDerivAt
  have hev : fderiv ℝ (blend s μ ν H) =ᶠ[𝓝 p] fun w =>
      (1 - μ) • fderiv ℝ H w + μ • fderiv ℝ (flat s) w - (2 * ν) • fderiv ℝ birthBump w := by
    filter_upwards [(continuous_norm.tendsto p).eventually (eventually_lt_nhds hp),
      (hH.of_le h2).eventually (by simp)] with w hw hwH
    have hb : blend s μ ν H =ᶠ[𝓝 w] fun x =>
        (1 - μ) * H x + μ * flat s x - 2 * ν * birthBump x :=
      ((continuous_norm.tendsto w).eventually (eventually_lt_nhds hw)).mono fun x hx => by
        simp [blend, blendCutoff_eq_one hx.le]; ring
    rw [hb.fderiv_eq]
    exact ((((hwH.differentiableAt (by simp)).hasFDerivAt.const_mul (1 - μ)).add
      (((contDiff_flat s).differentiable (by simp) w).hasFDerivAt.const_mul μ)).sub
      ((contDiff_birthBump.differentiable (by simp) w).hasFDerivAt.const_mul (2 * ν))).fderiv
  rw [hev.fderiv_eq]
  exact ((((hd H hH).const_smul (1 - μ)).add
    ((hd _ (contDiff_flat s).contDiffAt).const_smul μ)).sub
    ((hd _ contDiff_birthBump.contDiffAt).const_smul (2 * ν))).fderiv

/-- For small scales the blends near models have only non-degenerate critical points in a given
ball. -/
theorem IsNormalBirth.eventually_forall_blend (hh : IsNormalBirth h T s)
    (hs : ∀ i, s i ^ 2 = 1) {Q : Set (ℝ × ℝ × ℝ)} (hQ : IsCompact Q)
    (hQm : ∀ q ∈ Q, IsModel s q)
    (R : ℝ) : ∀ᶠ d in 𝓝[>] (0 : ℝ), ∀ q ∈ Q, ∀ p ∈ closedBall (0 : Space n) R,
      scale d p ∈ T ∧ (fderiv ℝ (blend s q.1 q.2.1 (rescaled h d q.2.2)) p = 0 →
        Injective (fderiv ℝ (fderiv ℝ (blend s q.1 q.2.1 (rescaled h d q.2.2))) p)) := by
  set K := Q ×ˢ closedBall (0 : Space n) R
  let S : Set (ℝ × (ℝ × ℝ × ℝ) × Space n) := {x | scale x.1 x.2.2 ∈ T ∧
    (fderiv ℝ (blend s x.2.1.1 x.2.1.2.1 (rescaled h x.1 x.2.1.2.2)) x.2.2 = 0 →
      Injective (fderiv ℝ (fderiv ℝ (blend s x.2.1.1 x.2.1.2.1
        (rescaled h x.1 x.2.1.2.2))) x.2.2))}
  suffices hS : S ∈ 𝓝[>] (0 : ℝ) ×ˢ 𝓝ˢ K by
    obtain ⟨A, hA, B, hB, hAB⟩ := mem_prod_iff.1 hS
    exact eventually_of_mem hA fun d hd q hq p hp =>
      hAB (mk_mem_prod hd (subset_of_mem_nhdsSet hB (mk_mem_prod hq hp)))
  refine (hQ.prod (isCompact_closedBall _ _)).mem_prod_nhdsSet_of_forall fun y hy => ?_
  obtain ⟨⟨μ, ν, τ⟩, p⟩ := y
  set l := 𝓝[>] (0 : ℝ) ×ˢ 𝓝 (((μ, ν, τ), p) : (ℝ × ℝ × ℝ) × Space n)
  have hmap : Tendsto (fun x : ℝ × (ℝ × ℝ × ℝ) × Space n => (x.1, x.2.1.2.2, x.2.2)) l
      (smallScale τ p) :=
    tendsto_fst.prodMk (((by fun_prop : Continuous fun y : (ℝ × ℝ × ℝ) × Space n =>
      (y.1.2.2, y.2)).tendsto ((μ, ν, τ), p)).comp tendsto_snd)
  have hμν : Tendsto (fun x : ℝ × (ℝ × ℝ × ℝ) × Space n => (x.2.1.1, x.2.1.2.1, x.2.2)) l
      (𝓝 (μ, ν, p)) :=
    (((by fun_prop : Continuous fun y : (ℝ × ℝ × ℝ) × Space n =>
      (y.1.1, y.1.2.1, y.2)).tendsto ((μ, ν, τ), p)).comp tendsto_snd)
  have hmem : ∀ᶠ x in l, scale x.1 x.2.2 ∈ T := hmap.eventually (hh.eventually_mem τ p)
  have h2 : (2 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.2 le_top
  rcases (hQm _ hy.1).regular hs p with hreg | ⟨hp, hinj⟩
  · have hc : Continuous fun w : (ℝ × ℝ × Space n) × ℝ × (Space n →L[ℝ] ℝ) =>
        blendD s w.1.1 w.1.2.1 w.1.2.2 w.2 := by
      have h1 := (contDiff_blendCutoff (n := n)).continuous
      have h3 := (contDiff_flat s).continuous
      have h4 := (contDiff_blendCutoff (n := n)).continuous_fderiv (by simp)
      have h5 := (contDiff_birthBump (n := n)).continuous_fderiv (by simp)
      unfold blendD cubicD transFormD
      fun_prop
    have hlim := (hc.tendsto ((μ, ν, p), cubic s τ p, cubicD s τ p)).comp
      (hμν.prodMk_nhds (((hh.tendsto_rescaled τ p).comp hmap).prodMk_nhds
        ((hh.tendsto_fderiv τ p).comp hmap)))
    rw [(hasFDerivAt_blend (hasFDerivAt_cubic s τ p)).fderiv] at hreg
    filter_upwards [hlim.eventually (eventually_ne_nhds hreg), hmem] with x hx hxT
    refine ⟨hxT, fun h0 => absurd ?_ hx⟩
    rw [(hasFDerivAt_blend (hh.hasFDerivAt_rescaled hxT).differentiableAt.hasFDerivAt).fderiv]
      at h0
    exact h0
  · have hc : Continuous fun w : (ℝ × ℝ × Space n) × (Space n →L[ℝ] Space n →L[ℝ] ℝ) =>
        blendD2 s w.1.1 w.1.2.1 w.1.2.2 w.2 := by
      have h4 := ((contDiff_flat s).fderiv_right (m := 1) h2).continuous_fderiv one_ne_zero
      have h5 :=
        ((contDiff_birthBump (n := n)).fderiv_right (m := 1) h2).continuous_fderiv one_ne_zero
      unfold blendD2
      exact (((continuous_const.sub continuous_fst.fst).smul continuous_snd).add
        (continuous_fst.fst.smul (h4.comp continuous_fst.snd.snd))).sub
        ((continuous_const.mul continuous_fst.snd.fst).smul (h5.comp continuous_fst.snd.snd))
    have hlim := (hc.tendsto ((μ, ν, p), fderiv ℝ (fderiv ℝ (cubic s τ)) p)).comp
      (hμν.prodMk_nhds ((hh.tendsto_fderiv_fderiv τ p).comp hmap))
    rw [fderiv_fderiv_blend (contDiff_cubic s τ).contDiffAt hp] at hinj
    filter_upwards [hlim.eventually (ContinuousLinearMap.isOpen_injective.mem_nhds hinj), hmem,
      (((continuous_norm.comp (continuous_snd.comp continuous_snd)).tendsto (μ, ν, p)).comp
        hμν).eventually (eventually_lt_nhds hp)] with x hx hxT hxp
    refine ⟨hxT, fun _ => ?_⟩
    rw [fderiv_fderiv_blend (hh.contDiffAt_rescaled hxT) hxp]
    exact hx

end HandleCalculus.BirthModel
