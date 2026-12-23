/-
Independent sections are completed to a trivialisation off one point.
-/
import Canon.Lemmas.FurtherProofs.LaszloGluing.Generation
import Canon.Lemmas.FurtherProofs.LaszloGluing.Independence

/-!
# Completion of independent sections

Let the columns but one of a smooth family of sections with poles be independent at every point.  Then
the last column can be chosen so that the sections have determinant one: they trivialise the flat
bundles off the orbit of the pole.

## Main results

* `LaszloRoute.exists_completion`
-/

noncomputable section

open Set Filter Topology FurtherTheory.Faithful LowDimensionalTopology.TwistedHodge ComplexConjugate
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped MatrixGroups ContDiff Matrix.Norms.L2Operator

namespace LaszloRoute

variable {Γ : Type*} [Group Γ] {N : ℕ} {q z : ℂ} {r : ℝ} {n : ℕ} {i₀ : Fin N}

section Single

variable {ι : Γ →* SL(2, ℝ)} {j : Γ → ℂ → Matrix (Fin N) (Fin N) ℂ}
  {f g : ℂ → Matrix (Fin N) (Fin N) ℂ}

open Classical in
/-- The failure of the complementary column to be holomorphic, extended by zero to the orbit. -/
def completionForm (ι : Γ →* SL(2, ℝ)) (q : ℂ) (i₀ : Fin N) (f : ℂ → Matrix (Fin N) (Fin N) ℂ)
    (z : ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  if ∀ γ, moebius (ι γ) z ≠ q then columnBar i₀ f z else 0

/-- It is a form on the quotient. -/
theorem isAutomorphic_completionForm (hj : IsFlat j) (hf : IsPolarSection ι j q r n f g)
    (h0 : ∀ z ∈ upperHalfPlaneSet, (∀ γ, moebius (ι γ) z ≠ q) → gram i₀ (f z) ≠ 0) :
    IsAutomorphic ι (barFactor ι fun _ _ => 1) (completionForm ι q i₀ f) := fun γ z hz => by
  have h1 : (∀ δ, moebius (ι δ) (moebius (ι γ) z) ≠ q) ↔ ∀ δ, moebius (ι δ) z ≠ q := by
    simp only [← moebius_mul _ _ hz, ← map_mul]
    exact (Equiv.mulRight γ).forall_congr fun _ => Iff.rfl
  by_cases h2 : ∀ δ, moebius (ι δ) z ≠ q
  · have h3 := h1.2 h2
    obtain ⟨U, hU, hjU⟩ := hj γ
    have hm := moebius_mem (ι γ) hz
    have h4 := columnBar_smul_mul (F := f) (F' := f) (c := fun _ => 1) hU (eventually_of_mem
      (isOpen_upperHalfPlaneSet.mem_nhds hz) fun w hw => by
        beta_reduce
        rw [one_smul, ← hjU w hw, hf.isAutomorphic γ w hw]) (differentiableAt_const _) one_ne_zero
      (differentiableAt_moebius (ι γ) hz) (hf.differentiableAt _ hm h3) (h0 _ hm h3)
    rw [completionForm, if_pos h3, completionForm, if_pos h2, h4, barFactor, one_pow, inv_one,
      one_smul, smul_mul_assoc, one_mul]
  · rw [completionForm, if_neg (h1.not.2 h2), completionForm, if_neg h2, mul_zero]

/-- Near the pole it is small. -/
theorem completionForm_add (hf : IsPolarSection ι j q r n f g) (hn : 0 < n)
    (hrU : Metric.ball q r ⊆ upperHalfPlaneSet)
    (hr : ∀ w ∈ Metric.ball q r, ∀ γ, moebius (ι γ) w ∈ Metric.ball q r → γ = 1)
    (h0 : ∀ z ∈ upperHalfPlaneSet, (∀ γ, moebius (ι γ) z ≠ q) → gram i₀ (f z) ≠ 0) {s : ℂ}
    (hs : s ∈ Metric.ball (0 : ℂ) r) :
    completionForm ι q i₀ f (q + s) = s ^ (n * N) • columnBar i₀ g s := by
  have hw : q + s ∈ Metric.ball q r := by simpa using hs
  rcases eq_or_ne s 0 with rfl | hs0
  · rw [add_zero] at hw ⊢
    rw [completionForm, if_neg fun h1 => h1 1 (by rw [map_one, moebius_one (hrU hw)]),
      zero_pow (Nat.mul_ne_zero hn.ne' i₀.pos.ne'), zero_smul]
  have h1 := moebius_ne_of_mem_ball hrU hr hw (by simpa using hs0)
  have h2 := columnBar_smul_mul (F := f) (F' := g) (c := fun t => t ^ n) (m := fun t => q + t)
    (one_mem (Matrix.specialUnitaryGroup (Fin N) ℂ)) (by
      filter_upwards [(Metric.isOpen_ball.sdiff isClosed_singleton).mem_nhds
        (show s ∈ Metric.ball (0 : ℂ) r \ {0} from ⟨hs, hs0⟩)] with t ht
      rw [one_mul, hf.eq_smul t ht.1 ht.2]) (differentiableAt_id.pow n) (pow_ne_zero n hs0)
    (by fun_prop) (hf.differentiableAt _ (hrU hw) h1) (h0 _ (hrU hw) h1)
  rw [completionForm, if_pos h1, h2, deriv_const_add, deriv_id'', map_one, one_smul, ← pow_mul,
    smul_inv_smul₀ (pow_ne_zero _ hs0)]

end Single

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {R : Set E} {x₀ : E}
  {ι : E → Γ →* SL(2, ℝ)} {μ : Γ → E → ℂ → ℂ} {j : Γ → E → ℂ → Matrix (Fin N) (Fin N) ℂ}
  {F G : E → ℂ → Matrix (Fin N) (Fin N) ℂ}

/-- The completed matrix is smooth in families. -/
theorem IsSmoothNear.complete (hF : IsSmoothNear R x₀ F z) (hx : x₀ ∈ R)
    (h : gram i₀ (F x₀ z) ≠ 0) : IsSmoothNear R x₀ (fun x w => complete i₀ (F x w)) z :=
  hF.comp₁ hx (isOpen_gram_ne_zero i₀) h (contDiffOn_complete i₀)

/-- The failure of the complementary column to be holomorphic is smooth in families. -/
theorem IsSmoothNear.columnBar (hF : IsSmoothNear R x₀ F z) (hx : x₀ ∈ R)
    (h : gram i₀ (F x₀ z) ≠ 0) : IsSmoothNear R x₀ (fun x => columnBar i₀ (F x)) z :=
  ((hF.complete hx h).comp₁ hx isOpen_univ (mem_univ _)
    (contDiff_adjugate.restrict_scalars ℝ).contDiffOn).mul
    ((hF.complete hx h).mul (isSmoothNear_of_contDiffAt
      (Eventually.of_forall fun _ => contDiffAt_const))).dzbar

/-- The trivial factor. -/
theorem isFactorFamily_one (h : IsFactorFamily R x₀ ι μ j) :
    IsFactorFamily R x₀ ι μ fun _ _ _ => (1 : Matrix (Fin N) (Fin N) ℂ) :=
  { h with
    contDiffAt_factor := fun _ _ _ => contDiffAt_const
    isFactor := fun _ _ => ⟨fun _ _ => rfl, fun _ _ _ _ => (one_mul 1).symm⟩
    differentiableOn := fun _ _ _ => differentiableOn_const _ }

/-- The form on the quotients is smooth in the family. -/
theorem isSmoothNear_completionForm (h : IsFactorFamily R x₀ ι μ j)
    (hj : ∀ x ∈ R, IsFlat fun γ => j γ x) (hq : q ∈ upperHalfPlaneSet) (hr0 : 0 < r)
    (hrU : Metric.ball q r ⊆ upperHalfPlaneSet)
    (hr : ∀ᶠ x in 𝓝[R] x₀, ∀ w ∈ Metric.ball q r, ∀ γ,
      moebius (ι x γ) w ∈ Metric.ball q r → γ = 1) (hn : 0 < n)
    (hF : IsPolarFamily R x₀ ι j q r n F G)
    (h1 : ∀ z ∈ upperHalfPlaneSet, (∀ γ, moebius (ι x₀ γ) z ≠ q) → gram i₀ (F x₀ z) ≠ 0)
    (h2 : gram i₀ (G x₀ 0) ≠ 0) (hz : z ∈ upperHalfPlaneSet) :
    IsSmoothNear R x₀ (fun x => completionForm (ι x) q i₀ (F x)) z := by
  by_cases hzq : ∀ γ, moebius (ι x₀ γ) z ≠ q
  · refine ((hF.isSmoothNear z hz hzq).columnBar h.mem (h1 z hz hzq)).congr ?_
    filter_upwards [eventually_off_orbit h hq hz hzq] with y hy
    rw [completionForm, if_pos hy]
  push Not at hzq
  obtain ⟨γ, hγ⟩ := hzq
  have hU := isOpen_upperHalfPlaneSet.mem_nhds hz
  have hm : ∀ᶠ w in 𝓝 z, ContDiffAt ℝ ∞ (Function.uncurry fun x w => μ γ x w - q) (x₀, w) := by
    filter_upwards [hU] with w hw using (h.contDiffAt_moebius γ w hw).sub contDiffAt_const
  have e0 : μ γ x₀ z - q = 0 := by rw [h.eq_moebius x₀ h.mem γ z hz, hγ, sub_self]
  have h3 : IsSmoothNear R x₀ (fun x s => s ^ (n * N) • columnBar i₀ (G x) s) (μ γ x₀ z - q) := by
    rw [e0]
    exact (isSmoothNear_of_contDiffAt (Eventually.of_forall fun w =>
      ContDiffAt.pow (f := Prod.snd) contDiffAt_snd _)).smul
        ((hF.isSmoothNear_disc 0 (Metric.mem_ball_self hr0)).columnBar h.mem h2)
  have h4 : IsSmoothNear R x₀ (barFamily μ (fun _ _ _ => (1 : Matrix (Fin N) (Fin N) ℂ)) γ) z :=
    isSmoothNear_of_contDiffAt (by
      filter_upwards [hU] with w hw using (isFactorFamily_one h).contDiffAt_barFamily γ hw)
  refine (h4.mul (h3.comp_family hm)).congr ?_
  have h5 : ∀ᶠ y : E × ℂ in 𝓝[R ×ˢ univ] (x₀, z), ((gram i₀ (G y.1 0) ≠ 0 ∧
      ∀ z ∈ upperHalfPlaneSet, (∀ γ, moebius (ι y.1 γ) z ≠ q) → gram i₀ (F y.1 z) ≠ 0) ∧
      IsPolarSection (ι y.1) (fun γ => j γ y.1) q r n (F y.1) (G y.1) ∧
      ∀ w ∈ Metric.ball q r, ∀ γ, moebius (ι y.1 γ) w ∈ Metric.ball q r → γ = 1) ∧
        y.2 ∈ upperHalfPlaneSet := by
    rw [nhdsWithin_prod_eq, nhdsWithin_univ]
    exact ((hF.eventually_gram_ne_zero h hj hr0 h1 h2).and (hF.eventually.and hr)).prod_mk hU
  have h6 : ∀ᶠ y : E × ℂ in 𝓝[R ×ˢ univ] (x₀, z), μ γ y.1 y.2 - q ∈ Metric.ball 0 r :=
    nhdsWithin_le_nhds (hm.self_of_nhds.continuousAt.eventually
      (Metric.isOpen_ball.mem_nhds (by
        rw [Function.uncurry_apply_pair, e0]
        exact Metric.mem_ball_self hr0)))
  filter_upwards [h5, h6, self_mem_nhdsWithin] with y ⟨⟨hy, hyF, hyr⟩, hyU⟩ hys hyR
  have h7 := isAutomorphic_completionForm (hj y.1 hyR.1) hyF hy.2 γ y.2 hyU
  have h8 := completionForm_add hyF hn hrU hyr hy.2 hys
  rw [← h7, (isFactorFamily_one h).barFamily_eq hyR.1 γ hyU, ← h8, add_sub_cancel,
    h.eq_moebius y.1 hyR.1 γ y.2 hyU]

/-- The completed matrix is a family with poles. -/
theorem IsSmoothPolar.complete (hF : IsSmoothPolar R x₀ ι q r n F G) (hx : x₀ ∈ R)
    (hrU : Metric.ball q r ⊆ upperHalfPlaneSet)
    (hr : ∀ w ∈ Metric.ball q r, ∀ γ, moebius (ι x₀ γ) w ∈ Metric.ball q r → γ = 1)
    (h1 : ∀ z ∈ upperHalfPlaneSet, (∀ γ, moebius (ι x₀ γ) z ≠ q) → gram i₀ (F x₀ z) ≠ 0)
    (h2 : gram i₀ (G x₀ 0) ≠ 0) :
    IsSmoothPolar R x₀ ι q r n (fun x z => complete i₀ (F x z)) fun x s => complete i₀ (G x s) *
      ((1 - Matrix.single i₀ i₀ 1) + s ^ (n * N) • Matrix.single i₀ i₀ 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := Nat.exists_eq_succ_of_ne_zero i₀.pos.ne'
  have h3 : ∀ x, ∀ s ≠ 0, G x s = s ^ n • F x (q + s) →
      (gram i₀ (G x s) ≠ 0 ↔ gram i₀ (F x (q + s)) ≠ 0) ∧
      complete i₀ (G x s) * ((1 - Matrix.single i₀ i₀ 1) +
        s ^ (n * (m + 1)) • Matrix.single i₀ i₀ 1) = s ^ n • complete i₀ (F x (q + s)) :=
    fun x s h0 e => by
      obtain ⟨h4, h5⟩ := complete_smul_mul i₀ (F x (q + s))
        (one_mem (Matrix.specialUnitaryGroup (Fin (m + 1)) ℂ)) (pow_ne_zero n h0)
      rw [one_mul, ← e] at h4
      rw [one_mul, one_mul, ← e] at h5
      refine ⟨h4, ?_⟩
      have hE : Matrix.single i₀ i₀ (1 : ℂ) * Matrix.single i₀ i₀ 1 = Matrix.single i₀ i₀ 1 := by
        rw [Matrix.single_mul_single_same, mul_one]
      have h6 : s ^ (n * m + n) * ((s ^ n) ^ m)⁻¹ = s ^ n := by
        rw [pow_add, pow_mul, mul_comm, inv_mul_cancel_left₀ (pow_ne_zero m (pow_ne_zero n h0))]
      rw [h5, mul_assoc, Nat.add_sub_cancel]
      simp only [add_mul, mul_add, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, hE, one_mul,
        mul_one, sub_self, smul_zero, zero_add, smul_smul, h6]
      module
  refine ⟨fun z hz hne => (hF.isSmoothNear z hz hne).complete hx (h1 z hz hne), fun s hs => ?_, ?_⟩
  · have h4 : gram i₀ (G x₀ s) ≠ 0 := by
      rcases eq_or_ne s 0 with rfl | h0
      · exact h2
      · have hw : q + s ∈ Metric.ball q r := by simpa using hs
        exact (h3 x₀ s h0 (hF.eq_smul.self_of_nhdsWithin hx s hs h0)).1.2
          (h1 _ (hrU hw) (moebius_ne_of_mem_ball hrU hr hw (by simpa using h0)))
    exact ((hF.isSmoothNear_disc s hs).complete hx h4).mul (isSmoothNear_of_contDiffAt
      (Eventually.of_forall fun w => contDiffAt_const.add ((contDiffAt_snd.pow _).smul
        contDiffAt_const)))
  · filter_upwards [hF.eq_smul] with x hx s hs h0 using (h3 x s h0 (hx s hs h0)).2

/-- The matrix with the last column corrected by a combination of the others. -/
def corrected (i₀ : Fin N) (X u : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  complete i₀ X - X * ((1 - Matrix.single i₀ i₀ 1) * u * Matrix.single i₀ i₀ 1)

/-- The product of the two projections. -/
theorem single_mul_one_sub (i₀ : Fin N) :
    Matrix.single i₀ i₀ (1 : ℂ) * (1 - Matrix.single i₀ i₀ 1) = 0 := by
  rw [mul_sub, mul_one, Matrix.single_mul_single_same, mul_one, sub_self]

/-- The other columns remain. -/
theorem corrected_mul_one_sub (i₀ : Fin N) (X u : Matrix (Fin N) (Fin N) ℂ) :
    corrected i₀ X u * (1 - Matrix.single i₀ i₀ 1) = X * (1 - Matrix.single i₀ i₀ 1) := by
  rw [corrected, sub_mul, complete_mul_one_sub, mul_assoc, mul_assoc _ (Matrix.single i₀ i₀ 1),
    single_mul_one_sub, mul_zero, mul_zero, sub_zero]

/-- The determinant remains one. -/
theorem det_corrected {X : Matrix (Fin N) (Fin N) ℂ} (h : gram i₀ X ≠ 0)
    (u : Matrix (Fin N) (Fin N) ℂ) : (corrected i₀ X u).det = 1 := by
  have e : corrected i₀ X u =
      complete i₀ X * (1 - (1 - Matrix.single i₀ i₀ 1) * u * Matrix.single i₀ i₀ 1) := by
    rw [corrected, mul_sub (complete i₀ X) 1, mul_one, mul_assoc _ u, ← mul_assoc X,
      ← mul_assoc (complete i₀ X), complete_mul_one_sub]
  rw [e, Matrix.det_mul, det_complete h, one_mul, Matrix.det_one_sub_mul_comm, ← mul_assoc,
    single_mul_one_sub, zero_mul, sub_zero, Matrix.det_one]

/-- The corrected matrix in other coordinates. -/
theorem corrected_mul (i₀ : Fin N) (X u : Matrix (Fin N) (Fin N) ℂ) {U : Matrix (Fin N) (Fin N) ℂ}
    (hU : U ∈ Matrix.specialUnitaryGroup (Fin N) ℂ) :
    corrected i₀ (U * X) u = U * corrected i₀ X u := by
  have h1 := (complete_smul_mul i₀ X hU one_ne_zero).2
  rw [one_smul, one_smul, one_pow, inv_one, one_smul, sub_add_cancel, mul_one] at h1
  rw [corrected, corrected, h1, mul_sub, mul_assoc U X]

/-- **The corrected matrix is holomorphic**, if the correction solves the equation. -/
theorem dzbar_corrected {f u : ℂ → Matrix (Fin N) (Fin N) ℂ} (hf : DifferentiableAt ℂ f z)
    (h : gram i₀ (f z) ≠ 0) (hu : DifferentiableAt ℝ u z) (e : dzbar u z = columnBar i₀ f z) :
    dzbar (fun w => corrected i₀ (f w) (u w)) z = 0 := by
  have hf' := hf.restrictScalars ℝ
  have hC := differentiableAt_complete hf' h
  have h1 : dzbar (fun w => complete i₀ (f w)) z = complete i₀ (f z) * columnBar i₀ f z := by
    have h2 : dzbar (fun w => complete i₀ (f w)) z * (1 - Matrix.single i₀ i₀ 1) = 0 := by
      rw [← dzbar_mul_const hC]
      simp only [complete_mul_one_sub]
      exact dzbar_eq_zero_of_differentiableAt (hf.mul_const _)
    rw [mul_sub, mul_one, sub_eq_zero] at h2
    rw [h2, complete_mul_columnBar h, dzbar_mul_const hC]
  have h3 : dzbar (fun w => (1 - Matrix.single i₀ i₀ 1) * u w * Matrix.single i₀ i₀ 1) z =
      (1 - Matrix.single i₀ i₀ 1) * columnBar i₀ f z := by
    rw [dzbar_mul_const (hu.const_mul _), dzbar_mul (differentiableAt_const _) hu, e, mul_assoc,
      columnBar_mul_single hf' h]
  simp only [corrected]
  rw [dzbar_sub hC (hf'.fun_mul ((hu.const_mul _).mul_const _)),
    dzbar_mul hf ((hu.const_mul _).mul_const _), h1, h3, ← mul_assoc, ← complete_mul_one_sub,
    mul_assoc, sub_mul, single_mul_columnBar hf h, one_mul, sub_zero, sub_self]

/-- The corrected matrices form a family with poles. -/
theorem isSmoothPolar_corrected {m : ℕ} {u W : E → ℂ → Matrix (Fin N) (Fin N) ℂ}
    (hF : IsSmoothPolar R x₀ ι q r n F G) (hu : IsSmoothPolar R x₀ ι q r m u W) (hx : x₀ ∈ R)
    (hrU : Metric.ball q r ⊆ upperHalfPlaneSet)
    (hr : ∀ w ∈ Metric.ball q r, ∀ γ, moebius (ι x₀ γ) w ∈ Metric.ball q r → γ = 1)
    (h1 : ∀ z ∈ upperHalfPlaneSet, (∀ γ, moebius (ι x₀ γ) z ≠ q) → gram i₀ (F x₀ z) ≠ 0)
    (h2 : gram i₀ (G x₀ 0) ≠ 0) :
    IsSmoothPolar R x₀ ι q r (m + n) (fun x z => corrected i₀ (F x z) (u x z)) fun x s =>
      s ^ m • (complete i₀ (G x s) *
        ((1 - Matrix.single i₀ i₀ 1) + s ^ (n * N) • Matrix.single i₀ i₀ 1)) -
      G x s * ((1 - Matrix.single i₀ i₀ 1) * W x s * Matrix.single i₀ i₀ 1) := by
  have hc : ∀ c : Matrix (Fin N) (Fin N) ℂ,
      IsSmoothPolar R x₀ ι q r 0 (fun _ _ => c) fun _ _ => c := fun c =>
    ⟨fun _ _ _ => isSmoothNear_of_contDiffAt (Eventually.of_forall fun _ => contDiffAt_const),
      fun _ _ => isSmoothNear_of_contDiffAt (Eventually.of_forall fun _ => contDiffAt_const),
      Eventually.of_forall fun x s _ _ => by rw [pow_zero, one_smul]⟩
  have h3 := hF.mul (((hc (1 - Matrix.single i₀ i₀ 1)).mul hu).mul (hc (Matrix.single i₀ i₀ 1)))
  rw [zero_add, add_zero, add_comm] at h3
  exact ((hF.complete hx hrU hr h1 h2).pow m).sub h3

/-- **Completion of independent sections.**  The last column can be chosen so that the determinant is
one off the orbit of the pole. -/
theorem exists_completion [Group.FG Γ] (h : IsFactorFamily R x₀ ι μ j)
    (hj : ∀ x ∈ R, IsFlat fun γ => j γ x) (hq : q ∈ upperHalfPlaneSet) (hr0 : 0 < r)
    (hrU : Metric.ball q r ⊆ upperHalfPlaneSet)
    (hr : ∀ᶠ x in 𝓝[R] x₀, ∀ w ∈ Metric.ball q r, ∀ γ,
      moebius (ι x γ) w ∈ Metric.ball q r → γ = 1) (hn : 0 < n)
    (hF : IsPolarFamily R x₀ ι j q r n F G)
    (h1 : ∀ z ∈ upperHalfPlaneSet, (∀ γ, moebius (ι x₀ γ) z ≠ q) → gram i₀ (F x₀ z) ≠ 0)
    (h2 : gram i₀ (G x₀ 0) ≠ 0) :
    ∃ k A B, IsPolarFamily R x₀ ι j q r k A B ∧ ∀ᶠ x in 𝓝[R] x₀, ∀ z ∈ upperHalfPlaneSet,
      (∀ γ, moebius (ι x γ) z ≠ q) → (A x z).det = 1 ∧
        A x z * (1 - Matrix.single i₀ i₀ 1) = F x z * (1 - Matrix.single i₀ i₀ 1) := by
  obtain ⟨m, hm⟩ := exists_detecting h.isProperCocompact (1 : Γ →* Matrix.unitaryGroup (Fin N) ℂ)
    (j := fun _ _ => 1) (fun _ _ _ => by simp) hq
  obtain ⟨M, -, -, hM⟩ := h.exists_isCompact
  have hx := hF.eventually_gram_ne_zero h hj hr0 h1 h2
  -- the families that do not depend on the parameter
  have hc : ∀ᶠ x in 𝓝[R] x₀, ContDiffOn ℝ ∞ (completionForm (ι x) q i₀ (F x)) upperHalfPlaneSet ∧
      IsAutomorphic (ι x) (barFactor (ι x) fun _ _ => 1) (completionForm (ι x) q i₀ (F x)) := by
    filter_upwards [hx, hF.eventually, hr, hM, self_mem_nhdsWithin] with x hx hxF hxr hxM hxR
    refine ⟨fun z hz => ?_, isAutomorphic_completionForm (hj x hxR) hxF hx.2⟩
    have h3 := isSmoothNear_completionForm
      ((h.isFactor x hxR).isFactorFamily (h.differentiableOn x hxR) hxM.1) (fun _ _ => hj x hxR) hq hr0
      hrU (Eventually.of_forall fun _ => hxr) hn
      ⟨hxF.isSmoothPolar hxM.1 hq, Eventually.of_forall fun _ => hxF⟩ hx.2 hx.1 hz
    exact (h3.eventually_contDiffAt (mem_univ _)).self_of_nhds.contDiffWithinAt
  obtain ⟨u, W, hu, hux, -⟩ := exists_solution (isFactorFamily_one h) hq hrU hr
    (e := fun k : Fin m × Fin N × Fin N => k.1) (fun k => k.1.2) hm
    (fun z hz => isSmoothNear_completionForm h hj hq hr0 hrU hr hn hF h1 h2 hz) hc
  refine ⟨_, _, _, ⟨isSmoothPolar_corrected hF.toIsSmoothPolar hu h.mem hrU
    (hr.self_of_nhdsWithin h.mem) h1 h2, ?_⟩,
    hx.mono fun x hx z hz hzq => ⟨det_corrected (hx.2 z hz hzq) _, corrected_mul_one_sub i₀ _ _⟩⟩
  filter_upwards [hx, hF.eventually, hr, hM, hux, self_mem_nhdsWithin] with x hx hxF hxr hxM hxu hxR
  refine isPolarSection_of_dzbar (isSmoothPolar_corrected (hxF.isSmoothPolar hxM.1 hq) hxu.2.1
    (mem_univ _) hrU hxr hx.2 hx.1) (fun γ z hz => ?_) (fun z hz hzq => ?_) hrU hxr
  · obtain ⟨U, hU, hjU⟩ := hj x hxR γ
    have h3 := hxF.isAutomorphic γ z hz
    have h4 := hxu.1 γ z hz
    rw [one_mul] at h4
    beta_reduce at h3 hjU ⊢
    rw [hjU z hz] at h3 ⊢
    rw [← corrected_mul i₀ _ _ hU, h3, h4]
  · refine dzbar_corrected (hxF.differentiableAt z hz hzq) (hx.2 z hz hzq)
      (((hxu.2.1.isSmoothNear z hz hzq).eventually_contDiffAt
        (mem_univ _)).self_of_nhds.differentiableAt (by simp)) ((hxu.2.2 z hz hzq).trans ?_)
    rw [completionForm, if_pos hzq]

end LaszloRoute

end
