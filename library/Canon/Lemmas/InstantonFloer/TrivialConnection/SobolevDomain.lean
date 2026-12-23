/-
The Sobolev spaces over the round cylinder are the domains of the operators of the trivial
connection.
-/
import Canon.InstantonFloer.CobordismSign
import Canon.Lemmas.InstantonFloer.SobolevSections.Comparison
import Canon.Lemmas.InstantonFloer.SobolevSections.Elliptic
import Canon.Lemmas.InstantonFloer.SobolevSections.Examples
import Canon.Lemmas.InstantonFloer.TrivialConnection.FrameEstimates
import Canon.Lemmas.InstantonFloer.TrivialConnection.Signs

/-!
# The Sobolev space over the round cylinder

The operators of the trivial connection over the cylinder on the round 3-sphere and the covariant
derivative for the Levi-Civita connection bound each other, for every weight.  So the operators are
elliptic of first order, and their closures are defined on the Sobolev space `exp(-ε t) L²₁`.  For
the weights at which they are invertible they carry it one to one onto `exp(-ε t) L²`.  The same
holds when the values are read as pairs of a function and a self-dual 2-form, whose length is that
of the metric.

## Main definitions

* `SingularInstanton.TrivialConnection.roundSpaces`: the spaces of the round metric.

## Main results

* `SingularInstanton.SobolevData.IsEquivalent.isElliptic`: equivalent norms have the same elliptic
  operators.
* `SingularInstanton.TrivialConnection.isElliptic_trivialOperator`,
  `SingularInstanton.TrivialConnection.isElliptic_roundSpaces`: **the operators are elliptic**.
* `SingularInstanton.TrivialConnection.domain_trivialOperator_eq`: their domain.
* `SingularInstanton.TrivialConnection.bijOn_roundSpaces`: **they are invertible** on
  `exp(-ε t) L²₁`.
-/

open scoped ContDiff ENNReal NNReal Quaternion RealInnerProductSpace Topology
open MeasureTheory Metric Filter

noncomputable section

namespace SingularInstanton

/-- For equivalent norms and one density the elliptic operators are the same. -/
theorem SobolevData.IsEquivalent.isElliptic {S S' : SobolevData} (h : S.IsEquivalent S')
    (hd : S.density = S'.density) {G : Gram4} {A : PairPath} {ε : ℝ} {D : PairPath → PairPath}
    (hD : S.IsElliptic G A ε D) : S'.IsElliptic G A ε D where
  toClass_sub := h.testSections_eq ▸ hD.toClass_sub
  toClass_mem hφ := h.values_eq ε ▸ hD.toClass_mem (h.testSections_eq ▸ hφ)
  exists_le := by
    obtain ⟨C, hC⟩ := hD.exists_le
    obtain ⟨C₁, h1⟩ := h.norm_le
    obtain ⟨C₂, h2⟩ := h.valueNorm_le
    have h3 : C₁ ≤ C₁ + C₂ + 1 := by rw [add_assoc]; exact le_self_add
    have h4 : C₂ ≤ C₁ + C₂ + 1 := le_add_self.trans le_self_add
    have h5 : 1 ≤ C₁ + C₂ + 1 := le_add_self
    generalize C₁ + C₂ + 1 = K at h3 h4 h5
    refine ⟨K * C * K, fun φ hφ => ?_⟩
    rw [← h.testSections_eq] at hφ
    have e : S'.gradientEnergy G A ε φ = S.gradientEnergy G A ε φ := by
      simp only [gradientEnergy, hd]
    obtain ⟨h6, h7⟩ := hC φ hφ
    have h8 : S.IsSupported (toClass φ) :=
      isSupported_toClass (aestronglyMeasurable_of_test hφ) fun _ => valueAt_eq_zero_of_test hφ
    have h9 := isSupported_of_mem (hD.toClass_mem hφ)
    have h10 : S.normSq S.norm ε (toClass φ) ≤ K * S'.normSq S'.norm ε (toClass φ) :=
      (normSq_le_of_energy_le (fun u p hp => (h1 u p hp).1) h8 ε).trans (by gcongr)
    have h11 : S.normSq S.valueNorm ε (toClass (D φ)) ≤
        K * S'.normSq S'.valueNorm ε (toClass (D φ)) :=
      (normSq_le_of_energy_le (fun u p hp => (h2 u p hp).1) h9 ε).trans (by gcongr)
    have h12 : S'.normSq S'.valueNorm ε (toClass (D φ)) ≤
        K * S.normSq S.valueNorm ε (toClass (D φ)) :=
      (normSq_le_of_energy_le (fun u p hp => (h2 u p (h.slice_eq ▸ hp)).2)
        (by rwa [IsSupported, ← h.slice_eq]) ε).trans (by gcongr)
    have h13 (a : ℝ≥0∞) : a ≤ K * a := le_mul_of_one_le_left' (by exact_mod_cast h5)
    rw [e]
    push_cast
    constructor
    · refine h12.trans ((mul_le_mul_right (h6.trans (mul_le_mul_right
        (add_le_add h10 (h13 _)) _)) _).trans_eq ?_)
      ring
    · refine h7.trans ((mul_le_mul_right (add_le_add h10 h11) _).trans ((h13 _).trans_eq ?_))
      ring

namespace TrivialConnection

private theorem lintegral_sum_inner {ι : Type*} [Fintype ι] (f : ι → testSpace) :
    ∫⁻ x : ℝ × EuclideanSpace ℝ (Fin 4), ENNReal.ofReal
      (∑ i, ⟪(f i).1 x.1 (toQuaternion x.2), (f i).1 x.1 (toQuaternion x.2)⟫) ∂cylinderMeasure =
        ENNReal.ofReal (∑ i, testCore.inner (f i) (f i)) := by
  have hi i := integrable_inner_testFunctions (f i).2 (f i).2
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_finsetSum _ fun i _ => hi i)
    (.of_forall fun _ => Finset.sum_nonneg fun _ _ => real_inner_self_nonneg),
    integral_finsetSum _ fun i _ => hi i]
  rfl

/-- The weighted norm of a smooth section with compact support. -/
private theorem normSq_toClass_testPath (ε : ℝ) (p : testSpace × (Fin 3 → testSpace)) :
    roundData.normSq roundData.norm ε (toClass (testPath p)) =
      ENNReal.ofReal ((pairCore testCore).inner (onPairs (expMap ε) p) (onPairs (expMap ε) p)) := by
  have h1 : weighted ε (toClass (testPath p)) =ᵐ[cylinderMeasure]
      valueAt (testPath (onPairs (expMap ε) p)) :=
    (toL2_onPairs_expMap ε p).symm.trans (memLp_valueAt _).coeFn_toLp
  generalize onPairs (expMap ε) p = q at h1
  have h2 := lintegral_sum_inner (Fin.cons q.1 q.2 : Fin 4 → testSpace)
  simp only [Fin.sum_univ_succ (n := 3), Fin.cons_zero, Fin.cons_succ] at h2
  rw [normSq_roundData]
  exact (lintegral_congr_ae (h1.mono fun x hx => by rw [hx]; rfl)).trans h2

open SobolevData (gradient gradientEnergy)

/-- The coefficients of the Levi-Civita connection of the round cylinder. -/
private def christoffel (μ ν ρ : Fin 4) : ℝ :=
  ∑ σ, koszul (fun _ _ => 1) μ ν σ 0 0 * (1 : Matrix (Fin 4) (Fin 4) ℝ)⁻¹ σ ρ

private theorem koszul_one (μ ν σ : Fin 4) (t : ℝ) (x : ℍ[ℝ]) :
    koszul (fun _ _ => 1) μ ν σ t x = koszul (fun _ _ => 1) μ ν σ 0 0 := by
  have h (κ : Fin 4) (c : ℝ) (t : ℝ) (x : ℍ[ℝ]) : alongFrame κ (fun _ _ => c) t x = 0 :=
    Fin.cases (deriv_const _ _) (fun a => deriv_const _ _) κ
  simp only [koszul, h]

/-- The covariant derivative on test functions. -/
private theorem gradient_testPath (p : testSpace × (Fin 3 → testSpace)) (μ ν : Fin 4) (t : ℝ)
    (x : ℍ[ℝ]) : gradient (fun _ _ => 1) 0 (testPath p) μ ν t x =
      (frameGradient timeMap frameMap christoffel p μ ν).1 t x := by
  have h1 (ν : Fin 4) : formComponent (testPath p) ν =
      ((Fin.cons p.1 p.2 : Fin 4 → testSpace) ν).1 := Fin.cases rfl (fun _ => rfl) ν
  have h2 (f : testSpace) : alongFrame μ f.1 =
      ((Fin.cons timeMap frameMap : Fin 4 → testSpace →ₗ[ℝ] testSpace) μ f).1 :=
    Fin.cases rfl (fun _ => rfl) μ
  have h3 : formComponent 0 μ t x = 0 := Fin.cases rfl (fun _ => rfl) μ
  simp only [gradient, koszul_one, h1, h2, h3, frameGradient, christoffel]
  simp [Finset.sum_smul, Ring.lie_def]

/-- Multiplication by `exp(ε t)` adds a term of order zero to the derivatives. -/
private theorem expMap_frameGradient (ε : ℝ) (k : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (p : testSpace × (Fin 3 → testSpace)) (μ ν : Fin 4) :
    expMap ε (frameGradient timeMap frameMap k p μ ν) = frameGradient timeMap frameMap
      (fun μ ν ρ => k μ ν ρ + if μ = 0 ∧ ν = ρ then ε else 0) (onPairs (expMap ε) p) μ ν := by
  have h1 (ν : Fin 4) : (Fin.cons (onPairs (expMap ε) p).1 (onPairs (expMap ε) p).2 :
      Fin 4 → testSpace) ν = expMap ε ((Fin.cons p.1 p.2 : Fin 4 → testSpace) ν) :=
    Fin.cases rfl (fun _ => rfl) ν
  simp only [frameGradient, h1, map_sub, map_sum, map_smul, add_smul, Finset.sum_add_distrib]
  refine Fin.cases ?_ (fun a => ?_) μ
  · simp [timeMap_expMap]
  · simp [frameMap_expMap]

/-- The weighted norm of the covariant derivative of a smooth section with compact support. -/
private theorem gradientEnergy_testPath (ε : ℝ) (p : testSpace × (Fin 3 → testSpace)) :
    roundData.gradientEnergy (fun _ _ => 1) 0 ε (testPath p) = ENNReal.ofReal (∑ μ, ∑ ν,
      testCore.inner (expMap ε (frameGradient timeMap frameMap christoffel p μ ν))
        (expMap ε (frameGradient timeMap frameMap christoffel p μ ν))) := by
  have h1 := lintegral_sum_inner fun i : Fin 4 × Fin 4 =>
    expMap ε (frameGradient timeMap frameMap christoffel p i.1 i.2)
  rw [Fintype.sum_prod_type] at h1
  refine Eq.trans (lintegral_congr fun x => congrArg ENNReal.ofReal ?_) h1
  have h2 : roundData.density x.1 (toQuaternion x.2) = 1 := by simp [cylinderData]
  have h3 (X : Fin 4 → Fin 4 → ℍ[ℝ]) : tensorInner (1 : Matrix (Fin 4) (Fin 4) ℝ)⁻¹ X X =
      ∑ μ, ∑ ν, ⟪X μ ν, X μ ν⟫ := by simp [tensorInner, Matrix.one_apply]
  have h4 (f : testSpace) : (expMap ε f).1 x.1 (toQuaternion x.2) =
      Real.exp (ε * x.1) • f.1 x.1 (toQuaternion x.2) := rfl
  simp only [h2, h3, h4, gradient_testPath, Fintype.sum_prod_type, inner_smul_left,
    inner_smul_right, conj_trivial, Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
  rw [mul_one, ← mul_assoc, ← Real.exp_add]
  ring_nf

/-- **The operators of the trivial connection** over the round cylinder are elliptic of first
order. -/
theorem isElliptic_trivialOperator (s ε : ℝ) :
    roundData.IsElliptic (fun _ _ => 1) 0 ε (trivialOperator s) where
  toClass_sub {φ ψ} hφ hψ := by
    obtain ⟨⟨h1, h2, -⟩, -⟩ := isClosable_trivialOperator s
    have h3 := h1 φ hφ ψ hψ (-1)
    rw [show φ + (-1 : ℝ) • ψ = φ - ψ by module, show trivialOperator s φ + (-1 : ℝ) •
      trivialOperator s ψ = trivialOperator s φ - trivialOperator s ψ by module] at h3
    rw [h3, toClass_sub (h2 φ hφ) (h2 ψ hψ)]
  toClass_mem hφ :=
    isQuadratic_roundData.toClass_mem ε (trivialOperator_mem_testSections s hφ)
  exists_le := by
    obtain ⟨C, hC, h⟩ := isFrameAction_frameMap.exists_inner_le (τ := timeMap)
      (fun f g => (neg_eq_iff_eq_neg.2 (pairing_deriv f.2 g.2)).symm)
      (fun a f => testSpace_ext fun t _ hx => (frameDeriv_deriv f.2 a t hx).symm) (-s - ε)
      (fun a => (![s - 2, -2, -2] : Fin 3 → ℝ) a - ε)
      fun μ ν ρ => christoffel μ ν ρ + if μ = 0 ∧ ν = ρ then ε else 0
    refine ⟨C.toNNReal, fun φ hφ => ?_⟩
    obtain ⟨p, rfl⟩ := exists_testPath_eq hφ
    have h1 := h (onPairs (expMap ε) p)
    have h2 := cylinderMap_onPairs_expMap ε (-s - ε)
      (fun a => (![s - 2, -2, -2] : Fin 3 → ℝ) a - ε) p
    simp only [sub_add_cancel] at h2
    simp only [← expMap_frameGradient] at h1
    have h3 : cylinderMap (-s - ε) (fun a => (![s - 2, -2, -2] : Fin 3 → ℝ) a - ε)
      (onPairs (expMap ε) p) = onPairs (expMap ε) (cylinderMap (-s) ![s - 2, -2, -2] p) := h2
    change (pairCore testCore).inner (cylinderMap _ _ _) (cylinderMap _ _ _) ≤ _ ∧
      _ ≤ C * (_ + (pairCore testCore).inner (cylinderMap _ _ _) (cylinderMap _ _ _)) at h1
    rw [h3] at h1
    have h4 (p) : 0 ≤ (pairCore testCore).inner p p := (pairCore testCore).re_inner_nonneg p
    have h5 {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : (C.toNNReal : ℝ≥0∞) *
        (ENNReal.ofReal a + ENNReal.ofReal b) = ENNReal.ofReal (C * (a + b)) := by
      rw [← ENNReal.ofReal_add ha hb, ENNReal.ofReal_mul hC, ENNReal.ofReal.eq_1 C]
    have h6 : 0 ≤ ∑ μ, ∑ ν, testCore.inner
        (expMap ε (frameGradient timeMap frameMap christoffel p μ ν))
        (expMap ε (frameGradient timeMap frameMap christoffel p μ ν)) :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => testCore.re_inner_nonneg _
    rw [show trivialOperator s (testPath p) = _ from transitionOperator_testPath s p,
      show roundData.valueNorm = roundData.norm from rfl, normSq_toClass_testPath,
      normSq_toClass_testPath, gradientEnergy_testPath, h5 (h4 _) h6, h5 (h4 _) (h4 _)]
    exact h1.imp ENNReal.ofReal_le_ofReal ENNReal.ofReal_le_ofReal

/-- The closures of the operators are defined on the Sobolev space `exp(-ε t) L²₁`. -/
theorem domain_trivialOperator_eq (s ε : ℝ) :
    roundData.domain (trivialOperator s) ε = roundData.sobolevSpace (fun _ _ => 1) 0 ε :=
  (isElliptic_trivialOperator s ε).domain_eq isQuadratic_roundData isQuadratic_roundData
    (isOpenPart_cylinderData isOpen_univ (Set.univ_inter _).symm)

/-- The spaces of 1-forms and of pairs of a function and a self-dual 2-form over the round cylinder.
-/
abbrev roundSpaces : SobolevData := cobordismSpaces (fun _ => sphere 0 1) fun _ _ => 1

/-- They are those of the round metric. -/
theorem isRiemannian_roundSpaces : roundSpaces.IsRiemannian fun _ _ => 1 := by
  have h : {q : ℝ × ℍ[ℝ] | ‖q.2‖⁻¹ • q.2 ∈ roundSpaces.slice q.1} = {q | q.2 ≠ 0} := by
    ext q
    rcases eq_or_ne q.2 0 with h | h <;> simp [cobordismSpaces, h, norm_smul]
  refine ⟨h ▸ isOpen_ne_fun continuous_snd continuous_const,
    fun t x hx => ⟨mem_sphere_zero_iff_norm.1 hx, Matrix.PosDef.one⟩,
    fun _ _ => contDiffOn_const, fun _ _ => rfl, fun u p _ => congrArg Real.sqrt ?_,
    fun u p _ => congrArg Real.sqrt ?_⟩
  · simp [matrixForm, valueComponent, valueAt, Matrix.one_apply, Fin.sum_univ_succ (n := 3),
      (Fin.succ_ne_zero _).symm]
  · simp [matrixForm_productGram, valueAt, Matrix.one_apply, Finset.mul_sum]

/-- Their norms are equivalent to those of pairs of a function and a 1-form. -/
theorem isEquivalent_roundSpaces : roundData.IsEquivalent roundSpaces := by
  have h1 (u : PairPath) (p : ℝ × EuclideanSpace ℝ (Fin 4)) : roundData.energy roundData.norm u p =
      ‖(u p.1).1 (toQuaternion p.2)‖ ^ 2 + ∑ a, ‖(u p.1).2 a (toQuaternion p.2)‖ ^ 2 := by
    have h : 0 ≤ ‖(u p.1).1 (toQuaternion p.2)‖ ^ 2 +
        ∑ a, ‖(u p.1).2 a (toQuaternion p.2)‖ ^ 2 := by
      positivity
    simp [SobolevData.energy, cylinderData, pairNorm, Matrix.one_apply, Real.sq_sqrt h]
  have h2 (u : PairPath) (p : ℝ × EuclideanSpace ℝ (Fin 4)) :
      roundSpaces.energy roundSpaces.norm u p =
        ‖(u p.1).1 (toQuaternion p.2)‖ ^ 2 + ∑ a, ‖(u p.1).2 a (toQuaternion p.2)‖ ^ 2 := by
    have h : 0 ≤ ‖(u p.1).1 (toQuaternion p.2)‖ ^ 2 +
        ∑ a, ‖(u p.1).2 a (toQuaternion p.2)‖ ^ 2 := by
      positivity
    simp [SobolevData.energy, cobordismSpaces, formNorm, Matrix.one_apply, Real.sq_sqrt h,
      (Fin.succ_ne_zero _).symm]
  have h3 (u : PairPath) (p : ℝ × EuclideanSpace ℝ (Fin 4)) :
      roundSpaces.energy roundSpaces.valueNorm u p =
        ‖(u p.1).1 (toQuaternion p.2)‖ ^ 2 + 2 * ∑ a, ‖(u p.1).2 a (toQuaternion p.2)‖ ^ 2 := by
    have h : 0 ≤ ‖(u p.1).1 (toQuaternion p.2)‖ ^ 2 +
        2 * ∑ a, ‖(u p.1).2 a (toQuaternion p.2)‖ ^ 2 := by
      positivity
    simp [SobolevData.energy, cobordismSpaces, selfDualNorm, Matrix.one_apply, Real.sq_sqrt h]
  refine ⟨rfl, ⟨1, fun u p _ => ?_⟩, ⟨2, fun u p _ => ?_⟩⟩
  · rw [h1, h2]
    simp
  · rw [show roundData.valueNorm = roundData.norm from rfl, h1, h3]
    have e1 := sq_nonneg ‖(u p.1).1 (toQuaternion p.2)‖
    have e2 : 0 ≤ ∑ a, ‖(u p.1).2 a (toQuaternion p.2)‖ ^ 2 := by positivity
    norm_num
    constructor <;> linarith

/-- The operators of the trivial connection are elliptic of first order between these spaces. -/
theorem isElliptic_roundSpaces (s ε : ℝ) :
    roundSpaces.IsElliptic (fun _ _ => 1) 0 ε (trivialOperator s) :=
  isEquivalent_roundSpaces.isElliptic
    (funext fun _ => funext fun _ => by simp [cylinderData, cobordismSpaces])
    (isElliptic_trivialOperator s ε)

/-- **The operators are invertible** from the Sobolev space `exp(-ε t) L²₁` of 1-forms to the space
`exp(-ε t) L²` of pairs of a function and a self-dual 2-form, for small positive weights. -/
theorem bijOn_roundSpaces {s ε : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (h0 : 0 < ε) (h1 : ε ≤ 1 / 2) :
    Set.BijOn (roundSpaces.extend (trivialOperator s) ε)
      (roundSpaces.sobolevSpace (fun _ _ => 1) 0 ε) (roundSpaces.values ε) := by
  have h := isEquivalent_roundSpaces
  have h2 (φ) (hφ : φ ∈ roundData.testSections) (p : ℝ × EuclideanSpace ℝ (Fin 4))
      (hp : toQuaternion p.2 ∉ roundData.slice p.1) : valueAt (trivialOperator s φ) p = 0 :=
    SobolevData.valueAt_eq_zero_of_test (S := roundData) (trivialOperator_mem_testSections s hφ) hp
  have h3 : roundData.extend (trivialOperator s) ε = roundSpaces.extend (trivialOperator s) ε :=
    h.extend_eq (fun _ _ => rfl) h2 ε
  have h4 : roundData.domain (trivialOperator s) ε = roundSpaces.domain (trivialOperator s) ε :=
    h.domain_eq (fun _ _ => rfl) h2 ε
  have hS := isRiemannian_roundSpaces
  have h5 := (isElliptic_roundSpaces s ε).domain_eq hS.isQuadratic_norm hS.isQuadratic_valueNorm
    hS.isOpenPart
  rw [← h5, ← h3, ← h4, ← h.values_eq ε]
  exact bijOn_trivialOperator hs h0 h1

end TrivialConnection

end SingularInstanton
