/-
Projective flatness of Hitchin's connection in homogeneous coordinates of the moduli space.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.FlatCurvature
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.FrameConnection
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.FrameEquation
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.FrameLinear
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.IrreducibleClass
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Lift
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.PoissonPoint
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.PoissonSymbol
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.ProjectiveRigid
import Canon.Lemmas.FurtherTheory.Faithful.Operator.VariationPairing

/-!
# Projective flatness in homogeneous coordinates

The tensors of the variations of the complex structure of the moduli space commute, up to their
exterior derivative.  In homogeneous coordinates this gives the flatness of Hitchin's connection, up
to scalars, for flat `SU(2)`-connections on a closed surface of genus two.

## Main results

* `FurtherTheory.Faithful.IsHitchinFrame.exists_eval_bracket`: the Poisson bracket of the tensors.
* `FurtherTheory.Faithful.IsHitchinFrame.exists_coordCurvature_eq_mul`: the curvature is scalar.
* `FurtherTheory.Faithful.exists_isProjectivelyFlat_of_isHitchinFrame`: flat Hitchin connections.
-/

open FlatConnection Matrix FurtherNotions.ExplicitFormula QuantumRep.SUn Disproofs Module
open scoped Manifold ContDiff MatrixGroups

noncomputable section

namespace FurtherTheory.Faithful

variable {g n N m : ℕ} {d : ZMod n} {Q : QuantumModuli g n d} {C : TeichmullerCoordinates g N}
  {W : Set (EuclideanSpace ℝ (Fin N))} {Z : EuclideanSpace ℝ (Fin N) → Q.Total → Fin m → ℂ}
  {q : EuclideanSpace ℝ (Fin N) → Fin N → Fin m → Fin m → MvPolynomial (Fin m) ℂ}

section Partial

variable {T E V : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V] {f : T × E → V} {y : T} {x : E}
  (hf : DifferentiableAt ℝ f (y, x))
include hf

/-- The derivative in the second variable. -/
theorem fderiv_apply_inr (v : E) : fderiv ℝ f (y, x) (0, v) = fderiv ℝ (fun x => f (y, x)) x v :=
  (DFunLike.congr_fun (hf.hasFDerivAt.comp x (hasFDerivAt_prodMk_right y x)).fderiv v).symm

/-- The derivative in the first variable. -/
theorem fderiv_apply_inl (v : T) : fderiv ℝ f (y, x) (v, 0) = fderiv ℝ (fun y => f (y, x)) y v :=
  (DFunLike.congr_fun (HasFDerivAt.comp (f := fun y => (y, x)) y hf.hasFDerivAt
    (hasFDerivAt_prodMk_left y x)).fderiv v).symm

end Partial

namespace IsHitchinFrame

variable (hF : IsHitchinFrame Q C W Z q) (hm : moduliDim g n + 2 = 2 * m)
  {y : EuclideanSpace ℝ (Fin N)} (hy : y ∈ W) {i j : Fin N}
  {r : Fin m → Fin m → MvPolynomial (Fin m) ℂ}
include hF hm hy

/-- The Poisson bracket of the tensors at the coordinates of a point. -/
theorem exists_eval_bracket
    (hv : ∀ y ∈ W, ∀ i (p : IrrTotal Q), ∃ μ : ℂ, frameVelocity Z y i p =
      evalMatrix (q y i) (Z y p.1) *ᵥ frameCovector Z y p + μ • Z y p.1)
    (hr : ∀ a b e, (r a b).coeff e =
      deriv (fun t : ℝ => (q (y + t • EuclideanSpace.single i 1) j a b).coeff e) 0 -
        deriv (fun t : ℝ => (q (y + t • EuclideanSpace.single j 1) i a b).coeff e) 0)
    (p : IrrTotal Q) : ∃ w : Fin m → ℂ, ∀ β : Fin m → ℂ,
      MvPolynomial.eval (Sum.elim (Z y p.1) β)
        (SecondOrder.bracket (SecondOrder.symbol (q y i)) (SecondOrder.symbol (q y j)) +
          2 • (SecondOrder.symbol r * SecondOrder.pairing (Fin m))) =
        (β ⬝ᵥ Z y p.1) ^ 2 * (β ⬝ᵥ w) := by
  let c := chartAt (EuclideanSpace ℝ (Fin (moduliDim g n + 1))) p
  have hZs := contDiffOn_family_chart (f := fun y (p : IrrTotal Q) => Z y p.1)
    hF.contMDiffOn_frame p
  have hbs := contDiffOn_formCovector hF.isOpen (f := fun y (p : IrrTotal Q) => Z y p.1)
    hF.contMDiffOn_frame Q.contMDiff_θ (fun y hy => hF.isContactFrameAt hy hm) p
  have ho := hF.isOpen.prod c.open_target
  have hZd : ∀ y ∈ W, ∀ x ∈ c.target, DifferentiableAt ℝ
      (fun z : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin (moduliDim g n + 1)) =>
        Z z.1 (c.symm z.2).1) (y, x) := fun y hy x hx =>
    (hZs.contDiffAt (ho.mem_nhds ⟨hy, hx⟩)).differentiableAt (by simp)
  have hbd : ∀ y ∈ W, ∀ x ∈ c.target, DifferentiableAt ℝ
      (fun z : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin (moduliDim g n + 1)) =>
        frameCovector Z z.1 (c.symm z.2)) (y, x) := fun y hy x hx =>
    (hbs.contDiffAt (ho.mem_nhds ⟨hy, hx⟩)).differentiableAt (by simp)
  have hcp : c p ∈ c.target := c.map_source (mem_chart_source _ p)
  have hpc : c.symm (c p) = p := c.left_inv (mem_chart_source _ p)
  have hfd : ∀ y ∈ W, ∀ p, MDifferentiableAt (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, Fin m → ℂ)
      (fun p : IrrTotal Q => Z y p.1) p := fun y hy =>
    (hF.contMDiff_frame hy).mdifferentiable (by simp)
  have h := SecondOrder.exists_eval_bracket_symbol hF.isOpen c.open_target
    hF.isHomogeneous_tensor hF.contDiffOn_coeff hF.tensor_symm
    (Z := fun z => Z z.1 (c.symm z.2).1) (b := fun z => frameCovector Z z.1 (c.symm z.2))
    hZs hbs
    (fun y hy x _ => hF.frameCovector_dotProduct_self hy hm _)
    (ϑ := fun x v => -(pullForm Q.θ c.symm x v * Complex.I)) ?_ ?_ ?_ ?_ hy hcp hr
  · simpa only [hpc] using h
  · intro y hy x hx v
    rw [fderiv_apply_inr (hZd y hy x hx)]
    exact (congrArg (· ⬝ᵥ _)
      ((hF.isContactFrameAt hy hm _).formCovector_eq hx (hfd y hy _))).trans
        (IsContactFrame.dotProduct_apply ((hF.isContactFrameAt hy hm _).chart hx (hfd y hy _)) v)
  · intro y hy x hx i
    rw [fderiv_apply_inl (hZd y hy x hx)]
    obtain ⟨μ, hμ⟩ := hv y hy i (c.symm x)
    refine ⟨μ, Eq.trans (funext fun a => ?_) hμ⟩
    rw [hF.frameVelocity_apply hy]
    exact congrArg (fun L : EuclideanSpace ℝ (Fin N) →L[ℝ] Fin m → ℂ => L _ a) (fderiv_pi
      (φ := fun a y => Z y (c.symm x).1 a) fun a => (hF.hasFDerivAt_frame hy _ a).differentiableAt)
  · intro y hy x hx β h0 hβ
    simp only [fderiv_apply_inr (hZd y hy x hx)] at hβ
    exact ((hF.isContactFrameAt hy hm _).chart hx (hfd y hy _)).eq_zero h0 hβ
  · intro y hy x hx δ hδ
    simp only [fderiv_apply_inr (hZd y hy x hx), fderiv_apply_inr (hbd y hy x hx)]
    obtain ⟨X, hX⟩ := hF.exists_isFrameCovector hy hδ
    obtain ⟨v, hv⟩ := (bijective_dproj_θ Q (c.symm x)).2 (X, 0)
    obtain ⟨v', hv'⟩ := (bijective_dproj_θ Q (c.symm x)).2
      (Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y) (Q.projIrr (c.symm x)) X, 0)
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hv
    obtain ⟨h3, h4⟩ := Prod.ext_iff.1 hv'
    replace h3 : Q.dproj (c.symm x) v' = Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y)
        (Q.projIrr (c.symm x)) (Q.dproj (c.symm x) v) := by
      rw [show Q.dproj (c.symm x) v = X from h1]
      exact h3
    have h5 := hF.isFrameCovector_formDbar hy hm h3
    rw [show Q.dproj (c.symm x) v = X from h1] at h5
    have h6 : formDbar Q.θ (fun p : IrrTotal Q => Z y p.1) (c.symm x) v v' = δ :=
      sub_eq_zero.1 (IsContactFrame.eq_zero (hF.isContactFrameAt hy hm _)
        (by rw [sub_dotProduct, h5.apply_self, hX.apply_self, sub_self]) fun w => by
          rw [sub_dotProduct, sub_eq_zero]
          exact (h5.apply_mfderiv w).trans (hX.apply_mfderiv w).symm)
    obtain ⟨D, hD⟩ := exists_equiv_eq_rawDeriv (c := c) (contMDiffOn_chart (n := ∞))
      (contMDiffOn_chart_symm (n := ∞)) hx
    have hDv : ∀ v, rawDeriv (𝓡 (moduliDim g n + 1)) (𝓡 (moduliDim g n + 1)) c.symm x (D.symm v) =
        v := fun v => by
      rw [← hD]
      exact D.apply_symm_apply v
    have hD' : ∀ {f : IrrTotal Q → Fin m → ℂ},
        ContMDiff (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, Fin m → ℂ) ∞ f →
          ∀ v, fderiv ℝ (fun x => f (c.symm x)) x (D.symm v) =
            rawDeriv (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, Fin m → ℂ) f (c.symm x) v := fun {f} hf v => by
      rw [fderiv_comp_chart_symm hx (hf.mdifferentiable (by simp) _)]
      exact congrArg _ (hDv v)
    have h7 := hF.rawDeriv_frame_eq hy h3
    replace h2 : Q.θ (c.symm x) v = 0 := h2
    replace h4 : Q.θ (c.symm x) v' = 0 := h4
    refine ⟨(2 : ℝ)⁻¹ • D.symm v', -(2 : ℝ)⁻¹ • D.symm v, ?_, ?_⟩
    · rw [map_smul, map_smul, hD' (hF.contMDiff_frame hy), hD' (hF.contMDiff_frame hy)]
      simp only [h2, h4, Complex.ofReal_zero, zero_mul, zero_smul, add_zero] at h7
      rw [h7]
      module
    · rw [map_smul, map_smul, hD' (hF.contMDiff_frameCovector hy hm),
        hD' (hF.contMDiff_frameCovector hy hm), ← h6, formDbar, h2, h4]
      simp only [Complex.ofReal_zero, zero_mul, zero_smul, sub_zero]
      change (2 : ℝ)⁻¹ • rawDeriv _ _ (frameCovector Z y) _ v' + _ = (2 : ℂ)⁻¹ •
        (rawDeriv _ _ (frameCovector Z y) _ v' - Complex.I • rawDeriv _ _ (frameCovector Z y) _ v)
      module

omit hm in
/-- The tensors have an exterior derivative. -/
theorem exists_exterior (i j : Fin N) : ∃ r : Fin m → Fin m → MvPolynomial (Fin m) ℂ,
    ∀ a b e, (r a b).coeff e =
      deriv (fun t : ℝ => (q (y + t • EuclideanSpace.single i 1) j a b).coeff e) 0 -
        deriv (fun t : ℝ => (q (y + t • EuclideanSpace.single j 1) i a b).coeff e) 0 := by
  have hfin : {e : Fin m →₀ ℕ | e.degree ≤ 2}.Finite := Finsupp.finite_of_degree_le 2
  refine ⟨fun a b => ∑ e ∈ hfin.toFinset, MvPolynomial.monomial e
    (deriv (fun t : ℝ => (q (y + t • EuclideanSpace.single i 1) j a b).coeff e) 0 -
      deriv (fun t : ℝ => (q (y + t • EuclideanSpace.single j 1) i a b).coeff e) 0),
    fun a b e => ?_⟩
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, Finset.sum_ite_eq',
    Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  split_ifs with he
  · rfl
  · have h : ∀ v j, deriv (fun t : ℝ => (q (y + t • v) j a b).coeff e) 0 = 0 := fun v j => by
      rw [Filter.EventuallyEq.deriv_eq (f := fun _ => (0 : ℂ)), deriv_const]
      refine (hF.eventually_mem hy v).mono fun t ht => by_contra fun h0 => he ?_
      rw [← hF.isHomogeneous_tensor _ ht j a b h0, Finsupp.degree_eq_weight_one]
      rfl
    rw [h, h, sub_zero]

omit hm in
/-- The twists leave the exterior derivative of the tensors invariant. -/
theorem eval_exterior_mulVec
    (hr : ∀ a b e, (r a b).coeff e =
      deriv (fun t : ℝ => (q (y + t • EuclideanSpace.single i 1) j a b).coeff e) 0 -
        deriv (fun t : ℝ => (q (y + t • EuclideanSpace.single j 1) i a b).coeff e) 0)
    {A : Matrix (Fin m) (Fin m) ℂ} (hA : ∀ y ∈ W, ∀ i a b z,
      MvPolynomial.eval (A *ᵥ z) (q y i a b) =
        ∑ a', ∑ b', A a a' * A b b' * MvPolynomial.eval z (q y i a' b')) (a b : Fin m)
    (z : Fin m → ℂ) : MvPolynomial.eval (A *ᵥ z) (r a b) =
      ∑ a', ∑ b', A a a' * A b b' * MvPolynomial.eval z (r a' b') := by
  have h : ∀ v j, deriv (fun t : ℝ => MvPolynomial.eval (A *ᵥ z) (q (y + t • v) j a b)) 0 =
      ∑ a', ∑ b', A a a' * A b b' *
        deriv (fun t : ℝ => MvPolynomial.eval z (q (y + t • v) j a' b')) 0 := fun v j => by
    have h1 : ∀ a b, DifferentiableAt ℝ
        (fun t : ℝ => MvPolynomial.eval z (q (y + t • v) j a b)) 0 := fun a b =>
      DifferentiableAt.comp (0 : ℝ)
        (g := fun x : EuclideanSpace ℝ (Fin N) × (Fin m → ℂ) => MvPolynomial.eval x.2 (q x.1 j a b))
        (f := fun t : ℝ => (y + t • v, z))
        (by simpa using (hF.contDiffAt_tensor hy j a b z).differentiableAt (by simp)) (by fun_prop)
    refine ((HasDerivAt.fun_sum fun a' _ => HasDerivAt.fun_sum fun b' _ =>
      (h1 a' b').hasDerivAt.const_mul (A a a' * A b b')).congr_of_eventuallyEq
        ((hF.eventually_mem hy v).mono fun t ht => hA _ ht j a b z)).deriv
  rw [hF.eval_exterior hr hy, h, h]
  simp only [hF.eval_exterior hr hy, mul_sub, Finset.sum_sub_distrib]

end IsHitchinFrame

/-- **Hitchin's connection has scalar curvature** over the part of Teichmüller space where the
moduli space has homogeneous coordinates in which the twists act by constant matrices. -/
theorem IsHitchinFrame.exists_coordCurvature_eq_mul {Q : QuantumModuli 2 2 0}
    [Nonempty (IrrTotal Q)] {C : TeichmullerCoordinates 2 N} {W : Set (EuclideanSpace ℝ (Fin N))}
    {Z : EuclideanSpace ℝ (Fin N) → Q.Total → Fin 4 → ℂ}
    {q : EuclideanSpace ℝ (Fin N) → Fin N → Fin 4 → Fin 4 → MvPolynomial (Fin 4) ℂ}
    (hF : IsHitchinFrame Q C W Z q)
    (hP : ∀ h hh, Nonempty (ProjectiveFrame Q h hh 4))
    (hΨ : ∀ χ : Fin 2 × Fin 2 → ZMod 2, Nonempty (Q.BundleLift (QuantumModuli.IsTwist χ)))
    (hD : ∀ (m : irreducibleModuli 2 2 0) (X : EuclideanSpace ℝ (Fin (moduliDim 2 2))),
      Differentiable ℝ fun y =>
        Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y) m X) {k : ℕ+}
    {U : EuclideanSpace ℝ (Fin N) → Fin N → (IrrTotal Q → ℂ) → IrrTotal Q → ℂ}
    (hU : IsCoordinateFamily Q C k U) {y : EuclideanSpace ℝ (Fin N)} (hy : y ∈ W) (i j : Fin N) :
    ∃ ρ : ℂ, ∀ s ∈ Q.verlindeFibre k (C.lift y) (C.isTeichmullerPoint_lift y), ∀ p,
      coordCurvature U y i j s p = ρ * s p := by
  have hm : moduliDim 2 2 + 2 = 2 * 4 := rfl
  have hFy : ∀ y ∈ W, ∃ F : ProjectiveFrame Q (C.lift y) (C.isTeichmullerPoint_lift y) 4,
      F.toFun = Z y := fun y hy => hF.toIsMovingFrame.exists_projectiveFrame hm hy (hP _ _).some
  obtain ⟨F, hFZ⟩ := hFy y hy
  obtain ⟨c, hc⟩ := hF.exists_deriv_eval_sub_eq hm rfl hD (isRigid_of_projectiveFrame Q hP hΨ k) hU
  obtain ⟨r, hr⟩ := hF.exists_exterior hy i j
  choose A hA hAq using fun χ => hF.exists_twistMatrix χ (hΨ χ).some
  have hAF : ∀ χ p, F.toFun ((hΨ χ).some.toHomeomorph p) = A χ *ᵥ F.toFun p := fun χ p => by
    rw [hFZ, hA χ y hy]
  obtain ⟨l, R, hR, -, hR0⟩ := F.exists_equation
  have key : ∀ z, MvPolynomial.eval z R ≠ 0 → ∃ w : Fin 4 → ℂ, ∀ β : Fin 4 → ℂ,
      MvPolynomial.eval (Sum.elim z β)
        (SecondOrder.bracket (SecondOrder.symbol (q y i)) (SecondOrder.symbol (q y j)) +
          2 • (SecondOrder.symbol r * SecondOrder.pairing (Fin 4))) =
        (β ⬝ᵥ z) ^ 2 * (β ⬝ᵥ w) := fun z hz => by
    obtain ⟨a, p, rfl⟩ := F.exists_eq_smul hm z
    obtain ⟨-, hp, -⟩ := hR0 a p hz
    obtain ⟨w, hw⟩ := hF.exists_eval_bracket hm hy (fun y hy i p => by
      obtain ⟨F, hFZ⟩ := hFy y hy
      exact hF.exists_frameVelocity_eq hΨ hD hy hFZ i p) hr ⟨p, hp⟩
    refine ⟨a • w, fun β => ?_⟩
    have h1 := hw β
    have h2 := SecondOrder.isHomogeneous_evalRight_bracket (hF.isHomogeneous_tensor y hy i)
      (hF.isHomogeneous_tensor y hy j) β
    rw [hFZ]
    simp only [map_add, map_nsmul, map_mul, SecondOrder.eval_symbol r, SecondOrder.eval_pairing,
      ← SecondOrder.eval_evalRight _ _ (SecondOrder.bracket _ _), eval_smul_of_isHomogeneous h2,
      eval_smul_of_isHomogeneous (hF.isHomogeneous_exterior hr hy _ _), dotProduct_smul,
      smul_eq_mul] at h1 ⊢
    simp only [mul_assoc (a ^ 2), ← Finset.mul_sum]
    linear_combination a ^ 3 * h1
  obtain ⟨c', hc'⟩ := SecondOrder.exists_bracket_symbol_eq (by norm_num)
    (hF.isHomogeneous_tensor y hy i) (hF.isHomogeneous_tensor y hy j)
    (hF.isHomogeneous_exterior hr hy) hR key (F.isUnit_twistMatrix hAF)
    (F.span_twistMatrix hAF) (fun χ => hAq χ y hy i) (fun χ => hAq χ y hy j)
    fun χ => hF.eval_exterior_mulVec hy hr (hAq χ)
  exact hF.exists_coordCurvature_eq hU hc hy hr hc'

/-- **Flat Hitchin connections in genus two.**  If the moduli space of flat `SU(2)`-connections has
homogeneous coordinates that vary with the point of Teichmüller space, at every level some operators
with the laws of the heat equation give a projectively flat connection. -/
theorem exists_isProjectivelyFlat_of_isHitchinFrame {Q : QuantumModuli 2 2 0}
    {C : TeichmullerCoordinates 2 N} (hP : ∀ h hh, Nonempty (ProjectiveFrame Q h hh 4))
    (hex : ∀ y₀, ∃ W, y₀ ∈ W ∧ ∃ Z q, IsHitchinFrame (m := 4) Q C W Z q) (k : ℕ+) :
    ∃ u, HasHeatLaws Q k u ∧ IsProjectivelyFlat Q k u := by
  have := nonempty_irrTotal Q
  have hC := fun h h' (e : SameMarkedStructure h h') => complexStructure_congr Q e
  have hD := differentiable_complexStructure_lift Q C
  obtain ⟨U, hU⟩ := exists_isCoordinateFamily_of_isHitchinFrame rfl hD hex k
  obtain ⟨u, hu, huU⟩ := exists_hasHeatLaws_of_isCoordinateFamily hC hD hU
  refine ⟨u, hu, isProjectivelyFlat_of_coordCurvature hC hU huU fun y i j => ?_⟩
  obtain ⟨W, hy, Z, q, hF⟩ := hex y
  exact hF.exists_coordCurvature_eq_mul hP nonempty_bundleLift_isTwist_genusTwo hD hU hy i j

end FurtherTheory.Faithful
