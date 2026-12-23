/-
Hitchin's tensor in homogeneous coordinates of the moduli space.
-/
import Canon.Lemmas.FurtherTheory.Faithful.FlatSections.Generators
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.KoszulMap
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.TwistFrame
import Canon.Lemmas.FurtherTheory.Faithful.Tensor.RatioPairing

/-!
# Hitchin's tensor in homogeneous coordinates

Where the moduli space has homogeneous coordinates, the values of the tensor of a variation of the
complex structure on the ratios of the coordinates are polynomials of degree four.  They come from
a symmetric tensor whose components are quadratic polynomials.

## Main results

* `FurtherTheory.Faithful.IsMovingFrame.exists_isHitchinFrame`
-/

open Complex FlatConnection Filter QuantumRep.SUn Topology
open scoped Manifold ContDiff Matrix MatrixGroups

noncomputable section

namespace FurtherTheory.Faithful

/-- The value of a tensor at a covector from its values on the covectors of Plücker. -/
theorem sum_mul_koszul {m : ℕ} {z β : Fin m → ℂ} (h : β ⬝ᵥ z = 0) (T : Fin m → Fin m → ℂ)
    (a : Fin m) : ∑ b, ∑ c, β b * β c * (z a * z a * T b c - z a * z c * T b a -
      z b * z a * T a c + z b * z c * T a a) = z a ^ 2 * ∑ b, ∑ c, T b c * β b * β c := by
  have h1 : ∀ x : ℂ, ∑ c, β c * z c * x = 0 := fun x => by
    rw [← Finset.sum_mul]
    exact mul_eq_zero_of_left h x
  have h2 : ∀ b, ∑ c, β b * β c * (z a * z a * T b c - z a * z c * T b a -
      z b * z a * T a c + z b * z c * T a a) =
      z a ^ 2 * ∑ c, T b c * β b * β c - β b * z b * ∑ c, β c * z a * T a c := fun b => by
    rw [Finset.mul_sum, Finset.mul_sum, ← sub_eq_zero, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib, ← h1 (β b * z b * T a a - β b * z a * T b a)]
    exact Finset.sum_congr rfl fun c _ => by ring
  rw [Finset.sum_congr rfl fun b _ => h2 b, Finset.sum_sub_distrib, h1, sub_zero, ← Finset.mul_sum]

variable {g n N m : ℕ} {d : ZMod n} {Q : QuantumModuli g n d} {C : TeichmullerCoordinates g N}

variable {W : Set (EuclideanSpace ℝ (Fin N))} {Z : EuclideanSpace ℝ (Fin N) → Q.Total → Fin m → ℂ}

namespace IsMovingFrame

variable (hF : IsMovingFrame Q C W Z)

include hF

/-- A homogeneous polynomial that vanishes at the coordinates of all points is zero. -/
theorem eq_zero_of_eval {y : EuclideanSpace ℝ (Fin N)} (hy : y ∈ W)
    (hm : moduliDim g n + 2 = 2 * m) [Nonempty (IrrTotal Q)] {k : ℕ} {P : MvPolynomial (Fin m) ℂ}
    (hP : P.IsHomogeneous k) (h : ∀ p : IrrTotal Q, MvPolynomial.eval (Z y p.1) P = 0) : P = 0 := by
  by_contra h0
  have h1 := hF.eventually_frame (A := fun z => MvPolynomial.eval z P = 0)
    (p := Classical.arbitrary (IrrTotal Q)) hy hm (Eventually.of_forall fun p a _ => by
      rw [eval_smul_of_isHomogeneous hP, h, mul_zero])
  obtain ⟨z, hz, hz'⟩ := mem_closure_iff_nhds.1 (dense_eval_ne_zero h0 _) _ h1
  exact hz' hz

/-- Homogeneous polynomials with smooth values at the coordinates of all points have smooth
coefficients. -/
theorem contDiffOn_coeff (hm : moduliDim g n + 2 = 2 * m) [Nonempty (IrrTotal Q)] {T : Type*}
    [NormedAddCommGroup T] [NormedSpace ℝ T] {S : Set T} (hS : IsOpen S)
    {c : T → EuclideanSpace ℝ (Fin N)} (hc : ContDiffOn ℝ ∞ c S) (hcW : Set.MapsTo c S W) {k : ℕ}
    {P : T → MvPolynomial (Fin m) ℂ} (hP : ∀ t ∈ S, (P t).IsHomogeneous k)
    (hs : ∀ p : IrrTotal Q, ContDiffOn ℝ ∞ (fun t => MvPolynomial.eval (Z (c t) p.1) (P t)) S)
    (e : Fin m →₀ ℕ) : ContDiffOn ℝ ∞ (fun t => (P t).coeff e) S := by
  let D : Finset (Fin m →₀ ℕ) := Finset.univ.finsuppAntidiag k
  have hD : ∀ e : Fin m →₀ ℕ, e ∈ D ↔ e.degree = k := fun e => by
    simp [D, Finset.mem_finsuppAntidiag, Finsupp.degree_eq_sum]
  have hPD : ∀ t ∈ S, ∀ e ∉ D, (P t).coeff e = 0 := fun t ht e he =>
    (hP t ht).coeff_eq_zero fun h => he ((hD e).2 h)
  by_cases he : e ∈ D
  swap
  · exact contDiffOn_const.congr fun t ht => hPD t ht e he
  let ε : Fin D.card ≃ D := D.equivFin.symm
  let V : T → Fin D.card → IrrTotal Q → ℂ := fun t i p =>
    MvPolynomial.eval (Z (c t) p.1) (MvPolynomial.monomial (ε i).1 1)
  intro t₀ ht₀
  have hli : LinearIndependent ℂ (V t₀) := by
    refine Fintype.linearIndependent_iff.2 fun a ha i => ?_
    have h0 : ∑ i, a i • MvPolynomial.monomial (ε i).1 (1 : ℂ) = 0 := by
      refine hF.eq_zero_of_eval (hcW ht₀) hm (k := k) (.sum _ _ _ fun i _ =>
        Submodule.smul_mem (MvPolynomial.homogeneousSubmodule _ ℂ k) _
          (MvPolynomial.isHomogeneous_monomial _ ((hD _).1 (ε i).2))) fun p => ?_
      simpa [V, MvPolynomial.smul_eval] using congrFun ha p
    have h1 := congrArg (MvPolynomial.coeff (ε i).1) h0
    simpa [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, Subtype.coe_inj] using h1
  obtain ⟨x, hx⟩ := exists_isUnit_values hli
  let A : T → Matrix (Fin D.card) (Fin D.card) ℂ := fun t => Matrix.of fun i j => V t i (x j)
  have hA : ∀ i j, ContDiffOn ℝ ∞ (fun t => A t i j) S := fun i j => by
    simp only [A, V, Matrix.of_apply, MvPolynomial.eval_monomial, one_mul, Finsupp.prod]
    exact contDiffOn_prod fun a _ => ((hF.contDiffOn_frame _ a).comp hc hcW).pow _
  have hW := (isOpen_det_ne_zero hS hA).mem_nhds
    ⟨ht₀, ((Matrix.isUnit_iff_isUnit_det _).1 hx).ne_zero⟩
  refine ContDiffAt.contDiffWithinAt (ContDiffOn.contDiffAt ?_ hW)
  refine (RowProjection.contDiffOn_mul (B := fun t => Matrix.of fun (_ : Unit) j =>
    MvPolynomial.eval (Z (c t) (x j).1) (P t)) (C := fun t => (A t)⁻¹)
      (fun _ j => (hs (x j)).mono Set.inter_subset_left)
      (RowProjection.contDiffOn_inv (fun i j => (hA i j).mono Set.inter_subset_left)
        fun t ht => ht.2) () (ε.symm ⟨e, he⟩)).congr fun t ht => ?_
  have h1 : (Matrix.of fun (_ : Unit) j => MvPolynomial.eval (Z (c t) (x j).1) (P t)) =
      (Matrix.of fun (_ : Unit) i => (P t).coeff (ε i).1) * A t := by
    ext _ j
    have h2 : (P t).support ⊆ D := fun e he => by
      by_contra h
      exact MvPolynomial.mem_support_iff.1 he (hPD t ht.1 e h)
    rw [Matrix.of_apply, Matrix.mul_apply, MvPolynomial.eval_eq,
      Finset.sum_subset h2 fun e _ he => by rw [MvPolynomial.notMem_support_iff.1 he, zero_mul],
      ← Finset.sum_coe_sort, ← ε.sum_comp]
    simp [A, V, MvPolynomial.eval_monomial, Finsupp.prod]
  rw [h1, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 ht.2), Matrix.mul_one,
    Matrix.of_apply, Equiv.apply_symm_apply]

/-- The values of the tensor on the coordinates are smooth in the parameter. -/
theorem contDiffOn_ratioPairing (i : Fin N) (a b c e : Fin m) (p : IrrTotal Q) :
    ContDiffOn ℝ ∞ (fun y => ratioPairing Q C y i (fun q => Z y q.1 a) (fun q => Z y q.1 b)
      (fun q => Z y q.1 c) (fun q => Z y q.1 e) p) W := fun y hy => by
  have h1 : ∀ a, ContDiffAt ℝ ∞ (fun y => sectionForm (fun q : IrrTotal Q => Z y q.1 a) p) y :=
    fun a => (contDiffAt_dComplex_param (F := fun x : EuclideanSpace ℝ (Fin N) × IrrTotal Q =>
      Z x.1 x.2.1 a) (contMDiffAt_pi_space.1 (hF.contMDiffAt_frame hy p) a) (by
        filter_upwards [hF.isOpen.mem_nhds hy] with y hy
        exact (hF.mem_verlindeFibre y hy a).1.1.mdifferentiable (by simp) p)).clm_comp
          contDiffAt_const
  have h2 : ∀ a, ContDiffAt ℝ ∞ (fun y => Z y p.1 a) y := fun a =>
    (hF.contDiffOn_frame p a).contDiffAt (hF.isOpen.mem_nhds hy)
  have h3 : ∀ a b, ContDiffAt ℝ ∞ (fun y => ratioForm (fun q : IrrTotal Q => Z y q.1 a)
      (fun q => Z y q.1 b) p) y := fun a b => ((h2 a).smul (h1 b)).sub ((h2 b).smul (h1 a))
  exact (contDiffAt_variationPairing (h3 a b) (h3 c e) i _).contDiffWithinAt

/-- **Hitchin's tensor in homogeneous coordinates.** -/
theorem exists_isHitchinFrame (hm : moduliDim g n + 2 = 2 * m) [Nonempty (IrrTotal Q)]
    (hA : ∀ (χ : Fin g × Fin 2 → ZMod n) (Ψ : Q.BundleLift (QuantumModuli.IsTwist χ)),
      ∃ A : Matrix (Fin m) (Fin m) ℂ, ∀ y ∈ W, ∀ p, Z y (Ψ.toHomeomorph p) = A *ᵥ Z y p)
    (hc : ∀ y ∈ W, ∀ i a b c e, HasContinuousExtension (fun p : IrrTotal Q => p.1)
      (ratioPairing Q C y i (fun q => Z y q.1 a) (fun q => Z y q.1 b) (fun q => Z y q.1 c)
        fun q => Z y q.1 e)) :
    ∃ q, IsHitchinFrame Q C W Z q := by
  have hs : ∀ y ∈ W, ∀ a, (fun q : IrrTotal Q => Z y q.1 a) ∈
    Q.verlindeFibre 1 (C.lift y) (C.isTeichmullerPoint_lift y) := hF.mem_verlindeFibre
  have hP : ∀ y ∈ W, ∀ i a b c e, ∃ P : MvPolynomial (Fin m) ℂ, P.IsHomogeneous 4 ∧
      ∀ p : IrrTotal Q, ratioPairing Q C y i (fun q => Z y q.1 a) (fun q => Z y q.1 b)
        (fun q => Z y q.1 c) (fun q => Z y q.1 e) p = MvPolynomial.eval (Z y p.1) P :=
    fun y hy i a b c e => by
      obtain ⟨h1, h2⟩ := ratioPairing_mem_smoothSections (i := i) (hs y hy a) (hs y hy b)
        (hs y hy c) (hs y hy e) fun p => by
          obtain ⟨j, hj⟩ := Function.ne_iff.1 (hF.ne_zero y hy p.1)
          exact ⟨_, hs y hy j, hj⟩
      exact hF.exists_isHomogeneous y hy 4 _ ⟨h1, h2, hc y hy i a b c e⟩
  choose! P hP hPv using hP
  have h1 : ∀ y ∈ W, ∀ i a b c e, P y i b a c e = -P y i a b c e := fun y hy i a b c e => by
    refine eq_neg_of_add_eq_zero_left (hF.eq_zero_of_eval hy hm
      ((hP y hy i b a c e).add (hP y hy i a b c e)) fun p => ?_)
    rw [map_add, ← hPv y hy, ← hPv y hy, ratioPairing_swap, neg_add_cancel]
  have h2 : ∀ y ∈ W, ∀ i a b c e, P y i c e a b = P y i a b c e := fun y hy i a b c e => by
    refine sub_eq_zero.1 (hF.eq_zero_of_eval hy hm
      ((hP y hy i c e a b).sub (hP y hy i a b c e)) fun p => ?_)
    rw [map_sub, ← hPv y hy, ← hPv y hy, ratioPairing_comm (hs y hy a) (hs y hy b) (hs y hy c)
      (hs y hy e), sub_self]
  have h3 : ∀ y ∈ W, ∀ i r a b c e, MvPolynomial.X r * P y i a b c e +
      MvPolynomial.X a * P y i b r c e + MvPolynomial.X b * P y i r a c e = 0 :=
    fun y hy i r a b c e => by
      refine hF.eq_zero_of_eval (k := 1 + 4) hy hm
        ((((MvPolynomial.isHomogeneous_X ℂ r).mul (hP y hy i a b c e)).add
          ((MvPolynomial.isHomogeneous_X ℂ a).mul (hP y hy i b r c e))).add
            ((MvPolynomial.isHomogeneous_X ℂ b).mul (hP y hy i r a c e))) fun p => ?_
      simp only [map_add, map_mul, MvPolynomial.eval_X, ← hPv y hy]
      exact ratioPairing_koszul (fun q => Z y q.1 r) _ _ _ _ p
  refine ⟨fun y i => koszulTensor (P y i), { hF with
    isHomogeneous_tensor := fun y hy i => isHomogeneous_koszulTensor (hP y hy i)
    contDiffOn_coeff := fun i a b e => ?_
    tensor_symm := fun y hy i => koszulTensor_symm (h2 y hy i)
    divergence_tensor := fun y hy i b => ?_
    sum_tensor := fun y hy i p X β hβ => ?_
    exists_twistMatrix := fun χ Ψ => ?_ }⟩
  · simp only [koszulTensor, MvPolynomial.coeff_smul, MvPolynomial.coeff_sum,
      MvPolynomial.coeff_pderiv]
    refine ContDiffOn.const_smul _ (ContDiffOn.sum fun k _ => ContDiffOn.sum fun j _ => ?_)
    refine ((hF.contDiffOn_coeff hm hF.isOpen contDiffOn_id (Set.mapsTo_id W)
      (fun y hy => hP y hy i j a k b) (fun p => ?_) _).mul contDiffOn_const).mul contDiffOn_const
    exact (hF.contDiffOn_ratioPairing i j a k b p).congr fun y hy => (hPv y hy i j a k b p).symm
  · simp only [koszulTensor_symm (h2 y hy i) _ b]
    exact divergence_koszulTensor (fun a b c e => by
      rw [← h2 y hy, h1 y hy, h2 y hy]) b
  · obtain ⟨a, ha⟩ := Function.ne_iff.1 (hF.ne_zero y hy p.1)
    have e1 := ratioPairing_self (i := i) (hs y hy) (p := p) (β := β) hβ.apply_self a
    have e2 : ∀ v, (∑ b, β b • sectionForm (fun q : IrrTotal Q => Z y q.1 b) p) v =
        (Q.curvatureForm (Q.projIrr p) X v - I * Q.curvatureForm (Q.projIrr p) X
          (Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y) (Q.projIrr p) v)) / 2 :=
      fun v => by
        obtain ⟨D, hD, hDp⟩ := exists_dprojL Q p
        obtain ⟨w, rfl⟩ := hD v
        have e3 := hβ.apply_mfderiv w
        rw [hDp] at e3
        rw [← e3, sum_apply, dotProduct]
        simp only [smul_apply, smul_eq_mul, ← hDp, sectionForm_dproj ((hs y hy _).2.1 p),
          hF.mfderiv_frame_apply hy, QuantumModuli.cov, covDeriv, mul_add, Finset.sum_add_distrib]
        rw [add_eq_left]
        refine Eq.trans ?_ (mul_eq_zero_of_right (((1 : ℕ+) : ℕ) * Q.θ p w * I : ℂ) hβ.apply_self)
        rw [dotProduct, Finset.mul_sum]
        exact Finset.sum_congr rfl fun b _ => by push_cast; ring
    rw [variationPairing_self e2] at e1
    refine mul_left_cancel₀ (pow_ne_zero 2 ha) (Eq.trans ?_ e1)
    have e3 : ∀ b c, ratioPairing Q C y i (fun q => Z y q.1 a) (fun q => Z y q.1 b)
        (fun q => Z y q.1 a) (fun q => Z y q.1 c) p =
        Z y p.1 a * Z y p.1 a * MvPolynomial.eval (Z y p.1) (koszulTensor (P y i) b c) -
          Z y p.1 a * Z y p.1 c * MvPolynomial.eval (Z y p.1) (koszulTensor (P y i) b a) -
          Z y p.1 b * Z y p.1 a * MvPolynomial.eval (Z y p.1) (koszulTensor (P y i) a c) +
          Z y p.1 b * Z y p.1 c * MvPolynomial.eval (Z y p.1) (koszulTensor (P y i) a a) :=
      fun b c => by
        rw [hPv y hy, eq_koszulTensor (hP y hy i) (h1 y hy i) (h2 y hy i) (h3 y hy i)]
        simp
    simp only [e3]
    exact (sum_mul_koszul hβ.apply_self _ a).symm
  · obtain ⟨A, hAZ⟩ := hA χ Ψ
    refine ⟨A, hAZ, fun y hy i a b z => eval_koszulTensor_mulVec
      (hF.isUnit_twistMatrix hy hm Ψ (hAZ y hy)) (fun a b c e z => ?_) a b z⟩
    have e1 : ∀ p : IrrTotal Q, Z y (Ψ.restrict p).1 = A *ᵥ Z y p.1 := fun p => by
      rw [Ψ.restrict_apply, hAZ y hy]
    have e2 : linearSubst A (P y i a b c e) = ∑ a', ∑ b', ∑ c', ∑ e',
        (A a a' * A b b' * A c c' * A e e') • P y i a' b' c' e' := by
      refine sub_eq_zero.1 (hF.eq_zero_of_eval (k := 4) hy hm (.sub ?_ ?_) fun p => ?_)
      · rw [← one_mul 4]
        exact (hP y hy i a b c e).aeval _ fun j => .sum _ _ _ fun k _ =>
          Submodule.smul_mem (MvPolynomial.homogeneousSubmodule _ ℂ 1) _
            (MvPolynomial.isHomogeneous_X ℂ k)
      · exact .sum _ _ _ fun a' _ => .sum _ _ _ fun b' _ => .sum _ _ _ fun c' _ =>
          .sum _ _ _ fun e' _ => Submodule.smul_mem (MvPolynomial.homogeneousSubmodule _ ℂ 4) _
            (hP y hy i a' b' c' e')
      · have e3 : ∀ a, (fun q : IrrTotal Q => Z y q.1 a) ∘ Ψ.restrict =
            fun q => ∑ j, A a j * Z y q.1 j := fun a => funext fun q => congrFun (e1 q) a
        rw [map_sub, eval_linearSubst, ← e1, ← hPv y hy, ratioPairing_twist Ψ (hs y hy a)
          (hs y hy b) (hs y hy c) (hs y hy e), e3, e3, e3, e3, ratioPairing_sum (hs y hy)]
        simp [hPv y hy, MvPolynomial.smul_eval]
    rw [← eval_linearSubst, e2]
    simp [MvPolynomial.smul_eval]

end IsMovingFrame

end FurtherTheory.Faithful

end
