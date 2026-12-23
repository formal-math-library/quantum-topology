/-
Chern–Weil forms of one-forms whose curvature vanishes on a hyperplane.
-/
import Canon.Lemmas.Gauge.ChernWeilPullback

/-!
# One-forms that are flat along a hyperplane

If the curvature of a one-form with values in a Lie algebra vanishes on the pairs of vectors of a
hyperplane of the tangent space, it is the product of a covector and a one-form, so its square
vanishes: the Chern–Weil form of degree four is zero there.

## Main results

* `LieGroup.curvatureForm_comp_mfderiv`: the curvature is natural;
* `LieGroup.chernWeilForm_eq_zero_of_hyperplane`: the vanishing.
-/

open Set
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace LieGroup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G]
  [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {X : Type*} [TopologicalSpace X] [ChartedSpace H' X]
  [IsManifold J ∞ X]

omit [FiniteDimensional ℝ E] in
/-- **The curvature is natural** in smooth maps. -/
theorem curvatureForm_comp_mfderiv {EZ : Type*} [NormedAddCommGroup EZ] [NormedSpace ℝ EZ]
    {HZ : Type*} [TopologicalSpace HZ] {K : ModelWithCorners ℝ EZ HZ} {Z : Type*}
    [TopologicalSpace Z] [ChartedSpace HZ Z] [IsManifold K ∞ Z] {f : Z → X}
    (hf : ContMDiff K J ∞ f) {Θ : ∀ x : X, TangentSpace J x →L[ℝ] GroupLieAlgebra I G}
    (hΘ : ∀ x, DifferentiableWithinAt ℝ (formInChart I J Θ x) (range J) (extChartAt J x x))
    (z : Z) (v w : TangentSpace K z) :
    curvatureForm I K (fun z => Θ (f z) ∘L mfderiv K J f z) z v w =
      curvatureForm I J Θ (f z) (mfderiv K J f z v) (mfderiv K J f z w) := by
  show @id (GroupLieAlgebra I G) (extDerivWithin (formInChart I K _ z) (range K)
    (extChartAt K z z) ![v, w]) + ⁅_, _⁆ = _
  rw [extDerivWithin_formInChart_comp_mfderiv hf hΘ z]
  refine congrArg₂ (· + ·) (congrArg (@id (GroupLieAlgebra I G)) ?_) rfl
  refine congrArg (extDerivWithin (formInChart I J Θ (f z)) (range J)
    (extChartAt J (f z) (f z))) (funext fun i => ?_)
  fin_cases i <;> rfl

/-- **Vanishing along a flat hyperplane.**  Where the curvature vanishes on the kernel of a
covector that does not vanish, the Chern–Weil form of degree four is zero. -/
theorem chernWeilForm_eq_zero_of_hyperplane [CompleteSpace E] (pol : invariantForms I G 2)
    {Θ : ∀ x : X, TangentSpace J x →L[ℝ] GroupLieAlgebra I G} {x : X}
    (ℓ : TangentSpace J x →L[ℝ] ℝ) {e : TangentSpace J x} (he : ℓ e = 1)
    (h : ∀ v w : TangentSpace J x, ℓ v = 0 → ℓ w = 0 → curvatureForm I J Θ x v w = 0) :
    invariantForms.chernWeilForm I J pol Θ x = 0 := by
  classical
  let Ω : MultilinearMap ℝ (fun _ : Fin 2 => TangentSpace J x) (GroupLieAlgebra I G) :=
    (show MultilinearMap ℝ (fun _ : Fin 2 => TangentSpace J x) (GroupLieAlgebra I G) from
      (extDerivWithin (formInChart I J Θ x) (range J) (extChartAt J x x)).1.1) +
    { toFun := fun w => ⁅Θ x (w 0), Θ x (w 1)⁆
      map_update_add' := fun w i a b => by
        fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, ne_eq, one_ne_zero,
          zero_ne_one, not_false_eq_true, Function.update_self, Function.update_of_ne, map_add,
          lie_add, add_lie]
      map_update_smul' := fun w i c a => by
        fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, ne_eq, one_ne_zero,
          zero_ne_one, not_false_eq_true, Function.update_self, Function.update_of_ne, map_smul,
          lie_smul, smul_lie] }
  have hΩ : ∀ u, Ω u = curvatureForm I J Θ x (u 0) (u 1) := fun u => by
    have hu : u = ![u 0, u 1] := funext fun i => by fin_cases i <;> rfl
    conv_lhs => rw [hu]
    rfl
  have hself : ∀ a, Ω ![a, a] = 0 := fun a => by
    show @id (GroupLieAlgebra I G) (extDerivWithin (formInChart I J Θ x) (range J)
      (extChartAt J x x) ![a, a]) + ⁅Θ x a, Θ x a⁆ = 0
    rw [lie_self, add_zero]
    exact (extDerivWithin (formInChart I J Θ x) (range J) (extChartAt J x x)).map_eq_zero_of_eq
      ![a, a]
      (i := 0) (j := 1) rfl (by decide)
  have u0 : ∀ {M : Type _} (p z r : M), Function.update ![p, r] 0 z = ![z, r] :=
    fun p z r => funext fun i => by fin_cases i <;> simp
  have u1 : ∀ {M : Type _} (p z r : M), Function.update ![r, p] 1 z = ![r, z] :=
    fun p z r => funext fun i => by fin_cases i <;> simp
  have l1 : ∀ p q r, Ω ![p + q, r] = Ω ![p, r] + Ω ![q, r] := fun p q r => by
    have h1 := Ω.map_update_add ![p, r] 0 p q
    rwa [u0, u0, u0] at h1
  have l2 : ∀ p q r, Ω ![r, p + q] = Ω ![r, p] + Ω ![r, q] := fun p q r => by
    have h1 := Ω.map_update_add ![r, p] 1 p q
    rwa [u1, u1, u1] at h1
  have s1 : ∀ (c : ℝ) q r, Ω ![c • q, r] = c • Ω ![q, r] := fun c q r => by
    have h1 := Ω.map_update_smul ![q, r] 0 c q
    rwa [u0, u0] at h1
  have s2 : ∀ (c : ℝ) q r, Ω ![r, c • q] = c • Ω ![r, q] := fun c q r => by
    have h1 := Ω.map_update_smul ![r, q] 1 c q
    rwa [u1, u1] at h1
  have hskew : ∀ a b, Ω ![a, b] = -Ω ![b, a] := fun a b => by
    have hab := hself (a + b)
    rw [l1, l2, l2, hself, hself, zero_add, add_zero] at hab
    exact eq_neg_of_add_eq_zero_left hab
  -- the curvature is the product of the covector and `θ`
  let θ : TangentSpace J x →ₗ[ℝ] GroupLieAlgebra I G :=
    { toFun := fun a => Ω ![e, a]
      map_add' := fun p q => l2 p q e
      map_smul' := fun c p => s2 c p e }
  have hF : ∀ a b, Ω ![a, b] = ℓ a • θ b - ℓ b • θ a := fun a b => by
    have hk : ∀ a : TangentSpace J x, ℓ (a - ℓ a • e) = 0 := fun a => by
      simp [map_sub, map_smul, he]
    have h0 : Ω ![a - ℓ a • e, b - ℓ b • e] = 0 := (hΩ _).trans (h _ _ (hk a) (hk b))
    rw [sub_eq_add_neg a, sub_eq_add_neg b, ← neg_smul, ← neg_smul, l1, l2, l2, s1, s1, s2, s2,
      hself, hskew a e] at h0
    rw [← sub_eq_zero]
    show Ω ![a, b] - (ℓ a • Ω ![e, b] - ℓ b • Ω ![e, a]) = 0
    rw [← h0]
    module
  -- the products of two such two-forms
  have w0 : ∀ p z r : GroupLieAlgebra I G, Function.update ![p, r] 0 z = ![z, r] :=
    fun p z r => funext fun i => by fin_cases i <;> simp
  have w1 : ∀ p z r : GroupLieAlgebra I G, Function.update ![r, p] 1 z = ![r, z] :=
    fun p z r => funext fun i => by fin_cases i <;> simp
  let P : GroupLieAlgebra I G →ₗ[ℝ] GroupLieAlgebra I G →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (fun a b => pol.1 ![a, b])
      (fun a a' b => by
        have h1 := pol.1.map_update_add ![a, b] 0 a a'
        rwa [w0, w0, w0] at h1)
      (fun c a b => by
        have h1 := pol.1.map_update_smul ![a, b] 0 c a
        rwa [w0, w0] at h1)
      (fun a b b' => by
        have h1 := pol.1.map_update_add ![a, b] 1 b b'
        rwa [w1, w1, w1] at h1)
      (fun c a b => by
        have h1 := pol.1.map_update_smul ![a, b] 1 c b
        rwa [w1, w1] at h1)
  have key : ∀ v : Fin (2 * 2) → TangentSpace J x, (chernWeilProduct I J pol Θ x).1 v =
      ℓ (v 0) * ℓ (v 2) * P (θ (v 1)) (θ (v 3)) - ℓ (v 0) * ℓ (v 3) * P (θ (v 1)) (θ (v 2)) -
        ℓ (v 1) * ℓ (v 2) * P (θ (v 0)) (θ (v 3)) +
        ℓ (v 1) * ℓ (v 3) * P (θ (v 0)) (θ (v 2)) := fun v => by
    have e2 : (chernWeilProduct I J pol Θ x).1 v = P (Ω ![v 0, v 1]) (Ω ![v 2, v 3]) := by
      refine congrArg pol.1 (funext fun i => ?_)
      fin_cases i <;> exact congrArg Ω (funext fun k => by fin_cases k <;> rfl)
    rw [e2, hF, hF]
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
    ring
  ext v
  show (2 ^ 2 : ℝ)⁻¹ • MultilinearMap.alternatization (chernWeilProduct I J pol Θ x).1 v = 0
  rw [MultilinearMap.alternatization_apply]
  have term : ∀ a b c d : Fin (2 * 2), a ≠ b → c ≠ a → c ≠ b → d ≠ a → d ≠ b →
      ∑ σ : Equiv.Perm (Fin (2 * 2)), Equiv.Perm.sign σ •
        (ℓ (v (σ a)) * ℓ (v (σ b)) * P (θ (v (σ c))) (θ (v (σ d)))) = 0 := by
    intro a b c d hab hca hcb hda hdb
    refine Finset.sum_involution (fun σ _ => σ * Equiv.swap a b) (fun σ _ => ?_) (fun σ _ _ => ?_)
      (fun _ _ => Finset.mem_univ _) fun σ _ => ?_
    · rw [map_mul, Equiv.Perm.sign_swap hab]
      simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne hca hcb, Equiv.swap_apply_of_ne_of_ne hda hdb, mul_neg,
        mul_one, Units.neg_smul]
      rw [mul_comm (ℓ (v (σ b))), add_neg_cancel]
    · exact fun e => Equiv.swap_eq_one_iff.not.2 hab (mul_eq_left.1 e)
    · rw [mul_assoc, Equiv.swap_mul_self, mul_one]
  refine smul_eq_zero_of_right _ ?_
  refine Eq.trans (Finset.sum_congr rfl fun σ _ => congrArg (Equiv.Perm.sign σ • ·)
    (key fun i => v (σ i))) ?_
  simp only [smul_sub, smul_add, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [term 0 2 1 3 (by decide) (by decide) (by decide) (by decide) (by decide),
    term 0 3 1 2 (by decide) (by decide) (by decide) (by decide) (by decide),
    term 1 2 0 3 (by decide) (by decide) (by decide) (by decide) (by decide),
    term 1 3 0 2 (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp

end LieGroup
