/-
The linearised Seiberg-Witten equations.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framed.Deformation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.ProdSymbol
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Engine.Equation
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Engine.Pairing

/-!
# The linearised Seiberg-Witten equations

The derivative of the Seiberg-Witten equations at a pair, together with the gauge fixing which is
the transpose of the action of the gauge group, is an operator of Dirac type between metric bundles
with a parallel symbol.  Its part of order zero and the quadratic part of the equations come from
one parallel pairing.

## Main definitions

* `FurtherProofs.MonopoleKnot.pairSymbol`: the symbol of the operator.
* `FurtherProofs.MonopoleKnot.pairProduct`: the pairing.
* `FurtherProofs.MonopoleKnot.SpincBundle.linearisation`: the operator.
* `FurtherProofs.MonopoleKnot.SpincBundle.fixing`: the gauge fixing.

## Main results

* `FurtherProofs.MonopoleKnot.isDiracSymbol_pairSymbol`,
  `FurtherProofs.MonopoleKnot.SpincBundle.isParallelSymbol_pairSymbol`: the symbol is parallel and
  of Dirac type.
* `FurtherProofs.MonopoleKnot.SpincBundle.isParallelPairing_pairProduct`: the pairing is parallel.
* `FurtherProofs.MonopoleKnot.SpincBundle.equation_add`: the equation for a sum of two pairs.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold WithLp

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

/-- The symbol of the Dirac operator. -/
def cliffordSymbol (k : Fin 4) : ℍ[ℝ] →L[ℝ] ℍ[ℝ] :=
  (clifford (EuclideanSpace.single k 1)).toContinuousLinearMap

theorem cliffordSymbol_apply (k : Fin 4) (p : ℍ[ℝ]) :
    cliffordSymbol k p = clifford (EuclideanSpace.single k 1) p := rfl

theorem clifford_eq_sum (v : PiLp 2 fun _ : Fin 4 => ℝ) (p : ℍ[ℝ]) :
    clifford v p = ∑ k, v k • cliffordSymbol k p := by
  have h : v = ∑ k, v k • EuclideanSpace.single k (1 : ℝ) := by
    ext i
    simp [Pi.single_apply]
  conv_lhs => rw [h, map_sum, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun k _ => by rw [map_smul, LinearMap.smul_apply, cliffordSymbol_apply]

/-- **The Clifford relations.** -/
theorem inner_clifford_add_inner (v w : PiLp 2 fun _ : Fin 4 => ℝ) (p q : ℍ[ℝ]) :
    ⟪clifford v p, clifford w q⟫ + ⟪clifford w p, clifford v q⟫ = 2 * ⟪v, w⟫ * ⟪p, q⟫ := by
  have h (v : PiLp 2 fun _ : Fin 4 => ℝ) : (toQuaternion v).re = v 0 ∧
    (toQuaternion v).imI = v 1 ∧ (toQuaternion v).imJ = v 2 ∧ (toQuaternion v).imK = v 3 :=
    ⟨rfl, rfl, rfl, rfl⟩
  simp only [clifford_apply, Quaternion.inner_def, PiLp.inner_apply, star_mul, star_star,
    Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
    Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star, h,
    Fin.sum_univ_four, RCLike.inner_apply, conj_trivial]
  ring

theorem isDiracSymbol_cliffordSymbol : PropertyP.IsDiracSymbol cliffordSymbol := by
  have h (i j : Fin 4) (p q : ℍ[ℝ]) : ⟪cliffordSymbol i p, cliffordSymbol j q⟫ +
      ⟪cliffordSymbol j p, cliffordSymbol i q⟫ = if i = j then 2 * ⟪p, q⟫ else 0 := by
    have h1 : ⟪EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single j (1 : ℝ)⟫ =
        if i = j then 1 else 0 := by
      rw [EuclideanSpace.inner_single_left]
      simp
    refine (inner_clifford_add_inner _ _ p q).trans ?_
    rw [h1]
    split_ifs <;> simp
  refine ⟨h, fun k => LinearMap.surjective_of_injective (f := (cliffordSymbol k).toLinearMap)
    ((injective_iff_map_eq_zero _).2 fun p hp => ?_)⟩
  have h1 := h k k p p
  have h2 : cliffordSymbol k p = 0 := hp
  rw [h2, inner_zero_left, if_pos rfl] at h1
  exact (inner_self_eq_zero (𝕜 := ℝ)).1 (by linarith)

/-- The symbol of the linearised Seiberg-Witten equations with gauge fixing. -/
def pairSymbol : Fin 4 → PairSpace →L[ℝ] PairSpace := prodSymbol (valueSymbol ℝ) cliffordSymbol

/-- **The symbol is of Dirac type.** -/
theorem isDiracSymbol_pairSymbol : PropertyP.IsDiracSymbol pairSymbol :=
  isDiracSymbol_prodSymbol isDiracSymbol_valueSymbol isDiracSymbol_cliffordSymbol

/-- The bilinear part of the Seiberg-Witten equations with gauge fixing. -/
def pairProduct : PairSpace →ₗ[ℝ] PairSpace →ₗ[ℝ] PairSpace :=
  LinearMap.mk₂ ℝ (fun u v => toLp 2 (spinorPairing u.snd v.snd,
      clifford u.fst (phase Complex.I v.snd) + clifford v.fst (phase Complex.I u.snd)))
    (fun u u' v => ofLp_injective 2 (Prod.ext (LinearMap.map_add₂ _ _ _ _) (by
      simp only [add_fst, add_snd, map_add, LinearMap.add_apply]
      exact add_add_add_comm _ _ _ _)))
    (fun c u v => ofLp_injective 2 (Prod.ext (LinearMap.map_smul₂ _ _ _ _) (by
      simp only [smul_fst, smul_snd, map_smul, LinearMap.smul_apply]
      exact (smul_add _ _ _).symm)))
    (fun u v v' => ofLp_injective 2 (Prod.ext (map_add _ _ _) (by
      simp only [add_fst, add_snd, map_add, LinearMap.add_apply]
      exact add_add_add_comm _ _ _ _)))
    fun c u v => ofLp_injective 2 (Prod.ext (map_smul _ _ _) (by
      simp only [smul_fst, smul_snd, map_smul, LinearMap.smul_apply]
      exact (smul_add _ _ _).symm))

theorem pairProduct_apply (u v : PairSpace) : pairProduct u v =
    toLp 2 (spinorPairing u.snd v.snd,
      clifford u.fst (phase Complex.I v.snd) + clifford v.fst (phase Complex.I u.snd)) := rfl

/-- The parallel symbol on the values of a covariant derivative. -/
theorem sum_valueSymbol (D : Fin 4 → PiLp 2 fun _ : Fin 4 => ℝ) :
    ∑ k, valueSymbol ℝ k (D k) = toLp 2 (Fin.cons (∑ k, D k k) fun i =>
      PropertyP.selfDual (fun j k => D j k - D k j) i) := by
  ext i
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  refine Fin.cases ?_ (fun i => ?_) i
  · simp [Fin.sum_univ_four, valueSymbol_apply, symbolMatrix]
  · simp only [Fin.cons_succ, PropertyP.selfDual]
    fin_cases i <;> simp [Fin.sum_univ_four, valueSymbol_apply, symbolMatrix] <;> ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {T : MetricFrame I M 4}

/-- **The symbol of the Dirac operator is parallel.** -/
theorem SpincBundle.isParallelSymbol_cliffordSymbol [CompleteSpace E] (S : SpincBundle T) :
    IsParallelSymbol S.plus S.minus cliffordSymbol where
  turn {k x} hk i p := by
    rw [cliffordSymbol_apply, S.isParallelPairing_clifford.turn hk, clifford_eq_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [MetricBundle.forms_turn_apply]
  form {k x} hk i j p := by
    rw [cliffordSymbol_apply, S.isParallelPairing_clifford.form hk, clifford_eq_sum, add_comm,
      sub_eq_add_neg, ← Finset.sum_neg_distrib]
    refine congrArg _ (Finset.sum_congr rfl fun m _ => ?_)
    simp [MetricBundle.forms_form_apply]

namespace SpincBundle

variable [CompleteSpace E] (S : SpincBundle T)

/-- The bundle of the pairs of a one-form and a positive spinor. -/
abbrev pairs : MetricBundle T PairSpace := (MetricBundle.trivial T ℝ).forms.prod S.plus

/-- The bundle of the values of the linearised equations: a function, a self-dual form and a
negative spinor. -/
abbrev targets : MetricBundle T PairSpace := (MetricBundle.trivial T ℝ).values.prod S.minus

/-- **The symbol is parallel.** -/
theorem isParallelSymbol_pairSymbol [FiniteDimensional ℝ E] :
    IsParallelSymbol S.pairs S.targets pairSymbol :=
  (MetricBundle.trivial T ℝ).isParallelSymbol_valueSymbol.prod S.isParallelSymbol_cliffordSymbol

/-- **The pairing is parallel.** -/
theorem isParallelPairing_pairProduct :
    IsParallelPairing S.pairs S.pairs S.targets pairProduct where
  turn {k x} hk u v := by
    have h (a : PiLp 2 fun _ : Fin 4 => ℝ) (p : ℍ[ℝ]) :
        S.minus.turn k x (clifford a (phase Complex.I p)) =
          clifford ((MetricBundle.trivial T ℝ).forms.turn k x a)
            (phase Complex.I (S.plus.turn k x p)) := by
      rw [S.isParallelPairing_clifford.turn hk, S.isParallel_plus.turn hk]
    refine ofLp_injective 2 (Prod.ext (S.isParallelPairing_spinorPairing.turn hk u.snd v.snd) ?_)
    exact ((S.minus.turn k x).map_add _ _).trans (congrArg₂ _ (h u.fst v.snd) (h v.fst u.snd))
  form {k x} hk i u v := by
    have h (a : PiLp 2 fun _ : Fin 4 => ℝ) (p : ℍ[ℝ]) :
        S.minus.form k i x (clifford a (phase Complex.I p)) =
          clifford ((MetricBundle.trivial T ℝ).forms.form k i x a) (phase Complex.I p) +
            clifford a (phase Complex.I (S.plus.form k i x p)) := by
      rw [S.isParallelPairing_clifford.form hk, S.isParallel_plus.form hk]
    refine ofLp_injective 2 (Prod.ext (S.isParallelPairing_spinorPairing.form hk i u.snd v.snd) ?_)
    refine ((S.minus.form k i x).map_add _ _).trans
      ((congrArg₂ _ (h u.fst v.snd) (h v.fst u.snd)).trans ?_)
    have h1 (a b c d : ℍ[ℝ]) : a + b + (c + d) = a + d + (b + c) := by abel
    exact h1 _ _ _ _

/-- The linearised Seiberg-Witten equations with gauge fixing at the pair `u`. -/
def linearisation (u v : M → PairSpace) (x : M) : PairSpace :=
  ∑ k, pairSymbol k (S.pairs.deriv k v x) + pairProduct (u x) (v x)

/-- The gauge fixing at the pair `u`: the transpose of the action of the gauge group. -/
def fixing (T : MetricFrame I M 4) (u v : M → PairSpace) (x : M) : PairSpace :=
  toLp 2 (toLp 2 (Fin.cons ((MetricBundle.trivial T ℝ).divergence (fun y => (v y).fst) x +
    ⟪phase Complex.I (u x).snd, (v x).snd⟫) 0), 0)

variable {S} {u v : M → PairSpace} {x : M}

private theorem spinorSquare_add (p q : ℍ[ℝ]) (i : Fin 3) : spinorSquare (p + q) i =
    spinorSquare p i + spinorPairing p q i.succ + (1 / 2 : ℝ) * spinorPairing q q i.succ := by
  have h1 (q : ℍ[ℝ]) : Quaternion.linearIsometryEquivTuple q =
      toLp 2 ![q.re, q.imI, q.imJ, q.imK] := rfl
  rw [spinorPairing_apply, spinorPairing_apply, phase_apply, phase_apply, h1, h1]
  fin_cases i <;> simp [spinorSquare] <;> ring

/-- The Dirac operator for a sum of two pairs. -/
private theorem dirac_add {a b : M → PiLp 2 fun _ : Fin 4 => ℝ} {φ χ : M → ℍ[ℝ]}
    (hφ : S.plus.IsDiffAt φ x) (hχ : S.plus.IsDiffAt χ x) :
    S.dirac (fun y => a y + b y) (fun y => φ y + χ y) x = S.dirac a φ x +
      (∑ k, cliffordSymbol k (S.plus.deriv k χ x) + (clifford (a x) (phase Complex.I (χ x)) +
        clifford (b x) (phase Complex.I (φ x)))) + clifford (b x) (phase Complex.I (χ x)) := by
  have h (a : M → PiLp 2 fun _ : Fin 4 => ℝ) (φ : M → ℍ[ℝ]) : S.dirac a φ x =
      ∑ k, cliffordSymbol k (S.covariant a φ k x) := rfl
  simp only [h, clifford_eq_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [covariant, MetricBundle.deriv_add hφ hχ, PiLp.add_apply, covariant]
  simp only [map_add, map_smul, add_smul, smul_add]
  abel

private theorem sum_toLp (p : Fin 4 → PiLp 2 fun _ : Fin 4 => ℝ) (q : Fin 4 → ℍ[ℝ]) :
    ∑ k, (toLp 2 (p k, q k) : PairSpace) = toLp 2 (∑ k, p k, ∑ k, q k) :=
  ofLp_injective 2 (Prod.ext
    (map_sum (fstL 2 ℝ (PiLp 2 fun _ : Fin 4 => ℝ) ℍ[ℝ]) (fun k => toLp 2 (p k, q k)) Finset.univ)
    (map_sum (sndL 2 ℝ (PiLp 2 fun _ : Fin 4 => ℝ) ℍ[ℝ]) (fun k => toLp 2 (p k, q k)) Finset.univ))

/-- The components of the linearised equations. -/
theorem linearisation_eq (hv : S.pairs.IsDiffAt v x) : S.linearisation u v x = toLp 2
    (∑ k, valueSymbol ℝ k ((MetricBundle.trivial T ℝ).forms.deriv k (fun y => (v y).fst) x) +
      spinorPairing (u x).snd (v x).snd,
    ∑ k, cliffordSymbol k (S.plus.deriv k (fun y => (v y).snd) x) +
      (clifford (u x).fst (phase Complex.I (v x).snd) +
        clifford (v x).fst (phase Complex.I (u x).snd))) := by
  simp only [linearisation, MetricBundle.deriv_prod hv]
  exact congrArg (· + pairProduct (u x) (v x)) (sum_toLp _ _)

/-- **The Seiberg-Witten equations for a sum of two pairs.** -/
theorem equation_add (hu : S.pairs.IsDiffAt u x) (hv : S.pairs.IsDiffAt v x) :
    S.equation (fun y => u y + v y) x + fixing T u v x =
      S.equation u x + S.linearisation u v x + (1 / 2 : ℝ) • pairProduct (v x) (v x) := by
  obtain ⟨ha, hφ⟩ := MetricBundle.isDiffAt_prod.1 hu
  obtain ⟨hb, hχ⟩ := MetricBundle.isDiffAt_prod.1 hv
  rw [linearisation_eq hv]
  refine ofLp_injective 2 (Prod.ext ?_ ?_)
  · rw [sum_valueSymbol]
    ext i
    refine Fin.cases ?_ (fun i => ?_) i
    · have h1 : ⟪phase Complex.I (v x).snd, (v x).snd⟫ = 0 := by
        rw [phase_apply, Quaternion.inner_def]
        simp
        ring
      show (0 : ℝ) + (_ + ⟪phase Complex.I (u x).snd, (v x).snd⟫) = 0 + (_ +
        ⟪phase Complex.I (u x).snd, (v x).snd⟫) + 1 / 2 * ⟪phase Complex.I (v x).snd, (v x).snd⟫
      rw [h1, mul_zero, add_zero]
      rfl
    · have h1 (j k : Fin 4) : S.curvature (fun y => (u y + v y).fst) j k x =
          S.curvature (fun y => (u y).fst) j k x +
            (MetricBundle.trivial T ℝ).extDeriv (fun y => (v y).fst) j k x := by
        have h (j : Fin 4) : (MetricBundle.trivial T ℝ).forms.deriv j (fun y => (u y + v y).fst) x =
            (MetricBundle.trivial T ℝ).forms.deriv j (fun y => (u y).fst) x +
              (MetricBundle.trivial T ℝ).forms.deriv j (fun y => (v y).fst) x :=
          MetricBundle.deriv_add ha hb
        rw [curvature, curvature, MetricBundle.extDeriv, MetricBundle.extDeriv,
          MetricBundle.extDeriv, h, h, PiLp.add_apply, PiLp.add_apply]
        ring
      show (PropertyP.selfDual (fun j k => S.curvature (fun y => (u y + v y).fst) j k x) i +
        spinorSquare ((u x).snd + (v x).snd) i) + (0 : ℝ) =
        (PropertyP.selfDual (fun j k => S.curvature (fun y => (u y).fst) j k x) i +
          spinorSquare (u x).snd i) + (PropertyP.selfDual (fun j k =>
            (MetricBundle.trivial T ℝ).extDeriv (fun y => (v y).fst) j k x) i +
              spinorPairing (u x).snd (v x).snd i.succ) +
            1 / 2 * spinorPairing (v x).snd (v x).snd i.succ
      simp only [h1, PropertyP.selfDual, spinorSquare_add]
      ring
  · have h1 (p : ℍ[ℝ]) : p = (1 / 2 : ℝ) • (p + p) := by module
    refine (add_zero _).trans ((dirac_add hφ hχ).trans (congrArg _ (h1 _)))

end SpincBundle

end FurtherProofs.MonopoleKnot
