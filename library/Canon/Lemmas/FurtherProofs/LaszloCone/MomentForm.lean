/-
The two-form of a slice for which the value at the relator is a moment map.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Bundle.WordOrbit
import Canon.Lemmas.FurtherProofs.LaszloCone.Basic
import Canon.Lemmas.FurtherProofs.LaszloCone.ExpForm
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# The two-form of a slice

On a slice at a tuple in `SU(n)` with a central value at the relator, the two-form of the relator,
corrected by the two-form of the exponential, is invariant under the stabiliser of the tuple, and
the logarithm of the value at the relator is a moment map for it.

## Main result

* `LaszloCone.IsSlice.exists_momentForm`: the two-form.
-/

open Filter Topology Matrix FlatConnection FurtherTheory.Faithful NormedSpace
open scoped ContDiff Matrix.Norms.L2Operator

noncomputable section

namespace LaszloCone

section WordForm

variable {𝔸 P S : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [NormedAddCommGroup P]
  [NormedSpace ℝ P] (τ : 𝔸 →L[ℝ] ℝ) (ρ : P → FreeGroup S →* 𝔸) (L : List (S × Bool)) (p : P)

/-- The two-form of a word is alternating. -/
theorem wordForm_swap (v w : P) : wordForm τ ρ L p w v = -wordForm τ ρ L p v w := by
  simp only [wordForm, ← Finset.sum_neg_distrib, neg_sub]

/-- The two-form of a word is additive in the second vector. -/
theorem wordForm_add_right (v w w' : P) :
    wordForm τ ρ L p v (w + w') = wordForm τ ρ L p v w + wordForm τ ρ L p v w' := by
  simp only [wordForm, variation, map_add, add_mul, mul_add, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- The two-form of a word is homogeneous in the second vector. -/
theorem wordForm_smul_right (c : ℝ) (v w : P) :
    wordForm τ ρ L p v (c • w) = c * wordForm τ ρ L p v w := by
  simp only [wordForm, variation, map_smul, smul_mul_assoc, mul_smul_comm, smul_eq_mul, ← mul_sub,
    Finset.mul_sum]

variable {τ ρ p}

/-- The two-form of a word is invariant under the conjugations of a family. -/
theorem wordForm_conj (hτ : ∀ a b, τ (a * b) = τ (b * a)) (k : 𝔸ˣ) (T : P ≃L[ℝ] P)
    (hρ : ∀ x, DifferentiableAt ℝ (fun q => ρ q x) p)
    (h : ∀ᶠ q in 𝓝 p, ∀ x, ρ (T q) x = k * ρ q x * ↑k⁻¹) (v w : P) :
    wordForm τ ρ L (T p) (T v) (T w) = wordForm τ ρ L p v w := by
  have h1 : ∀ (x : FreeGroup S) (v : P), variation ρ (T p) (T v) x =
      k * variation ρ p v x * ↑k⁻¹ := fun x v => by
    have h2 : fderiv ℝ (fun q => ρ (T q) x) p v = k * fderiv ℝ (fun q => ρ q x) p v * ↑k⁻¹ := by
      rw [EventuallyEq.fderiv_eq (h.mono fun q hq => hq x),
        (((hρ x).hasFDerivAt.const_mul (k : 𝔸)).mul_const' (↑k⁻¹ : 𝔸)).fderiv]
      simp
    rw [show (fun q => ρ (T q) x) = (fun q => ρ q x) ∘ T from rfl, T.comp_right_fderiv] at h2
    rw [variation, variation, h.self_of_nhds]
    refine (congrArg (· * (↑k * ρ p x⁻¹ * ↑k⁻¹)) h2).trans ?_
    simp only [mul_assoc, Units.inv_mul_cancel_left]
  have h4 : ∀ X Y : 𝔸, τ (k * X * ↑k⁻¹ * (k * Y * ↑k⁻¹)) = τ (X * Y) := fun X Y => by
    have e : (k : 𝔸) * X * ↑k⁻¹ * (k * Y * ↑k⁻¹) = k * (X * Y * ↑k⁻¹) := by
      simp only [mul_assoc, Units.inv_mul_cancel_left]
    rw [e, hτ, mul_assoc, Units.inv_mul, mul_one]
  simp only [wordForm, h1, h4]

end WordForm

variable {g n : ℕ} {a : Tuple g n}

variable (a) in
/-- The pairing of two velocities of a family of tuples moved from `a` and a family of logarithms:
minus half the two-form of the relator and that of the exponential. -/
def momentPair (σ : Harmonic a → Fin g × Fin 2 → suAlgebra n) (m : Harmonic a → suAlgebra n)
    (w u v : Harmonic a) : ℝ :=
  -(wordForm (traceRe n) (fun w => movedHom a (σ w)) (surfaceWord g) w u v +
    expForm (traceRe n) (m w).1 (fderiv ℝ m w u).1 (fderiv ℝ m w v).1) / 2

variable (σ : Harmonic a → Fin g × Fin 2 → suAlgebra n) (m : Harmonic a → suAlgebra n)
  (w : Harmonic a)

/-- The pairing is alternating. -/
theorem momentPair_swap (u v : Harmonic a) :
    momentPair a σ m w v u = -momentPair a σ m w u v := by
  rw [momentPair, momentPair, wordForm_swap, expForm_swap traceRe_mul_comm]
  ring

/-- The pairing is additive in the second velocity. -/
theorem momentPair_add_right (u v v' : Harmonic a) :
    momentPair a σ m w u (v + v') = momentPair a σ m w u v + momentPair a σ m w u v' := by
  simp only [momentPair, wordForm_add_right, map_add, Submodule.coe_add, expForm_add_right]
  ring

/-- The pairing is homogeneous in the second velocity. -/
theorem momentPair_smul_right (c : ℝ) (u v : Harmonic a) :
    momentPair a σ m w u (c • v) = c * momentPair a σ m w u v := by
  simp only [momentPair, wordForm_smul_right, map_smul, Submodule.coe_smul, expForm_smul_right]
  ring

/-- The two-form of a family of tuples moved from `a` and a family of logarithms. -/
def momentForm : Harmonic a →L[ℝ] Harmonic a →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ
    LinearMap.mk₂ ℝ (momentPair a σ m w)
      (fun u u' v => by
        rw [← neg_inj, ← momentPair_swap, momentPair_add_right, neg_add, ← momentPair_swap,
          ← momentPair_swap])
      (fun c u v => by
        rw [← neg_inj, ← momentPair_swap, momentPair_smul_right, momentPair_swap, smul_eq_mul,
          mul_neg])
      (momentPair_add_right σ m w) (momentPair_smul_right σ m w))

variable {σ m} (h : IsSlice a σ m)

/-- A matrix of `SU(n)` as a unit of the algebra of matrices. -/
def suUnit (k : specialUnitaryGroup (Fin n) ℂ) : (Matrix (Fin n) (Fin n) ℂ)ˣ :=
  ⟨k.1, star k.1, su_mul_star k, su_star_mul k⟩

/-- The exponential is equivariant. -/
theorem suExp_suAd (k : specialUnitaryGroup (Fin n) ℂ) (X : suAlgebra n) :
    suExp (suAd n k X) = k * suExp X * k⁻¹ := by
  exact Subtype.ext (Matrix.exp_units_conj (suUnit k) X.1)

/-- The tuples moved by conjugate elements. -/
theorem moved_suAd (k : stabiliser a) (X : Fin g × Fin 2 → suAlgebra n) :
    moved a (fun x => suAd n k.1 (X x)) = conjTuple k.1 (moved a X) := funext fun x => by
  have hk : k.1⁻¹ * a x = a x * k.1⁻¹ :=
    (show Commute k.1 (a x) from commute_of_mem_stabiliser k.2 x).inv_left
  rw [moved, conjTuple, moved, suExp_suAd, mul_assoc, hk]
  simp only [mul_assoc]

/-- The values at words of the tuples moved by conjugate elements. -/
theorem movedHom_suAd (k : stabiliser a) (X : Fin g × Fin 2 → suAlgebra n)
    (x : FreeGroup (Fin g × Fin 2)) : movedHom a (fun y => suAd n k.1 (X y)) x =
      (suUnit k.1).1 * movedHom a X x * (suUnit k.1)⁻¹.1 := by
  show (FreeGroup.lift (moved a _) x).1 = _
  rw [moved_suAd, lift_conjTuple]
  rfl

variable (a) in
/-- The matrices of the harmonic velocities. -/
def Harmonic.matrices : Harmonic a →L[ℝ] Fin g × Fin 2 → Matrix (Fin n) (Fin n) ℂ :=
  ContinuousLinearMap.pi fun x => (suAlgebra n).subtypeL ∘L ContinuousLinearMap.proj x ∘L
    Harmonic.incl a

/-- The exponentials of the infinitesimal stabiliser lie in the stabiliser. -/
def stabiliserExp (X : LinearMap.ker (orbitMap a)) (t : ℝ) : stabiliser a :=
  ⟨suExp (t • X.1), mem_stabiliser.2 (funext fun x => by
    have h0 : suAd n (a x) X.1 = X.1 := (sub_eq_zero.1 (congrFun X.2 x)).symm
    have h1 : suAd n (a x) (t • X.1) = t • X.1 := by rw [map_smul, h0]
    have h2 := suExp_suAd (a x) (t • X.1)
    rw [h1, eq_mul_inv_iff_mul_eq] at h2
    exact mul_inv_eq_iff_eq_mul.2 h2)⟩

/-- The conjugation by an exponential of the infinitesimal stabiliser. -/
theorem suUnit_stabiliserExp (X : LinearMap.ker (orbitMap a)) (t : ℝ)
    (Y : Matrix (Fin n) (Fin n) ℂ) : (suUnit (stabiliserExp X t).1).1 * Y *
      (suUnit (stabiliserExp X t).1)⁻¹.1 = expConj X.1.1 t Y := by
  have h : star (exp (t • X.1.1)) = exp (-(t • X.1.1)) := by
    rw [star_exp, star_smul, star_trivial, X.1.2.1, smul_neg]
  show exp (t • X.1.1) * Y * star (exp (t • X.1.1)) = _
  rw [h, expConj]

/-- The velocity of the action of the stabiliser. -/
theorem hasDerivAt_harmonicAd (X : LinearMap.ker (orbitMap a)) (w : Harmonic a) :
    HasDerivAt (fun t => harmonicAd (stabiliserExp X t) w) (harmonicBracket X w) 0 := by
  obtain ⟨P, hP⟩ := (Harmonic.matrices a).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 fun u v huv => Subtype.ext (funext fun x => Subtype.ext
      (congrFun huv x)))
  have hP' : ∀ u, LinearMap.toContinuousLinearMap P (Harmonic.matrices a u) = u :=
    LinearMap.congr_fun hP
  have h1 : HasDerivAt (fun t => Harmonic.matrices a (harmonicAd (stabiliserExp X t) w))
      (Harmonic.matrices a (harmonicBracket X w)) 0 := hasDerivAt_pi.2 fun x => by
    have h2 := hasDerivAt_expConj X.1.1 (w.1 x).1 0
    rw [expConj_zero] at h2
    refine h2.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    exact suUnit_stabiliserExp X t _
  have h3 := (LinearMap.toContinuousLinearMap P).hasFDerivAt.comp_hasDerivAt 0 h1
  rw [hP'] at h3
  exact h3.congr_of_eventuallyEq (Eventually.of_forall fun t => (hP' _).symm)

/-- A function that is equivariant at a point turns along the infinitesimal action. -/
theorem fderiv_harmonicBracket {f : Harmonic a → Matrix (Fin n) (Fin n) ℂ} {w : Harmonic a}
    (hf : DifferentiableAt ℝ f w) (h : ∀ k : stabiliser a, f (harmonicAd k w) =
      (suUnit k.1).1 * f w * (suUnit k.1)⁻¹.1) (X : LinearMap.ker (orbitMap a)) :
    fderiv ℝ f w (harmonicBracket X w) = X.1.1 * f w - f w * X.1.1 := by
  have h0 : harmonicAd (stabiliserExp X 0) w = w := Subtype.ext (funext fun x => by
    show suAd n (suExp ((0 : ℝ) • X.1)) (w.1 x) = w.1 x
    rw [zero_smul, suExp_zero, map_one, Module.End.one_apply])
  have h1 : HasDerivAt (fun t => f (harmonicAd (stabiliserExp X t) w))
      (fderiv ℝ f w (harmonicBracket X w)) 0 :=
    HasFDerivAt.comp_hasDerivAt (f := fun t => harmonicAd (stabiliserExp X t) w) 0
      (h0.symm ▸ hf.hasFDerivAt) (hasDerivAt_harmonicAd X w)
  have h2 := hasDerivAt_expConj X.1.1 (f w) 0
  rw [expConj_zero] at h2
  refine h1.unique (h2.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_))
  exact (h _).trans (suUnit_stabiliserExp X t _)

/-- The members of a slice are smooth. -/
theorem IsSlice.eventually_contDiffAt (h : IsSlice a σ m) :
    ∀ᶠ w in 𝓝 0, (∀ x, ContDiffAt ℝ ∞ (fun q => movedHom a (σ q) x) w) ∧ ContDiffAt ℝ ∞ m w := by
  filter_upwards [h.contDiffAt] with w hw
  exact ⟨contDiffAt_lift (U := fun q => moved a (σ q)) fun x =>
    (contDiff_moved a x).contDiffAt.comp w hw.1, hw.2⟩

/-- The pairing is smooth. -/
theorem contDiffAt_momentPair {w : Harmonic a}
    (h : ∀ x, ContDiffAt ℝ ∞ (fun q => movedHom a (σ q) x) w) (hm : ContDiffAt ℝ ∞ m w)
    (u v : Harmonic a) : ContDiffAt ℝ ∞ (fun q => momentPair a σ m q u v) w := by
  have h3 : ∀ u, ContDiffAt ℝ ∞ (fun q => (fderiv ℝ m q u).1) w := fun u =>
    (suAlgebra n).subtypeL.contDiff.contDiffAt.comp w
      ((hm.fderiv_right (m := ∞) le_rfl).clm_apply contDiffAt_const)
  have h4 : ContDiffAt ℝ ∞ (fun q => expForm (traceRe n) (m q).1 (fderiv ℝ m q u).1
      (fderiv ℝ m q v).1) w :=
    ContDiffAt.comp w (g := fun z => expForm (traceRe n) z.1 z.2.1 z.2.2)
      (f := fun q => ((m q).1, (fderiv ℝ m q u).1, (fderiv ℝ m q v).1))
      (contDiff_expForm (traceRe n)).contDiffAt
      (((suAlgebra n).subtypeL.contDiff.contDiffAt.comp w hm).prodMk ((h3 u).prodMk (h3 v)))
  exact ((contDiffAt_wordForm h _ u v).add h4).neg.div_const 2

/-- The derivative of the logarithm is equivariant. -/
theorem fderiv_moment_harmonicAd {w : Harmonic a} (k : stabiliser a)
    (hm : DifferentiableAt ℝ m w)
    (h : ∀ᶠ q in 𝓝 w, m (harmonicAd k q) = suAd n k.1 (m q)) (u : Harmonic a) :
    fderiv ℝ m (harmonicAd k w) (harmonicAd k u) = suAd n k.1 (fderiv ℝ m w u) := by
  have h1 := (harmonicAd k).toContinuousLinearEquiv.comp_right_fderiv (f := m) (x := w)
  have h2 : HasFDerivAt (fun q => m (harmonicAd k q))
      (LinearMap.toContinuousLinearMap (suAd n k.1) ∘L fderiv ℝ m w) w :=
    ((LinearMap.toContinuousLinearMap (suAd n k.1)).hasFDerivAt.comp w
      hm.hasFDerivAt).congr_of_eventuallyEq h
  have h3 := h1.symm.trans h2.fderiv
  exact DFunLike.congr_fun h3 u

/-- **The two-form of a slice**, for which the logarithm of the value at the relator is a moment
map. -/
theorem IsSlice.exists_momentForm {z : ℂ}
    (hz : (FreeGroup.lift a (FreeGroup.mk (surfaceWord g))).1 = z • 1) (h : IsSlice a σ m) :
    ∃ Ω : Harmonic a → Harmonic a →L[ℝ] Harmonic a →L[ℝ] ℝ,
      (∀ᶠ w in 𝓝 0, ContDiffAt ℝ ∞ Ω w) ∧ (∀ w u v, Ω w u v = -Ω w v u) ∧
      (∀ u v, Ω 0 u v = cupForm a u.1 v.1) ∧
      (∀ᶠ w in 𝓝 0, ∀ (k : stabiliser a) (u v),
        Ω (harmonicAd k w) (harmonicAd k u) (harmonicAd k v) = Ω w u v) ∧
      ∀ᶠ w in 𝓝 0, ∀ X : LinearMap.ker (orbitMap a),
        HasFDerivAt (fun w => suForm n (m w) X.1) (Ω w (harmonicBracket X w)) w := by
  refine ⟨momentForm σ m, ?_, fun w u v => momentPair_swap σ m w v u, fun u v => ?_, ?_, ?_⟩
  · obtain ⟨U, hU, hUo, h0⟩ := eventually_nhds_iff.1 h.eventually_contDiffAt
    refine (hUo.eventually_mem h0).mono fun w hw => ContDiffOn.contDiffAt (s := U) ?_
      (hUo.mem_nhds hw)
    exact contDiffOn_clm_apply.2 fun u => contDiffOn_clm_apply.2 fun v q hq =>
      (contDiffAt_momentPair (hU q hq).1 (hU q hq).2 u v).contDiffWithinAt
  · have h1 : ∀ (x : FreeGroup (Fin g × Fin 2)) (u : Harmonic a),
        variation (fun w => movedHom a (σ w)) 0 u x = variation (movedHom a) 0 u.1 x := by
      intro x u
      have h2 : DifferentiableAt ℝ (fun X => movedHom a X x) (σ 0) :=
        (contDiffAt_lift (U := moved a) (fun x => (contDiff_moved a x).contDiffAt)
          x).differentiableAt (by simp)
      have h3 := (h2.hasFDerivAt.comp (0 : Harmonic a) h.hasFDerivAt).fderiv
      rw [variation, variation, h.apply_zero]
      refine congrArg (· * movedHom a 0 x⁻¹) ((DFunLike.congr_fun h3 u).trans ?_)
      rw [h.apply_zero]
      rfl
    show momentPair a σ m 0 u v = _
    rw [momentPair, cupForm, h.moment_zero, Submodule.coe_zero, expForm_zero, add_zero, neg_div]
    simp only [wordForm, h1]
  · filter_upwards [eventually_eventually_nhds.2 h.equivariant, h.eventually_contDiffAt] with
      w he hs k u v
    show momentPair a σ m _ _ _ = momentPair a σ m w u v
    have h1 := wordForm_conj (surfaceWord g) traceRe_mul_comm (suUnit k.1)
      (harmonicAd k).toContinuousLinearEquiv (fun x => (hs.1 x).differentiableAt (by simp))
      (he.mono fun q hq x => (congrArg (fun X => movedHom a X x) (hq k).1).trans
        (movedHom_suAd k (σ q) x)) u v
    have h2 := fderiv_moment_harmonicAd k (hs.2.differentiableAt (by simp))
      (he.mono fun q hq => (hq k).2)
    rw [momentPair, momentPair, h2, h2, (he.self_of_nhds k).2]
    refine congrArg (fun r : ℝ => -r / 2) (congrArg₂ (· + ·) h1 ?_)
    exact expForm_conj traceRe_mul_comm (suUnit k.1) _ _ _
  · filter_upwards [h.eventually_contDiffAt, h.equivariant, eventually_eventually_nhds.2 h.relator]
      with w hs he hr X
    obtain ⟨r, hr'⟩ : ∃ r, r = FreeGroup.mk (surfaceWord g) := ⟨_, rfl⟩
    have hd : ∀ x, DifferentiableAt ℝ (fun q => movedHom a (σ q) x) w := fun x =>
      (hs.1 x).differentiableAt (by simp)
    have hm : DifferentiableAt ℝ m w := hs.2.differentiableAt (by simp)
    have hm' : HasFDerivAt (fun q => (m q).1) ((suAlgebra n).subtypeL ∘L fderiv ℝ m w) w :=
      (suAlgebra n).subtypeL.hasFDerivAt.comp w hm.hasFDerivAt
    have h1 : HasFDerivAt (fun q => suForm n (m q) X.1)
        (LinearMap.toContinuousLinearMap ((suForm n).flip X.1) ∘L fderiv ℝ m w) w :=
      (LinearMap.toContinuousLinearMap ((suForm n).flip X.1)).hasFDerivAt.comp w hm.hasFDerivAt
    refine h1.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    show suForm n (fderiv ℝ m w v) X.1 = momentPair a σ m w (harmonicBracket X w) v
    -- the velocities along the orbit
    have h2 : ∀ x, variation (fun q => movedHom a (σ q)) w (harmonicBracket X w) x =
        X.1.1 - movedHom a (σ w) x * X.1.1 * movedHom a (σ w) x⁻¹ := fun x => by
      rw [variation, fderiv_harmonicBracket (hd x) (fun k => by
        rw [(he k).1]
        exact movedHom_suAd k (σ w) x), sub_mul, mul_assoc, map_mul_map_inv, mul_one]
    have h3 : (fderiv ℝ m w (harmonicBracket X w)).1 = X.1.1 * (m w).1 - (m w).1 * X.1.1 := by
      rw [← fderiv_harmonicBracket (f := fun q => (m q).1) hm'.differentiableAt (fun k => by
        rw [(he k).2]
        rfl), hm'.fderiv]
      rfl
    have h4 := wordForm_surfaceWord_of_coboundary traceRe_mul_comm hd h2 v
    -- the logarithmic derivatives of the value at the relator
    obtain ⟨E, hE⟩ : ∃ E, E = fderiv ℝ exp (m w).1 (fderiv ℝ m w v).1 := ⟨_, rfl⟩
    have h5 : ∀ᶠ q in 𝓝 w, movedHom a (σ q) r = z • exp (m q).1 := hr.mono fun q hq => by
      rw [← mul_one (exp (m q).1), ← mul_smul_comm, ← hz, hr']
      exact congrArg Subtype.val hq.2
    have h6 : fderiv ℝ (fun q => movedHom a (σ q) r) w v = z • E := by
      have h := (((contDiff_exp (𝔸 := Matrix (Fin n) (Fin n) ℂ)).differentiable (by simp)
        (m w).1).hasFDerivAt.comp w hm').const_smul z
      rw [(h.congr_of_eventuallyEq h5).fderiv, hE]
      rfl
    have h7 : z • movedHom a (σ w) r⁻¹ = exp (-(m w).1) := by
      have h := congrArg (exp (-(m w).1) * ·) (map_mul_map_inv (movedHom a (σ w)) r)
      simpa [h5.self_of_nhds, ← mul_assoc, exp_neg_mul_exp'] using h
    have h8 : variation (fun q => movedHom a (σ q)) w v r = E * exp (-(m w).1) := by
      rw [variation, h6, smul_mul_assoc, ← mul_smul_comm, h7]
    have h9 : movedHom a (σ w) r⁻¹ * (E * exp (-(m w).1)) * movedHom a (σ w) r =
        exp (-(m w).1) * E := by
      rw [h5.self_of_nhds, mul_smul_comm, mul_assoc, mul_assoc, exp_neg_mul_exp', mul_one,
        ← smul_mul_assoc, h7]
    have h10 := trace_fderiv_exp (traceRe_mul_comm (n := n)) (m w).1 X.1.1 (fderiv ℝ m w v).1
    rw [momentPair, h4, h3, ← hr', logPair, h8, h9, hE, h10, ← neg_sub, expForm_neg_left,
      suForm_comm, suForm_apply]
    show -traceRe n (X.1.1 * (fderiv ℝ m w v).1) = _
    ring

end LaszloCone
