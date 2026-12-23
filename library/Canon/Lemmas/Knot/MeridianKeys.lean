/-
Circles round the unit circle at arbitrary angles.
-/
import Canon.Knot.KeyChain
import Canon.Lemmas.Kontsevich.Combinatorial.Insertion.RingTube

/-!
# Meridian circles of the unit circle

A key chain with its keys at arbitrary distinct angles, of arbitrary radii below one and with
shifted parameters. Its isotopy class does not depend on the radii, on the shifts or on a common
rotation, and a small key at the angle `0` is a meridian of the unit circle.

## Main definitions and results

* `Knot.MeridianKeys.keys`: the link.
* `Knot.MeridianKeys.isotopicB_keys`: deformations.
* `Knot.MeridianKeys.exists_hasMeridian_keys`: a small key at the angle `0`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Knot.MeridianKeys

variable {m : ℕ}

/-- No two angles differ by a multiple of `2π`. -/
def Apart (θ : Fin m → ℝ) : Prop :=
  ∀ i j, i ≠ j → ∀ k : ℤ, θ i - θ j ≠ k * (2 * Real.pi)

/-- A radius between `0` and `1`. -/
def IsSmall (r : Fin m → ℝ) : Prop :=
  ∀ i, r i ∈ Set.Ioo (0 : ℝ) 1

/-- The curves of the link. -/
def keysCurve (θ r c : Fin m → ℝ) : Fin (m + 1) → ℝ → EuclideanSpace ℝ (Fin 3) :=
  Fin.cases unknotCurve fun i t => HopfChainWitness.meridian (θ i) (r i) (-t + c i)

variable {θ r c : Fin m → ℝ}

/-- The curves are smooth. -/
theorem contDiff_keysCurve (a : Fin (m + 1)) : ContDiff ℝ ∞ (keysCurve θ r c a) := by
  refine Fin.cases ?_ (fun i => ?_) a
  · exact contDiff_unknotCurve
  · exact (HopfChainWitness.contDiff_meridian _ _).comp (contDiff_neg.add contDiff_const)

/-- The curves are periodic. -/
theorem periodic_keysCurve (a : Fin (m + 1)) :
    Function.Periodic (keysCurve θ r c a) (2 * Real.pi) := by
  refine Fin.cases ?_ (fun i => ?_) a
  · exact periodic_unknotCurve
  · intro t
    simp only [keysCurve, Fin.cases_succ]
    rw [show -(t + 2 * Real.pi) + c i = -t + c i - 2 * Real.pi by ring]
    exact (HopfChainWitness.periodic_meridian _ _).sub_eq _

/-- The velocities vanish nowhere. -/
theorem deriv_keysCurve_ne_zero (hr : IsSmall r) (a : Fin (m + 1)) (t : ℝ) :
    deriv (keysCurve θ r c a) t ≠ 0 := by
  refine Fin.cases ?_ (fun i => ?_) a
  · exact deriv_unknotCurve_ne_zero t
  · simp only [keysCurve, Fin.cases_succ]
    rw [deriv_comp_neg (f := fun x => HopfChainWitness.meridian (θ i) (r i) (x + c i)), ne_eq,
      neg_eq_zero, deriv_comp_add_const]
    exact HopfChainWitness.deriv_meridian_ne_zero _ (hr i).1 _

/-- Meridian circles that meet have angles differing by a multiple of `2π`. -/
theorem exists_int_of_meridian_eq {φ φ' ρ ρ' s t : ℝ} (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1)
    (hρ' : ρ' ∈ Set.Ioo (0 : ℝ) 1)
    (h : HopfChainWitness.meridian φ ρ s = HopfChainWitness.meridian φ' ρ' t) :
    ∃ k : ℤ, φ - φ' = k * (2 * Real.pi) := by
  have h0 : (1 + ρ * Real.cos s) * Real.cos φ = (1 + ρ' * Real.cos t) * Real.cos φ' :=
    congrArg (fun p => p 0) h
  have h1 : (1 + ρ * Real.cos s) * Real.sin φ = (1 + ρ' * Real.cos t) * Real.sin φ' :=
    congrArg (fun p => p 1) h
  have ha : 0 < 1 + ρ * Real.cos s := by nlinarith [Real.neg_one_le_cos s, hρ.1, hρ.2]
  have hb : 0 < 1 + ρ' * Real.cos t := by nlinarith [Real.neg_one_le_cos t, hρ'.1, hρ'.2]
  have hsq : (1 + ρ * Real.cos s) ^ 2 = (1 + ρ' * Real.cos t) ^ 2 := by
    linear_combination
      ((1 + ρ * Real.cos s) * Real.cos φ + (1 + ρ' * Real.cos t) * Real.cos φ') * h0 +
      ((1 + ρ * Real.cos s) * Real.sin φ + (1 + ρ' * Real.cos t) * Real.sin φ') * h1 -
      (1 + ρ * Real.cos s) ^ 2 * Real.sin_sq_add_cos_sq φ +
      (1 + ρ' * Real.cos t) ^ 2 * Real.sin_sq_add_cos_sq φ'
  rw [(sq_eq_sq₀ ha.le hb.le).1 hsq] at h0 h1
  exact exists_int_sub_eq_of_cos_eq_of_sin_eq (mul_left_cancel₀ hb.ne' h0)
    (mul_left_cancel₀ hb.ne' h1)

/-- The curves are disjoint and have no double points. -/
theorem keysCurve_injective (hθ : Apart θ) (hr : IsSmall r) (a b : Fin (m + 1)) (s t : ℝ)
    (h : keysCurve θ r c a s = keysCurve θ r c b t) :
    a = b ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  revert h
  refine Fin.cases ?_ (fun i => ?_) a <;> refine Fin.cases ?_ (fun j => ?_) b <;>
    simp only [keysCurve, Fin.cases_zero, Fin.cases_succ] <;> intro h
  · exact ⟨trivial, unknotCurve_injective h⟩
  · exact absurd h
      (HopfChainWitness.unknotCurve_ne_meridian _ (hr j).1 (by linarith [(hr j).2]) _ _)
  · exact absurd h.symm
      (HopfChainWitness.unknotCurve_ne_meridian _ (hr i).1 (by linarith [(hr i).2]) _ _)
  · obtain rfl : i = j := by
      by_contra hij
      obtain ⟨k, hk⟩ := exists_int_of_meridian_eq (hr i) (hr j) h
      exact hθ i j hij k hk
    obtain ⟨k, hk⟩ := HopfChainWitness.meridian_injective _ (hr i).1 h
    exact ⟨rfl, -k, by push_cast; linarith⟩

/-- The unit circle with meridian circles at the angles `θ`. -/
def keys (θ r c : Fin m → ℝ) (hθ : Apart θ) (hr : IsSmall r) :
    Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) (m + 1) :=
  Link.ofContDiff (keysCurve θ r c) contDiff_keysCurve periodic_keysCurve
    (deriv_keysCurve_ne_zero hr) (keysCurve_injective hθ hr)

/-- The key chain is such a link. -/
theorem keyChain_eq_keys (n : ℕ) (h : Apart fun i : Fin n => 2 * Real.pi * (i : ℕ) / n)
    (hr : IsSmall fun _ : Fin n => (1 / 2 : ℝ)) :
    keyChain n = keys _ _ 0 h hr := by
  refine Link.ext fun a t => ?_
  change keyChainCurve n a t = keysCurve _ _ 0 a t
  refine Fin.cases rfl (fun i => ?_) a
  simp [keyChainCurve, keysCurve]

/-- **Deformations**: a smooth path of angles that stay apart, small radii and shifts. -/
theorem isotopicB_keys {Θ R C : ℝ → Fin m → ℝ} (hΘ : ∀ i, ContDiff ℝ ∞ fun u => Θ u i)
    (hR : ∀ i, ContDiff ℝ ∞ fun u => R u i) (hC : ∀ i, ContDiff ℝ ∞ fun u => C u i)
    (hθ : ∀ u, Apart (Θ u)) (hr : ∀ u, IsSmall (R u)) :
    (keys (Θ 0) (R 0) (C 0) (hθ 0) (hr 0)).IsotopicB
      (keys (Θ 1) (R 1) (C 1) (hθ 1) (hr 1)) := by
  refine ⟨fun u => keys (Θ u) (R u) (C u) (hθ u) (hr u), fun a => ?_, rfl, rfl⟩
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  refine contMDiff_iff_contDiff.2 ?_
  refine Fin.cases ?_ (fun i => ?_) a
  · exact contDiff_unknotCurve.comp contDiff_snd
  · exact ((HopfChainWitness.contDiff_meridian_family (hΘ i) (hR i)).comp
      (contDiff_fst.prodMk (contDiff_snd.neg.add ((hC i).comp contDiff_fst))) :)

/-- A common rotation keeps the angles apart. -/
theorem Apart.add_const (hθ : Apart θ) (φ : ℝ) : Apart fun i => θ i + φ := fun i j hij k h =>
  hθ i j hij k (by linarith)

/-- The rotated link is isotopic. -/
theorem isotopicB_add_const (hθ : Apart θ) (hr : IsSmall r) (φ : ℝ) :
    (keys θ r c hθ hr).IsotopicB (keys (fun i => θ i + φ) r c (hθ.add_const φ) hr) := by
  have h := isotopicB_keys (Θ := fun u i => θ i + u * φ) (R := fun _ => r) (C := fun _ => c)
    (fun i => contDiff_const.add (contDiff_id.mul contDiff_const)) (fun _ => contDiff_const)
    (fun _ => contDiff_const) (fun u => hθ.add_const (u * φ)) fun _ => hr
  simpa using h

/-- The radii and the shifts do not matter. -/
theorem isotopicB_radii {r' c' : Fin m → ℝ} (hθ : Apart θ) (hr : IsSmall r) (hr' : IsSmall r') :
    (keys θ r c hθ hr).IsotopicB (keys θ r' c' hθ hr') := by
  have hσ : ∀ u i, (1 - Real.smoothTransition u) * r i + Real.smoothTransition u * r' i ∈
      Set.Ioo (0 : ℝ) 1 := fun u i =>
    (convex_Ioo (0 : ℝ) 1) (hr i) (hr' i) (sub_nonneg.2 (Real.smoothTransition.le_one u))
      (Real.smoothTransition.nonneg u) (by ring)
  have h := isotopicB_keys (Θ := fun _ => θ)
    (R := fun u i => (1 - Real.smoothTransition u) * r i + Real.smoothTransition u * r' i)
    (C := fun u i => (1 - Real.smoothTransition u) * c i + Real.smoothTransition u * c' i)
    (fun _ => contDiff_const)
    (fun i => ((contDiff_const.sub Real.smoothTransition.contDiff).mul contDiff_const).add
      (Real.smoothTransition.contDiff.mul contDiff_const))
    (fun i => ((contDiff_const.sub Real.smoothTransition.contDiff).mul contDiff_const).add
      (Real.smoothTransition.contDiff.mul contDiff_const))
    (fun _ => hθ) hσ
  simpa [Real.smoothTransition.zero, Real.smoothTransition.one] using h

/-- **A small key at the angle `0` is a meridian of the unit circle.** -/
theorem exists_hasMeridian_keys {θ : Fin (m + 1) → ℝ} (hθ : Apart θ)
    (h0 : θ (Fin.last m) = 0) :
    ∃ (r c : Fin (m + 1) → ℝ) (hr : IsSmall r),
      ∃ (h : Apart (Fin.init θ)) (h' : IsSmall fun _ : Fin m => (1 / 2 : ℝ)),
        (keys (Fin.init θ) _ 0 h h').HasMeridian 0 (keys θ r c hθ hr) := by
  classical
  have h : Apart (Fin.init θ) := fun i j hij => hθ _ _ fun e => hij (Fin.castSucc_injective m e)
  have h' : IsSmall fun _ : Fin m => (1 / 2 : ℝ) := fun _ => by norm_num
  set K := keys (Fin.init θ) _ 0 h h' with hK
  set ez : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, 1] with hez
  have hv0 : ∀ s t : ℝ, ez ≠ s • deriv (K 0) t := fun s t e => by
    have := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2) e
    rw [show (K 0 : ℝ → _) = unknotCurve from rfl, (hasDerivAt_unknotCurve _).deriv] at this
    simp [hez] at this
  choose v hv using fun a => NormalFrame.exists_forall_ne_smul_deriv (K.contDiff a)
  set v' : Fin (m + 1) → EuclideanSpace ℝ (Fin 3) := Function.update v 0 ez
  have hv' : ∀ a s t, v' a ≠ s • deriv (K a) t := fun a s t => by
    rcases eq_or_ne a 0 with rfl | ha
    · simpa [v'] using hv0 s t
    · simpa [v', Function.update_of_ne ha] using hv a s t
  obtain ⟨ε, hε, hε1, T, hT⟩ := Tube.exists_eq_comp_univBall K
    (fun a => NormalFrame.discMap (K a) (v' a))
    (fun a => NormalFrame.contDiff_discMap (K.contDiff a) _)
    (fun a => NormalFrame.discMap_add_two_pi (K.periodic a) _)
    (fun a => NormalFrame.discMap_zero _ _)
    (fun a t => NormalFrame.exists_equiv_fderiv_discMap (K.contDiff a) (K.deriv_ne_zero a t)
      fun s => hv' a s t)
    (show (0 : ℝ) < 1 / 2 by norm_num)
  have h5 : (1 : ℝ) ≤ √5 := by simp
  set ρ := ε / √5 with hρdef
  have hρ : ρ ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨by positivity, lt_of_le_of_lt (le_trans (div_le_self hε.le h5) hε1) (by norm_num)⟩
  have hr : IsSmall (Fin.snoc (fun _ : Fin m => (1 / 2 : ℝ)) ρ : Fin (m + 1) → ℝ) := fun i => by
    induction i using Fin.lastCases with
    | last => simpa using hρ
    | cast i => norm_num
  refine ⟨Fin.snoc (fun _ => 1 / 2) ρ, Fin.snoc 0 (Real.pi / 2), hr, h, h', fun i t => ?_,
    T.toSphere, Tube.preservesOrientation_toSphere T fun a => ⟨(0, 0), ?_⟩, fun t => ?_⟩
  · change keysCurve _ _ _ i.castSucc t = keysCurve _ _ 0 i t
    induction i using Fin.cases with
    | zero => rfl
    | succ i =>
      rw [← Fin.succ_castSucc]
      simp [keysCurve, Fin.init]
  · rw [show (T a : ℝ × ℂ → EuclideanSpace ℝ (Fin 3)) = _ from funext (hT a)]
    exact Tube.preservesAt_comp_univBall
      ((NormalFrame.contDiff_discMap (K.contDiff a) _).differentiable (by simp)).differentiableAt
      hε (Kontsevich.Insertion.det_fderiv_discMap_pos (K.contDiff a) (K.deriv_ne_zero a 0)
        fun s => hv' a s 0)
  · refine congrArg stereoInv ?_
    change keysCurve _ _ _ (Fin.last (m + 1)) t = _
    have hz : OpenPartialHomeomorph.univBall (0 : ℂ) ε (Complex.exp (t * Complex.I) / 2) =
        (ρ : ℂ) * Complex.exp (t * Complex.I) := by
      rw [univBall_zero_apply hε, norm_div, Complex.norm_exp_ofReal_mul_I,
        Complex.norm_ofNat, show (1 : ℝ) + (1 / 2) ^ 2 = 5 / 2 ^ 2 by norm_num,
        Real.sqrt_div (by norm_num), Real.sqrt_sq (by norm_num), Complex.real_smul, hρdef]
      push_cast
      field_simp
    rw [hT, hz, show v' 0 = ez from Function.update_self _ _ _, ← Fin.succ_last]
    simp only [keysCurve, Fin.cases_succ, Fin.snoc_last, h0, NormalFrame.discMap,
      show (K 0 : ℝ → _) = unknotCurve from rfl, (hasDerivAt_unknotCurve _).deriv]
    ext j
    fin_cases j <;>
      simp [HopfChainWitness.meridian, unknotCurve, hez, NormalFrame.crossRight, cross_apply,
        Real.cos_add, Real.sin_add, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

end Knot.MeridianKeys

end
