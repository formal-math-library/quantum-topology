/-
Automorphisms and cylinder functions of twin traces.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.HalfTurn
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.Basic
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.InnerOver
import Canon.Lemmas.FurtherProofs.Orbifold.TurnedEnds.Derivatives
import Canon.Lemmas.FurtherProofs.Orbifold.Twin.Carry
import Canon.Lemmas.FurtherProofs.Orbifold.Twin.CoverSigns
import Canon.Lemmas.FurtherProofs.Orbifold.Twin.Symmetry
import Canon.Lemmas.FurtherProofs.Orbifold.Twin.System

/-!
# Automorphisms and twin traces

An automorphism of a bundle over an orbifold of dimension three conjugates the transports round
loops, up to signs.  So it multiplies the signs in the cylinder functions of twin traces.  If it is
a gauge transformation over the region where the second loops of twin traces lie, then it keeps
all these functions.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.IsTurn.exists_isSign_eval_carry`: the signs.
* `FurtherProofs.Orbifold.TwinBundle.IsTerm.keeps_of_eval_eq`: automorphisms which keep the
  functions keep the perturbations.
* `FurtherProofs.Orbifold.TwinBundle.IsTerm.keeps`: gauge transformations over the region.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set TopologicalSpace FarTopology.InstantonClosed
open InstantonFloer.Closed (CylinderData OrientedFrame Form IsConnection alongCurve covDeriv
  exists_clm_eq_star)
open FurtherProofs.InstantonKnot (contMDiffAt_clm_of_apply exists_conj_of_map_mul
  formMap_apply_eq)

noncomputable section

namespace FurtherProofs.Orbifold

/-- The mean of the conjugates with `1, i, j, k` is the real part. -/
private theorem exists_sum_mul_star : ∃ v : Fin 4 → ℍ[ℝ], ∀ q : ℍ[ℝ],
    ∑ k, v k * q * star (v k) = ((4 * q.re : ℝ) : ℍ[ℝ]) := by
  obtain ⟨i, hi⟩ : ∃ i : ℍ[ℝ], i.re = 0 ∧ i.imI = 1 ∧ i.imJ = 0 ∧ i.imK = 0 :=
    ⟨⟨0, 1, 0, 0⟩, rfl, rfl, rfl, rfl⟩
  obtain ⟨j, hj⟩ : ∃ j : ℍ[ℝ], j.re = 0 ∧ j.imI = 0 ∧ j.imJ = 1 ∧ j.imK = 0 :=
    ⟨⟨0, 0, 1, 0⟩, rfl, rfl, rfl, rfl⟩
  refine ⟨![1, i, j, i * j], fun q => ?_⟩
  ext <;> simp [Fin.sum_univ_four, hi, hj, Quaternion.re_mul, Quaternion.imI_mul,
    Quaternion.imJ_mul, Quaternion.imK_mul]
  ring

/-- Isometries of the quaternions which keep products are conjugations. -/
private theorem exists_unit_of_map_mul {L : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (h : ∀ p q, L (p * q) = L p * L q) : ∃ g : ℍ[ℝ], ‖g‖ = 1 ∧ ∀ p, g * L p = p * g := by
  obtain ⟨q, -, hq⟩ := exists_conj_of_map_mul (P := ℝ) isOpen_univ convex_univ (τ := fun _ => L)
    (fun _ => h) fun _ => contDiffOn_const
  obtain ⟨h1, h2⟩ := hq 0 trivial
  have h3 : q 0 ≠ 0 := norm_ne_zero_iff.1 (by simp [h1])
  exact ⟨(q 0)⁻¹, by simp [h1], fun p => by simp [h2, mul_assoc, h3]⟩

/-- **The signs of a field of conjugations**: along a closed curve a continuous unit quaternion over
the field comes back to itself up to the sign. -/
private theorem exists_isSign_of_map_mul {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {W : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (hWmul : ∀ y p q, W y (p * q) = W y p * W y q) (hW : ∀ p, Continuous fun y => W y p) :
    ∃ ψ : (ℝ → M) → ℝ, IsSign univ ψ ∧ ∀ {γ : ℝ → M} {g : ℝ → ℍ[ℝ]}, Continuous γ →
      Continuous g → γ (2 * Real.pi) = γ 0 → (∀ t, ‖g t‖ = 1 ∧ ∀ p, g t * W (γ t) p = p * g t) →
        g (2 * Real.pi) = ψ γ • g 0 := by
  choose G hG hGW using fun y => exists_unit_of_map_mul (hWmul y)
  have hWG (y : M) (p : ℍ[ℝ]) : W y p = star (G y) * p * G y := by
    rw [mul_assoc, ← hGW, ← mul_assoc, (LinearTransport.star_mul_self_of_norm_eq_one (hG y)).1,
      one_mul]
  have h1 (u v : ℍ[ℝ]) : Continuous fun y => ⟪u, G y⟫ * ⟪v, G y⟫ := by
    obtain ⟨w, hw⟩ := exists_sum_mul_star
    have h2 : Continuous fun y => ⟪v, ∑ k, w k * u * star (W y (w k))⟫ / 4 :=
      (continuous_const.inner (continuous_finsetSum _ fun k _ =>
        continuous_const.mul (hW (w k)).star)).div_const 4
    refine h2.congr fun y => ?_
    have h3 : ∑ k, w k * u * star (W y (w k)) = (4 * ⟪u, G y⟫) • G y := by
      rw [Quaternion.inner_def, ← Quaternion.coe_mul_eq_smul, ← hw, Finset.sum_mul]
      simp [hWG, mul_assoc]
    rw [h3, real_inner_smul_right]
    ring
  obtain ⟨ψ, hψ, h2⟩ := exists_isSign_of_mul (R := univ) (D := fun _ : ℍ[ℝ] => univ)
    (φ := fun u y => ⟪u, G y⟫) (fun _ => isOpen_univ) (fun u v => (h1 u v).continuousOn)
    fun y _ => ⟨G y, trivial, by simp [hG]⟩
  refine ⟨ψ, hψ, fun {γ g} hγ hg h0 h => ?_⟩
  have h3 (t : ℝ) : ∃ ε : ℤˣ, g t = ((ε : ℤ) : ℝ) • G (γ t) := by
    have h4 {p : ℍ[ℝ]} (hp : ‖p‖ = 1) (h : ∀ q, p * W (γ t) q = q * p) (q : ℍ[ℝ]) :
        W (γ t) q = star p * q * (star p)⁻¹ := by
      have h5 := (LinearTransport.star_mul_self_of_norm_eq_one hp).1
      rw [inv_eq_of_mul_eq_one_right h5, mul_assoc, ← h, ← mul_assoc, h5, one_mul]
    rcases InstantonKnot.eq_or_eq_neg_of_forall_conj (p := star (g t)) (r := star (G (γ t)))
      (by simp [(h t).1]) (by simp [hG]) fun q =>
        (h4 (h t).1 (h t).2 q).symm.trans (h4 (hG _) (hGW _) q) with h5 | h5
    · exact ⟨1, by simpa using h5⟩
    · exact ⟨-1, by simpa using congrArg star h5⟩
  choose ε hε using h3
  have h4 := h2 γ ε hγ (subset_univ _) fun u => by
    refine ((continuous_const.inner hg).continuousOn (f := fun t => ⟪u, g t⟫)).congr fun t _ => ?_
    beta_reduce
    rw [hε, real_inner_smul_right]
  rw [hε, h0, h4, mul_smul, ← hε]

section Transport

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o)
  {A B : Form M}

variable (hA : IsConnection A) (hB : IsConnection B) {W : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  (hW : ∀ p, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => W y p)
  (hWd : ∀ p i y, covDeriv e B (fun y => W y p) i y = W y (covDeriv e A (fun _ => p) i y))
  {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ) (𝓡 3) ∞ γ)
include hA hB hW hWd hγ

/-- **Isomorphisms of connections** carry the transports along. -/
private theorem apply_conj_curveTransport (t : ℝ) (p : ℍ[ℝ]) :
    W (γ t) (curveTransport e A γ t * p * star (curveTransport e A γ t)) * curveTransport e B γ t =
      curveTransport e B γ t * W (γ 0) p := by
  let L (s : ℝ) : ℍ[ℝ] →L[ℝ] ℍ[ℝ] := (W (γ s)).toContinuousLinearEquiv
  have hL (s : ℝ) : HasDerivAt L (deriv L s) s := by
    have h1 : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ] →L[ℝ] ℍ[ℝ]) ∞ fun y =>
        ((W y).toContinuousLinearEquiv : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) := fun y =>
      contMDiffAt_clm_of_apply fun p => hW p y
    exact ((contMDiff_iff_contDiff.1 (h1.comp hγ)).differentiable (by simp) s).hasDerivAt
  have hL' (s : ℝ) (p : ℍ[ℝ]) :
      deriv L s p = L s ⁅alongCurve e A γ s, p⁆ - ⁅alongCurve e B γ s, L s p⁆ := by
    have h1 := ((hL s).clm_apply (hasDerivAt_const s p)).unique
      (hasDerivAt_comp_frameSpeed e (hW p) hγ s)
    rw [map_zero, add_zero] at h1
    have h2 (i : Fin 3) : e.deriv i (fun y => W y p) (γ s) =
        W (γ s) ⁅A i (γ s), p⁆ - ⁅B i (γ s), W (γ s) p⁆ := by
      have h3 := hWd p i (γ s)
      rw [covDeriv, covDeriv, show e.deriv i (fun _ => p) (γ s) = 0 from
        Manifold.frameDeriv_fun_const e.toFun i _ _, zero_add] at h3
      exact eq_sub_of_add_eq h3
    rw [h1]
    show _ = W (γ s) _ - ⁅_, W (γ s) p⁆
    simp only [h2, alongCurve_eq_frameSpeed, Ring.lie_def, Finset.sum_mul, Finset.mul_sum, map_sum,
      map_sub, smul_sub, Finset.sum_sub_distrib, smul_mul_assoc, mul_smul_comm, map_smul]
  obtain ⟨S, hS⟩ := exists_clm_eq_star
  have h1 := eq_curveTransport_mul e hγ hB convex_univ (mem_univ 0)
    (u := fun s => L s (curveTransport e A γ s * p * star (curveTransport e A γ s)) *
      curveTransport e B γ s) (fun s _ => by
        have h2 := hasDerivAt_curveTransport e hγ hA s
        have h3 := (S.hasFDerivAt.comp_hasDerivAt s h2).congr_of_eventuallyEq
          (.of_forall fun s => (hS (curveTransport e A γ s)).symm)
        refine (((hL s).clm_apply ((h2.mul_const p).mul h3)).mul
          (hasDerivAt_curveTransport e hγ hB s)).congr_deriv ?_ |>.hasDerivWithinAt
        have h4 : star (alongCurve e A γ s) = -alongCurve e A γ s :=
          Quaternion.star_eq_neg.2 (re_alongCurve e hA γ s)
        have h5 (c : ℍ[ℝ]) : -alongCurve e A γ s * c * p * star c +
            c * p * (star c * alongCurve e A γ s) = -⁅alongCurve e A γ s, c * p * star c⁆ := by
          rw [Ring.lie_def]
          noncomm_ring
        rw [hS, star_mul, star_neg, h4, neg_neg, h5, hL', map_neg, Pi.mul_apply,
          Ring.lie_def (alongCurve e B γ s)]
        noncomm_ring) (mem_univ t)
  refine h1.trans ?_
  simp [curveTransport_zero e hγ, hA, hB, L]

/-- Isomorphisms of connections conjugate the transports round a closed curve, up to the sign `ε` of
the curve. -/
private theorem curveTransport_mul {g : ℍ[ℝ]} (hg : ‖g‖ = 1) (hgW : ∀ p, g * W (γ 0) p = p * g)
    {ε : ℝ} (h : ∀ u : ℝ → ℍ[ℝ], Continuous u → (∀ t, ‖u t‖ = 1 ∧ ∀ p, u t * W (γ t) p = p * u t) →
      u (2 * Real.pi) = ε • u 0) :
    curveTransport e A γ (2 * Real.pi) * g = ε • (g * curveTransport e B γ (2 * Real.pi)) := by
  have h1 := h (fun t => curveTransport e A γ t * g * star (curveTransport e B γ t))
    (((continuous_curveTransport e hγ hA).mul continuous_const).mul
      (continuous_curveTransport e hγ hB).star) fun t => ⟨by
        simp [hg, norm_curveTransport e hγ hA, norm_curveTransport e hγ hB], fun p => by
      obtain ⟨h1, h2⟩ := star_mul_curveTransport e hγ hA t
      obtain ⟨h3, h4⟩ := star_mul_curveTransport e hγ hB t
      have h5 := congrArg (fun q => star (curveTransport e B γ t) * q *
        star (curveTransport e B γ t)) (apply_conj_curveTransport e hA hB hW hWd hγ t
          (star (curveTransport e A γ t) * p * curveTransport e A γ t))
      simp only [mul_assoc, h2, h4, mul_one] at h5
      simp only [← mul_assoc, h2, h3, one_mul] at h5
      rw [mul_assoc, h5, mul_assoc _ g, ← mul_assoc g, hgW]
      simp only [← mul_assoc, h2, one_mul]⟩
  have h2 := congrArg (· * curveTransport e B γ (2 * Real.pi)) h1
  simp only [curveTransport_zero e hγ hA, curveTransport_zero e hγ hB, star_one, mul_one, one_mul,
    mul_assoc, (star_mul_curveTransport e hγ hB _).1, smul_mul_assoc] at h2
  exact h2

end Transport

variable {X : Type*} [TopologicalSpace X] [OrbifoldSpace (𝓡 3) X]
  {T : MetricFrame (𝓡 3) X 3} {U : Opens (RegularPart (𝓡 3) X)} {o : Manifold.Orientation (𝓡 3) U}
  {e : OrientedFrame o} {R : Set X}

section Field

variable {F : QuaternionBundle T} (V : F.Trivialization e) {Φ : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  {b : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (h : F.IsTurn F Φ b)

/-- An automorphism over the part. -/
private theorem exists_field : ∃ W : U → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ],
    (∀ y v, (∀ p, Φ y.1.1 p * v = v * p) →
      ∀ p, (V.toFibre y).symm v * W y p = p * (V.toFibre y).symm v) ∧
      (∀ y p q, W y (p * q) = W y p * W y q) ∧
        (∀ p, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => W y p) ∧
          ∀ a p i y, covDeriv e (V.connection (h.carry a)) (fun y => W y p) i y =
            W y (covDeriv e (V.connection a) (fun _ => p) i y) := by
  -- the section with constant values
  let f (p : ℍ[ℝ]) : X → ℍ[ℝ] := Function.extend (fun y : U => y.1.1) (fun y => V.toFibre y p) 0
  have hf (p : ℍ[ℝ]) (y : U) : f p y.1.1 = V.toFibre y p :=
    (RegularPart.isOpenEmbedding_val.injective.comp Subtype.val_injective).extend_apply _ _ y
  have hfp (p : ℍ[ℝ]) : (fun y : U => (V.toFibre y).symm (f p y.1.1)) = fun _ => p :=
    funext fun y => by rw [hf, LinearIsometryEquiv.symm_apply_apply]
  have hfs (p : ℍ[ℝ]) (y : U) : F.IsSmoothAt (f p) y.1.1 :=
    V.isSmoothAt_iff.2 (hfp p ▸ contMDiffAt_const)
  have hfΦ (p : ℍ[ℝ]) (y : U) : F.IsSmoothAt (fun x => (Φ x).symm (f p x)) y.1.1 :=
    h.isBundleMap.isSmoothAt_comp (mem_univ y.1.1) (hfs p y)
  have hW (p : ℍ[ℝ]) : (fun y => (V.toFibre y).symm ((Φ y.1.1).symm (V.toFibre y p))) =
      fun y => (V.toFibre y).symm ((Φ y.1.1).symm (f p y.1.1)) := funext fun y => by rw [hf]
  refine ⟨fun y => (V.toFibre y).trans ((Φ y.1.1).symm.trans (V.toFibre y).symm),
    fun y v hv p => (V.toFibre y).injective ?_, fun y p q => (V.toFibre y).injective ?_,
      fun p y => ?_, fun a p i y => ?_⟩
  · show V.toFibre y ((V.toFibre y).symm v *
      (V.toFibre y).symm ((Φ y.1.1).symm (V.toFibre y p))) = _
    simp only [V.isBundleMap.map_mul, LinearIsometryEquiv.apply_symm_apply]
    rw [← hv, LinearIsometryEquiv.apply_symm_apply]
  · simp [V.isBundleMap.map_mul, h.symm_mul]
  · exact (congrArg (ContMDiffAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ · y) (hW p)).mpr (V.isSmoothAt_iff.1 (hfΦ p y))
  · have h1 := V.covDeriv_eq (a := a) (hfs p y) i
    rw [hfp] at h1
    refine (congrArg (covDeriv e (V.connection (h.carry a)) · i y) (hW p)).trans ?_
    rw [V.covDeriv_eq (hfΦ p y), h1, QuaternionBundle.Trivialization.form,
      QuaternionBundle.Trivialization.form, formMap_apply_eq, formMap_apply_eq]
    simp only [h.covForm_carry a (hfs p y).isDiffAt, ← map_smul, ← map_sum]
    exact congrArg (fun q => (V.toFibre y).symm ((Φ y.1.1).symm q))
      ((V.toFibre y).apply_symm_apply _).symm

/-- **Automorphisms multiply the signs** of twin traces with the signs of the loops round which they
turn unit quaternions into the opposite ones.  These are trivial for gauge transformations over the
region of the second loops. -/
theorem QuaternionBundle.IsTurn.exists_isSign_eval_carry (R : Set X) : ∃ ψ : (ℝ → U) → ℝ,
    IsSign {y : U | y.1.1 ∈ R} ψ ∧ (Φ ∈ F.innerOver R → ∀ γ : ℝ → U, Continuous γ →
      γ (2 * Real.pi) = γ 0 → (∀ t, (γ t).1.1 ∈ R) → ψ γ = 1) ∧
        ∀ {χ}, IsSign {y : U | y.1.1 ∈ R} χ →
          ∀ (D : TwinData {y : U | y.1.1 ∈ R}) {a}, F.IsConnection a →
            D.eval e χ (V.connection (h.carry a)) = D.eval e (χ * ψ) (V.connection a) := by
  obtain ⟨W, hWv, hWmul, hW, hWd⟩ := exists_field V h
  obtain ⟨ψ, hψ, h1⟩ := exists_isSign_of_map_mul hWmul fun p => (hW p).continuous
  have hψR : IsSign {y : U | y.1.1 ∈ R} ψ := ⟨hψ.eq_one_or, fun hy hz _ _ =>
    hψ.map_composite hy hz (subset_univ _) (subset_univ _),
      fun hy hy' _ => hψ.eventually_eq hy hy' (subset_univ _)⟩
  refine ⟨ψ, hψR, fun ⟨_, v, hv⟩ γ hγ hγ1 hγR => ?_, fun {χ} hχ D a ha => ?_⟩
  · let g (t : ℝ) : ℍ[ℝ] := (V.toFibre (γ t)).symm (v (γ t).1.1)
    have hg (t : ℝ) : ‖g t‖ = 1 := ((V.toFibre _).symm.norm_map _).trans (hv _ (hγR t)).2.1
    have h2 := h1 (g := g) hγ (continuous_iff_continuousAt.2 fun t =>
      ContinuousAt.comp (g := fun y : U => (V.toFibre y).symm (v y.1.1))
        (V.isSmoothAt_iff.1 (hv _ (hγR t)).1).continuousAt hγ.continuousAt) hγ1 fun t =>
          ⟨hg t, hWv _ _ fun p => by
            rw [(hv _ (hγR t)).2.2,
              inv_mul_cancel_right₀ (norm_ne_zero_iff.1 (by simp [(hv _ (hγR t)).2.1]))]⟩
    rw [show g (2 * Real.pi) = g 0 by simp only [g, hγ1]] at h2
    exact smul_left_injective ℝ (norm_ne_zero_iff.1 (by simp [hg 0]))
      (h2.symm.trans (one_smul ℝ _).symm)
  · have hA := V.isConnection_connection ha
    have hB := V.isConnection_connection (h.isConnection_carry.2 ha)
    refine D.eval_eq e hB hA hχ (hχ.mul hψR) fun k y hy => ?_
    obtain ⟨η, hη, hbase⟩ := D.tori.base_q
    let γ (j : Fin 2) (τ : ℝ) : U := D.tori.q (D.pair (k, j)) τ y
    have h0 (j : Fin 2) : γ j 0 = γ 1 0 := hbase _ _ 0 y (by simp [hη.le]) hy
    have hγ (j : Fin 2) : ContMDiff 𝓘(ℝ) (𝓡 3) ∞ (γ j) :=
      (D.tori.contMDiff_q _).comp (contDiff_id.prodMk contDiff_const).contMDiff
    obtain ⟨g, hg, hgW⟩ := exists_unit_of_map_mul (hWmul (γ 1 0))
    have h2 (j : Fin 2) := curveTransport_mul e hA hB hW (hWd a) (hγ j) hg (h0 j ▸ hgW)
      fun u hu hu' => h1 (hγ j).continuous hu (D.tori.periodic_q _ y).eq hu'
    have h3 (j : Fin 2) : curveTransport e (V.connection a) (γ j) (2 * Real.pi) = ψ (γ j) •
        (g * curveTransport e (V.connection (h.carry a)) (γ j) (2 * Real.pi) * star g) := by
      rw [← smul_mul_assoc, ← h2, mul_assoc, (LinearTransport.star_mul_self_of_norm_eq_one hg).2,
        mul_one]
    have h4 (q : Fin 2 → ℍ[ℝ]) : twin (fun j => ψ (γ j) • q j) = ψ (γ 1) * twin q := by
      rcases hψ.eq_one_or (γ 0) with h | h <;> simp [twin, h, mul_left_comm]
    change χ (γ 1) * twin (fun j => curveTransport e _ (γ j) _) =
      χ (γ 1) * ψ (γ 1) * twin fun j => curveTransport e _ (γ j) _
    simp only [h3]
    rw [h4, twin_conj hg]
    rcases hψ.eq_one_or (γ 1) with h | h <;> simp [h]

end Field

namespace TwinBundle.IsTerm

variable [CompactSpace X] [MeasurableSpace X] [BorelSpace X] {Y : TwinBundle T e R}
  {π : List (ℝ × TwinData {y : U | y.1.1 ∈ R})} {S : SliceTerm Y.bundle} (hS : Y.IsTerm π S)
  {Φ : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {b : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
  (h : Y.bundle.IsTurn Y.bundle Φ b)
include hS

/-- Automorphisms which keep the cylinder functions keep the perturbation. -/
theorem keeps_of_eval_eq (h1 : ∀ t ∈ π, ∀ a, Y.bundle.IsConnection a →
    t.2.eval e Y.sign (Y.trivialization.connection (h.carry a)) =
      t.2.eval e Y.sign (Y.trivialization.connection a)) : h.Keeps S.toFun :=
  fun A hA => h.isBundleMap.toFun_eq (fun a B ha hB hab => by
    obtain rfl : h.carry B = a := funext fun x => (h.carry_apply B x).trans (hab x).symm
    rw [hS.function_eq ha, hS.function_eq hB, eval, eval]
    exact congrArg List.sum (List.map_congr_left fun t ht => congrArg (t.1 * ·) (h1 t ht B hB)))
      hA (h.carry_apply A)

/-- **Automorphisms which are gauge transformations over the region** of the second loops keep all
perturbations by twin traces. -/
theorem keeps (hΦ : Φ ∈ Y.bundle.innerOver R) : h.Keeps S.toFun := by
  obtain ⟨ψ, -, hψ, h1⟩ := h.exists_isSign_eval_carry Y.trivialization R
  refine hS.keeps_of_eval_eq h fun t _ a ha => (h1 Y.isSign t.2 ha).trans
    (congrArg (fun ε => (t.2.cylinder ε).eval e _) (funext fun k => ?_))
  rw [Pi.mul_apply, hψ hΦ, mul_one]
  · exact ((t.2.tori.contMDiff_q _).comp (contDiff_id.prodMk contDiff_const).contMDiff).continuous
  · exact (t.2.tori.periodic_q _ 0).eq
  · exact fun τ => t.2.mem_q k τ 0 (by simp)

end TwinBundle.IsTerm

end FurtherProofs.Orbifold
