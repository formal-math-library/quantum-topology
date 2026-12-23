/-
The contact framing of a transverse closed braid against the blackboard framing.
-/
import Canon.Lemmas.Knot.FramedTwistLinking
import Canon.Lemmas.Knot.GordonLitherland.BoundaryValues
import Canon.Lemmas.Knot.GordonLitherland.FramingWinding

/-!
# The contact framing of a closed braid

Let a link in `ℝ³` wind positively about the third axis and be positively transverse to the
standard contact structure `ker (dz + x dy - y dx)`.  The field `∂x + y ∂z`, which spans this
structure together with `∂y - x ∂z`, is then nowhere tangent to the link, and with respect to the
vertical field of the blackboard framing it makes, along each component, minus as many turns as
the component makes about the axis.  Hence the linking integral of a component with its push-off
along `∂x + y ∂z` is the one with the vertical push-off less `4π` times the number of turns.

## Main results

* `Knot.Link.contactField_ne_smul_deriv`, `Knot.Link.vertical_ne_smul_deriv_of_angular`: the two
  fields are nowhere tangent.
* `Knot.Link.exists_pos_linkingIntegral_contactField_eq`: the comparison of the two push-offs.
* `Knot.Link.exists_pos_sum_linkingIntegral_contactField_eq`: the comparison summed over all
  pairs of components.
-/

open Real Filter Set
open scoped ContDiff Manifold InnerProductSpace Topology

noncomputable section

namespace Knot

namespace Link

variable {n : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}

/-- A link that winds about the third axis is nowhere vertical. -/
theorem vertical_ne_smul_deriv_of_angular
    (hθ : ∀ i t, 0 < L i t 0 * deriv (L i) t 1 - L i t 1 * deriv (L i) t 0)
    (i : Fin n) (t c : ℝ) :
    (EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 3)) ≠ c • deriv (L i) t := by
  intro h
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
  have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h
  simp [PiLp.smul_apply] at h0 h1 h2
  have hc : c ≠ 0 := fun hc => by simp [hc] at h2
  have := hθ i t
  rw [h0.resolve_left hc, h1.resolve_left hc] at this
  simp at this

/-- The field `∂x + y ∂z` is nowhere tangent to a link transverse to the standard contact
structure. -/
theorem contactField_ne_smul_deriv
    (hα : ∀ i t, 0 < deriv (L i) t 2 + L i t 0 * deriv (L i) t 1 - L i t 1 * deriv (L i) t 0)
    (i : Fin n) (t c : ℝ) :
    (!₂[1, 0, L i t 1] : EuclideanSpace ℝ (Fin 3)) ≠ c • deriv (L i) t := by
  intro h
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
  have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h
  simp [PiLp.smul_apply] at h0 h1 h2
  have hc : c ≠ 0 := fun hc => by simp [hc] at h0
  have h1' := h1.resolve_left hc
  have hz : deriv (L i) t 2 = L i t 1 * deriv (L i) t 0 := by
    have : c * deriv (L i) t 2 = c * (L i t 1 * deriv (L i) t 0) := by
      rw [← h2]
      linear_combination (L i t 1) * h0
    exact mul_left_cancel₀ hc this
  have := hα i t
  rw [h1', hz] at this
  simp at this

/-- The field `∂x + y ∂z` along a component is smooth and periodic. -/
theorem contDiff_periodic_contactField (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (i : Fin n) :
    ContDiff ℝ ∞ (fun t => (!₂[1, 0, L i t 1] : EuclideanSpace ℝ (Fin 3))) ∧
      Function.Periodic (fun t => (!₂[1, 0, L i t 1] : EuclideanSpace ℝ (Fin 3))) (2 * π) := by
  refine ⟨?_, fun t => by simp only [L.periodic i t]⟩
  have h1 : ContDiff ℝ ∞ fun t => L i t 1 := contDiff_euclidean.1 (L.contDiff i) 1
  rw [contDiff_euclidean]
  intro k
  fin_cases k
  · simpa using contDiff_const
  · simpa using contDiff_const
  · simpa using h1

/-- Negating the first coordinate of a plane curve negates its angular velocity. -/
theorem angVel_neg_left (x y : ℝ → ℝ) (t : ℝ) :
    AngularForm.angVel (fun s => -x s) y t = -AngularForm.angVel x y t := by
  simp only [AngularForm.angVel, deriv.fun_neg, neg_sq, ← neg_div]
  ring

/-- Turning a plane curve by a quarter turn keeps its angular velocity. -/
theorem angVel_quarter (x y : ℝ → ℝ) (t : ℝ) :
    AngularForm.angVel (fun s => -y s) x t = AngularForm.angVel x y t := by
  simp only [AngularForm.angVel, deriv.fun_neg, neg_sq]
  ring

/-- **The contact framing of a closed braid.**  For a link that winds positively about the third
axis and is positively transverse to `ker (dz + x dy - y dx)`, the linking integral of a
component with its small push-off along `∂x + y ∂z` is the linking integral with its vertical
push-off less `4π` times the number of turns of the component about the axis. -/
theorem exists_pos_linkingIntegral_contactField_eq
    (hθ : ∀ i t, 0 < L i t 0 * deriv (L i) t 1 - L i t 1 * deriv (L i) t 0)
    (hα : ∀ i t, 0 < deriv (L i) t 2 + L i t 0 * deriv (L i) t 1 - L i t 1 * deriv (L i) t 0)
    {N : Fin n → ℤ}
    (hN : ∀ i, ∫ t in (0 : ℝ)..2 * π,
      AngularForm.angVel (fun s => L i s 0) (fun s => L i s 1) t = N i * (2 * π)) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ i,
      linkingIntegral (L i) (fun t => L i t + ε • (!₂[1, 0, L i t 1] : EuclideanSpace ℝ (Fin 3))) =
        linkingIntegral (L i) (fun t => L i t + ε • EuclideanSpace.single 2 1) -
          4 * π * N i := by
  let V : FramedLink (EuclideanSpace ℝ (Fin 3)) n :=
    FramedLink.blackboard L (EuclideanSpace.single 2 1) (vertical_ne_smul_deriv_of_angular hθ)
  let K : FramedLink (EuclideanSpace ℝ (Fin 3)) n :=
    { toLink := L
      framing := fun i t => !₂[1, 0, L i t 1]
      contDiff_framing' := fun i => (contDiff_periodic_contactField L i).1
      periodic_framing' := fun i => (contDiff_periodic_contactField L i).2
      not_tangent' := fun i t c => contactField_ne_smul_deriv hα i t c }
  obtain ⟨k, hKV, hk⟩ := K.exists_isotopic_twist_integral V fun _ _ => rfl
  have hkN : ∀ i, k i = -N i := by
    intro i
    set T : ℝ → EuclideanSpace ℝ (Fin 3) := deriv (L i)
    set ν : ℝ → EuclideanSpace ℝ (Fin 3) :=
      fun t => normalPart (T t) (EuclideanSpace.single 2 1)
    set q : ℝ → EuclideanSpace ℝ (Fin 3) := fun t => normalQuarter (T t) (ν t)
    set v : ℝ → EuclideanSpace ℝ (Fin 3) := fun t => !₂[1, 0, L i t 1]
    have hkey : ∫ t in (0 : ℝ)..2 * π,
        AngularForm.angVel (fun t => ⟪v t, ν t⟫_ℝ) (fun t => ⟪v t, q t⟫_ℝ) t =
          k i * (2 * π) := hk i
    have hTs : ContDiff ℝ ∞ T := (contDiff_infty_iff_deriv.1 (L.contDiff i)).2
    have hTne : ∀ t, T t ≠ 0 := L.deriv_ne_zero i
    have hTp : Function.Periodic T (2 * π) := V.periodic_deriv_toFun i
    have hvs : ContDiff ℝ ∞ v := (contDiff_periodic_contactField L i).1
    have hvp : Function.Periodic v (2 * π) := (contDiff_periodic_contactField L i).2
    have hνs : ContDiff ℝ ∞ ν := contDiff_normalPart hTs contDiff_const hTne
    have hqs : ContDiff ℝ ∞ q := contDiff_normalQuarter hTs hνs hTne
    have hνp : Function.Periodic ν (2 * π) := fun t => by simp only [ν, hTp t]
    have hqp : Function.Periodic q (2 * π) := fun t => by simp only [q, hTp t, hνp t]
    have hT2 : ∀ t, 0 < T t 0 ^ 2 + T t 1 ^ 2 := by
      intro t
      by_contra hcon
      have h0 : T t 0 ^ 2 + T t 1 ^ 2 = 0 := le_antisymm (not_lt.1 hcon) (by positivity)
      have ha : T t 0 = 0 := by nlinarith [sq_nonneg (T t 0), sq_nonneg (T t 1)]
      have hb : T t 1 = 0 := by nlinarith [sq_nonneg (T t 0), sq_nonneg (T t 1)]
      have := hθ i t
      simp only [T] at ha hb
      rw [ha, hb] at this
      simp at this
    have hqval : ∀ t, ⟪v t, q t⟫_ℝ = ‖T t‖⁻¹ * T t 1 := by
      intro t
      simp only [q, ν, v, normalQuarter, cross_normalPart, inner_smul_right, inner_eq_three]
      simp [cross]
    have hνval : ∀ t, T t 1 = 0 →
        ⟪v t, ν t⟫_ℝ = T t 0 * (L i t 1 * T t 0 - T t 2) / (T t 0 ^ 2 + T t 2 ^ 2) := by
      intro t ht
      have hne : T t 0 ^ 2 + T t 2 ^ 2 ≠ 0 := by
        have h := hT2 t
        rw [ht] at h
        nlinarith [sq_nonneg (T t 2)]
      simp only [ν, v, normalPart, inner_sub_right, inner_smul_right, inner_eq_three]
      simp [ht]
      field_simp
      ring
    have hpos : ∀ t, 0 < ⟪v t, ν t⟫_ℝ ^ 2 + ⟪v t, q t⟫_ℝ ^ 2 := by
      intro t
      rcases eq_or_ne (T t 1) 0 with ht | ht
      · have h := hT2 t
        have ha := hα i t
        simp only [T] at ht
        rw [ht] at ha
        have h0 : T t 0 ≠ 0 := fun h0 => by simp [h0, ht, T] at h
        rw [hνval t ht]
        have : T t 0 * (L i t 1 * T t 0 - T t 2) / (T t 0 ^ 2 + T t 2 ^ 2) ≠ 0 :=
          div_ne_zero (mul_ne_zero h0 (by simp only [T]; nlinarith))
            (by positivity)
        positivity
      · have : ⟪v t, q t⟫_ℝ ≠ 0 := by
          rw [hqval t]
          exact mul_ne_zero (inv_ne_zero (norm_ne_zero_iff.2 (hTne t))) ht
        positivity
    have hcoord : ∀ j, ContDiff ℝ ∞ fun t => T t j := contDiff_euclidean.1 hTs
    have hLc : ∀ j, ContDiff ℝ ∞ fun t => L i t j := contDiff_euclidean.1 (L.contDiff i)
    have e1 : ∫ t in (0 : ℝ)..2 * π,
        AngularForm.angVel (fun t => ⟪v t, ν t⟫_ℝ) (fun t => ⟪v t, q t⟫_ℝ) t =
        ∫ t in (0 : ℝ)..2 * π, AngularForm.angVel (fun t => -T t 0) (fun t => T t 1) t := by
      refine AngularForm.integral_angVel_eq_of_not_antipodal (hvs.inner ℝ hνs) (hvs.inner ℝ hqs)
        (hcoord 0).neg (hcoord 1) (fun t => by simp only [hvp t, hνp t])
        (fun t => by simp only [hvp t, hqp t]) (fun t => by simp only [hTp t])
        (fun t => by simp only [hTp t]) hpos (fun t => by simpa using hT2 t) fun t h => ?_
      rw [hqval t] at h ⊢
      have hn : 0 < ‖T t‖⁻¹ := inv_pos.2 (norm_pos_iff.2 (hTne t))
      rcases eq_or_ne (T t 1) 0 with ht | ht
      · rw [hνval t ht, ht]
        simp only [mul_zero, add_zero]
        have h2 := hT2 t
        rw [ht] at h2
        have ha := hα i t
        simp only [T] at ht
        rw [ht] at ha
        simp only [mul_zero, add_zero] at ha
        have hd : 0 < T t 0 ^ 2 + T t 2 ^ 2 := by nlinarith [sq_nonneg (T t 2)]
        rw [div_mul_eq_mul_div, lt_div_iff₀ hd, zero_mul]
        have hb : L i t 1 * T t 0 - T t 2 < 0 := by simp only [T]; linarith
        nlinarith [mul_pos h2 (neg_pos.2 hb)]
      · have hx : ⟪v t, ν t⟫_ℝ = -(‖T t‖⁻¹ * T t 0) :=
          mul_right_cancel₀ ht (by linarith)
        rw [hx]
        nlinarith [mul_pos hn (hT2 t)]
    have e2 : ∫ t in (0 : ℝ)..2 * π, AngularForm.angVel (fun t => T t 0) (fun t => T t 1) t =
        ∫ t in (0 : ℝ)..2 * π,
          AngularForm.angVel (fun t => -L i t 1) (fun t => L i t 0) t := by
      refine AngularForm.integral_angVel_eq_of_not_antipodal (hcoord 0) (hcoord 1)
        (hLc 1).neg (hLc 0) (fun t => by simp only [hTp t]) (fun t => by simp only [hTp t])
        (fun t => by simp only [L.periodic i t]) (fun t => by simp only [L.periodic i t])
        hT2 (fun t => ?_) fun t _ => ?_
      · have h := hθ i t
        by_contra hcon
        have ha : L i t 0 = 0 := by nlinarith [sq_nonneg (L i t 0), sq_nonneg (L i t 1)]
        have hb : L i t 1 = 0 := by nlinarith [sq_nonneg (L i t 0), sq_nonneg (L i t 1)]
        rw [ha, hb] at h
        simp at h
      · have := hθ i t
        simp only [T]
        linarith
    have e0 : ∫ t in (0 : ℝ)..2 * π, AngularForm.angVel (fun t => -T t 0) (fun t => T t 1) t =
        -∫ t in (0 : ℝ)..2 * π, AngularForm.angVel (fun t => T t 0) (fun t => T t 1) t := by
      rw [← intervalIntegral.integral_neg]
      simp only [angVel_neg_left]
    have e3 : ∫ t in (0 : ℝ)..2 * π,
        AngularForm.angVel (fun t => -L i t 1) (fun t => L i t 0) t = N i * (2 * π) := by
      simp only [angVel_quarter]
      exact hN i
    rw [e1, e0, e2, e3] at hkey
    have h : ((k i : ℤ) : ℝ) = ((-N i : ℤ) : ℝ) := by
      push_cast
      exact mul_right_cancel₀ Real.two_pi_pos.ne' (by linarith)
    exact_mod_cast h
  obtain ⟨ε₁, hε₁, h1⟩ := hKV.exists_pos_forall_linkingIntegral_pushoff_eq
  obtain ⟨ε₂, hε₂, h2⟩ := V.exists_pos_forall_linkingIntegral_pushoff_twist k
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun ε hε hle i => ?_⟩
  have a := h1 ε hε (hle.trans (min_le_left _ _)) i
  have b := h2 ε hε (hle.trans (min_le_right _ _)) i
  rw [hkN i] at b
  refine a.trans (b.trans ?_)
  push_cast
  show linkingIntegral (L i) (fun t => L i t + ε • EuclideanSpace.single 2 1) + _ = _
  ring

/-- **The self-linking sum of a transverse closed braid.**  Summed over all ordered pairs of
components, the linking integrals with the small push-off along `∂x + y ∂z` are those with the
vertical push-off less `4π` times the total number of turns about the axis. -/
theorem exists_pos_sum_linkingIntegral_contactField_eq
    (hθ : ∀ i t, 0 < L i t 0 * deriv (L i) t 1 - L i t 1 * deriv (L i) t 0)
    (hα : ∀ i t, 0 < deriv (L i) t 2 + L i t 0 * deriv (L i) t 1 - L i t 1 * deriv (L i) t 0)
    {N : Fin n → ℤ}
    (hN : ∀ i, ∫ t in (0 : ℝ)..2 * π,
      AngularForm.angVel (fun s => L i s 0) (fun s => L i s 1) t = N i * (2 * π)) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      ∑ i, ∑ j,
          linkingIntegral (L i)
            (fun t => L j t + ε • (!₂[1, 0, L j t 1] : EuclideanSpace ℝ (Fin 3))) =
        (∑ i, ∑ j, linkingIntegral (L i) (fun t => L j t + ε • EuclideanSpace.single 2 1)) -
          4 * π * ((∑ i, N i : ℤ) : ℝ) := by
  obtain ⟨ε₁, hε₁, h1⟩ := exists_pos_linkingIntegral_contactField_eq hθ hα hN
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i j, i ≠ j →
      linkingIntegral (L i) (fun t => L j t + ε • (!₂[1, 0, L j t 1] : EuclideanSpace ℝ (Fin 3))) =
        linkingIntegral (L i) (fun t => L j t + ε • EuclideanSpace.single 2 1) := by
    refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun ε h => absurd hij h
    filter_upwards [L.eventually_linkingIntegral_pushOff_of_ne
        (contDiff_periodic_contactField L) (contactField_ne_smul_deriv hα) hij,
      L.eventually_linkingIntegral_pushOff_of_ne
        (v := fun _ _ => EuclideanSpace.single 2 1)
        (fun _ => ⟨contDiff_const, fun _ => rfl⟩) (vertical_ne_smul_deriv_of_angular hθ) hij]
      with ε a b _ using a.trans b.symm
  obtain ⟨δ, hδ, hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 hev
  refine ⟨min ε₁ δ, lt_min hε₁ hδ, fun ε hε hle => ?_⟩
  have h2 := hsub ⟨hε, hle.trans (min_le_right _ _)⟩
  push_cast
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase (Finset.univ : Finset (Fin n))
      (fun j => linkingIntegral (L i) (fun t => L j t + ε • EuclideanSpace.single 2 1))
      (Finset.mem_univ i),
    h1 ε hε (hle.trans (min_le_left _ _)) i,
    Finset.sum_congr rfl fun j hj => h2 i j (Finset.mem_erase.1 hj).1.symm]
  ring

end Link

end Knot

end
