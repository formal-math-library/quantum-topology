/-
The linking integral of a framed link with its push-off counts the twists of the field.
-/
import Canon.Lemmas.Diagram.BlackboardWrithe
import Canon.Lemmas.Knot.FramedLinking
import Canon.Lemmas.Knot.FramedTwist
import Canon.Lemmas.Knot.LinkingJump

/-!
# The twist formula for the self-linking integral

Let `K` be a framed link in `ℝ³`.  Turning its field by `k i` full twists about the component `i`
raises the Gauss linking integral of that component with its small push-offs along the field by
`4π k i`.  The proof deforms the push-off along the field into the push-off along the twisted
field through the push-offs along the convex combinations of the two fields: inside a thin tube
around the link these curves meet the link only half way, at the `|k i|` points where the twisted
field is opposite to the field, and there the jump formula for the Gauss integral applies, every
crossing having the sign of `k i`.

Since the fields on one link differ by twists, and a field can be carried along an isotopy of
links, framed links in `ℝ³` are isotopic as framed links exactly when their links are isotopic
and the self-linking integrals of their components agree.

## Main results

* `Knot.FramedLink.exists_pos_forall_eq_add_normalRot`: a thin tube around a framed link.
* `Knot.FramedLink.exists_pos_forall_linkingIntegral_pushoff_twist`: the twist formula.
* `Knot.FramedLink.isotopic_iff_toLink_and_linkingIntegral_eq`: framed isotopy is isotopy of the
  links together with equality of the self-linking integrals.
* `Diagram.PlaneDiagram.IsProjectionOf.framed_isotopic_iff_toLink_and_writhe_eq`: for knots with
  the blackboard framing of a diagram, framed isotopy is isotopy of the knots together with
  equality of the writhes of the diagrams.
-/

open scoped Manifold ContDiff InnerProductSpace
open Set

namespace Knot

/-! ### Triple products and polar coordinates -/

/-- The triple product of three vectors is the inner product of the cross product of the first
two with the third. -/
theorem tripleProduct_eq_inner_cross (x y z : EuclideanSpace ℝ (Fin 3)) :
    tripleProduct x y z = ⟪cross x y, z⟫_ℝ := by
  rw [inner_eq_three, tripleProduct, Matrix.det_fin_three]
  simp [cross]
  ring

/-- The triple product of a vector, a vector normal to it and the quarter turn of the latter
about the former: the three form a positive frame. -/
theorem tripleProduct_normalQuarter {T ν : EuclideanSpace ℝ (Fin 3)} (hT : T ≠ 0)
    (h : ⟪ν, T⟫_ℝ = 0) : tripleProduct T ν (normalQuarter T ν) = ‖T‖ * ⟪ν, ν⟫_ℝ := by
  have hn : ‖T‖ ≠ 0 := norm_ne_zero_iff.2 hT
  have h' : ⟪T, ν⟫_ℝ = 0 := by rw [real_inner_comm]; exact h
  rw [tripleProduct_eq_inner_cross, normalQuarter, inner_smul_right, inner_cross_cross, h',
    real_inner_self_eq_norm_sq T]
  field_simp
  ring

/-- The triple product of `T`, of `T` plus a multiple of `q` and of a multiple of `ν`. -/
theorem tripleProduct_add_smul_smul (T q ν : EuclideanSpace ℝ (Fin 3)) (a b : ℝ) :
    tripleProduct T (T + a • q) (b • ν) = -(a * b) * tripleProduct T ν q := by
  simp only [tripleProduct, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul]
  ring

/-- Polar coordinates in the plane: every pair of real numbers is a nonnegative multiple of a
point of the unit circle. -/
theorem exists_polar (A B : ℝ) :
    ∃ r θ : ℝ, 0 ≤ r ∧ r ^ 2 = A ^ 2 + B ^ 2 ∧ A = r * Real.cos θ ∧ B = r * Real.sin θ := by
  refine ⟨‖(⟨A, B⟩ : ℂ)‖, Complex.arg ⟨A, B⟩, norm_nonneg _, ?_, ?_, ?_⟩
  · rw [Complex.sq_norm, Complex.normSq_mk]
    ring
  · exact (Complex.norm_mul_cos_arg ⟨A, B⟩).symm
  · exact (Complex.norm_mul_sin_arg ⟨A, B⟩).symm

/-! ### The parameters where a turned field is opposite to the field -/

/-- The `j`-th parameter in a period at which the angle `m t` is an odd multiple of `π`: there are
`|m|` of them, `j = 0, …, |m| - 1`. -/
noncomputable def twistParam (m : ℤ) (j : ℕ) : ℝ := (2 * j + 1) * Real.pi / |(m : ℝ)|

/-- An index below the absolute value of an integer, in real numbers. -/
theorem cast_add_one_le_abs_of_lt_natAbs {m : ℤ} {j : ℕ} (hj : j < m.natAbs) :
    (j : ℝ) + 1 ≤ |(m : ℝ)| := by
  have h1 : ((j + 1 : ℕ) : ℝ) ≤ ((m.natAbs : ℕ) : ℝ) := Nat.cast_le.2 hj
  rw [Nat.cast_natAbs, Int.cast_abs] at h1
  exact_mod_cast h1

/-- At the parameters `twistParam m j` the angle `m t` has cosine `-1` and sine `0`. -/
theorem cos_sin_mul_twistParam {m : ℤ} {j : ℕ} (hj : j < m.natAbs) :
    Real.cos (m * twistParam m j) = -1 ∧ Real.sin (m * twistParam m j) = 0 := by
  have hM : |(m : ℝ)| ≠ 0 := by
    have := cast_add_one_le_abs_of_lt_natAbs hj
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    intro h0
    rw [h0] at this
    linarith
  have hc : Real.cos ((2 * j + 1) * Real.pi) = -1 := by
    have := Real.cos_nat_mul_two_pi_add_pi j
    rw [← this]
    congr 1
    ring
  have hs : Real.sin ((2 * j + 1) * Real.pi) = 0 := by
    have h1 : ((2 : ℝ) * j + 1) * Real.pi = ((2 * j + 1 : ℕ) : ℝ) * Real.pi := by push_cast; ring
    rw [h1, Real.sin_nat_mul_pi]
  rcases abs_choice (m : ℝ) with h | h
  · have e : (m : ℝ) * twistParam m j = (2 * j + 1) * Real.pi := by
      rw [twistParam, h]
      have hm : (m : ℝ) ≠ 0 := by rwa [h] at hM
      field_simp
    rw [e]
    exact ⟨hc, hs⟩
  · have e : (m : ℝ) * twistParam m j = -((2 * j + 1) * Real.pi) := by
      rw [twistParam, h]
      have hm : -(m : ℝ) ≠ 0 := by rwa [h] at hM
      have hm' : (m : ℝ) ≠ 0 := fun h0 => hm (by rw [h0, neg_zero])
      field_simp
    rw [e, Real.cos_neg, Real.sin_neg, hs, neg_zero]
    exact ⟨hc, rfl⟩

/-- The parameters `twistParam m j`, `j < |m|`, lie in the open period interval. -/
theorem twistParam_mem_Ioo {m : ℤ} {j : ℕ} (hj : j < m.natAbs) :
    twistParam m j ∈ Ioo (0 : ℝ) (0 + 2 * Real.pi) := by
  have hj' := cast_add_one_le_abs_of_lt_natAbs hj
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hM : (0 : ℝ) < |(m : ℝ)| := by linarith
  have hpi := Real.pi_pos
  refine ⟨by unfold twistParam; positivity, ?_⟩
  rw [zero_add, twistParam, div_lt_iff₀ hM]
  nlinarith

/-- The parameters `twistParam m j` are distinct for distinct `j`. -/
theorem twistParam_injective {m : ℤ} (hm : m ≠ 0) : Function.Injective (twistParam m) := by
  intro j j' h
  have hM : |(m : ℝ)| ≠ 0 := abs_ne_zero.2 (by exact_mod_cast hm)
  have hpi := Real.pi_ne_zero
  unfold twistParam at h
  rw [div_left_inj' hM] at h
  have h2 : (2 * (j : ℝ) + 1) = 2 * j' + 1 := mul_right_cancel₀ hpi h
  have h3 : (j : ℝ) = j' := by linarith
  exact_mod_cast h3

/-- Every parameter at which the angle `m t` has cosine `-1` is one of the parameters
`twistParam m j`, `j < |m|`, up to periods. -/
theorem exists_twistParam_of_cos_eq_neg_one {m : ℤ} {t : ℝ} (h : Real.cos (m * t) = -1) :
    ∃ j < m.natAbs, ∃ b : ℤ, t = twistParam m j + b * (2 * Real.pi) := by
  have hm0 : m ≠ 0 := by
    rintro rfl
    norm_num at h
  have hMpos : 0 < |m| := abs_pos.2 hm0
  have hMr : ((|m| : ℤ) : ℝ) = |(m : ℝ)| := Int.cast_abs
  have hM : |(m : ℝ)| ≠ 0 := abs_ne_zero.2 (by exact_mod_cast hm0)
  have hcos : Real.cos (|(m : ℝ)| * t) = -1 := by
    rcases abs_choice (m : ℝ) with h' | h'
    · rwa [h']
    · rw [h', neg_mul, Real.cos_neg]
      exact h
  have h1 : Real.cos (|(m : ℝ)| * t - Real.pi) = 1 := by
    rw [Real.cos_sub_pi, hcos, neg_neg]
  obtain ⟨a, ha⟩ := (Real.cos_eq_one_iff _).1 h1
  have hj0 : 0 ≤ a % |m| := Int.emod_nonneg _ hMpos.ne'
  have hj1 : a % |m| < |m| := Int.emod_lt_of_pos _ hMpos
  refine ⟨(a % |m|).toNat, ?_, a / |m|, ?_⟩
  · have hj2 : a % |m| < (m.natAbs : ℤ) := by rwa [Int.natCast_natAbs]
    exact (Int.toNat_lt hj0).2 hj2
  · have hcast : (((a % |m|).toNat : ℕ) : ℝ) = ((a % |m| : ℤ) : ℝ) := by
      have : (((a % |m|).toNat : ℕ) : ℤ) = a % |m| := Int.toNat_of_nonneg hj0
      rw [← this]
      push_cast
      rfl
    have hdiv : (a : ℝ) = |(m : ℝ)| * ((a / |m| : ℤ) : ℝ) + ((a % |m| : ℤ) : ℝ) := by
      have := Int.mul_ediv_add_emod a |m|
      rw [← hMr]
      exact_mod_cast this.symm
    rw [twistParam, hcast]
    have ht : t = (2 * (a : ℝ) + 1) * Real.pi / |(m : ℝ)| := by
      field_simp
      linarith
    rw [ht, hdiv]
    field_simp
    ring

namespace FramedLink

variable {n : ℕ}

/-! ### A thin tube around a framed link -/

/-- **A thin tube around a framed link.**  A point of the link that lies on a short normal
segment issuing from a point of the link, in the direction of the normal part of the field turned
by any angle, is the foot of the segment. -/
theorem exists_pos_forall_eq_add_normalRot (K : FramedLink (EuclideanSpace ℝ (Fin 3)) n) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ (i j : Fin n) (s t x θ : ℝ), |x| ≤ ε₀ →
      K.toFun i s = K.toFun j t + x • normalRot (deriv (K.toFun j) t)
        (normalPart (deriv (K.toFun j) t) (K.framing j t)) θ →
      x = 0 ∧ i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  have hc : ∀ i, ContDiff ℝ 1 fun p : ℝ × ℝ => K.toFun i p.2 := fun i =>
    ((K.toLink.contDiff i).comp contDiff_snd).of_le (by exact_mod_cast le_top)
  have hv : ∀ i, ContDiff ℝ 1 fun p : ℝ × ℝ => normalRot (deriv (K.toFun i) p.2)
      (normalPart (deriv (K.toFun i) p.2) (K.framing i p.2)) (2 * Real.pi * p.1) := fun i =>
    (contDiff_normalRot (m := ∞) ((K.contDiff_deriv_toFun i).comp contDiff_snd)
      ((K.contDiff_normalPart_framing i).comp contDiff_snd) (contDiff_const.mul contDiff_fst)
      (fun p => K.deriv_toFun_ne_zero i p.2)).of_le (by exact_mod_cast le_top)
  obtain ⟨ε₀, hε₀, hband⟩ := NormalBand.exists_pos_band_family
    (c := fun _ i => K.toFun i)
    (v := fun u i t => normalRot (deriv (K.toFun i) t)
      (normalPart (deriv (K.toFun i) t) (K.framing i t)) (2 * Real.pi * u))
    Real.two_pi_pos hc hv (fun _ i => K.toLink.periodic i)
    (fun u i t => by
      show normalRot (deriv (K.toFun i) (t + 2 * Real.pi))
        (normalPart (deriv (K.toFun i) (t + 2 * Real.pi)) (K.framing i (t + 2 * Real.pi))) _ = _
      rw [K.periodic_deriv_toFun i t, K.periodic_framing i t])
    (fun _ _ i j s t h => K.toLink.injective h)
    (fun u _ i t => (LinearIndependent.pair_iff' (K.deriv_toFun_ne_zero i t)).2 fun a h =>
      normalRot_ne_smul (K.deriv_toFun_ne_zero i t) (K.inner_normalPart_framing i t)
        (K.normalPart_framing_ne_zero i t) _ a h.symm)
  refine ⟨ε₀, hε₀, fun i j s t x θ hx h => ?_⟩
  have hpi : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  obtain ⟨θ', hθ', m, rfl⟩ : ∃ θ' ∈ Ico (0 : ℝ) (2 * Real.pi), ∃ m : ℤ,
      θ = θ' + m * (2 * Real.pi) := by
    refine ⟨toIcoMod hpi 0 θ, ?_, toIcoDiv hpi 0 θ, ?_⟩
    · simpa using toIcoMod_mem_Ico hpi 0 θ
    · have h := toIcoMod_add_toIcoDiv_zsmul hpi 0 θ
      rw [zsmul_eq_mul] at h
      exact h.symm
  have hu : θ' / (2 * Real.pi) ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hθ'.1 hpi.le, (div_le_one hpi).2 hθ'.2.le⟩
  have hmul : 2 * Real.pi * (θ' / (2 * Real.pi)) = θ' := by field_simp
  have key := (hband _ hu).1 i j s t 0 x (by simpa using hε₀.le) hx (by
    show K.toFun i s + (0 : ℝ) • _ =
      K.toFun j t + x • normalRot _ _ (2 * Real.pi * (θ' / (2 * Real.pi)))
    rw [hmul, zero_smul, add_zero, h, normalRot_add_int_mul])
  exact ⟨key.2.1.symm, key.1, key.2.2⟩

/-! ### The twist formula -/

/-- **The twist formula, for normal fields.**  For every small `ε > 0`, the Gauss linking integral
of a component of a framed link in `ℝ³` with its push-off by `ε` along the field turned by `k i`
full twists exceeds the linking integral with the push-off along the normal part of the field by
`4π k i`. -/
theorem exists_pos_forall_linkingIntegral_pushoff_twist_sub
    (K : FramedLink (EuclideanSpace ℝ (Fin 3)) n) (k : Fin n → ℤ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ i : Fin n,
      linkingIntegral (K.toFun i) ((K.twist k).pushoff i ε) -
        linkingIntegral (K.toFun i) ((K.twist 0).pushoff i ε) = 4 * Real.pi * k i := by
  obtain ⟨ε₀, hε₀, htube⟩ := K.exists_pos_forall_eq_add_normalRot
  refine ⟨ε₀, hε₀, fun ε hε hεle i => ?_⟩
  have hpi : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  set γ : ℝ → EuclideanSpace ℝ (Fin 3) := K.toFun i with hγdef
  set T : ℝ → EuclideanSpace ℝ (Fin 3) := fun t => deriv (K.toFun i) t with hTdef
  set ν : ℝ → EuclideanSpace ℝ (Fin 3) := fun t => normalPart (T t) (K.framing i t) with hνdef
  set q : ℝ → EuclideanSpace ℝ (Fin 3) := fun t => normalQuarter (T t) (ν t) with hqdef
  set m : ℤ := k i with hmdef
  set W : ℝ → EuclideanSpace ℝ (Fin 3) := fun t =>
    Real.cos (m * t) • ν t + Real.sin (m * t) • q t with hWdef
  have hT0 : ∀ t, T t ≠ 0 := fun t => K.deriv_toFun_ne_zero i t
  have hνT : ∀ t, ⟪ν t, T t⟫_ℝ = 0 := fun t => K.inner_normalPart_framing i t
  have hν0 : ∀ t, ν t ≠ 0 := fun t => K.normalPart_framing_ne_zero i t
  have hγs : ContDiff ℝ ∞ γ := K.toLink.contDiff i
  have hTs : ContDiff ℝ ∞ T := K.contDiff_deriv_toFun i
  have hνs : ContDiff ℝ ∞ ν := K.contDiff_normalPart_framing i
  have hqs : ContDiff ℝ ∞ q := contDiff_normalQuarter hTs hνs hT0
  have hWs : ContDiff ℝ ∞ W :=
    ((Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)).smul hνs).add
      ((Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).smul hqs)
  have hγp : Function.Periodic γ (2 * Real.pi) := K.toLink.periodic i
  have hTp : Function.Periodic T (2 * Real.pi) := K.periodic_deriv_toFun i
  have hνp : Function.Periodic ν (2 * Real.pi) := fun t => by
    simp only [hνdef, hTp t, K.periodic_framing i t]
  have hqp : Function.Periodic q (2 * Real.pi) := fun t => by
    simp only [hqdef, hTp t, hνp t]
  have hWp : Function.Periodic W (2 * Real.pi) := fun t => by
    have e : (m : ℝ) * (t + 2 * Real.pi) = m * t + m * (2 * Real.pi) := by ring
    simp only [hWdef, hνp t, hqp t, e, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
  -- the two push-offs
  have hpush1 : (K.twist k).pushoff i ε = fun t => γ t + ε • W t := by
    funext t
    rfl
  have hpush0 : (K.twist 0).pushoff i ε = fun t => γ t + ε • ν t := by
    funext t
    show K.toFun i t + ε • turnedField K (fun i t => ((0 : Fin n → ℤ) i : ℝ) * t) i t = _
    simp only [turnedField, Pi.zero_apply, Int.cast_zero, zero_mul, normalRot_zero]
    rfl
  -- the family
  set g₁ : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) := fun _ s => γ s with hg₁
  set g₂ : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) := fun u t =>
    γ t + ε • ((1 / 2 - u) • ν t + (1 / 2 + u) • W t) with hg₂
  have h₁ : ContDiff ℝ 2 (fun p : ℝ × ℝ => g₁ p.1 p.2) :=
    (hγs.comp contDiff_snd).of_le ENat.LEInfty.out
  have h₂ : ContDiff ℝ 2 (fun p : ℝ × ℝ => g₂ p.1 p.2) := by
    have h : ContDiff ℝ ∞ (fun p : ℝ × ℝ => g₂ p.1 p.2) :=
      (hγs.comp contDiff_snd).add
        ((((contDiff_const.sub contDiff_fst).smul (hνs.comp contDiff_snd)).add
          ((contDiff_const.add contDiff_fst).smul (hWs.comp contDiff_snd))).const_smul ε)
    exact h.of_le ENat.LEInfty.out
  have hp₁ : ∀ u s, g₁ u (s + 2 * Real.pi) = g₁ u s := fun _ s => hγp s
  have hp₂ : ∀ u t, g₂ u (t + 2 * Real.pi) = g₂ u t := fun u t => by
    simp only [hg₂, hγp t, hνp t, hWp t]
  have hb1 : g₂ (1 / 2) = (K.twist k).pushoff i ε := by
    rw [hpush1]
    funext t
    simp only [hg₂]
    norm_num
  have ha1 : g₂ (-(1 / 2)) = (K.twist 0).pushoff i ε := by
    rw [hpush0]
    funext t
    simp only [hg₂]
    norm_num
  -- the crossings
  set S : Finset (ℝ × ℝ) :=
    (Finset.range m.natAbs).image fun j => (twistParam m j, twistParam m j) with hSdef
  have hWat : ∀ j < m.natAbs, W (twistParam m j) = -ν (twistParam m j) := by
    intro j hj
    obtain ⟨hc, hs⟩ := cos_sin_mul_twistParam hj
    simp only [hWdef, hc, hs]
    module
  have hSq : ∀ p ∈ S,
      p.1 ∈ Ioo (0 : ℝ) (0 + 2 * Real.pi) ∧ p.2 ∈ Ioo (0 : ℝ) (0 + 2 * Real.pi) := by
    intro p hp
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hp
    exact ⟨twistParam_mem_Ioo (Finset.mem_range.1 hj), twistParam_mem_Ioo (Finset.mem_range.1 hj)⟩
  have hS : ∀ p ∈ S, g₁ 0 p.1 = g₂ 0 p.2 := by
    intro p hp
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hp
    simp only [hg₁, hg₂, hWat j (Finset.mem_range.1 hj)]
    module
  have honly : ∀ u ∈ Icc (-(1 / 2) : ℝ) (1 / 2), ∀ s t, g₁ u s = g₂ u t → u = 0 ∧
      ∃ p ∈ S, (∃ a : ℤ, s = p.1 + a * (2 * Real.pi)) ∧ (∃ b : ℤ, t = p.2 + b * (2 * Real.pi)) := by
    intro u hu s t h
    set A : ℝ := (1 / 2 - u) + (1 / 2 + u) * Real.cos (m * t) with hA
    set B : ℝ := (1 / 2 + u) * Real.sin (m * t) with hB
    have hV : (1 / 2 - u) • ν t + (1 / 2 + u) • W t = A • ν t + B • q t := by
      simp only [hWdef, hA, hB]
      module
    obtain ⟨r, θ, hr, hr2, hAr, hBr⟩ := exists_polar A B
    have hV' : A • ν t + B • q t = r • normalRot (T t) (ν t) θ := by
      rw [hAr, hBr, normalRot]
      module
    have hcs := Real.sin_sq_add_cos_sq (m * t)
    have hc1 := Real.cos_le_one (m * t)
    have hr1 : r ≤ 1 := by
      have hpp : 0 ≤ (1 / 2 - u) * (1 / 2 + u) :=
        mul_nonneg (by linarith [hu.2]) (by linarith [hu.1])
      have h2 : r ^ 2 = 1 - 2 * ((1 / 2 - u) * (1 / 2 + u)) * (1 - Real.cos (m * t)) := by
        rw [hr2, hA, hB]
        linear_combination (1 / 2 + u) ^ 2 * hcs
      have h3 : r ^ 2 ≤ 1 := by
        rw [h2]
        have := mul_nonneg hpp (sub_nonneg.2 hc1)
        linarith
      by_contra hcon
      have h4 : 1 < r := not_le.1 hcon
      have h5 : 1 < r ^ 2 := by
        have := mul_lt_mul_of_pos_right h4 (lt_trans one_pos h4)
        rw [one_mul] at this
        rw [sq]
        exact lt_trans h4 this
      exact absurd h3 (not_le.2 h5)
    have h' : K.toFun i s = K.toFun i t + (ε * r) • normalRot (deriv (K.toFun i) t)
        (normalPart (deriv (K.toFun i) t) (K.framing i t)) θ := by
      have h0 : γ s = γ t + ε • ((1 / 2 - u) • ν t + (1 / 2 + u) • W t) := h
      rw [hV, hV', smul_smul] at h0
      exact h0
    have hx : |ε * r| ≤ ε₀ := by
      rw [abs_of_nonneg (mul_nonneg hε.le hr)]
      have := mul_le_mul_of_nonneg_left hr1 hε.le
      rw [mul_one] at this
      exact this.trans hεle
    obtain ⟨hx0, -, a, ha⟩ := htube i i s t (ε * r) θ hx h'
    have hr0 : r = 0 := by
      rcases mul_eq_zero.1 hx0 with h0 | h0
      · exact absurd h0 hε.ne'
      · exact h0
    have hA0 : A = 0 := by rw [hAr, hr0, zero_mul]
    have hB0 : B = 0 := by rw [hBr, hr0, zero_mul]
    have hsin : Real.sin (m * t) = 0 := by
      rcases mul_eq_zero.1 hB0 with h0 | h0
      · exfalso
        have hu' : u = -(1 / 2) := by linarith
        rw [hA, hu'] at hA0
        norm_num at hA0
      · exact h0
    have hcos : Real.cos (m * t) = -1 := by
      have h2 : Real.cos (m * t) ^ 2 = 1 := by
        linear_combination hcs - Real.sin (m * t) * hsin
      have h3 : (Real.cos (m * t) - 1) * (Real.cos (m * t) + 1) = 0 := by
        linear_combination h2
      rcases mul_eq_zero.1 h3 with h0 | h0
      · exfalso
        have h4 : Real.cos (m * t) = 1 := by linarith
        rw [hA, h4] at hA0
        norm_num at hA0
      · linarith
    have hu0 : u = 0 := by
      rw [hA, hcos] at hA0
      linarith
    obtain ⟨j, hj, b, hb⟩ := exists_twistParam_of_cos_eq_neg_one hcos
    refine ⟨hu0, (twistParam m j, twistParam m j),
      Finset.mem_image.2 ⟨j, Finset.mem_range.2 hj, rfl⟩, ⟨a + b, ?_⟩, ⟨b, hb⟩⟩
    push_cast
    linarith
  -- the triple products at the crossings
  have hval : ∀ j < m.natAbs,
      tripleProduct (deriv (g₁ 0) (twistParam m j)) (deriv (g₂ 0) (twistParam m j))
        (deriv (fun v => g₁ v (twistParam m j)) 0 - deriv (fun v => g₂ v (twistParam m j)) 0)
        = ε ^ 2 * m * (‖T (twistParam m j)‖ * ⟪ν (twistParam m j), ν (twistParam m j)⟫_ℝ) := by
    intro j hj
    obtain ⟨hc, hs⟩ := cos_sin_mul_twistParam hj
    set t : ℝ := twistParam m j with ht
    have hγd : HasDerivAt γ (T t) t := (hγs.differentiable (by simp)).differentiableAt.hasDerivAt
    have hνd : HasDerivAt ν (deriv ν t) t :=
      (hνs.differentiable (by simp)).differentiableAt.hasDerivAt
    have hqd : HasDerivAt q (deriv q t) t :=
      (hqs.differentiable (by simp)).differentiableAt.hasDerivAt
    have hcd : HasDerivAt (fun x : ℝ => Real.cos (m * x)) (-Real.sin (m * t) * m) t := by
      simpa using ((hasDerivAt_id t).const_mul (m : ℝ)).cos
    have hsd : HasDerivAt (fun x : ℝ => Real.sin (m * x)) (Real.cos (m * t) * m) t := by
      simpa using ((hasDerivAt_id t).const_mul (m : ℝ)).sin
    have hWd : HasDerivAt W (Real.cos (m * t) • deriv ν t + (-Real.sin (m * t) * m) • ν t +
        (Real.sin (m * t) • deriv q t + (Real.cos (m * t) * m) • q t)) t :=
      (hcd.smul hνd).add (hsd.smul hqd)
    have hg : HasDerivAt (g₂ 0) (T t + ε • ((1 / 2 - 0 : ℝ) • deriv ν t + (1 / 2 + 0 : ℝ) •
        (Real.cos (m * t) • deriv ν t + (-Real.sin (m * t) * m) • ν t +
          (Real.sin (m * t) • deriv q t + (Real.cos (m * t) * m) • q t)))) t :=
      hγd.add (((hνd.const_smul (1 / 2 - 0 : ℝ)).add (hWd.const_smul (1 / 2 + 0 : ℝ))).const_smul ε)
    have d2 : deriv (g₂ 0) t = T t + (-(ε * m / 2)) • q t := by
      rw [hg.deriv, hc, hs]
      module
    have d1 : deriv (g₁ 0) t = T t := rfl
    have d3 : deriv (fun v => g₁ v t) 0 = 0 := deriv_const _ _
    have e1 : HasDerivAt (fun v : ℝ => (1 / 2 - v) • ν t) ((-1 : ℝ) • ν t) 0 :=
      ((hasDerivAt_id (0 : ℝ)).const_sub (1 / 2)).smul_const (ν t)
    have e2 : HasDerivAt (fun v : ℝ => (1 / 2 + v) • W t) ((1 : ℝ) • W t) 0 :=
      ((hasDerivAt_id (0 : ℝ)).const_add (1 / 2)).smul_const (W t)
    have e3 : HasDerivAt (fun v => g₂ v t) (ε • ((-1 : ℝ) • ν t + (1 : ℝ) • W t)) 0 :=
      ((e1.add e2).const_smul ε).const_add (γ t)
    have d4 : deriv (fun v => g₂ v t) 0 = (-(2 * ε)) • ν t := by
      rw [e3.deriv, hWat j hj]
      module
    have d5 : (0 : EuclideanSpace ℝ (Fin 3)) - (-(2 * ε)) • ν t = (2 * ε) • ν t := by module
    rw [d1, d2, d3, d4, d5, tripleProduct_add_smul_smul,
      tripleProduct_normalQuarter (hT0 t) (hνT t)]
    ring
  have hpos : ∀ t, 0 < ‖T t‖ * ⟪ν t, ν t⟫_ℝ := fun t =>
    mul_pos (norm_pos_iff.2 (hT0 t)) (real_inner_self_pos.2 (hν0 t))
  have hD : ∀ p ∈ S, tripleProduct (deriv (g₁ 0) p.1) (deriv (g₂ 0) p.2)
      (deriv (fun v => g₁ v p.1) 0 - deriv (fun v => g₂ v p.2) 0) ≠ 0 := by
    intro p hp
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hp
    have hj' := Finset.mem_range.1 hj
    have hm0 : (m : ℝ) ≠ 0 := by
      have : m ≠ 0 := fun h0 => by rw [h0] at hj'; exact Nat.not_lt_zero _ hj'
      exact_mod_cast this
    show tripleProduct (deriv (g₁ 0) (twistParam m j)) (deriv (g₂ 0) (twistParam m j))
      (deriv (fun v => g₁ v (twistParam m j)) 0 - deriv (fun v => g₂ v (twistParam m j)) 0) ≠ 0
    rw [hval j hj']
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hε.ne') hm0) (hpos _).ne'
  have key := linkingIntegral_sub_eq_of_crossings (a := -(1 / 2)) (b := 1 / 2) (x₀ := 0) (y₀ := 0)
    (by norm_num) (by norm_num) h₁ h₂ hp₁ hp₂ S hSq hS honly hD
  have hsum : ∑ p ∈ S, Real.sign (tripleProduct (deriv (g₁ 0) p.1) (deriv (g₂ 0) p.2)
      (deriv (fun v => g₁ v p.1) 0 - deriv (fun v => g₂ v p.2) 0)) = (m : ℝ) := by
    rcases eq_or_ne m 0 with hm0 | hm0
    · have hS0 : S = ∅ := by rw [hSdef, hm0]; rfl
      rw [hS0, Finset.sum_empty, hm0, Int.cast_zero]
    · have hinj : ∀ x ∈ Finset.range m.natAbs, ∀ y ∈ Finset.range m.natAbs,
          (twistParam m x, twistParam m x) = (twistParam m y, twistParam m y) → x = y :=
        fun x _ y _ h => twistParam_injective hm0 (congrArg Prod.fst h)
      have hterm : ∀ j ∈ Finset.range m.natAbs,
          Real.sign (tripleProduct (deriv (g₁ 0) (twistParam m j, twistParam m j).1)
            (deriv (g₂ 0) (twistParam m j, twistParam m j).2)
            (deriv (fun v => g₁ v (twistParam m j, twistParam m j).1) 0 -
              deriv (fun v => g₂ v (twistParam m j, twistParam m j).2) 0)) = Real.sign m := by
        intro j hj
        show Real.sign (tripleProduct (deriv (g₁ 0) (twistParam m j))
          (deriv (g₂ 0) (twistParam m j)) (deriv (fun v => g₁ v (twistParam m j)) 0 -
            deriv (fun v => g₂ v (twistParam m j)) 0)) = _
        rw [hval j (Finset.mem_range.1 hj)]
        have hP := hpos (twistParam m j)
        have hε2 : 0 < ε ^ 2 := pow_pos hε 2
        rcases lt_or_gt_of_ne (show (m : ℝ) ≠ 0 by exact_mod_cast hm0) with hneg | hpos'
        · rw [Real.sign_of_neg hneg, Real.sign_of_neg]
          exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hε2 hneg) hP
        · rw [Real.sign_of_pos hpos', Real.sign_of_pos]
          exact mul_pos (mul_pos hε2 hpos') hP
      rw [hSdef, Finset.sum_image hinj, Finset.sum_congr rfl hterm, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul, Nat.cast_natAbs, Int.cast_abs]
      rcases lt_or_gt_of_ne (show (m : ℝ) ≠ 0 by exact_mod_cast hm0) with hneg | hpos'
      · rw [Real.sign_of_neg hneg, abs_of_neg hneg]
        ring
      · rw [Real.sign_of_pos hpos', abs_of_pos hpos', mul_one]
  rw [hsum, hb1, ha1] at key
  exact key

/-- **The twist formula.**  For every small `ε > 0`, adding `k i` full twists to the field of a
framed link in `ℝ³` raises the Gauss linking integral of the component `i` with its push-off by
`ε` along the field by `4π k i`: each twist changes the self-linking number by one. -/
theorem exists_pos_forall_linkingIntegral_pushoff_twist
    (K : FramedLink (EuclideanSpace ℝ (Fin 3)) n) (k : Fin n → ℤ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ i : Fin n,
      linkingIntegral (K.toFun i) ((K.twist k).pushoff i ε) =
        linkingIntegral (K.toFun i) (K.pushoff i ε) + 4 * Real.pi * k i := by
  obtain ⟨ε₁, hε₁, h1⟩ := K.exists_pos_forall_linkingIntegral_pushoff_twist_sub k
  obtain ⟨ε₂, hε₂, h2⟩ := K.isotopic_twist_zero.exists_pos_forall_linkingIntegral_pushoff_eq
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun ε hε hεle i => ?_⟩
  have e1 := h1 ε hε (hεle.trans (min_le_left _ _)) i
  have e2 : linkingIntegral (K.toFun i) (K.pushoff i ε) =
      linkingIntegral (K.toFun i) ((K.twist 0).pushoff i ε) :=
    h2 ε hε (hεle.trans (min_le_right _ _)) i
  rw [e2]
  linarith

/-! ### Framed isotopy and the self-linking integral -/

/-- **Framed links on isotopic links with equal self-linking numbers are isotopic.**  Let `K` and
`K'` be framed links in `ℝ³` whose links are isotopic, and suppose that for all small `ε > 0`
the Gauss linking integrals of the components with their push-offs by `ε` along the fields agree.
Then `K` and `K'` are isotopic as framed links. -/
theorem isotopic_of_isotopic_toLink_of_linkingIntegral_eq
    {K K' : FramedLink (EuclideanSpace ℝ (Fin 3)) n} (h : K.toLink.IsotopicB K'.toLink)
    (hlk : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ i : Fin n,
      linkingIntegral (K.toFun i) (K.pushoff i ε) =
        linkingIntegral (K'.toFun i) (K'.pushoff i ε)) : K.IsotopicB K' := by
  obtain ⟨K'', hK'', hiso⟩ := K.exists_isotopic_of_link_isotopic h
  obtain ⟨k, hk⟩ := K''.exists_isotopic_twist K' fun i t => by rw [hK'']
  have hKk : K.IsotopicB (K'.twist k) := hiso.trans hk
  obtain ⟨ε₁, hε₁, h1⟩ := hKk.exists_pos_forall_linkingIntegral_pushoff_eq
  obtain ⟨ε₂, hε₂, h2⟩ := K'.exists_pos_forall_linkingIntegral_pushoff_twist k
  obtain ⟨ε₃, hε₃, h3⟩ := hlk
  set ε := min ε₁ (min ε₂ ε₃) with hε
  have hε0 : 0 < ε := lt_min hε₁ (lt_min hε₂ hε₃)
  have hk0 : k = 0 := by
    funext i
    have e1 : linkingIntegral (K.toFun i) (K.pushoff i ε) =
        linkingIntegral (K'.toFun i) ((K'.twist k).pushoff i ε) :=
      h1 ε hε0 (min_le_left _ _) i
    have e2 := h2 ε hε0 ((min_le_right _ _).trans (min_le_left _ _)) i
    have e3 := h3 ε hε0 ((min_le_right _ _).trans (min_le_right _ _)) i
    rw [e2, e3] at e1
    have hpi : (4 * Real.pi : ℝ) ≠ 0 := by positivity
    have e4 : (4 * Real.pi : ℝ) * k i = 4 * Real.pi * (0 : ℤ) := by
      rw [Int.cast_zero, mul_zero]
      linarith
    exact_mod_cast mul_left_cancel₀ hpi e4
  rw [hk0] at hKk
  exact hKk.trans K'.isotopic_twist_zero.symm

/-- **Framed isotopy is isotopy of the links together with equality of the self-linking
numbers.**  Two framed links in `ℝ³` are isotopic as framed links exactly when their links are
isotopic and, for all small `ε > 0`, the Gauss linking integrals of the components with their
push-offs by `ε` along the fields agree. -/
theorem isotopic_iff_toLink_and_linkingIntegral_eq
    {K K' : FramedLink (EuclideanSpace ℝ (Fin 3)) n} :
    K.IsotopicB K' ↔ K.toLink.IsotopicB K'.toLink ∧
      ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ i : Fin n,
        linkingIntegral (K.toFun i) (K.pushoff i ε) =
          linkingIntegral (K'.toFun i) (K'.pushoff i ε) :=
  ⟨fun h => ⟨h.toLink, h.exists_pos_forall_linkingIntegral_pushoff_eq⟩,
    fun h => isotopic_of_isotopic_toLink_of_linkingIntegral_eq h.1 h.2⟩

end FramedLink

end Knot

namespace Diagram

namespace PlaneDiagram

/-- **Blackboard framed knots are classified by the knot and the writhe.**  Let the knot diagrams
`D₁`, `D₂` be the vertical projections of the knots of the framed knots `K₁`, `K₂`, whose fields
are horizontal and perpendicular to the knots.  Then `K₁` and `K₂` are isotopic as framed knots
exactly when their knots are isotopic and the two diagrams have the same writhe. -/
theorem IsProjectionOf.framed_isotopic_iff_toLink_and_writhe_eq {D₁ D₂ : PlaneDiagram 1}
    {K₁ K₂ : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1} (h₁ : D₁.IsProjectionOf K₁.toLink)
    (hK₁ : ∀ i t, K₁.framing i t 2 = 0 ∧ inner ℝ (K₁.framing i t) (deriv (K₁.toFun i) t) = 0)
    (h₂ : D₂.IsProjectionOf K₂.toLink)
    (hK₂ : ∀ i t, K₂.framing i t 2 = 0 ∧ inner ℝ (K₂.framing i t) (deriv (K₂.toFun i) t) = 0) :
    K₁.IsotopicB K₂ ↔ K₁.toLink.IsotopicB K₂.toLink ∧ D₁.writhe = D₂.writhe := by
  refine ⟨fun h => ⟨h.toLink, h₁.writhe_eq_of_framed_isotopic hK₁ h₂ hK₂ h⟩, fun h => ?_⟩
  obtain ⟨ε₁, hε₁, e1⟩ := h₁.exists_pos_linkingIntegral_pushoff hK₁
  obtain ⟨ε₂, hε₂, e2⟩ := h₂.exists_pos_linkingIntegral_pushoff hK₂
  refine Knot.FramedLink.isotopic_of_isotopic_toLink_of_linkingIntegral_eq h.1
    ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun ε hε hle i => ?_⟩
  rw [Subsingleton.elim i 0, e1 ε hε (hle.trans (min_le_left _ _)),
    e2 ε hε (hle.trans (min_le_right _ _)), h.2]

end PlaneDiagram

end Diagram
