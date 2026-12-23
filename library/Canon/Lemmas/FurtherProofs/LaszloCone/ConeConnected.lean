/-
The harmonic velocities with trivial infinitesimal stabiliser and zero moment form a connected set.
-/
import Canon.Lemmas.FurtherProofs.LaszloCone.Polarised
import Canon.Lemmas.FurtherProofs.LaszloCone.RealForm

/-!
# The cone of a tuple is connected

The harmonic velocities with values in `su(n)` are the parts in `su(n)` of the positive complex
ones.  Those with trivial infinitesimal stabiliser and zero moment come from the stable positive
velocities with zero moment, which form a connected set.

## Main results

* `LaszloCone.cone_eq_image`: the cone as the image of these positive velocities.
* `LaszloCone.isConnected_cone`: the cone is connected.
-/

open Matrix FlatConnection FurtherTheory.Faithful
open scoped ComplexOrder InnerProductSpace ComplexConjugate

noncomputable section

namespace LaszloCone

attribute [local instance high] InnerProductSpace.toInner

variable {g n : ℕ} {a : Tuple g n} {A B : Matrix (Fin n) (Fin n) ℂ}

/-- The conjugation of the harmonic velocities is additive. -/
theorem harmonicConj_add (u v : complexHarmonic a) :
    harmonicConj a (u + v) = harmonicConj a u + harmonicConj a v := Subtype.ext (by
  show -adj (u.1 + v.1) = -adj u.1 + -adj v.1
  rw [adj_add, neg_add])

/-- The conjugation of the harmonic velocities is an involution. -/
theorem harmonicConj_harmonicConj (u : complexHarmonic a) :
    harmonicConj a (harmonicConj a u) = u := Subtype.ext (by
  show -adj (-adj u.1) = u.1
  rw [adj_neg, adj_adj, neg_neg])

/-- The conjugation of the harmonic velocities is antiunitary. -/
theorem inner_harmonicConj (u v : complexHarmonic a) :
    ⟪harmonicConj a u, harmonicConj a v⟫_ℂ = ⟪v, u⟫_ℂ := by
  show ⟪-adj u.1, -adj v.1⟫_ℂ = ⟪v.1, u.1⟫_ℂ
  rw [inner_neg_neg, inner_adj]

/-- The conjugation of the harmonic velocities is antilinear. -/
theorem harmonicConj_smul (c : ℂ) (u : complexHarmonic a) :
    harmonicConj a (c • u) = conj c • harmonicConj a u := Subtype.ext (by
  show -adj (c • u.1) = conj c • -adj u.1
  rw [adj_smul, smul_neg])

/-- The positive part is orthogonal to its conjugate. -/
theorem inner_harmonicConj_eq_zero {u v : complexHarmonic a} (hu : u ∈ positivePart (cupOperator a))
    (hv : v ∈ positivePart (cupOperator a)) : ⟪harmonicConj a u, v⟫_ℂ = 0 :=
  inner_conj_eq_zero harmonicConj_harmonicConj inner_harmonicConj harmonicConj_smul
    cupOperator_harmonicConj isSymmetric_cupOperator hu hv

/-- The cup product of the parts of two positive velocities. -/
theorem velocityCup_add_harmonicConj (u v : Polarised a) :
    velocityCup a (Polarised.val a u + harmonicConj a (Polarised.val a u)).1
      (Polarised.val a v + harmonicConj a (Polarised.val a v)).1 =
        ((-2 * (⟪u, v⟫_ℂ).im : ℝ) : ℂ) := by
  have hT : cupOperator a (Polarised.val a u) ∈ positivePart (cupOperator a) :=
    map_mem_positivePart (L' := cupOperator a) isSymmetric_cupOperator (fun _ => rfl) u.val_mem
  have h1 : adj (Polarised.val a u + harmonicConj a (Polarised.val a u)).1 =
      -(Polarised.val a u + harmonicConj a (Polarised.val a u)).1 := by
    show adj ((Polarised.val a u).1 + -adj (Polarised.val a u).1) =
      -((Polarised.val a u).1 + -adj (Polarised.val a u).1)
    rw [adj_add, adj_neg, adj_adj]
    abel
  have h2 := inner_cupOperator (Polarised.val a u + harmonicConj a (Polarised.val a u))
    (Polarised.val a v + harmonicConj a (Polarised.val a v))
  have h3 : ⟪cupOperator a (Polarised.val a u), harmonicConj a (Polarised.val a v)⟫_ℂ = 0 := by
    rw [← inner_conj_symm, inner_harmonicConj_eq_zero v.val_mem hT, map_zero]
  rw [h1, map_neg, LinearMap.neg_apply, map_add, cupOperator_harmonicConj, inner_add_left,
    inner_add_right, inner_add_right, inner_neg_left, inner_neg_left, inner_harmonicConj,
    inner_harmonicConj_eq_zero hT v.val_mem, h3, ← inner_polarised,
    ← inner_conj_symm (Polarised.val a v), ← inner_polarised, mul_neg, ← neg_eq_iff_eq_neg] at h2
  generalize velocityCup a _ _ = c at h2 ⊢
  obtain rfl : c = Complex.I * (⟪u, v⟫_ℂ - conj ⟪u, v⟫_ℂ) := by
    linear_combination Complex.I * h2 + c * Complex.I_sq
  rw [Complex.sub_conj, mul_left_comm, Complex.I_mul_I]
  push_cast
  ring

/-- The infinitesimal stabiliser commutes with the tuple. -/
theorem mem_centralizer_of_ker (X : LinearMap.ker (orbitMap a)) :
    X.1.1 ∈ Subalgebra.centralizer ℂ (letters a) := by
  have h1 : ∀ x, (a x).1 * X.1.1 = X.1.1 * (a x).1 := fun x => by
    have h2 : suAd n (a x) X.1 = X.1 := (sub_eq_zero.1 (congrFun X.2 x)).symm
    conv_rhs => rw [← h2, coe_suAd, mul_assoc, su_star_mul, mul_one]
  rintro _ ⟨x, rfl | rfl⟩
  · exact h1 x
  · have h2 := congrArg star (h1 x)
    rw [star_mul, star_mul, X.1.2.1, neg_mul, mul_neg, neg_inj] at h2
    exact h2.symm

/-- The infinitesimal stabiliser acts on the parts of the positive velocities. -/
theorem harmonicBracket_realPart (X : LinearMap.ker (orbitMap a)) (v : Polarised a) :
    harmonicBracket X (realPart a (Polarised.val a v)) =
      realPart a (Polarised.val a (bracket (Polarised.incl a) X.1.1 v)) :=
  Subtype.ext (funext fun x => by
    rw [coe_harmonicBracket]
    refine (skewPart_bracket X.1 _).symm.trans (congrArg (skewPart n) ?_)
    exact (isBimodel_incl.apply_bracket (mem_centralizer_of_ker X) v x).symm)

/-- A commutator pairs to zero with the scalar velocities. -/
theorem cup_bracket_smul_one (hA : A ∈ Subalgebra.centralizer ℂ (letters a))
    (u : Fin g × Fin 2 → Matrix (Fin n) (Fin n) ℂ) (σ : Fin g × Fin 2 → ℂ) :
    cup a (fun x => A * u x - u x * A) (fun x => σ x • 1) = 0 := by
  have h1 : (fun x => A * u x - u x * A) = sandwich A 1 u - sandwich 1 A u := funext fun x => by
    simp
  rw [h1, LinearMap.map_sub₂, cup_sandwich hA (one_mem _), cup_sandwich (one_mem _) hA, sub_eq_zero]
  congr 1
  funext x
  simp

/-- The moment of the part of a positive velocity. -/
theorem cupForm_harmonicBracket (X : LinearMap.ker (orbitMap a)) (v : Polarised a) :
    cupForm a (harmonicBracket X (realPart a (Polarised.val a v))).1
      (realPart a (Polarised.val a v)).1 = 2 * (⟪bracket (Polarised.incl a) X.1.1 v, v⟫_ℂ).im := by
  have hX := mem_centralizer_of_ker X
  let u : Fin g × Fin 2 → Matrix (Fin n) (Fin n) ℂ := fun x =>
    Polarised.incl a v x - star (Polarised.incl a v x)
  let σ : Fin g × Fin 2 → ℂ := fun x => Matrix.trace (u x) / n
  have h1 : (fun x => ((realPart a (Polarised.val a v)).1 x).1) = u - fun x => σ x • 1 := rfl
  have h2 : (fun x => ((harmonicBracket X (realPart a (Polarised.val a v))).1 x).1) =
      fun x => X.1.1 * u x - u x * X.1.1 := funext fun x => by
    rw [coe_harmonicBracket, coe_suBracket]
    show X.1.1 * (u x - σ x • 1) - (u x - σ x • 1) * X.1.1 = _
    simp [mul_sub, sub_mul]
  let y := bracket (Polarised.incl a) X.1.1 v
  have h3 : (fun x => X.1.1 * u x - u x * X.1.1) =
      (Polarised.val a y + harmonicConj a (Polarised.val a y)).1 := funext fun x => by
    show _ = Polarised.incl a y x + -star (Polarised.incl a y x)
    rw [isBimodel_incl.apply_bracket hX, star_sub, star_mul, star_mul, X.1.2.1]
    show X.1.1 * (Polarised.incl a v x - star (Polarised.incl a v x)) -
      (Polarised.incl a v x - star (Polarised.incl a v x)) * X.1.1 = _
    noncomm_ring
  have h4 : u = (Polarised.val a v + harmonicConj a (Polarised.val a v)).1 := funext fun x =>
    sub_eq_add_neg _ _
  have h5 := velocityCup_add_harmonicConj (bracket (Polarised.incl a) X.1.1 v) v
  rw [cupForm_eq (harmonicBracket X _).2.1, h1, h2, map_sub, cup_bracket_smul_one hX, sub_zero, h3,
    h4]
  refine (congrArg (fun z : ℂ => -z.re) h5).trans ?_
  simp

/-- Only the elements that commute with a positive velocity fix its part in `su(n)`. -/
theorem bracket_eq_zero {X : LinearMap.ker (orbitMap a)} {v : Polarised a}
    (h : harmonicBracket X (realPart a (Polarised.val a v)) = 0) :
    bracket (Polarised.incl a) X.1.1 v = 0 := by
  rw [harmonicBracket_realPart] at h
  let y := bracket (Polarised.incl a) X.1.1 v
  have h1 : ∀ x, Matrix.trace (Polarised.incl a y x) = 0 := fun x => by
    rw [isBimodel_incl.apply_bracket (mem_centralizer_of_ker X), trace_sub, trace_mul_comm,
      sub_self]
  have h2 : harmonicConj a (Polarised.val a y) = -Polarised.val a y :=
    Subtype.ext (funext fun x => by
      have h3 : (skewPart n (Polarised.incl a y x)).1 = 0 :=
        congrArg Subtype.val (congrFun (congrArg Subtype.val h) x)
      rw [coe_skewPart, trace_sub, star_eq_conjTranspose, trace_conjTranspose, h1, star_zero,
        sub_zero, zero_div, zero_smul, sub_zero, sub_eq_zero] at h3
      exact congrArg Neg.neg h3.symm)
  have h3 := inner_harmonicConj_eq_zero y.val_mem y.val_mem
  rw [h2, inner_neg_left, neg_eq_zero, inner_self_eq_zero] at h3
  exact Polarised.val_injective (h3.trans (map_zero _).symm)

/-- The Hermitian matrices that commute with the tuple come from the infinitesimal stabiliser. -/
theorem exists_ker (hA : A ∈ Subalgebra.centralizer ℂ (letters a)) (hAs : IsSelfAdjoint A) :
    ∃ X : LinearMap.ker (orbitMap a), ∃ c : ℂ, X.1.1 = Complex.I • A - c • 1 := by
  have h1 : orbitMap a (skewPart n (Complex.I • A)) = 0 := funext fun x => by
    have h2 : wordAd a (FreeGroup.of x) (Complex.I • A) = Complex.I • A := by
      rw [map_smul, wordAd_apply, (commute_lift hA _).eq, mul_assoc, su_mul_star, mul_one]
    rw [← skewPart_conjugationVelocity]
    show skewPart n (Complex.I • A - wordAd a (FreeGroup.of x) (Complex.I • A)) = 0
    rw [h2, sub_self, map_zero]
  refine ⟨⟨(2 : ℝ)⁻¹ • skewPart n (Complex.I • A), by
    rw [LinearMap.mem_ker, map_smul, h1, smul_zero]⟩,
    (2 : ℝ)⁻¹ • (Matrix.trace (Complex.I • A - star (Complex.I • A)) / n), ?_⟩
  show (2 : ℝ)⁻¹ • (skewPart n (Complex.I • A)).1 = _
  have h3 : Complex.I • A - star (Complex.I • A) = (2 : ℝ) • (Complex.I • A) := by
    rw [star_smul, hAs.star_eq, two_smul, Complex.star_def, Complex.conj_I, neg_smul,
      sub_neg_eq_add]
  rw [coe_skewPart, smul_sub, h3, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul, smul_assoc]

/-- The commutator with an element of the infinitesimal stabiliser. -/
theorem bracket_eq_smul {X : LinearMap.ker (orbitMap a)} {c : ℂ}
    (hA : A ∈ Subalgebra.centralizer ℂ (letters a)) (hX : X.1.1 = Complex.I • A - c • 1)
    (v : Polarised a) :
    bracket (Polarised.incl a) X.1.1 v = Complex.I • bracket (Polarised.incl a) A v :=
  isBimodel_incl.injective (funext fun x => by
    rw [isBimodel_incl.apply_bracket (mem_centralizer_of_ker X), map_smul, Pi.smul_apply,
      isBimodel_incl.apply_bracket hA, hX]
    simp [sub_mul, mul_sub, smul_sub])

/-- The moment of the part of a positive velocity, for a Hermitian matrix. -/
theorem cupForm_eq_re {X : LinearMap.ker (orbitMap a)} {c : ℂ}
    (hA : A ∈ Subalgebra.centralizer ℂ (letters a)) (hX : X.1.1 = Complex.I • A - c • 1)
    (v : Polarised a) : cupForm a (harmonicBracket X (realPart a (Polarised.val a v))).1
      (realPart a (Polarised.val a v)).1 = -2 * (⟪v, bracket (Polarised.incl a) A v⟫_ℂ).re := by
  have h : (⟪v, bracket (Polarised.incl a) A v⟫_ℂ).re =
      (⟪bracket (Polarised.incl a) A v, v⟫_ℂ).re := inner_re_symm (𝕜 := ℂ) _ _
  rw [cupForm_harmonicBracket, bracket_eq_smul hA hX, inner_smul_left, h]
  simp

/-- The part of a stable positive velocity with zero moment lies in the cone. -/
theorem realPart_mem_cone [NeZero n] {v : Polarised a}
    (hv : IsStable (letters a) (Polarised.incl a v))
    (h : ∀ A ∈ Subalgebra.centralizer ℂ (letters a), IsSelfAdjoint A →
      (⟪v, bracket (Polarised.incl a) A v⟫_ℂ).re = 0) :
    realPart a (Polarised.val a v) ∈ cone a := fun X => by
  have hX := mem_centralizer_of_ker X
  refine ⟨?_, fun h0 => ?_⟩
  · have hA : -Complex.I • X.1.1 ∈ Subalgebra.centralizer ℂ (letters a) :=
      Subalgebra.smul_mem _ hX _
    have hAs : IsSelfAdjoint (-Complex.I • X.1.1) := by
      rw [isSelfAdjoint_iff, star_smul, X.1.2.1]
      simp
    rw [cupForm_eq_re (c := 0) hA (by simp [smul_smul]), h _ hA hAs, mul_zero]
  · have h1 := bracket_eq_zero h0
    obtain ⟨c, hc⟩ := hv.exists_eq_smul_one hX fun x => by
      have h2 := isBimodel_incl.apply_bracket hX v x
      rw [h1, map_zero, Pi.zero_apply, eq_comm, sub_eq_zero] at h2
      exact h2.symm
    have h3 := X.1.2.2
    rw [hc, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul, mul_eq_zero] at h3
    have h4 := h3.resolve_right (NeZero.ne _)
    rw [h4, zero_smul] at hc
    exact Subtype.ext (Subtype.ext hc)

/-- Every harmonic velocity with values in `su(n)` is the part of a positive velocity. -/
theorem exists_realPart_eq (hr : ∀ X, wordAd a (FreeGroup.mk (surfaceWord g)) X = X)
    (w : Harmonic a) : ∃ v : Polarised a, realPart a (Polarised.val a v) = w := by
  obtain ⟨v, hv, h⟩ := exists_add_conj harmonicConj_add harmonicConj_harmonicConj
    inner_harmonicConj harmonicConj_smul cupOperator_harmonicConj isSymmetric_cupOperator
    (fun _ => eq_zero_of_cupOperator hr) (w := ⟨w.velocity, w.velocity_mem⟩)
    (Subtype.ext (funext fun x => neg_eq_iff_eq_neg.2 (w.1 x).2.1))
  have h1 : realPart a (harmonicConj a v) = realPart a v := Subtype.ext (funext fun x =>
    Subtype.ext (by
      show (skewPart n (-star (v.1 x))).1 = (skewPart n (v.1 x)).1
      rw [coe_skewPart, coe_skewPart, star_neg, star_star, neg_sub_neg]))
  refine ⟨⟨v, hv⟩, smul_right_injective _ (two_ne_zero (α := ℝ)) ?_⟩
  show (2 : ℝ) • realPart a v = (2 : ℝ) • w
  rw [← realPart_velocity w, h, map_add, h1, two_smul]

/-- A positive velocity with zero moment that preserves the range of a projection commutes with
it. -/
theorem bracket_eq_zero_of_preserving {P : Matrix (Fin n) (Fin n) ℂ}
    (hPa : P ∈ Subalgebra.centralizer ℂ (letters a)) (hP : IsStarProjection P) {v : Polarised a}
    (hv : v ∈ preserving (Polarised.incl a) P)
    (h : (⟪v, bracket (Polarised.incl a) P v⟫_ℂ).re = 0) : bracket (Polarised.incl a) P v = 0 := by
  have hPa' : 1 - P ∈ Subalgebra.centralizer ℂ (letters a) := sub_mem (one_mem _) hPa
  have h1 : bracket (Polarised.incl a) P v = act (Polarised.incl a) P (1 - P) v :=
    isBimodel_incl.injective (funext fun x => by
      have h2 : (1 - P) * Polarised.incl a v x * P = 0 := congrFun (LinearMap.mem_ker.1 hv) x
      rw [isBimodel_incl.apply_bracket hPa, isBimodel_incl.apply_act hPa hPa', mul_sub, mul_one,
        sub_right_inj, ← sub_eq_zero, ← h2]
      simp only [sub_mul, one_mul])
  have h2 : ⟪v, bracket (Polarised.incl a) P v⟫_ℂ =
      ⟪bracket (Polarised.incl a) P v, bracket (Polarised.incl a) P v⟫_ℂ := by
    rw [h1, isBimodel_incl.inner_act hPa hPa', hP.isSelfAdjoint.star_eq,
      hP.one_sub.isSelfAdjoint.star_eq, isBimodel_incl.act_act hPa hPa' hPa hPa',
      hP.isIdempotentElem.eq, hP.one_sub.isIdempotentElem.eq]
  rw [h2] at h
  exact inner_self_eq_zero.1 (Complex.ext h (inner_self_im (𝕜 := ℂ) _))

/-- A positive velocity whose part lies in the cone is stable and has zero moment. -/
theorem isStable_of_realPart_mem_cone [NeZero n] {v : Polarised a}
    (hw : realPart a (Polarised.val a v) ∈ cone a) :
    IsStable (letters a) (Polarised.incl a v) ∧
      ∀ A ∈ Subalgebra.centralizer ℂ (letters a), IsSelfAdjoint A →
        (⟪v, bracket (Polarised.incl a) A v⟫_ℂ).re = 0 := by
  have hm : ∀ A ∈ Subalgebra.centralizer ℂ (letters a), IsSelfAdjoint A →
      (⟪v, bracket (Polarised.incl a) A v⟫_ℂ).re = 0 := fun A hA hAs => by
    obtain ⟨X, c, hX⟩ := exists_ker hA hAs
    have h1 := (hw X).1
    rw [cupForm_eq_re hA hX] at h1
    exact (mul_eq_zero.1 h1).resolve_left (by norm_num)
  refine ⟨?_, hm⟩
  by_contra hv
  obtain ⟨P, hPa, hP, h0, h1, hvP⟩ := isBimodel_incl.exists_mem_preserving hv
  have h2 := bracket_eq_zero_of_preserving hPa hP hvP (hm P hPa hP.isSelfAdjoint)
  obtain ⟨X, c, hX⟩ := exists_ker hPa hP.isSelfAdjoint
  have h3 : X = 0 := (hw X).2 (by
    rw [harmonicBracket_realPart, bracket_eq_smul hPa hX, h2, smul_zero, map_zero, map_zero])
  have h4 : P = (-Complex.I * c) • 1 := by
    have h5 : Complex.I • P = c • 1 := sub_eq_zero.1 (hX.symm.trans (by rw [h3]; rfl))
    rw [← smul_smul, ← h5, smul_smul]
    simp
  have h5 := hP.isIdempotentElem.eq
  rw [h4] at h5 h0 h1
  rw [smul_mul_smul_comm, mul_one] at h5
  rcases IsIdempotentElem.iff_eq_zero_or_one.1 (smul_left_injective ℂ
    (one_ne_zero (α := Matrix (Fin n) (Fin n) ℂ)) h5) with h6 | h6
  · exact h0 (by rw [h6, zero_smul])
  · exact h1 (by rw [h6, one_smul])

/-- **The cone is the image of the stable positive velocities with zero moment.** -/
theorem cone_eq_image [NeZero n] (hr : ∀ X, wordAd a (FreeGroup.mk (surfaceWord g)) X = X) :
    cone a = (fun v => realPart a (Polarised.val a v)) ''
      {v | IsStable (letters a) (Polarised.incl a v) ∧
        ∀ A ∈ Subalgebra.centralizer ℂ (letters a), IsSelfAdjoint A →
          (⟪v, bracket (Polarised.incl a) A v⟫_ℂ).re = 0} := by
  refine Set.Subset.antisymm (fun w hw => ?_) ?_
  · obtain ⟨v, rfl⟩ := exists_realPart_eq hr w
    exact ⟨v, isStable_of_realPart_mem_cone hw, rfl⟩
  · rintro _ ⟨v, hv, rfl⟩
    exact realPart_mem_cone hv.1 hv.2

/-- **The cone is connected.** -/
theorem isConnected_cone [NeZero n] (hg : 2 ≤ g)
    (hr : ∀ X, wordAd a (FreeGroup.mk (surfaceWord g)) X = X) : IsConnected (cone a) := by
  rw [cone_eq_image hr]
  refine (isBimodel_incl.isConnected_moment (isPathConnected_polarised hg hr).isConnected).image _
    (Continuous.continuousOn ?_)
  exact (realPart a ∘ₗ (Polarised.val a).restrictScalars ℝ).continuous_of_finiteDimensional

end LaszloCone

end
