/-
The complexified Lie algebra of a compact simple group of matrices is simple.
-/
import Canon.Gauge.SimpleGroup
import Canon.Lemmas.FurtherTheory.DifferentialRepresentation
import Canon.Lemmas.Lie.MatrixGroup.ExpChart
import Mathlib.Algebra.Lie.Semisimple.Defs

/-!
# The complexified Lie algebra of a compact simple group

The Lie algebra `𝔤₀` of a compact group of matrices meets `i 𝔤₀` in zero.  An ideal of `𝔤₀ + i 𝔤₀`
other than zero and the whole algebra would make a simple `𝔤₀` a complex Lie algebra.  Then the
conjugations by the exponentials of all complex multiples of an element of `𝔤₀` would be bounded on
the ideal, hence constant by Liouville's theorem, and `𝔤₀` would be commutative.

## Main result

* `Gauge.IsCompactSimplyConnectedSimple.isSimple`: the complexified Lie algebra of a compact,
  simple, simply connected group is simple.
-/

open NormedSpace
open scoped Matrix.Norms.L2Operator

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Gauge

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A matrix commutes with `X` if its conjugates by the exponentials of the complex multiples of `X`
are bounded: by Liouville's theorem they are constant. -/
theorem commute_of_isBounded {X U : Matrix n n ℂ}
    (hb : Bornology.IsBounded (Set.range fun z : ℂ => exp (z • X) * U * exp (z • -X))) :
    X * U = U * X := by
  have hd (Y : Matrix n n ℂ) (z : ℂ) : HasDerivAt (fun z : ℂ => exp (z • Y)) (exp (z • Y) * Y) z :=
    hasDerivAt_exp_smul_const Y z
  have hf (z : ℂ) := ((hd X z).mul_const U).mul (hd (-X) z)
  have hc (z : ℂ) := Differentiable.apply_eq_apply_of_bounded
    (fun z => (hf z).differentiableAt) hb z 0
  have h0 := (hf 0).unique ((hasDerivAt_const (0 : ℂ) _).congr_of_eventuallyEq
    (Filter.Eventually.of_forall hc))
  simpa [sub_eq_zero, ← sub_eq_add_neg] using h0

/-- In the complexified Lie algebra of a compact group, an ideal that meets the Lie algebra of the
group in zero and projects onto it makes the Lie algebra commutative. -/
theorem mul_eq_mul_of_forall_exists_add_mem {G : Submonoid (Matrix n n ℂ)}
    (hG : IsCompact (G : Set (Matrix n n ℂ))) {P : Submodule ℝ (Matrix n n ℂ)}
    (hP : ∀ X, X ∈ P ↔ X ∈ lieAlgebra G) {J : Submodule ℂ (Matrix n n ℂ)}
    (hJ : ∀ X ∈ P, ∀ U ∈ J, X * U - U * X ∈ J) (hJP : ∀ X ∈ P, X ∈ J → X = 0)
    (hPJ : ∀ X ∈ P, ∃ Y ∈ P, X + Complex.I • Y ∈ J) {X Z : Matrix n n ℂ} (hX : X ∈ P)
    (hZ : Z ∈ P) : X * Z = Z * X := by
  have hbr {X Y : Matrix n n ℂ} (hX : X ∈ P) (hY : Y ∈ P) : X * Y - Y * X ∈ P := by
    have : CompleteSpace (Matrix n n ℂ) := FiniteDimensional.complete ℝ _
    exact (hP _).2 (JonesRep.lieSet_bracket_mem hG.isClosed (fun _ ha _ hb => mul_mem ha hb)
      ((hP _).1 hX) ((hP _).1 hY))
  -- the complex structure of the Lie algebra
  have huniq {X Y Y' : Matrix n n ℂ} (hY : Y ∈ P) (hY' : Y' ∈ P) (h : X + Complex.I • Y ∈ J)
      (h' : X + Complex.I • Y' ∈ J) : Y = Y' := by
    have h1 := J.smul_mem (-Complex.I) (J.sub_mem h h')
    have h2 : -Complex.I • (X + Complex.I • Y - (X + Complex.I • Y')) = Y - Y' := by
      rw [add_sub_add_left_eq_sub, ← smul_sub, smul_smul]
      simp
    exact sub_eq_zero.1 (hJP _ (P.sub_mem hY hY') (h2 ▸ h1))
  obtain ⟨Y, hY, hXY⟩ := hPJ X hX
  obtain ⟨W, hW, hZW⟩ := hPJ Z hZ
  have hcomm {X Y Z : Matrix n n ℂ} (hZ : Z ∈ P) (h : X + Complex.I • Y ∈ J) :
      (Z * X - X * Z) + Complex.I • (Z * Y - Y * Z) ∈ J := by
    convert hJ Z hZ _ h using 1
    simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, smul_sub]
    abel
  have h1 := hcomm hX hZW
  have h2 : (X * Z - Z * X) + Complex.I • (Y * Z - Z * Y) ∈ J := by
    convert J.neg_mem (hcomm hZ hXY) using 1
    module
  have h3 : X * W - W * X = Y * Z - Z * Y := huniq (hbr hX hW) (hbr hY hZ) h1 h2
  have h4 : (Y * Z - Z * Y) + Complex.I • -(X * Z - Z * X) ∈ J := by
    convert J.smul_mem (-Complex.I) h1 using 1
    rw [smul_add, smul_smul, ← h3, neg_mul, Complex.I_mul_I, neg_neg, one_smul, smul_neg, neg_smul,
      add_comm]
  have h5 : Y * W - W * Y = -(X * Z - Z * X) :=
    huniq (hbr hY hW) (P.neg_mem (hbr hX hZ)) (hcomm hY hZW) h4
  have h6 : X * Y - Y * X = 0 := by
    refine huniq (X := 0) (hbr hX hY) P.zero_mem ?_ (by simp)
    simpa using hcomm hX hXY
  -- the complex multiples of `X` act on the ideal with bounded exponentials
  set U := Z + Complex.I • W with hU
  have h7 : Commute (Y + Complex.I • X) U := by
    rw [Commute, SemiconjBy, ← sub_eq_zero]
    have : (Y + Complex.I • X) * U - U * (Y + Complex.I • X) = (Y * Z - Z * Y) - (X * W - W * X) +
        Complex.I • ((Y * W - W * Y) + (X * Z - Z * X)) := by
      rw [hU]
      simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, smul_sub, smul_add, smul_smul,
        Complex.I_mul_I, neg_smul, one_smul]
      abel
    rw [this, h3, h5, sub_self, neg_add_cancel, smul_zero, add_zero]
  have h8 : Commute X Y := sub_eq_zero.1 h6
  have h9 : X * U = U * X := by
    refine commute_of_isBounded (((hG.prod hG).image (f := fun p : _ × _ => p.1 * U * p.2)
      (by fun_prop)).isBounded.subset ?_)
    rintro _ ⟨z, rfl⟩
    have hX' := (hP X).1 hX
    have hY' := (hP Y).1 hY
    set V := Y + Complex.I • X with hV
    have hXV : Commute X V := h8.add_right ((Commute.refl X).smul_right _)
    have hYV : Commute Y V := (Commute.refl Y).add_right (h8.symm.smul_right _)
    have hz (z : ℂ) : exp (z • X) = exp (z.re • X) * exp (-z.im • Y) * exp (z.im • V) := by
      rw [← Matrix.exp_add_of_commute _ _ ((h8.smul_left _).smul_right _),
        ← Matrix.exp_add_of_commute _ _ (((hXV.smul_left _).smul_right _).add_left
          ((hYV.smul_left _).smul_right _))]
      congr 1
      conv_lhs => rw [← Complex.re_add_im z, add_smul, mul_smul]
      rw [hV, smul_add, neg_smul, Complex.coe_smul, Complex.coe_smul]
      abel
    set g := exp (z.re • X) * exp (-z.im • Y)
    set h := exp ((-z).re • X) * exp (-(-z).im • Y)
    have h10 : Commute (exp (z.im • V)) (U * h) := by
      refine (h7.smul_left _).exp_left.mul_right (Commute.mul_right ?_ ?_)
      · exact ((hXV.symm.smul_left _).smul_right _).exp
      · exact ((hYV.symm.smul_left _).smul_right _).exp
    have h11 : exp (z.im • V) * exp ((-z).im • V) = 1 := by
      rw [← Matrix.exp_add_of_commute _ _ (((Commute.refl V).smul_left _).smul_right _), ← add_smul]
      simp
    refine ⟨(g, h), ⟨mul_mem (hX' _) (hY' _), mul_mem (hX' _) (hY' _)⟩, ?_⟩
    calc g * U * h = g * (U * h * exp (z.im • V)) * exp ((-z).im • V) := by
          rw [mul_assoc g (_ * _), mul_assoc (U * h), h11, mul_one, mul_assoc]
      _ = exp (z • X) * U * exp (-z • X) := by
          rw [← h10.eq, hz, hz]
          simp only [mul_assoc, g, h]
      _ = _ := by simp only [neg_smul, smul_neg]
  have h12 : Complex.I • (X * W - W * X) = -(X * Z - Z * X) := by
    rw [eq_neg_iff_add_eq_zero, ← sub_eq_zero.2 h9, hU]
    simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, smul_sub]
    abel
  have h13 := FurtherTheory.eq_zero_of_I_smul_mem_lieAlgebra hG ((hP _).1 (hbr hX hW))
    (h12 ▸ (hP _).1 (P.neg_mem (hbr hX hZ)))
  rw [h13, smul_zero, zero_eq_neg, sub_eq_zero] at h12
  exact h12

/-- **The complexified Lie algebra of a compact simple group is simple.** -/
theorem IsCompactSimplyConnectedSimple.isSimple {G : Submonoid (Matrix n n ℂ)}
    (hG : IsCompactSimplyConnectedSimple G) {𝔤 : LieSubalgebra ℂ (Matrix n n ℂ)}
    (h𝔤 : 𝔤.toSubmodule = Submodule.span ℂ (lieAlgebra G)) : LieAlgebra.IsSimple ℂ 𝔤 := by
  obtain ⟨P, hP⟩ := exists_submodule_lieAlgebra hG.isCompact.isClosed
  have hP𝔤 {X : Matrix n n ℂ} (hX : X ∈ P) : X ∈ 𝔤 :=
    h𝔤.ge (Submodule.subset_span ((hP X).1 hX))
  have hbr {X Y : Matrix n n ℂ} (hX : X ∈ P) (hY : Y ∈ P) : X * Y - Y * X ∈ P := by
    have : CompleteSpace (Matrix n n ℂ) := FiniteDimensional.complete ℝ _
    exact (hP _).2 (JonesRep.lieSet_bracket_mem hG.isCompact.isClosed
      (fun _ ha _ hb => mul_mem ha hb) ((hP _).1 hX) ((hP _).1 hY))
  obtain ⟨A, hA, B, hB, hAB⟩ := hG.exists_mul_ne_mul
  refine ⟨fun I => ?_, fun h => hAB (sub_eq_zero.1 (congrArg Subtype.val
    (h.trivial ⟨A, hP𝔤 ((hP A).2 hA)⟩ ⟨B, hP𝔤 ((hP B).2 hB)⟩)))⟩
  let J : Submodule ℂ (Matrix n n ℂ) := I.toSubmodule.map 𝔤.toSubmodule.subtype
  have hJ : ∀ X ∈ P, ∀ U ∈ J, X * U - U * X ∈ J := by
    rintro X hX _ ⟨U, hU, rfl⟩
    exact ⟨_, lie_mem_right ℂ 𝔤 I ⟨X, hP𝔤 hX⟩ U hU, rfl⟩
  have htop (h : ∀ X ∈ lieAlgebra G, X ∈ J) : I = ⊤ := by
    refine eq_top_iff.2 fun U _ => ?_
    obtain ⟨U', hU', h⟩ := Submodule.span_le.2 h (h𝔤.le U.2)
    exact Subtype.ext h ▸ hU'
  have hbot (h : ∀ X ∈ J, X = 0) : I = ⊥ :=
    (LieSubmodule.eq_bot_iff I).2 fun U hU => Subtype.ext (h _ ⟨U, hU, rfl⟩)
  have hdec {U : Matrix n n ℂ} (hU : U ∈ J) : ∃ X ∈ P, ∃ Y ∈ P, X + Complex.I • Y = U := by
    replace hU : U ∈ Submodule.span ℂ (lieAlgebra G) := by
      obtain ⟨U, -, rfl⟩ := hU
      exact h𝔤.le U.2
    induction hU using Submodule.span_induction with
    | mem X hX => exact ⟨X, (hP X).2 hX, 0, P.zero_mem, by simp⟩
    | zero => exact ⟨0, P.zero_mem, 0, P.zero_mem, by simp⟩
    | add U U' _ _ h h' =>
      obtain ⟨X, hX, Y, hY, rfl⟩ := h
      obtain ⟨X', hX', Y', hY', rfl⟩ := h'
      exact ⟨X + X', P.add_mem hX hX', Y + Y', P.add_mem hY hY', by rw [smul_add]; abel⟩
    | smul r U _ h =>
      obtain ⟨X, hX, Y, hY, rfl⟩ := h
      refine ⟨r.re • X - r.im • Y, P.sub_mem (P.smul_mem _ hX) (P.smul_mem _ hY),
        r.im • X + r.re • Y, P.add_mem (P.smul_mem _ hX) (P.smul_mem _ hY), ?_⟩
      ext i j
      simp [Complex.ext_iff]
      constructor <;> ring
  let K := P ⊓ (J.restrictScalars ℝ ⊔ P.map (DistribSMul.toLinearMap ℝ (Matrix n n ℂ) Complex.I))
  have hK : ∀ X ∈ lieAlgebra G, ∀ U ∈ K, X * U - U * X ∈ K := by
    rintro X hX U ⟨hU, hU'⟩
    refine ⟨hbr ((hP X).2 hX) hU, ?_⟩
    obtain ⟨V, hV, _, ⟨Y, hY, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hU'
    refine Submodule.mem_sup.2 ⟨_, hJ X ((hP X).2 hX) V hV, _, ⟨_, hbr ((hP X).2 hX) hY, rfl⟩, ?_⟩
    simp only [DistribSMul.toLinearMap_apply, mul_add, add_mul, mul_smul_comm, smul_mul_assoc,
      smul_sub]
    abel
  have hmem {X Y : Matrix n n ℂ} (hX : X ∈ P) (hY : Y ∈ P) (h : X + Complex.I • Y ∈ J) : X ∈ K :=
    ⟨hX, Submodule.mem_sup.2 ⟨_, h, _, ⟨-Y, P.neg_mem hY, rfl⟩, by simp⟩⟩
  rcases hG.eq_bot_or_eq_of_ideal (P ⊓ J.restrictScalars ℝ) (fun X hX => (hP X).1 hX.1)
    (fun X hX U hU => ⟨hbr ((hP X).2 hX) hU.1, hJ X ((hP X).2 hX) U hU.2⟩) with h | h
  · rcases hG.eq_bot_or_eq_of_ideal K (fun X hX => (hP X).1 hX.1) hK with h' | h'
    · refine .inl (hbot fun U hU => ?_)
      obtain ⟨X, hX, Y, hY, rfl⟩ := hdec hU
      have hX0 : X = 0 := (Submodule.mem_bot ℝ).1 (h' ▸ hmem hX hY hU)
      have hY0 : Y = 0 := (Submodule.mem_bot ℝ).1 <| h' ▸ hmem hY (P.neg_mem hX) (by
        convert J.smul_mem (-Complex.I) hU using 1
        rw [smul_add, smul_smul]
        simp [add_comm])
      rw [hX0, hY0, smul_zero, add_zero]
    · refine absurd (mul_eq_mul_of_forall_exists_add_mem hG.isCompact hP hJ
        (fun X hX hXJ => (Submodule.mem_bot ℝ).1 (h ▸ ⟨hX, hXJ⟩)) (fun X hX => ?_) ((hP A).2 hA)
        ((hP B).2 hB)) hAB
      obtain ⟨V, hV, _, ⟨Y, hY, rfl⟩, rfl⟩ := Submodule.mem_sup.1 (h'.ge ((hP X).1 hX)).2
      exact ⟨-Y, P.neg_mem hY, by simpa using hV⟩
  · exact .inr (htop fun X hX => (h.ge hX).2)

end Gauge
