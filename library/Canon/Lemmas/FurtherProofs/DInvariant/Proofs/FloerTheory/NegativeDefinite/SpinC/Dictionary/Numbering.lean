import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.SpinCFour.RestrictionUnique
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.AlgebraicGeometry.EllipticCurve.Jacobian.Basic
import Mathlib.Combinatorics.SimpleGraph.Regularity.Bound
import Mathlib.Data.Rat.Star
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.Tactic.Replace

/-!
# The numbering of the structures over one structure

To every structure `s` of a two-handle let a number `Λ` be attached with `a c₁(s)² = -Λ²` for one
positive `a`, such that two structures over one structure `t` of the incoming end have numbers
differing by an even integer and are equal when the numbers are.  Numbering the structures over
`t` by half this difference gives their outgoing restrictions `T k` and degrees `R k`, with
finitely many `R k` above any number, and structures whose numbers go up or down by two from turn
to turn have consecutive numbers (Ozsváth and Szabó, Section 9.1).

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.SpinC.exists_numbering`: the numbering.
-/

open scoped Manifold ContDiff

open AlgebraicTopology FloerAnalysis

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.SpinC

open FurtherProofs.DInvariant

variable {M N : BordismB.ClosedOrientedManifold 3} {W : BordismB M N}

/-- The degree `(q + 1) / 4` of the number `l` with `a q = -l²`. -/
def turnDegree (a l : ℚ) : ℚ := (-l ^ 2 / a + 1) / 4

/-- Only finitely many numbers of an arithmetic progression have a degree above a given one. -/
theorem finite_le_turnDegree {a : ℚ} (ha : 0 < a) (b C : ℚ) :
    {k : ℤ | C ≤ turnDegree a (b + 2 * k)}.Finite := by
  refine (Set.finite_Icc ⌊(-b - (a * (1 - 4 * C) + 1)) / 2⌋
    ⌈(-b + (a * (1 - 4 * C) + 1)) / 2⌉).subset fun k hk => ?_
  replace hk : C ≤ turnDegree a (b + 2 * k) := hk
  rw [turnDegree, le_div_iff₀ (by norm_num : (0 : ℚ) < 4), ← sub_le_iff_le_add,
    le_div_iff₀ ha] at hk
  have h₁ : (b + 2 * k) ≤ a * (1 - 4 * C) + 1 := by nlinarith [sq_nonneg (b + 2 * (k : ℚ) - 1)]
  have h₂ : -(b + 2 * k) ≤ a * (1 - 4 * C) + 1 := by nlinarith [sq_nonneg (b + 2 * (k : ℚ) + 1)]
  refine ⟨?_, ?_⟩
  · exact Int.floor_le_iff.2 (by linarith)
  · exact Int.cast_le.1 ((show ((k : ℤ) : ℚ) ≤ (-b + (a * (1 - 4 * C) + 1)) / 2 by linarith).trans
      (Int.le_ceil _))

/-- **The numbering.**  Over one `t` the structures are numbered by integers, with restrictions
`T k` and degrees `R k`, every structure over `t` has a number, and structures over `t` whose
values are `l + 2 ε i` have the numbers `k₀ + ε i`. -/
theorem exists_numbering {a : ℚ} (ha : 0 < a) (Val : SpinCStructure W.orientation → ℚ → Prop)
    (t : Manifold.VectorFieldClass (𝓡 3) M.carrier)
    (hval : ∀ s, RestrictsTo M.orientation (fun x => W.inCollar (0, x)) s t → ∃ l, Val s l)
    (hsq : ∀ s l q, Val s l → IsChernSquare W.orientation s q → a * q = -l ^ 2)
    (hdiff : ∀ s s' l l', RestrictsTo M.orientation (fun x => W.inCollar (0, x)) s t →
      RestrictsTo M.orientation (fun x => W.inCollar (0, x)) s' t → Val s l → Val s' l' →
      ∃ d : ℤ, l' - l = 2 * d ∧ (d = 0 → s' = s))
    (hsome : ∃ (s : SpinCStructure W.orientation) (t' : _),
      RestrictsTo M.orientation (fun x => W.inCollar (0, x)) s t ∧
      RestrictsTo N.orientation (fun x => W.outCollar (0, x)) s t') :
    ∃ (T : ℤ → Manifold.VectorFieldClass (𝓡 3) N.carrier) (R : ℤ → ℚ),
      (∀ C : ℚ, {k | C ≤ R k}.Finite) ∧
      (∀ (s : SpinCStructure W.orientation) t' q,
        RestrictsTo M.orientation (fun x => W.inCollar (0, x)) s t →
        RestrictsTo N.orientation (fun x => W.outCollar (0, x)) s t' →
        IsChernSquare W.orientation s q → ∃ k, t' = T k ∧ (q + 1) / 4 = R k) ∧
      ∀ (I : Set ℤ) (l₀ : ℚ) (ε : ℤˣ) (s : ℤ → SpinCStructure W.orientation)
        (t' : ℤ → Manifold.VectorFieldClass (𝓡 3) N.carrier), (0 : ℤ) ∈ I →
        (∀ i ∈ I, RestrictsTo M.orientation (fun x => W.inCollar (0, x)) (s i) t ∧
          RestrictsTo N.orientation (fun x => W.outCollar (0, x)) (s i) (t' i) ∧
          Val (s i) (l₀ + 2 * ((ε : ℤ) * i : ℤ))) →
        ∃ k₀ : ℤ, ∀ i ∈ I, t' i = T (k₀ + ε * i) ∧
          turnDegree a (l₀ + 2 * ((ε : ℤ) * i : ℤ)) = R (k₀ + ε * i) ∧
          ∀ q, IsChernSquare W.orientation (s i) q → (q + 1) / 4 = R (k₀ + ε * i) := by
  classical
  obtain ⟨s₀, t₀, hs₀, hout₀⟩ := hsome
  obtain ⟨b, hb⟩ := hval s₀ hs₀
  let Q : ℤ → SpinCStructure W.orientation × Manifold.VectorFieldClass (𝓡 3) N.carrier → Prop :=
    fun k p => RestrictsTo M.orientation (fun x => W.inCollar (0, x)) p.1 t ∧
      RestrictsTo N.orientation (fun x => W.outCollar (0, x)) p.1 p.2 ∧ Val p.1 (b + 2 * k)
  let T : ℤ → Manifold.VectorFieldClass (𝓡 3) N.carrier := fun k =>
    if h : ∃ p, Q k p then h.choose.2 else t₀
  -- a structure over `t` with value `b + 2 k` has the restriction `T k`
  have hT : ∀ (k : ℤ) s t', RestrictsTo M.orientation (fun x => W.inCollar (0, x)) s t →
      RestrictsTo N.orientation (fun x => W.outCollar (0, x)) s t' → Val s (b + 2 * k) →
      t' = T k := by
    intro k s t' hs ht' hl
    have h : ∃ p, Q k p := ⟨(s, t'), hs, ht', hl⟩
    obtain ⟨h₁, h₂, h₃⟩ := h.choose_spec
    obtain ⟨d, hd, heq⟩ := hdiff _ _ _ _ hs h₁ hl h₃
    rw [sub_self] at hd
    have hd0 : d = 0 := Int.cast_eq_zero.1 (by linarith : (d : ℚ) = 0)
    rw [heq hd0] at h₂
    rw [show T k = h.choose.2 from dif_pos h]
    exact ht'.eq_of_restrictsTo h₂
  have hR : ∀ s l q, Val s l → IsChernSquare W.orientation s q →
      (q + 1) / 4 = turnDegree a l := fun s l q hl hq => by
    rw [turnDegree, ← hsq s l q hl hq, mul_div_cancel_left₀ q ha.ne']
  refine ⟨T, fun k => turnDegree a (b + 2 * k), finite_le_turnDegree ha b, ?_, ?_⟩
  · intro s t' q hs ht' hq
    obtain ⟨l, hl⟩ := hval s hs
    obtain ⟨d, hd, -⟩ := hdiff _ _ _ _ hs₀ hs hb hl
    obtain rfl : l = b + 2 * d := by linarith
    exact ⟨d, hT d s t' hs ht' hl, hR _ _ q hl hq⟩
  · intro I l₀ ε s t' h0 hs
    obtain ⟨h₁, -, h₃⟩ := hs 0 h0
    obtain ⟨k₀, hk, -⟩ := hdiff _ _ _ _ hs₀ h₁ hb h₃
    refine ⟨k₀, fun i hi => ?_⟩
    obtain ⟨h₁, h₂, h₃⟩ := hs i hi
    have e : l₀ + 2 * (((ε : ℤ) * i : ℤ) : ℚ) = b + 2 * ((k₀ + (ε : ℤ) * i : ℤ) : ℚ) := by
      push_cast at hk ⊢
      linarith
    rw [e] at h₃
    refine ⟨hT _ _ _ h₁ h₂ h₃, ?_, fun q hq => hR _ _ q h₃ hq⟩
    rw [e]

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.SpinC

end
