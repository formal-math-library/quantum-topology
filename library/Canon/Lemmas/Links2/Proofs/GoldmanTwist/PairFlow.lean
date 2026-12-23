/-
The twist flows on four unitary elements, in the proofs and officially.
-/
import Canon.Goldman.Ergodicity.Proofs.Compact.Orbit.TwistFamilies
import Canon.Lemmas.Links2.Proofs.GoldmanTwist.TwistFlow

/-!
# Twist flows on two handles

A tuple of four unitary elements of a Banach algebra is a representation of the fundamental group of
a surface of genus two with one hole.  The proofs twist these tuples along five curves.  These are
the official twists of the representations.

## Main definitions and results

* `Published2.Links.GoldmanTwist.pairGenerators`: the generators as those of two handles.
* `Published2.Links.GoldmanTwist.pairCurve`: the five curves.
* `Published2.Links.GoldmanTwist.commute_of_isTwist`: a twist is by an element that commutes with
  the value at the curve.
* `Published2.Links.GoldmanTwist.isTwist_iff_pairFlow`: the flows on tuples of unitary elements.
-/

open NormedSpace Published2.GoldmanTwist Goldman.CompactErgodicity.Orbit
open SU2Rep hiding twistFlow

noncomputable section

namespace Published2.Links.GoldmanTwist

/-- The official twist along a curve of standard generators is by an element that commutes with the
value of the representation at the curve. -/
theorem commute_of_isTwist {π G : Type*} [Group π] [Group G] {g : ℕ} {x : Fin g × Fin 2 → π}
    {T : TwistCurve g} {ζ : G} {φ φ' : π →* G}
    (h : IsTwist (Subgroup.closure (cutLoops x T)) (crossingLoop x T) ζ φ φ') :
    Commute ζ (φ (curveValue T x)) := by
  obtain ⟨h1, h2⟩ := h
  replace h1 (y) (hy : y ∈ cutLoops x T) : φ' y = φ y := h1 y (Subgroup.subset_closure hy)
  have key (p q : Fin g × Fin 2) (hpq : p ≠ q) (hq : φ' (x q) = φ (x q) * ζ)
      (h1 : ∀ y ∈ x '' {q}ᶜ ∪ {x q * x p * (x q)⁻¹}, φ' y = φ y) : Commute ζ (φ (x p)) := by
    have e1 := h1 _ (.inl ⟨p, hpq, rfl⟩)
    have e2 := h1 _ (.inr rfl)
    simp only [map_mul, map_inv, e1, hq, mul_inv_rev] at e2
    have e3 := congrArg (fun z => (φ (x q))⁻¹ * z * φ (x q) * ζ) e2
    simpa [mul_assoc, commute_iff_eq] using e3
  cases T with
  | first i => exact key (i, 0) (i, 1) (by simp) h2 h1
  | second i => exact key (i, 1) (i, 0) (by simp) h2 h1
  | mix i j hij =>
    replace h2 : φ' (x (i, 0)) = φ (x (i, 0)) * ζ := h2
    have e0 : φ' (x (j, 1)) = φ (x (j, 1)) :=
      h1 _ (.inl ⟨(j, 1), by simp [(TwistCurve.ne_of_mix hij).symm], rfl⟩)
    have e1 := h1 _ (.inr (.inl rfl))
    have e2 := h1 _ (.inr (.inr (.inl rfl)))
    have e3 := h1 _ (.inr (.inr (.inr rfl)))
    simp only [mixValue, map_mul, map_inv] at e1 e2 e3
    rw [h2, mul_assoc, mul_right_inj, ← eq_inv_mul_iff_mul_eq] at e1
    rw [h2] at e2
    have e4 : φ' (x (i, 1)) = ζ⁻¹ * φ (x (i, 1)) * ζ := by
      have e5 := congrArg (fun z => ζ⁻¹ * (φ (x (i, 0)))⁻¹ * z * φ (x (i, 0)) * ζ) e2
      simpa [mul_assoc] using e5
    rw [e0, e1, e4] at e3
    have e5 := congrArg (fun z => ζ * z) e3
    simp only [curveValue, mixValue, map_mul, map_inv]
    simpa [mul_assoc, commute_iff_eq, eq_comm] using e5

/-- The generators of the free group of rank four as those of two handles. -/
def pairGenerators : Fin 2 × Fin 2 → FreeGroup (Fin 4) :=
  FreeGroup.of ∘ finProdFinEquiv

/-- The five curves of the surface of genus two with one hole along which the proofs twist. -/
def pairCurve : Fin 5 → TwistCurve 2 :=
  ![.first 0, .second 0, .first 1, .second 1, .mix 0 1 rfl]

variable {M E κ : Type*} [NormedRing M] [StarRing M] [NormedAlgebra ℝ M] [NormedAddCommGroup E]
  [NormedSpace ℝ E]

/-- **Twists of four unitary elements.**  Along each of the five curves the proofs twist four
elements as the values of a representation at the generators of two handles. -/
theorem coe_twistMove_pairCurve {M : Type*} [NormedRing M] [StarRing M] (i : Fin 5) (ζ : unitary M)
    (x : Fin 4 → unitary M) (p : Fin 2 × Fin 2) :
    ((twistMove (pairCurve i) ζ⁻¹ (x ∘ finProdFinEquiv) p : unitary M) : M) =
      twistBy i (ζ : M) (Subtype.val ∘ x) (finProdFinEquiv p) := by
  obtain ⟨a, b⟩ := p
  fin_cases i <;> fin_cases a <;> fin_cases b <;>
    simp [pairCurve, twistMove, twistBy, finProdFinEquiv, ← Unitary.star_eq_inv]

/-- **The twist flows on four unitary elements.**  Let `ζ` be the element by which the flow of the
proofs twists the tuple `x` at the time `t`.  If it commutes with the value of `x` at the curve, the
flow leads to the tuple `y` exactly if the representation `y` is the official twist of `x` by `ζ`
along the curve.  If not, no representation is a twist of `x` by `ζ`. -/
theorem isTwist_iff_pairFlow (L : E →L[ℝ] M) (F : κ → M → E) (q : Fin 5 × κ) (t : ℝ)
    {x : Fin 4 → unitary M} (y : Fin 4 → unitary M) {ζ : unitary M}
    (hζ : (ζ : M) = exp (t • (frame q.1 (Subtype.val ∘ x) *
      L (F q.2 (curve q.1 (Subtype.val ∘ x))) * star (frame q.1 (Subtype.val ∘ x))))) :
    IsTwist (Subgroup.closure (cutLoops pairGenerators (pairCurve q.1)))
        (crossingLoop pairGenerators (pairCurve q.1)) ζ (FreeGroup.lift x) (FreeGroup.lift y) ↔
      Commute ζ (FreeGroup.lift x (curveValue (pairCurve q.1) pairGenerators)) ∧
        Subtype.val ∘ y = twistFlow L F q t (Subtype.val ∘ x) := by
  have hx (z : Fin 4 → unitary M) : FreeGroup.lift z ∘ pairGenerators = z ∘ finProdFinEquiv :=
    funext fun p => FreeGroup.lift_apply_of ..
  refine (and_iff_right_of_imp commute_of_isTwist).symm.trans (and_congr_right fun hc => ?_)
  rw [map_curveValue] at hc
  rw [twistFlow, ← hζ, ← inv_inv ζ, isTwist_iff_twistMove _ _ hc.inv_left, hx, hx, inv_inv]
  constructor
  · intro h
    refine funext fun k => ?_
    obtain ⟨p, rfl⟩ := (finProdFinEquiv (m := 2) (n := 2)).surjective k
    rw [← coe_twistMove_pairCurve, ← h]
    rfl
  · intro h
    refine funext fun p => Subtype.ext ?_
    rw [coe_twistMove_pairCurve, ← h]
    rfl

end Published2.Links.GoldmanTwist
