/-
Two descriptions of the direction of a twist flow.
-/
import Canon.Lemmas.Links3.Goldman.FoxChain
import Canon.Lemmas.Links3.Goldman.TwistCocycle
import Canon.Lemmas.Links3.Goldman.UnitsPairing
import Canon.Lemmas.Links3.Proofs.CharacterVariety.SurfaceGenerators
import Canon.Other.Proofs.Lemmas.CharacterVariety.Tangent.WordTwist
import Canon.Published3.Goldman.TwistCocycle

/-!
# Two descriptions of the direction of a twist flow

For a representation `ρ` of a surface group in `SL(2, ℂ)` the traceless part of a matrix `ρ(x)` is
Goldman's variation of the trace.  Some proofs build the twist along a loop from these matrices, as
a cocycle whose cup product with every cocycle is known at the relator.  That value is the pairing
on Goldman's fundamental cycle, so the negative of this cocycle is an official twist cocycle.

## Main results

* `Published3.Links.TwistCocycle.rotationVector_eq`: the variation of the trace.
* `Published3.Links.TwistCocycle.goldmanPairing_eq`: the two pairings of cocycles are equal.
* `Published3.Links.TwistCocycle.isTwistCocycle_twistCocycle`: the two twists agree.
-/

open Canon.CharacterVariety Canon.CharacterVariety.Tangent Matrix LieAlgebra.SpecialLinear
open Matrix.SpecialLinearGroup (toGL)
open scoped MatrixGroups commutatorElement Manifold

namespace Published3.Links.TwistCocycle

variable {π : Type*} [Group π] {ρ : π →* SL(2, ℂ)}

/-- **The variation of the trace.**  The traceless part of `ρ(x)` is the official variation of the
trace at `ρ(x)`. -/
theorem rotationVector_eq (ρ : π →* SL(2, ℂ)) (x : π) :
    rotationVector ρ x = (traceVariation (ρ x)).1 := by
  show (ρ x : M₂) - (2⁻¹ * (ρ x : M₂).trace) • 1 =
    (ρ x).1 - ((ρ x).1.trace / Fintype.card (Fin 2)) • 1
  rw [Fintype.card_fin, div_eq_inv_mul, Nat.cast_ofNat]

section Words

open scoped Matrix.Norms.Operator

variable {α : Type*} [Fintype α] [DecidableEq α] (f : FreeGroup α →* π)

/-- Fox's formula: a cocycle at a word is a sum over the Fox chain of the word. -/
theorem linearCombination_foxChain (v : cocycles ρ) (w : FreeGroup α) :
    Finsupp.linearCombination ℤ (fun xy => adjointAction (ρ xy.1) (v.1 xy.2)) (foxChain f w) =
      v.1 (f w) := by
  induction w using FreeGroup.induction_on with
  | C1 => rw [foxChain_one, map_zero, map_one, map_one_of_mem v.2]
  | of x => simp [foxChain_of]
  | inv_of x _ =>
    rw [foxChain_inv_of, map_neg, Finsupp.linearCombination_single, one_smul, map_inv f,
      map_inv_of_mem v.2, map_inv]
  | mul x y hx hy =>
    rw [foxChain_mul, map_add, hx, Finsupp.linearCombination_mapDomain, map_mul, v.2.2, ← hy,
      Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, map_finsuppSum]
    simp [adjointAction_mul, map_zsmul, -zsmul_eq_mul]

set_option backward.isDefEq.respectTransparency false in
/-- The pairing of two cocycles by the trace form on a 2-chain of the bar complex. -/
theorem cupPairing_eq (c : π × π →₀ ℤ) (u v : cocycles ρ) :
    Goldman.cupPairing 𝓘(ℂ, M₂) (traceForm (Fin 2)) (toGL.comp ρ) c u.1 v.1 =
      Finsupp.linearCombination ℤ
        (fun xy => (u.1 xy.1 * adjointAction (ρ xy.1) (v.1 xy.2)).trace) c := by
  simp only [adjointAction_apply]
  exact cupPairing_units _ _ _ _ _

set_option backward.isDefEq.respectTransparency false in
/-- The pairing on the Fox chain of a product of words. -/
theorem cupPairing_foxChain_mul (u v : cocycles ρ) (x y : FreeGroup α) :
    Goldman.cupPairing 𝓘(ℂ, M₂) (traceForm (Fin 2)) (toGL.comp ρ) (foxChain f (x * y)) u.1 v.1 =
      Goldman.cupPairing 𝓘(ℂ, M₂) (traceForm (Fin 2)) (toGL.comp ρ) (foxChain f x) u.1 v.1 +
        Goldman.cupPairing 𝓘(ℂ, M₂) (traceForm (Fin 2)) (toGL.comp ρ) (foxChain f y) u.1 v.1 +
          (u.1 (f x) * adjointAction (ρ (f x)) (v.1 (f y))).trace := by
  rw [cupPairing_eq, cupPairing_eq, cupPairing_eq, foxChain_mul, map_add,
    Finsupp.linearCombination_mapDomain, add_assoc, ← linearCombination_foxChain f v y]
  congr 1
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, Finset.mul_sum, trace_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun xy _ => ?_
  simp [u.2.2, adjointAction_mul, add_mul, trace_adjointAction_mul, add_comm, map_zsmul, trace_smul,
    -zsmul_eq_mul]

end Words

section Surface

open scoped Matrix.Norms.Operator

variable {g : ℕ} {a b : Fin g → π}

set_option backward.isDefEq.respectTransparency false in
/-- **Goldman's pairing.**  The cup product of two cocycles at the relator of a surface group is
their official pairing on the fundamental cycle. -/
theorem goldmanPairing_eq (u v : cocycles ρ) :
    goldmanPairing a b ρ u v = Goldman.cupPairing 𝓘(ℂ, M₂) (traceForm (Fin 2)) (toGL.comp ρ)
      (surfaceFundamentalCycle a b) u.1 v.1 := by
  let e : Fin g × Fin 2 → Fin g ⊕ Fin g := fun q => ![Sum.inl q.1, Sum.inr q.1] q.2
  let f := FreeGroup.lift (Sum.elim a b)
  have hf : ∀ w, f (FreeGroup.map e w) = generatorMap a b w := DFunLike.congr_fun
    (FreeGroup.ext_hom (f.comp (FreeGroup.map e)) (generatorMap a b) fun q => by
      obtain ⟨i, j⟩ := q
      fin_cases j <;> simp [f, e, generatorMap])
  have hR : FreeGroup.map e (Canon.SurfaceWord.orientableWord g) = SurfaceGroup.relator g := by
    rw [Canon.SurfaceWord.orientableWord, SurfaceGroup.relator, map_list_prod, List.map_ofFn]
    simp [Function.comp_def, map_commutatorElement, e]
  have h := eq_cupValue_add (comp_generatorMap_mem u.2 (generatorMap a b))
    (comp_generatorMap_mem v.2 (generatorMap a b))
    (φ := fun w => Goldman.cupPairing 𝓘(ℂ, M₂) (traceForm (Fin 2)) (toGL.comp ρ)
      (foxChain f (FreeGroup.map e w)) u.1 v.1)
    (fun x y => by
      rw [map_mul, cupPairing_foxChain_mul, hf, hf]
      rfl) (Canon.SurfaceWord.orientableWord g)
  rw [hR] at h
  have h0 : (fun q => Goldman.cupPairing 𝓘(ℂ, M₂) (traceForm (Fin 2)) (toGL.comp ρ)
      (foxChain f (FreeGroup.map e (FreeGroup.of q))) u.1 v.1) = fun _ => 0 := funext fun q => by
    rw [FreeGroup.map.of, foxChain_of, cupPairing_eq]
    simp [map_one_of_mem u.2]
  rw [surfaceFundamentalCycle, h, h0, additiveExtend_zero, add_zero, goldmanPairing_apply]

end Surface

section Twist

open Published3.SpecialLinear (Traceless chartedSpace lieGroup ofSl realTrace toMatrix)
open scoped Matrix.Norms.L2Operator

attribute [local instance] chartedSpace lieGroup

variable {g : ℕ} {a b : Fin g → π}

/-- **The twist along a loop.**  The negative of the cocycle built from the traceless parts of the
rotations of a loop is a twist cocycle for the trace. -/
theorem isTwistCocycle_twistCocycle (p : Fin g → Bool × Bool) (h : IsStandardSurfaceGenerators a b)
    (ρ : π →* SL(2, ℂ)) :
    IsTwistCocycle Published3.SpecialLinear.traceForm realTrace a b ρ (handleLoop a b p)
      fun x => ofSl ⟨(-Tangent.twistCocycle p h ρ).1 x, (-Tangent.twistCocycle p h ρ).2.1 x⟩ := by
  refine isTwistCocycle_trace_iff.2 ⟨(isStandardSurfaceGenerators_iff_isSurfaceGenerators a b).1 h,
    fun x y => ?_, fun v hv => ?_⟩
  · show (-Tangent.twistCocycle p h ρ).1 (x * y) = _
    rw [(-Tangent.twistCocycle p h ρ).2.2, adjointAction_apply]
    rfl
  let v' : cocycles ρ := ⟨fun x => toMatrix (v x),
    fun x => Subtype.prop (p := (· ∈ Traceless)) (v x),
    fun x y => by rw [adjointAction_apply]; exact hv x y⟩
  have h1 := (goldmanPairing_eq (a := a) (b := b) v' (-Tangent.twistCocycle p h ρ)).trans
    (cupPairing_eq _ _ _)
  simp only [adjointAction_apply] at h1
  refine congrArg Complex.re (h1.symm.trans ?_)
  rw [map_neg, goldmanPairing_twistCocycle p h v', neg_neg, ← rotationVector_eq,
    trace_mul_comm (rotationVector _ _)]
  exact (trace_mul_tracelessPart (v'.2.1 _) _).symm

end Twist

end Published3.Links.TwistCocycle
