import Canon.KashiwaraVergne.TanExp
import Canon.Lemmas.KashiwaraVergne.Tder
import Canon.Lemmas.Links3.Proofs.KashiwaraVergne.Series
import Canon.Other.Proofs.Lemmas.FiniteType.Series.TangentialDerivation

/-!
# Tangential derivations and tangential automorphisms

The proofs about the Kashiwara–Vergne problem use a type `Canon.TangentialDerivation K n` of
tangential derivations, given by their normalised tuples of Lie series. Over a field it is the
official space `KV.tder K n`; the derivation of a tuple and its exponential are the official ones.

## Main definitions

* `Published3.Links.KashiwaraVergne.tderEquiv`: the bijection of the two spaces of tuples.

## Main results

* `Published3.Links.KashiwaraVergne.seriesEquiv_toEnd`: it keeps the action on series.
* `Published3.Links.KashiwaraVergne.seriesEquiv_exp`: it keeps the exponential.
-/

namespace Published3.Links.KashiwaraVergne

variable {K : Type*} [Field K] {n : ℕ}

/-- The sums of sequences of series agree. -/
theorem seriesEquiv_seriesSum {X : Type*} (y : ℕ → Canon.FreeSeries K X) :
    seriesEquiv (Canon.GradedCompletion.seriesSum y) = KV.Ass.sum fun k => seriesEquiv (y k) := by
  refine Subtype.ext (PowerSeries.ext fun e => ?_)
  refine Eq.trans ?_ (KV.Ass.component_sum (fun k => seriesEquiv (y k)) e).symm
  show Canon.GradedCompletion.component e (Canon.GradedCompletion.seriesSum y) = _
  rw [Canon.GradedCompletion.seriesSum, Canon.GradedCompletion.component_mk]
  rfl

/-- **Tangential derivations.** A tangential derivation of the proofs is an official one: the tuple
of its Lie series is kept. -/
noncomputable def tderEquiv : Canon.TangentialDerivation K n ≃ KV.tder K n where
  toFun u := ⟨fun k => seriesEquiv (u.coord k), KV.mem_tder_iff.2 fun k =>
    ⟨seriesEquiv_mem_lie_iff.2 (u.coord_mem k), (coeff_seriesEquiv _ _).trans (u.coeff_self k)⟩⟩
  invFun a := ⟨fun k => seriesEquiv.symm (a.1 k),
    fun k => seriesEquiv_mem_lie_iff.1 (by
      rw [AlgEquiv.apply_symm_apply]
      exact (KV.mem_tder_iff.1 a.2 k).1),
    fun k => by
      rw [← coeff_seriesEquiv, AlgEquiv.apply_symm_apply]
      exact (KV.mem_tder_iff.1 a.2 k).2⟩
  left_inv u := Canon.TangentialDerivation.ext (funext fun k => seriesEquiv.symm_apply_apply _)
  right_inv a := Subtype.ext (funext fun k => seriesEquiv.apply_symm_apply _)

/-- The bijection keeps the tuple. -/
theorem tderEquiv_apply (u : Canon.TangentialDerivation K n) (k : Fin n) :
    (tderEquiv u).1 k = seriesEquiv (u.coord k) :=
  rfl

/-- The isomorphism keeps the series of a noncommutative polynomial. -/
theorem seriesEquiv_lift_var {X : Type*} (p : FreeAlgebra K X) :
    seriesEquiv (FreeAlgebra.lift K (Canon.FreeSeries.var : X → Canon.FreeSeries K X) p) =
      FreeAlgebra.lift K (KV.Ass.gen : X → KV.Ass K X) p :=
  DFunLike.congr_fun (FreeAlgebra.hom_ext (funext fun x => by
    simp [seriesEquiv_var]) : seriesEquiv.toAlgHom.comp (FreeAlgebra.lift K _) = _) p

/-- The derivation of a tuple on noncommutative polynomials. -/
theorem seriesEquiv_snd_dualLift (u : Canon.TangentialDerivation K n) (p : FreeAlgebra K (Fin n)) :
    seriesEquiv (u.dualLift p).snd = KV.Ass.polyDer (fun k => KV.Ass.gen k * (tderEquiv u).1 k -
      (tderEquiv u).1 k * KV.Ass.gen k) p := by
  let φ : FreeAlgebra K (Fin n) →ₗ[K] KV.Ass K (Fin n) :=
    seriesEquiv.toLinearMap ∘ₗ
      (TrivSqZeroExt.sndHom _ _).restrictScalars K ∘ₗ u.dualLift.toLinearMap
  refine LinearMap.congr_fun (KV.Ass.eq_polyDer (φ := φ) (fun a b => ?_) fun k => ?_) p
  · show seriesEquiv (u.dualLift (a * b)).snd = _ * seriesEquiv (u.dualLift b).snd +
      seriesEquiv (u.dualLift a).snd * _
    rw [map_mul, DualNumber.snd_mul, u.fst_dualLift, u.fst_dualLift, map_add, map_mul, map_mul,
      seriesEquiv_lift_var, seriesEquiv_lift_var]
  · show seriesEquiv (u.dualLift (FreeAlgebra.ι K k)).snd = _
    rw [tderEquiv_apply, ← seriesEquiv_var, ← map_mul, ← map_mul, ← map_sub]
    simp [Canon.TangentialDerivation.dualLift]

/-- **The action on series.** The derivation of a tuple is the official one. -/
theorem seriesEquiv_toEnd (u : Canon.TangentialDerivation K n) (s : Canon.FreeSeries K (Fin n)) :
    seriesEquiv (u.toEnd s) = KV.tupleDer (tderEquiv u).1 (seriesEquiv s) := by
  refine (seriesEquiv_seriesSum _).trans (congrArg KV.Ass.sum (funext fun k => ?_))
  exact seriesEquiv_snd_dualLift u _

/-- **Tangential automorphisms.** The exponential of a tangential derivation is the official
one. -/
theorem seriesEquiv_exp [Algebra ℚ K] (u : Canon.TangentialDerivation K n)
    (s : Canon.FreeSeries K (Fin n)) :
    seriesEquiv (u.exp s) = KV.tanExp (tderEquiv u).1 (seriesEquiv s) := by
  rw [u.exp_apply]
  refine (seriesEquiv_seriesSum _).trans (congrArg KV.Ass.sum (funext fun k => ?_))
  have hpow : ∀ k : ℕ, seriesEquiv ((u.toEnd ^ k) s) =
      (KV.tupleDer (tderEquiv u).1 ^ k) (seriesEquiv s) := fun k => by
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply,
        seriesEquiv_toEnd, ih]
  rw [map_smul, hpow, PowerSeries.coeff_exp]
  simp

end Published3.Links.KashiwaraVergne
