import Canon.KashiwaraVergne.Tder
import Canon.Lemmas.KashiwaraVergne.TanExp
import Canon.Lemmas.Links2.Proofs.KashiwaraVergne.Series
import Canon.Other.Proofs.Lemmas.FiniteType.KashiwaraVergne.Group

/-!
# Tangential derivations and automorphisms of the Kashiwara–Vergne problem

A tangential derivation of the proofs is the tuple of Lie series that the official definitions call
an element of `KV.tder`.  The isomorphism of the algebras of noncommutative series conjugates its
derivation of series and its exponential into the official ones, and the simplicial and coproduct
maps agree, for every field of coefficients (of characteristic zero for the exponential).

## Main definition

* `Published2.Links.KashiwaraVergne.tderEquiv`: the spaces of tangential derivations.

## Main results

* `Published2.Links.KashiwaraVergne.conj_toEnd`: the derivations of series.
* `Published2.Links.KashiwaraVergne.conj_exp`: the tangential automorphisms.
* `Published2.Links.KashiwaraVergne.tderEquiv_pullback`: the simplicial and coproduct maps.
* `Published2.Links.KashiwaraVergne.conj_evalOperators`: the values of a series at operators.
-/

noncomputable section

namespace Published2.Links.KashiwaraVergne

variable {K : Type*} [Field K] {X Y : Type*} {m n : ℕ}

/-- The isomorphism of the algebras of series keeps the homogeneous components. -/
theorem component_seriesEquiv (k : ℕ) (a : Canon.FreeSeries K X) :
    GradedCompletion.component (FreeAlgebra.gradedPart K X) k (seriesEquiv K X a) =
      Canon.GradedCompletion.component k a :=
  rfl

/-- The sums of a sequence of series, degree by degree, agree. -/
theorem seriesEquiv_seriesSum (y : ℕ → Canon.FreeSeries K X) :
    seriesEquiv K X (Canon.GradedCompletion.seriesSum y) =
      KV.Ass.sum fun k => seriesEquiv K X (y k) := by
  refine KV.Ass.ext_component fun e => ?_
  rw [KV.Ass.component_sum, component_seriesEquiv, Canon.GradedCompletion.seriesSum,
    Canon.GradedCompletion.component_mk]
  rfl

/-- The Lie series agree. -/
theorem seriesEquiv_mem_lie_iff {a : Canon.FreeSeries K X} :
    seriesEquiv K X a ∈ KV.lie K X ↔ a ∈ Canon.FreeSeries.lieSeries K X :=
  KV.mem_lie_iff.trans Canon.FreeSeries.mem_lieSeries.symm

/-- Tangential derivations are the official tuples of Lie series. -/
def tderEquiv : Canon.TangentialDerivation K n ≃ₗ[K] KV.tder K n where
  toFun u := ⟨fun i => seriesEquiv K _ (u.coord i), by
    simp only [KV.tder, Submodule.mem_iInf, Submodule.mem_comap, Submodule.mem_inf]
    exact fun i => ⟨seriesEquiv_mem_lie_iff.2 (u.coord_mem i), u.coeff_self i⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun a :=
    { coord := fun i => (seriesEquiv K _).symm (a.1 i)
      coord_mem := fun i => by
        have h := a.2
        simp only [KV.tder, Submodule.mem_iInf, Submodule.mem_comap, Submodule.mem_inf] at h
        exact seriesEquiv_mem_lie_iff.1 (h i).1
      coeff_self := fun i => by
        have h := a.2
        simp only [KV.tder, Submodule.mem_iInf, Submodule.mem_comap, Submodule.mem_inf] at h
        exact (h i).2 }
  left_inv _ := rfl
  right_inv _ := rfl

/-- **The derivations agree.**  The isomorphism of the algebras of series conjugates the derivation
of series of a tangential derivation into the official one of its tuple. -/
theorem conj_toEnd (u : Canon.TangentialDerivation K n) :
    (seriesEquiv K (Fin n)).toLinearEquiv.conj u.toEnd =
      KV.tupleDer (tderEquiv u : Fin n → KV.Ass K (Fin n)) := by
  refine KV.tupleDer_unique _ _ (fun f g => ?_) fun k => ?_
  · obtain ⟨a, rfl⟩ := (seriesEquiv K (Fin n)).surjective f
    obtain ⟨b, rfl⟩ := (seriesEquiv K (Fin n)).surjective g
    simp [LinearEquiv.conj_apply, ← map_mul, u.toEnd_mul]
  · rw [← seriesEquiv_var]
    simp [LinearEquiv.conj_apply, u.toEnd_var]
    rfl

/-- Conjugating operators commutes with powers. -/
theorem conj_pow_apply (D : Module.End K (Canon.FreeSeries K X)) (k : ℕ)
    (s : Canon.FreeSeries K X) :
    ((seriesEquiv K X).toLinearEquiv.conj D ^ k) (seriesEquiv K X s) =
      seriesEquiv K X ((D ^ k) s) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ih]
    exact congrArg (fun t => seriesEquiv K X (D t)) ((seriesEquiv K X).symm_apply_apply _)

/-- The values of a power series at an operator agree. -/
theorem seriesEquiv_evalOperator (D : Module.End K (Canon.FreeSeries K X)) (f : PowerSeries K)
    (s : Canon.FreeSeries K X) :
    seriesEquiv K X (Canon.evalOperator D f s) = KV.Ass.sum fun k => PowerSeries.coeff k f •
      ((seriesEquiv K X).toLinearEquiv.conj D ^ k) (seriesEquiv K X s) := by
  rw [Canon.evalOperator_apply, seriesEquiv_seriesSum]
  simp only [conj_pow_apply, map_smul]

/-- **The tangential automorphisms agree.**  The isomorphism of the algebras of series conjugates
the exponential of a tangential derivation into the official one of its tuple. -/
theorem conj_exp [CharZero K] (u : Canon.TangentialDerivation K n) :
    (seriesEquiv K (Fin n)).toLinearEquiv.conj u.exp.toLinearMap =
      KV.tanExp (tderEquiv u : Fin n → KV.Ass K (Fin n)) := by
  refine LinearMap.ext fun f => ?_
  obtain ⟨s, rfl⟩ := (seriesEquiv K (Fin n)).surjective f
  refine (congrArg (fun t => seriesEquiv K (Fin n) (u.exp t))
    ((seriesEquiv K (Fin n)).symm_apply_apply s)).trans ?_
  rw [u.exp_apply, seriesEquiv_evalOperator, conj_toEnd]
  refine congrArg KV.Ass.sum (funext fun k => ?_)
  simp [PowerSeries.coeff_exp]

/-- The series that start in a given degree agree. -/
theorem seriesEquiv_mem_degreeGE_iff {a : Canon.FreeSeries K X} {d : ℕ} :
    seriesEquiv K X a ∈ GradedCompletion.degreeGE (FreeAlgebra.gradedPart K X) d ↔
      a ∈ Canon.GradedCompletion.degreeGE d :=
  KV.Ass.mem_degreeGE_iff

/-- The substitutions of sums of variables for the variables agree. -/
theorem seriesEquiv_mergeSeries (f : Fin m → Option (Fin n)) (a : Canon.FreeSeries K (Fin n)) :
    seriesEquiv K (Fin m) (Canon.TangentialDerivation.mergeSeries f a) =
      KV.Ass.subst (fun l => ∑ i' ∈ Finset.univ.filter fun i' => f i' = some l, KV.Ass.gen i')
        (seriesEquiv K (Fin n) a) := by
  let T : KV.Ass K (Fin n) →ₗ[K] KV.Ass K (Fin m) := (seriesEquiv K (Fin m)).toLinearMap ∘ₗ
    (Canon.TangentialDerivation.mergeSeries f).toLinearMap ∘ₗ
      (seriesEquiv K (Fin n)).symm.toLinearMap
  have hT : KV.Ass.IsFilteredAlgHom T := by
    refine ⟨by simp [T], fun a b => by simp [T], fun d b hb => ?_⟩
    exact seriesEquiv_mem_degreeGE_iff.2 (Canon.TangentialDerivation.mergeSeries_mem_degreeGE f d _
      (seriesEquiv_mem_degreeGE_iff.1 hb))
  refine LinearMap.congr_fun (hT.ext_gen (KV.Ass.isFilteredAlgHom_subst _) fun l => ?_)
    (seriesEquiv K (Fin n) a)
  rw [KV.Ass.subst_gen_of_coeff_nil (by simp [KV.Ass.coeff_gen]), ← seriesEquiv_var]
  exact (congrArg (seriesEquiv K (Fin m))
    (Canon.TangentialDerivation.mergeSeries_var_eq_sum f l)).trans
      (by simp only [map_sum, seriesEquiv_var])

/-- **The simplicial and coproduct maps agree.** -/
theorem tderEquiv_pullback (f : Fin m → Option (Fin n)) (u : Canon.TangentialDerivation K n) :
    (tderEquiv (u.pullback f) : Fin m → KV.Ass K (Fin m)) =
      KV.ins f (tderEquiv u : Fin n → KV.Ass K (Fin n)) := by
  funext i
  change seriesEquiv K (Fin m) ((f i).elim 0 _) = (f i).elim 0 _
  cases f i with
  | none => exact map_zero _
  | some j => exact seriesEquiv_mergeSeries f (u.coord j)

/-- Conjugating operators commutes with the evaluation of polynomials. -/
theorem conj_lift (T : Y → Module.End K (Canon.FreeSeries K X)) (p : FreeAlgebra K Y) :
    (seriesEquiv K X).toLinearEquiv.conj (FreeAlgebra.lift K T p) =
      FreeAlgebra.lift K (fun y => (seriesEquiv K X).toLinearEquiv.conj (T y)) p := by
  have h : ((seriesEquiv K X).toLinearEquiv.conjAlgEquiv K).toAlgHom.comp (FreeAlgebra.lift K T) =
      FreeAlgebra.lift K fun y => (seriesEquiv K X).toLinearEquiv.conj (T y) :=
    FreeAlgebra.hom_ext (funext fun y => by
      rw [Function.comp_apply, Function.comp_apply, FreeAlgebra.lift_ι_apply, AlgHom.comp_apply,
        FreeAlgebra.lift_ι_apply]
      rfl)
  exact AlgHom.congr_fun h p

/-- The values of a series at operators that raise degrees agree. -/
theorem conj_evalOperators {T : Y → Module.End K (Canon.FreeSeries K X)}
    (hT : ∀ y, Canon.RaisesDegree (T y)) (φ : Canon.FreeSeries K Y) :
    (seriesEquiv K X).toLinearEquiv.conj (Canon.evalOperators T φ) =
      KV.Ass.opEval (seriesEquiv K Y φ)
        fun y => (seriesEquiv K X).toLinearEquiv.conj (T y) := by
  have hT' : ∀ y, KV.Ass.RaisesDegree ((seriesEquiv K X).toLinearEquiv.conj (T y)) :=
    fun y d f hf => seriesEquiv_mem_degreeGE_iff.2 (hT y d _ (seriesEquiv_mem_degreeGE_iff.1 hf))
  refine LinearMap.ext fun f => ?_
  obtain ⟨s, rfl⟩ := (seriesEquiv K X).surjective f
  refine (congrArg (fun t => seriesEquiv K X (Canon.evalOperators T φ t))
    ((seriesEquiv K X).symm_apply_apply s)).trans ?_
  rw [Canon.evalOperators_apply, seriesEquiv_seriesSum, KV.Ass.opEval_apply hT']
  refine congrArg KV.Ass.sum (funext fun k => ?_)
  refine Eq.trans ?_ (LinearMap.congr_fun (conj_lift T (Canon.GradedCompletion.component k φ)) _)
  exact (congrArg (fun t => seriesEquiv K X (FreeAlgebra.lift K T _ t))
    ((seriesEquiv K X).symm_apply_apply s)).symm

end Published2.Links.KashiwaraVergne
