/-
The traces of the towers of a continuous family of parameters are continuous on the generators.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.TowerKernel
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.Algebra.GroupWithZero

/-!
# Continuity of the trace in the parameter

Let `q`, `r`, `d` be continuous functions on a space `G` that give parameters `P t` at every
point `t`. The algebra of Birman, Wenzl and Murakami over the ring `C(G, k)` of continuous
functions maps to every level of every tower with the parameters at a point, and the trace of the
image of one of its elements is one continuous function of the point, the same for all towers.

* `TubaWenzl.ParamFamily`: continuous families of parameters, with their algebras
  `ParamFamily.BWM`.
* `TubaWenzl.ParamFamily.evalTower`: the maps to the towers; `evalTower_surjective`, and
  `evalTower_jmElt` for the Jucys–Murphy elements.
* `TubaWenzl.ParamFamily.exists_hasTrace`: the continuity of the trace, uniformly in all the
  towers with the parameters of the family.
-/

namespace TubaWenzl

open BWMAlgebra (gLast eLast)

universe u v v' w

/-- Parameters that depend continuously on a point of `G`. -/
structure ParamFamily (k : Type u) [Field k] [TopologicalSpace k] (G : Type w)
    [TopologicalSpace G] where
  /-- The parameters at a point. -/
  par : G → Param k
  continuous_q : Continuous fun t => ((par t).q : k)
  continuous_r : Continuous fun t => ((par t).r : k)
  continuous_d : Continuous fun t => (par t).d

namespace ParamFamily

variable {k : Type u} [Field k] [TopologicalSpace k] [IsTopologicalRing k] [ContinuousInv₀ k]
  {G : Type w} [TopologicalSpace G] (F : ParamFamily k G)

/-- The function `q`. -/
noncomputable def qC : C(G, k) := ⟨_, F.continuous_q⟩

/-- The function `r`, as a unit of the ring of continuous functions. -/
noncomputable def rC : C(G, k)ˣ where
  val := ⟨_, F.continuous_r⟩
  inv := ⟨_, F.continuous_r.inv₀ fun t => (F.par t).r.ne_zero⟩
  val_inv := ContinuousMap.ext fun t => mul_inv_cancel₀ (F.par t).r.ne_zero
  inv_val := ContinuousMap.ext fun t => inv_mul_cancel₀ (F.par t).r.ne_zero

/-- The function `d`. -/
noncomputable def dC : C(G, k) := ⟨_, F.continuous_d⟩

/-- The function `q - q⁻¹`. -/
noncomputable def etaC : C(G, k) :=
  F.qC - ⟨_, F.continuous_q.inv₀ fun t => (F.par t).q.ne_zero⟩

/-- The algebra of Birman, Wenzl and Murakami of the family on `n` strands. -/
abbrev BWM (n : ℕ) : Type max u w := BWMAlgebra C(G, k) F.rC F.dC (-F.etaC) n

/-- The evaluation at a point, from continuous functions to the field. -/
noncomputable def evalPoint (_F : ParamFamily k G) (t : G) : C(G, k) →+* k :=
  (ContinuousMap.evalAlgHom k k t).toRingHom

variable {t : G} {A : ℕ → Type v} [∀ n, Ring (A n)] [∀ n, Algebra k (A n)]
  (T : Tower (F.par t) A)

/-- The map from the algebra of the family to the level `n` of a tower at the point `t`: it
carries the generators to the generators of the tower and evaluates the scalars at `t`. -/
noncomputable def evalTower (n : ℕ) : F.BWM n →+* A n :=
  letI : Algebra C(G, k) (A n) := Algebra.compHom (A n) (F.evalPoint t)
  AlgHom.toRingHom (R := C(G, k)) (BWMAlgebra.lift (lam := F.rC) (δ := F.dC) (z := -F.etaC)
    (G := fun i : Fin (n - 1) => T.gAt n i) (E := fun i : Fin (n - 1) => T.eAt n i)
    (have h := T.relations n
     ⟨h.e_mul_e, h.braid, h.g_comm, h.g_e_comm, h.e_comm, h.e_e_e, h.g_g_e, h.e_g_g, h.skein,
      fun i => (h.g_mul_e i).trans (congrArg (· • T.eAt n i) (Units.val_inv_eq_inv_val _)),
      fun i => (h.e_mul_g i).trans (congrArg (· • T.eAt n i) (Units.val_inv_eq_inv_val _)),
      h.e_g_e⟩))

/-- Scalars are evaluated at the point. -/
theorem evalTower_smul (n : ℕ) (f : C(G, k)) (x : F.BWM n) :
    F.evalTower T n (f • x) = f t • F.evalTower T n x := by
  let := Algebra.compHom (A n) (F.evalPoint t)
  exact map_smul (BWMAlgebra.lift (lam := F.rC) (δ := F.dC) (z := -F.etaC) _) f x

/-- The scalars at the level `n`. -/
theorem evalTower_algebraMap (n : ℕ) (f : C(G, k)) :
    F.evalTower T n (algebraMap _ _ f) = algebraMap k (A n) (f t) := by
  rw [Algebra.algebraMap_eq_smul_one, evalTower_smul, map_one, ← Algebra.algebraMap_eq_smul_one]

/-- The value on a crossing. -/
theorem evalTower_g (n : ℕ) (i : Fin (n - 1)) :
    F.evalTower T n (BWMAlgebra.g F.rC F.dC (-F.etaC) i : F.BWM n) = T.gAt n i := by
  let := Algebra.compHom (A n) (F.evalPoint t)
  exact BWMAlgebra.lift_g (lam := F.rC) (δ := F.dC) (z := -F.etaC) _ i

/-- The value on the inverse of a crossing. -/
theorem evalTower_g_inv (n : ℕ) (i : Fin (n - 1)) :
    F.evalTower T n ((BWMAlgebra.g F.rC F.dC (-F.etaC) i)⁻¹ : (F.BWM n)ˣ) =
      ((T.gAt n i)⁻¹ : (A n)ˣ) :=
  congrArg Units.val (congrArg (·⁻¹) (Units.ext (evalTower_g F T n i) :
    Units.map (F.evalTower T n).toMonoidHom (BWMAlgebra.g F.rC F.dC (-F.etaC) i) = _))

/-- The value on a cup over a cap. -/
theorem evalTower_e (n : ℕ) (i : Fin (n - 1)) :
    F.evalTower T n (BWMAlgebra.e F.rC F.dC (-F.etaC) i) = T.eAt n i := by
  let := Algebra.compHom (A n) (F.evalPoint t)
  exact BWMAlgebra.lift_e (lam := F.rC) (δ := F.dC) (z := -F.etaC) _ i

/-- The maps commute with the inclusions. -/
theorem evalTower_incl (n : ℕ) (x : F.BWM n) :
    F.evalTower T (n + 1) (BWMAlgebra.ι x) = T.incl n (F.evalTower T n x) := by
  induction x using BWMAlgebra.induction with
  | halg f => rw [AlgHom.commutes, evalTower_algebraMap, evalTower_algebraMap, AlgHom.commutes]
  | hg i =>
    rw [BWMAlgebra.incl_g, evalTower_g, evalTower_g, Fin.val_castLE,
      T.coe_gAt_succ (show (i : ℕ) + 2 ≤ n by omega)]
  | hginv i =>
    rw [BWMAlgebra.incl_g_inv, evalTower_g_inv, evalTower_g_inv, Fin.val_castLE,
      T.coe_gAt_inv_succ (show (i : ℕ) + 2 ≤ n by omega)]
  | he i =>
    rw [BWMAlgebra.incl_e, evalTower_e, evalTower_e, Fin.val_castLE,
      T.eAt_succ (show (i : ℕ) + 2 ≤ n by omega)]
  | hadd a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
  | hmul a b ha hb => rw [map_mul, map_mul, map_mul, map_mul, ha, hb]

/-- The value on the last crossing. -/
theorem evalTower_gLast (n : ℕ) :
    F.evalTower T (n + 2) (gLast F.rC F.dC (-F.etaC) n) = T.g n := by
  rw [gLast, evalTower_g]
  exact congrArg Units.val (T.gAt_last n)

/-- The value on the last cup over a cap. -/
theorem evalTower_eLast (n : ℕ) :
    F.evalTower T (n + 2) (eLast F.rC F.dC (-F.etaC) n) = T.e n := by
  rw [eLast, evalTower_e]
  exact T.eAt_last n

/-- If the generators of a tower generate a level, every element of the level is the value of an
element of the algebra of the family. -/
theorem evalTower_surjective {n : ℕ} (h : Function.Surjective (T.genHom n)) :
    Function.Surjective (F.evalTower T n) := by
  intro a
  obtain ⟨y, rfl⟩ := h a
  induction y using BWMAlgebra.induction with
  | halg c =>
    exact ⟨algebraMap _ _ (algebraMap k C(G, k) c), by
      rw [evalTower_algebraMap, AlgHom.commutes]; rfl⟩
  | hg i => exact ⟨_, (F.evalTower_g T n i).trans (T.genHom_g n i).symm⟩
  | hginv i =>
    refine ⟨_, (F.evalTower_g_inv T n i).trans ?_⟩
    exact congrArg Units.val (congrArg (·⁻¹) (Units.ext (T.genHom_g n i).symm :
      T.gAt n i = Units.map ((T.genHom n).toRingHom.toMonoidHom)
        (BWMAlgebra.g (F.par t).r (F.par t).d (-(F.par t).eta) i)))
  | he i => exact ⟨_, (F.evalTower_e T n i).trans (T.genHom_e n i).symm⟩
  | hadd x y hx hy =>
    obtain ⟨u, hu⟩ := hx
    obtain ⟨v, hv⟩ := hy
    exact ⟨u + v, by rw [map_add, map_add, hu, hv]⟩
  | hmul x y hx hy =>
    obtain ⟨u, hu⟩ := hx
    obtain ⟨v, hv⟩ := hy
    exact ⟨u * v, by rw [map_mul, map_mul, hu, hv]⟩

/-- The element of the algebra of the family whose values are the Jucys–Murphy elements. -/
noncomputable def jmElt : ∀ n, F.BWM (n + 1)
  | 0 => 0
  | n + 1 => gLast F.rC F.dC (-F.etaC) n * BWMAlgebra.ι (jmElt n) *
      gLast F.rC F.dC (-F.etaC) n +
        gLast F.rC F.dC (-F.etaC) n * (1 - eLast F.rC F.dC (-F.etaC) n)

/-- The values of `jmElt` are the Jucys–Murphy elements. -/
theorem evalTower_jmElt : ∀ n, F.evalTower T (n + 1) (F.jmElt n) = T.jm n
  | 0 => map_zero _
  | n + 1 => by
    rw [jmElt, Tower.jm, map_add, map_mul, map_mul, map_mul, map_sub, map_one, evalTower_incl,
      evalTower_gLast, evalTower_eLast, evalTower_jmElt n]

omit t A T in
/-- The continuous function `c` gives the traces of the values of `x` in every tower with the
parameters of the family. -/
def HasTrace (n : ℕ) (x : F.BWM n) (c : C(G, k)) : Prop :=
  ∀ (t : G) (A : ℕ → Type v) [∀ n, Ring (A n)] [∀ n, Algebra k (A n)]
    (T : Tower (F.par t) A), T.trace n (F.evalTower T n x) = algebraMap k (A 0) (c t)

section HasTrace

variable {F}

/-- The traces at the bottom level. -/
theorem hasTrace_zero (c : C(G, k)) : HasTrace.{u, v} F 0 (algebraMap _ _ c) c :=
  fun _ _ _ _ _ => by simp [Tower.trace, evalTower_algebraMap]

/-- The traces at the first level. -/
theorem hasTrace_one (c : C(G, k)) : HasTrace.{u, v} F 1 (algebraMap _ _ c) (F.dC * c) := by
  intro t A _ _ T
  change T.cond 0 (F.evalTower T 1 _) = _
  rw [evalTower_algebraMap, ← (T.incl 0).commutes, Tower.cond_incl, ContinuousMap.mul_apply,
    map_mul, ← Algebra.smul_def]
  rfl

/-- The traces of the products that do not meet the last strand. -/
theorem HasTrace.incl_mul {n : ℕ} {x y : F.BWM (n + 1)} {c : C(G, k)}
    (h : HasTrace.{u, v} F (n + 1) (x * y) c) :
    HasTrace.{u, v} F (n + 2) (BWMAlgebra.ι x * BWMAlgebra.ι y) (F.dC * c) := by
  intro t A _ _ T
  change T.trace (n + 1) (T.cond (n + 1) _) = _
  rw [← map_mul BWMAlgebra.ι, evalTower_incl, Tower.cond_incl, map_smul, h t A T,
    ContinuousMap.mul_apply, map_mul, ← Algebra.smul_def]
  rfl

/-- The traces of the products through the last crossing. -/
theorem HasTrace.gLast_mul {n : ℕ} {x y : F.BWM (n + 1)} {c : C(G, k)}
    (h : HasTrace.{u, v} F (n + 1) (x * y) c) :
    HasTrace.{u, v} F (n + 2)
      (BWMAlgebra.ι x * gLast F.rC F.dC (-F.etaC) n * BWMAlgebra.ι y) (F.rC * c) := by
  intro t A _ _ T
  change T.trace (n + 1) (T.cond (n + 1) _) = _
  rw [map_mul (F.evalTower T (n + 2)), map_mul (F.evalTower T (n + 2)), evalTower_incl,
    evalTower_incl, evalTower_gLast, mul_assoc, Tower.cond_mul_left, Tower.cond_mul_right,
    Tower.cond_g, smul_one_mul, mul_smul_comm, ← map_mul, map_smul, h t A T,
    ContinuousMap.mul_apply, map_mul, ← Algebra.smul_def]
  rfl

/-- The traces of the products through the last cup over a cap. -/
theorem HasTrace.eLast_mul {n : ℕ} {x y : F.BWM (n + 1)} {c : C(G, k)}
    (h : HasTrace.{u, v} F (n + 1) (x * y) c) :
    HasTrace.{u, v} F (n + 2)
      (BWMAlgebra.ι x * eLast F.rC F.dC (-F.etaC) n * BWMAlgebra.ι y) c := by
  intro t A _ _ T
  change T.trace (n + 1) (T.cond (n + 1) _) = _
  rw [map_mul (F.evalTower T (n + 2)), map_mul (F.evalTower T (n + 2)), evalTower_incl,
    evalTower_incl, evalTower_eLast, mul_assoc, Tower.cond_mul_left, Tower.cond_mul_right,
    Tower.cond_e, one_mul, ← map_mul, h t A T]

/-- The traces of a sum. -/
theorem HasTrace.add {n : ℕ} {x y : F.BWM n} {c c' : C(G, k)} (h : HasTrace.{u, v} F n x c)
    (h' : HasTrace.{u, v} F n y c') : HasTrace.{u, v} F n (x + y) (c + c') := fun t A _ _ T => by
  rw [map_add, map_add, h t A T, h' t A T, ContinuousMap.add_apply, map_add]

/-- The traces of a multiple. -/
theorem HasTrace.smul {n : ℕ} {x : F.BWM n} {c : C(G, k)} (h : HasTrace.{u, v} F n x c)
    (s : C(G, k)) : HasTrace.{u, v} F n (s • x) (s * c) := fun t A _ _ T => by
  rw [evalTower_smul, map_smul, h t A T, ContinuousMap.mul_apply, map_mul, ← Algebra.smul_def]

end HasTrace

omit t A T in
/-- One continuous function gives the traces of the values of an element in the towers of two
universes. -/
theorem exists_hasTrace : ∀ (n : ℕ) (x : F.BWM n),
    ∃ c : C(G, k), HasTrace.{u, v} F n x c ∧ HasTrace.{u, v'} F n x c
  | 0, x => by
    obtain ⟨c, rfl⟩ := BWMAlgebra.algebraMap_surjective_of_le_one _ _ _ zero_le_one x
    exact ⟨c, hasTrace_zero c, hasTrace_zero c⟩
  | 1, x => by
    obtain ⟨c, rfl⟩ := BWMAlgebra.algebraMap_surjective_of_le_one _ _ _ le_rfl x
    exact ⟨_, hasTrace_one c, hasTrace_one c⟩
  | n + 2, x => by
    induction x using BWMAlgebra.induction_last with
    | hone y z =>
      obtain ⟨c, h, h'⟩ := exists_hasTrace (n + 1) (y * z)
      exact ⟨_, h.incl_mul, h'.incl_mul⟩
    | hg y z =>
      obtain ⟨c, h, h'⟩ := exists_hasTrace (n + 1) (y * z)
      exact ⟨_, h.gLast_mul, h'.gLast_mul⟩
    | he y z =>
      obtain ⟨c, h, h'⟩ := exists_hasTrace (n + 1) (y * z)
      exact ⟨_, h.eLast_mul, h'.eLast_mul⟩
    | hadd x y hx hy =>
      obtain ⟨a, ha, ha'⟩ := hx
      obtain ⟨b, hb, hb'⟩ := hy
      exact ⟨a + b, ha.add hb, ha'.add hb'⟩
    | hsmul s x hx =>
      obtain ⟨a, ha, ha'⟩ := hx
      exact ⟨s * a, ha.smul s, ha'.smul s⟩

end ParamFamily

end TubaWenzl
