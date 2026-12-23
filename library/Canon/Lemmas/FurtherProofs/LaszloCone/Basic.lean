/-
Harmonic velocities at a tuple in SU(n) and the action of its stabiliser.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Locus.Slice
import Canon.Lemmas.FurtherTheory.Faithful.Locus.SymplecticForm

/-!
# Harmonic velocities

Let `a` be a tuple in `SU(n)` with a central value at the relator of the surface group, reducible or
not.  The velocities at `a` that keep the relator to first order and are orthogonal to those of the
conjugations form a space on which the stabiliser of `a` acts.  A slice at `a` is a family of tuples
over this space that meets all the classes near that of `a`.

## Main definitions

* `LaszloCone.stabiliser`: the matrices whose conjugation fixes a tuple.
* `LaszloCone.harmonic`, `LaszloCone.Harmonic`: the harmonic velocities.
* `LaszloCone.harmonicAd`, `LaszloCone.harmonicBracket`: the action of the stabiliser on them.
* `LaszloCone.cupForm`: the two-form of the relator on velocities.
* `LaszloCone.IsSlice`: slices.
* `LaszloCone.cone`: the harmonic velocities with trivial infinitesimal stabiliser and zero moment.
-/

open Filter Topology Matrix FlatConnection FurtherTheory.Faithful
open scoped ContDiff Matrix.Norms.L2Operator

noncomputable section

namespace LaszloCone

variable {g n : ℕ}

/-- The matrices whose conjugation fixes a tuple. -/
def stabiliser (a : Tuple g n) : Subgroup (specialUnitaryGroup (Fin n) ℂ) where
  carrier := {k | conjTuple k a = a}
  mul_mem' {k l} hk hl := by
    rw [Set.mem_ofPred_eq] at hk hl ⊢
    rw [conjTuple_mul, hl, hk]
  one_mem' := conjTuple_one a
  inv_mem' {k} hk := by
    rw [Set.mem_ofPred_eq] at hk ⊢
    conv_lhs => rw [← hk, ← conjTuple_mul, inv_mul_cancel, conjTuple_one]

variable {a : Tuple g n}

/-- Membership in the stabiliser. -/
theorem mem_stabiliser {k : specialUnitaryGroup (Fin n) ℂ} :
    k ∈ stabiliser a ↔ conjTuple k a = a := Iff.rfl

/-- The stabiliser of a tuple commutes with its members. -/
theorem commute_of_mem_stabiliser {k : specialUnitaryGroup (Fin n) ℂ} (hk : k ∈ stabiliser a)
    (x : Fin g × Fin 2) : k * a x = a x * k :=
  mul_inv_eq_iff_eq_mul.1 (congrFun hk x)

variable (a) in
/-- The harmonic velocities at a tuple: those that keep the relator to first order and are
orthogonal to the velocities of the conjugations. -/
def harmonic : Submodule ℝ (Fin g × Fin 2 → suAlgebra n) where
  carrier := {u | relatorMap a u = 0 ∧ ∀ X, ∑ x, suForm n (orbitMap a X x) (u x) = 0}
  add_mem' hu hv := ⟨by rw [map_add, hu.1, hv.1, add_zero], fun X => by
    simp only [Pi.add_apply, map_add, Finset.sum_add_distrib, hu.2, hv.2, add_zero]⟩
  zero_mem' := ⟨map_zero _, fun X => by simp⟩
  smul_mem' c u hu := ⟨by rw [map_smul, hu.1, smul_zero], fun X => by
    simp only [Pi.smul_apply, map_smul, ← Finset.smul_sum, hu.2, smul_zero]⟩

/-- The differential of the relator commutes with the maps that commute with the tuple. -/
theorem relatorMap_comp {T : suAlgebra n →ₗ[ℝ] suAlgebra n}
    (hT : ∀ x X, T (suAd n (a x) X) = suAd n (a x) (T X)) (u : Fin g × Fin 2 → suAlgebra n) :
    relatorMap a (fun x => T (u x)) = T (relatorMap a u) := by
  have h : ∀ w X, T (suAd n (FreeGroup.lift a w) X) = suAd n (FreeGroup.lift a w) (T X) :=
      fun w => by
    induction w using FreeGroup.induction_on with
    | C1 => simp
    | of x => simpa using hT x
    | inv_of x _ =>
      intro X
      have h1 := hT x (suAd n (a x)⁻¹ X)
      rw [Representation.self_inv_apply] at h1
      rw [map_inv, FreeGroup.lift_apply_of, h1, Representation.inv_self_apply]
    | mul v w hv hw => simp [hv, hw]
  simp only [relatorMap, Goldman.relatorDifferential, LinearMap.comp_apply, LinearMap.sum_apply,
    LinearMap.add_apply, LinearMap.sub_apply, map_sum, map_add, map_sub, MonoidHom.comp_apply, h,
    LinearMap.prod_apply, LinearMap.fst_apply, LinearMap.snd_apply, LinearMap.proj_apply]
  rfl

/-- A map that commutes with the tuple, as its adjoint does, preserves the harmonic velocities. -/
theorem comp_mem_harmonic {T T' : suAlgebra n →ₗ[ℝ] suAlgebra n}
    (hT : ∀ x X, T (suAd n (a x) X) = suAd n (a x) (T X))
    (hT' : ∀ x X, T' (suAd n (a x) X) = suAd n (a x) (T' X))
    (h : ∀ X Y, suForm n X (T Y) = suForm n (T' X) Y) {u : Fin g × Fin 2 → suAlgebra n}
    (hu : u ∈ harmonic a) : (fun x => T (u x)) ∈ harmonic a := by
  refine ⟨by rw [relatorMap_comp hT, hu.1, map_zero], fun X => ?_⟩
  rw [← hu.2 (T' X)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [h, orbitMap_apply, orbitMap_apply, map_sub, hT']

/-- The adjoint action of an element of the stabiliser commutes with the tuple. -/
theorem suAd_comm_of_mem_stabiliser {k : specialUnitaryGroup (Fin n) ℂ} (hk : k ∈ stabiliser a)
    (x : Fin g × Fin 2) (X : suAlgebra n) :
    suAd n k (suAd n (a x) X) = suAd n (a x) (suAd n k X) := by
  rw [← Module.End.mul_apply, ← map_mul, commute_of_mem_stabiliser hk, map_mul,
    Module.End.mul_apply]

/-- The adjoint of the adjoint action of a matrix is that of its inverse. -/
theorem suForm_suAd_right (k : specialUnitaryGroup (Fin n) ℂ) (X Y : suAlgebra n) :
    suForm n X (suAd n k Y) = suForm n (suAd n k⁻¹ X) Y := by
  rw [← suForm_suAd k (suAd n k⁻¹ X), Representation.self_inv_apply]

variable (a) in
/-- The normed space of harmonic velocities. -/
def Harmonic : Type := harmonic a

instance : NormedAddCommGroup (Harmonic a) := inferInstanceAs (NormedAddCommGroup (harmonic a))

instance : NormedSpace ℝ (Harmonic a) := inferInstanceAs (NormedSpace ℝ (harmonic a))

instance : FiniteDimensional ℝ (Harmonic a) := inferInstanceAs (FiniteDimensional ℝ (harmonic a))

variable (a) in
/-- The inclusion of the harmonic velocities. -/
def Harmonic.incl : Harmonic a →L[ℝ] Fin g × Fin 2 → suAlgebra n :=
  LinearMap.toContinuousLinearMap (harmonic a).subtype

/-- The action of an element of the stabiliser on the harmonic velocities. -/
def harmonicAd (k : stabiliser a) : Harmonic a ≃ₗᵢ[ℝ] Harmonic a where
  toFun u := ⟨fun x => suAd n k.1 (u.1 x), comp_mem_harmonic (suAd_comm_of_mem_stabiliser k.2)
    (suAd_comm_of_mem_stabiliser (k⁻¹).2) (suForm_suAd_right k.1) u.2⟩
  invFun u := ⟨fun x => suAd n (k⁻¹).1 (u.1 x),
    comp_mem_harmonic (suAd_comm_of_mem_stabiliser (k⁻¹).2)
      (suAd_comm_of_mem_stabiliser (k⁻¹)⁻¹.2) (suForm_suAd_right (k⁻¹).1) u.2⟩
  map_add' u v := Subtype.ext (funext fun x => map_add (suAd n k.1) (u.1 x) (v.1 x))
  map_smul' c u := Subtype.ext (funext fun x => map_smul (suAd n k.1) c (u.1 x))
  left_inv u := Subtype.ext (funext fun x => Representation.inv_self_apply _ _ _)
  right_inv u := Subtype.ext (funext fun x => Representation.self_inv_apply _ _ _)
  norm_map' u := by
    have h : ∀ Y : suAlgebra n, ‖suAd n k.1 Y‖ = ‖Y‖ := fun Y => by
      have h1 : star k.1.1 ∈ unitary (Matrix (Fin n) (Fin n) ℂ) :=
        Unitary.star_mem (mem_specialUnitaryGroup_iff.1 k.1.2).1
      rw [Submodule.coe_norm, coe_suAd, CStarRing.norm_mul_mem_unitary _ h1,
        CStarRing.norm_mem_unitary_mul _ (mem_specialUnitaryGroup_iff.1 k.1.2).1,
        Submodule.coe_norm]
    show ‖fun x => suAd n k.1 (u.1 x)‖ = ‖u.1‖
    exact congrArg NNReal.toReal (Finset.sup_congr rfl fun x _ => NNReal.eq (h _))

/-- The bracket with an element of the Lie algebra. -/
def suBracket (X : suAlgebra n) : suAlgebra n →ₗ[ℝ] suAlgebra n where
  toFun Y := ⟨X.1 * Y.1 - Y.1 * X.1, by
    refine mem_suAlgebra.2 ⟨?_, by rw [trace_sub, trace_mul_comm, sub_self]⟩
    rw [star_sub, star_mul, star_mul, X.2.1, Y.2.1]
    noncomm_ring⟩
  map_add' Y Z := Subtype.ext (by simp; noncomm_ring)
  map_smul' c Y := Subtype.ext (by simp [smul_sub])

/-- The matrix of a bracket. -/
@[simp] theorem coe_suBracket (X Y : suAlgebra n) : (suBracket X Y).1 = X.1 * Y.1 - Y.1 * X.1 := rfl

/-- The bracket with an element that the tuple fixes commutes with the tuple. -/
theorem suBracket_suAd {X : suAlgebra n} (hX : orbitMap a X = 0) (x : Fin g × Fin 2)
    (Y : suAlgebra n) : suBracket X (suAd n (a x) Y) = suAd n (a x) (suBracket X Y) := by
  have h1 : suAd n (a x) X = X := (sub_eq_zero.1 (congrFun hX x)).symm
  have h2 : (a x).1 * X.1 = X.1 * (a x).1 := by
    conv_rhs => rw [← h1, coe_suAd, mul_assoc, su_star_mul, mul_one]
  have h3 : X.1 * star (a x).1 = star (a x).1 * X.1 := by
    have h4 := congrArg star h2
    rw [star_mul, star_mul, X.2.1, neg_mul, mul_neg, neg_inj] at h4
    exact h4
  refine Subtype.ext ?_
  simp only [coe_suBracket, coe_suAd, mul_sub, sub_mul]
  rw [← mul_assoc, ← mul_assoc, ← h2, mul_assoc _ _ X.1, ← h3]
  simp only [mul_assoc]

/-- The bracket with an element is skew for the invariant form. -/
theorem suForm_suBracket (X Y Z : suAlgebra n) :
    suForm n Y (suBracket X Z) = suForm n (suBracket (-X) Y) Z := by
  have h : Matrix.trace (Y.1 * (Z.1 * X.1)) = Matrix.trace (X.1 * Y.1 * Z.1) := by
    rw [← mul_assoc, trace_mul_comm, mul_assoc]
  rw [suForm_apply, suForm_apply, coe_suBracket, coe_suBracket, mul_sub, trace_sub, h,
    Submodule.coe_neg, neg_mul, mul_neg, sub_neg_eq_add, add_mul, trace_add, neg_mul, trace_neg,
    ← mul_assoc]
  ring_nf

/-- The action of the infinitesimal stabiliser on the harmonic velocities. -/
def harmonicBracket (X : LinearMap.ker (orbitMap a)) : Harmonic a →L[ℝ] Harmonic a :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => ⟨fun x => suBracket X.1 (u.1 x), comp_mem_harmonic (suBracket_suAd X.2)
        (suBracket_suAd (-X).2) (suForm_suBracket X.1) u.2⟩
      map_add' := fun u v => Subtype.ext (funext fun x => map_add (suBracket X.1) (u.1 x) (v.1 x))
      map_smul' := fun c u => Subtype.ext (funext fun x => map_smul (suBracket X.1) c (u.1 x)) }

/-- The matrices of the action of the infinitesimal stabiliser. -/
@[simp] theorem coe_harmonicBracket (X : LinearMap.ker (orbitMap a)) (w : Harmonic a)
    (x : Fin g × Fin 2) : (harmonicBracket X w).1 x = suBracket X.1 (w.1 x) := rfl

/-- The values at words of the tuples moved from `a`. -/
def movedHom (a : Tuple g n) (X : Fin g × Fin 2 → suAlgebra n) :
    FreeGroup (Fin g × Fin 2) →* Matrix (Fin n) (Fin n) ℂ :=
  (specialUnitaryGroup (Fin n) ℂ).subtype.comp (FreeGroup.lift (moved a X))

/-- The two-form of the relator on the velocities at a tuple. -/
def cupForm (a : Tuple g n) (u v : Fin g × Fin 2 → suAlgebra n) : ℝ :=
  -(wordForm (traceRe n) (movedHom a) (surfaceWord g) 0 u v / 2)

/-- **A slice** at a tuple `a` with a central value at the relator: a family `σ` over the harmonic
velocities, equivariant under the stabiliser, such that the tuple moved by `σ w` has at the relator
the value of `a` times the exponential of an element `m w` fixed by `a`.  Every tuple near `a` with
the same value at the relator is conjugate to a member of the family, by the exponential of an
element that is small with the distance from `a`, and two small members are conjugate only by the
stabiliser. -/
structure IsSlice (a : Tuple g n) (σ : Harmonic a → Fin g × Fin 2 → suAlgebra n)
    (m : Harmonic a → suAlgebra n) : Prop where
  apply_zero : σ 0 = 0
  moment_zero : m 0 = 0
  hasFDerivAt : HasFDerivAt σ (Harmonic.incl a) 0
  contDiffAt : ∀ᶠ w in 𝓝 0, ContDiffAt ℝ ∞ σ w ∧ ContDiffAt ℝ ∞ m w
  relator : ∀ᶠ w in 𝓝 0, orbitMap a (m w) = 0 ∧
    FreeGroup.lift (moved a (σ w)) (FreeGroup.mk (surfaceWord g)) =
      suExp (m w) * FreeGroup.lift a (FreeGroup.mk (surfaceWord g))
  equivariant : ∀ᶠ w in 𝓝 0, ∀ k : stabiliser a,
    (σ (harmonicAd k w) = fun x => suAd n k.1 (σ w x)) ∧ m (harmonicAd k w) = suAd n k.1 (m w)
  exists_conj : ∃ p : Tuple g n → suAlgebra n × Harmonic a,
    (p =O[𝓝 a] fun b => values b - values a) ∧
      ∀ᶠ b in 𝓝 a, FreeGroup.lift b (FreeGroup.mk (surfaceWord g)) =
        FreeGroup.lift a (FreeGroup.mk (surfaceWord g)) →
          conjTuple (suExp (p b).1) (moved a (σ (p b).2)) = b
  eq_of_conj : ∀ᶠ p in 𝓝 (0 : Harmonic a) ×ˢ 𝓝 (0 : Harmonic a), ∀ k,
    conjTuple k (moved a (σ p.1)) = moved a (σ p.2) →
      ∃ hk : k ∈ stabiliser a, p.2 = harmonicAd ⟨k, hk⟩ p.1

variable (a) in
/-- The harmonic velocities with trivial infinitesimal stabiliser and zero moment. -/
def cone : Set (Harmonic a) :=
  {w | ∀ X : LinearMap.ker (orbitMap a),
    cupForm a (harmonicBracket X w).1 w.1 = 0 ∧ (harmonicBracket X w = 0 → X = 0)}

end LaszloCone

end
