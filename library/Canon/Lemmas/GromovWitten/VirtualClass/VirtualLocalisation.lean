/-
The virtual localisation formula for the space of stable maps to the sphere.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.SphereNormal
import Canon.Lemmas.GromovWitten.FixedMaps.VirtualTangent
import Canon.Lemmas.GromovWitten.VirtualClass.ConifoldValue
import Canon.Lemmas.GromovWitten.VirtualClass.LocalSum

/-!
# The virtual localisation formula

The deformations and obstructions of a stable map `f` from a curve `C` to the sphere are given by
`H⁰(C, f^*O(2)) + Def C - H¹(C, f^*O(2)) - Aut C`.  If a torus fixes `f`, the part of this that it
moves is the fibre of the virtual normal bundle of the space `F` of fixed maps.  The value of the
virtual class of the space of stable maps at an equivariant class is the integral over `F` of this
class, divided by the Euler class of the virtual normal bundle.  No other linear form has these
values.

## Main definitions

* `GromovWitten.FixedMaps.FixedSpace.restrict`: the restriction of equivariant classes to `F`.

## Main results

* `GromovWitten.FixedMaps.hasLocalForms_iff_eval₂_eq`: the virtual localisation formula.
-/

open Finset GromovWitten.TorusKnotBrane FurtherNotions StableMappingClass.Moduli
open StableMappingClass.Recon AlgebraicTopology
open scoped LaurentPolynomial Nat

noncomputable section

namespace GromovWitten

/-- A Laurent polynomial is determined by its values. -/
theorem eq_of_eval₂_eq {K : Type*} [Field K] [Infinite K] {p q : K[T;T⁻¹]}
    (h : ∀ t, LaurentPolynomial.eval₂ (.id K) t p = LaurentPolynomial.eval₂ (.id K) t q) :
    p = q := by
  obtain ⟨n, f, hf⟩ := (p - q).exists_T_pow
  have h0 : f = 0 := Polynomial.eq_of_infinite_eval_eq _ _ <|
    (Set.finite_singleton (0 : K)).infinite_compl.mono fun t ht => by
      have h1 := LaurentPolynomial.eval₂_toLaurent (.id K) (Units.mk0 t ht) f
      rw [hf, map_mul, map_sub, h, sub_self, zero_mul] at h1
      exact h1.symm.trans Polynomial.eval_zero.symm
  rw [h0, map_zero] at hf
  exact sub_eq_zero.1 ((LaurentPolynomial.isUnit_T (n : ℤ)).mul_left_eq_zero.1 hf.symm)

namespace FixedMaps

attribute [local instance] nonzeroSeqAction

variable {g d a b e r : ℕ}

/-! ### The restriction of equivariant classes to the space of fixed maps -/

namespace FixedSpace

/-- The inclusion of the space of fixed maps into the fixed points of the multiplicative group. -/
def inclusion : C(FixedSpace g 0 0 d,
    MulAction.fixedPoints (Unit → ℂˣ) (StableMap.SmallModuli g 0 d)) where
  toFun x := ⟨StableMap.toSmallModuli g 0 d x.1.1, fun t => by
    obtain ⟨Γ, y, rfl⟩ := exists_glue_eq x
    exact (StableMap.toSmallModuli_smul t _).symm.trans
      (congrArg (StableMap.toSmallModuli g 0 d) (smul_glueMap Γ.exists_slot t y))⟩
  continuous_toFun := continuous_iSup_dom.2 fun Γ => continuous_coinduced_dom.2
    (((StableMap.toSmallModuli g 0 d).continuous.comp
      (continuous_glueMap Γ.exists_slot)).subtype_mk _)

/-- The **restriction of equivariant classes** of the space of stable maps to the space of fixed
maps: polynomials in the parameter over its cohomology. -/
def restrict : MapCohomology g d →ₐ[ℂ] Polynomial (ComplexCohomology (FixedSpace g 0 0 d)) :=
  (Polynomial.mapAlgHom (StableMappingClass.cohomologyRingTransport ℂ inclusion)).comp
    (fixedPullback (F := MulAction.fixedPoints (Unit → ℂˣ) (StableMap.SmallModuli g 0 d))
      ⟨Subtype.val, continuous_subtype_val⟩ fun t y => y.2 t)

/-- The restriction to the maps with one graph. -/
theorem map_restrict (hd : 0 < d) (Γ : FixedGraph g d 0 a b e) (x : MapCohomology g d) :
    (restrict x).map (ComplexCohomology.pullback ⟨NumberedGraph.glue ⟨Γ, ![], fun v _ =>
      exists_slotVertex_eq_of_pos hd Γ v⟩, NumberedGraph.continuous_glue _⟩).toRingHom =
        graphPullback hd Γ x := by
  let k : C(∀ v, SmallModuli (Γ.genus v) (numPoints Γ ![] v),
      MulAction.fixedPoints (Unit → ℂˣ) (StableMap.SmallModuli g 0 d)) :=
    ⟨fun y => ⟨graphMap hd Γ y, fun t => smul_graphMap hd Γ t y⟩,
      (graphMap hd Γ).continuous.subtype_mk _⟩
  have h := congrArg (Polynomial.map (StableMappingClass.cohomologyRingTransport ℂ
    (⟨fun x v => toSmallModuli _ _ (x v), by fun_prop⟩ :
      C(VertexModuli Γ, ∀ v, SmallModuli (Γ.genus v) (numPoints Γ ![] v)))).toRingHom)
    (fixedPullback_comp (F := MulAction.fixedPoints (Unit → ℂˣ) (StableMap.SmallModuli g 0 d))
      ⟨Subtype.val, continuous_subtype_val⟩ (fun t y => y.2 t) k x)
  refine Eq.trans ?_ h.symm
  refine (Polynomial.map_map ..).trans (Eq.trans ?_ (Polynomial.map_map ..).symm)
  refine congrArg (Polynomial.map · _) (RingHom.ext fun y => (transport_pullback _ k inclusion _
    (ContinuousMap.ext fun z => Subtype.ext ?_) y).symm)
  exact congrArg (StableMap.toSmallModuli g 0 d) (congrArg (fun z => (glueMap (fun v _ =>
    exists_slotVertex_eq_of_pos hd Γ v) z : StableMap.Moduli g 0 d))
      (funext fun v => (toSmallModuli _ _).symm_apply_apply (z v)))

/-- The restriction to the maps with one graph, at a value of the parameter. -/
theorem pullback_glue_eval_restrict (hd : 0 < d) (Γ : FixedGraph g d 0 a b e)
    (x : MapCohomology g d) (t : ℂ) : ComplexCohomology.pullback ⟨NumberedGraph.glue ⟨Γ, ![],
      fun v _ => exists_slotVertex_eq_of_pos hd Γ v⟩, NumberedGraph.continuous_glue _⟩
        ((restrict x).eval (algebraMap ℂ _ t)) = (graphPullback hd Γ x).eval (algebraMap ℂ _ t) := by
  rw [← map_restrict, ← AlgHom.commutes (ComplexCohomology.pullback ⟨NumberedGraph.glue ⟨Γ, ![],
    fun v _ => exists_slotVertex_eq_of_pos hd Γ v⟩, NumberedGraph.continuous_glue _⟩) t]
  exact (Polynomial.eval_map_apply _ _).symm

end FixedSpace

/-! ### The formula -/

/-- **The fixed part of the virtual tangent space** at a fixed stable map `f` from a curve `C` to the
sphere is the tangent space of the space `F` of fixed maps: the differential of `f` is bijective from
the part of `Aut C` to that of `H⁰(C, f^*O(2))`, the part of `Def C` is the sum of the deformations
of the curves at the vertices, and that of `H¹(C, f^*O(2))` is zero.  So the virtual class of `F` is
its fundamental class. -/
theorem AssembledMap.sphereTangent_weight_zero {Γ : FixedGraph g d 0 a b e}
    (A : AssembledMap Γ ![]) (hd : 0 < d) {t : ℂ} (ht : t ≠ 0) :
    Set.BijOn (mapDifferential A.map.mdifferentiable (branches_subset_specialSet A.map.curve))
      (LinearMap.ker (RiemannSurface.fieldAction ⟨A.torusField t, (A.isRotation t).mem⟩))
      (LinearMap.ker (sectionAction A.map.mdifferentiable (A.isTorusField t) t 2)) ∧
    Set.BijOn (IsPart.gluedDeformations A.isAssembly.isPart) Set.univ
      (LinearMap.ker (deformationAction ⟨A.torusField t, (A.isRotation t).mem⟩)) ∧
    LinearMap.ker (obstructionAction A.map.mdifferentiable A.map.toFun_node (A.isTorusField t) t 2) =
      ⊥ :=
  ⟨A.isAssembly.bijOn_mapDifferential ht (A.isTorusField _) (A.isRotation _),
    (A.virtualTangent_weight_zero hd ht (α := fun _ => t) rfl).2.1,
    A.isAssembly.ker_obstructionAction ht (A.isTorusField _) (A.isRotation _)⟩

/-- The torus moves all obstructions. -/
theorem eulerClass_moving_tangentObstruction (Γ : FixedGraph g d 0 a b e) {t : ℂ} (ht : t ≠ 0) :
    (tangentObstruction Γ ![] t).moving.eulerClass (two_lt_numPoints Γ ![]) =
      (tangentObstruction Γ ![] t).eulerClass (two_lt_numPoints Γ ![]) :=
  TorusBundle.eulerClass_moving_of_ne_zero _ _ fun _ => frameWeight_two_ne_zero ht _

/-- **The Euler class of the residues and the branch points** of a numbered graph is that of the
tangent space at the branch divisor, divided by that of the virtual normal bundle. -/
theorem eval_graphEuler_eq (hd : 0 < d) (Γ : FixedGraph g d 0 a b e) {t : ℂ} (ht : t ≠ 0) {j : ℕ}
    (hr : r + 2 = 2 * g + 2 * d) (hj : ∑ i, branchNumber Γ (.inl i) = j) :
    (graphEuler hd Γ).eval (algebraMap ℂ _ t) =
      ((-1) ^ (r - j) * j ! * (r - j)! * t ^ r : ℂ) • inverseNormalClass Γ ![] t := by
  have h := eval_graphEuler_mul hd Γ ht hr hj
  obtain ⟨u, hu⟩ := TorusBundle.isUnit_eulerClass_moving
    ((sectionBundle Γ ![] t t 2).sum (defBundle Γ ![] t)) (two_lt_numPoints Γ ![])
  rw [inverseNormalClass, ← hu, Ring.inverse_unit, ← smul_mul_assoc, Units.eq_mul_inv_iff_mul_eq,
    hu, TorusBundle.eulerClass_moving_sum, TorusBundle.eulerClass_moving_sum,
    eulerClass_moving_defBundle Γ _ ht, eulerClass_moving_tangentObstruction Γ ht,
    eulerClass_moving_autBundle Γ _ ht, h]

variable {hd : 0 < d} {hr : r + 2 = 2 * g + 2 * d} {c : MapCohomology g d →ₗ[ℂ] ℂ[T;T⁻¹]}

/-- The value of the virtual class as a sum over the numbered graphs. -/
theorem HasLocalForms.eval₂_eq_sumFixedGraph (hc : HasLocalForms hd hr c)
    (x : MapCohomology g d) (t : ℂˣ) :
    LaurentPolynomial.eval₂ (.id ℂ) t (c x) = sumFixedGraph g d 0 fun Γ =>
      (∏ k, (Γ.degree k : ℂ))⁻¹ * graphIntegral (fun v => Γ.genus v) (numPoints Γ ![])
        ((graphPullback hd Γ x).eval (algebraMap ℂ _ (t : ℂ)) *
          (inverseNormalClass Γ ![] (t : ℂ)).1) := by
  have h := congrArg (LaurentPolynomial.eval₂ (.id ℂ) t) (hc.T_mul_eq_sum x)
  rw [map_mul, LaurentPolynomial.eval₂_T_n, LaurentPolynomial.eval₂_toLaurent] at h
  refine mul_left_cancel₀ (pow_ne_zero r t.ne_zero) (h.trans ?_)
  refine (Polynomial.eval_finsetSum _ _ _).trans ?_
  have h2 := sum_mul_sumFixedGraph (g := g) (d := d) {()} (fun _ => (t : ℂ) ^ r)
    fun _ {a b e} Γ => (∏ k, (Γ.degree k : ℂ))⁻¹ * graphIntegral (fun v => Γ.genus v)
      (numPoints Γ ![]) ((graphPullback hd Γ x).eval (algebraMap ℂ _ (t : ℂ)) *
        (inverseNormalClass Γ ![] (t : ℂ)).1)
  simp only [sum_singleton] at h2
  simp only [Polynomial.eval_smul, smul_eq_mul, eval_localForm]
  refine (sum_mul_sumFixedGraph _ _ _).trans (Eq.trans ?_ h2.symm)
  refine sum_congr rfl fun e _ => sum_congr rfl fun a _ => sum_congr rfl fun b _ =>
    congrArg (· / _) (sum_congr rfl fun Γ _ => ?_)
  have h3 := sum_branchNumber_add_two hd Γ
  rw [Fintype.sum_sum_type] at h3
  have h4 : ∑ v, branchNumber Γ (.inl v) < r + 1 := by omega
  refine (sum_eq_single ⟨_, h4⟩ (fun j _ hj => ?_) fun h => absurd (mem_univ _) h).trans ?_
  · rw [if_neg fun h => hj (Fin.ext h.symm), mul_zero]
  · rw [if_pos rfl, eval_graphEuler_eq hd Γ t.ne_zero hr rfl, Subalgebra.coe_smul, mul_smul_comm,
      map_smul, smul_eq_mul, prod_erase_sub_eq, mul_div_assoc, ← mul_assoc, ← mul_assoc,
      inv_mul_cancel₀, one_mul, div_eq_inv_mul]
    simp [Nat.factorial_ne_zero]

/-- **The virtual localisation formula** for the virtual class. -/
theorem HasLocalForms.eval₂_eq (hc : HasLocalForms hd hr c) (x : MapCohomology g d) (t : ℂˣ) :
    LaurentPolynomial.eval₂ (.id ℂ) t (c x) = FixedSpace.integral
      ((FixedSpace.restrict x).eval (algebraMap ℂ _ (t : ℂ)) *
        FixedSpace.inverseNormalClass (t : ℂ)) := by
  refine (hc.eval₂_eq_sumFixedGraph x t).trans (Eq.trans ?_
    (FixedSpace.integral_eq_sumFixedGraph _).symm)
  refine sum_congr rfl fun e _ => sum_congr rfl fun a _ => sum_congr rfl fun b _ =>
    congrArg (· / _) (sum_congr rfl fun Γ _ => ?_)
  refine Eq.trans ?_ (Fintype.sum_subsingleton _ ![]).symm
  rw [dif_pos fun v _ => exists_slotVertex_eq_of_pos hd Γ v, map_mul,
    FixedSpace.pullback_glue_inverseNormalClass, FixedSpace.pullback_glue_eval_restrict hd Γ x]

/-- **The virtual class is the linear form of the virtual localisation formula.**  Its value at an
equivariant class `x` is the integral over the space of fixed maps of the restriction of `x`, divided
by the Euler class of the virtual normal bundle.  The deformations and obstructions of a map `f` from
a curve `C` are `H⁰(C, f^*O(2)) + Def C - H¹(C, f^*O(2)) - Aut C`.  The virtual normal bundle is the
part of them that the torus moves (`FixedSpace.pullback_glue_inverseNormalClass_eq`), and the rest is
the tangent space of the space of fixed maps (`AssembledMap.sphereTangent_weight_zero`). -/
theorem hasLocalForms_iff_eval₂_eq : HasLocalForms hd hr c ↔ ∀ x (t : ℂˣ),
    LaurentPolynomial.eval₂ (.id ℂ) t (c x) = FixedSpace.integral
      ((FixedSpace.restrict x).eval (algebraMap ℂ _ (t : ℂ)) *
        FixedSpace.inverseNormalClass (t : ℂ)) := by
  refine ⟨fun hc => hc.eval₂_eq, fun h => ?_⟩
  obtain ⟨c', hc', -⟩ := existsUnique_hasLocalForms hd hr
  rwa [LinearMap.ext fun x => eq_of_eval₂_eq fun t => (h x t).trans (hc'.eval₂_eq x t).symm]

end FixedMaps

end GromovWitten
