import Canon.Lemmas.LieSuper.Duflo.Central
import Canon.Lemmas.LieSuper.Duflo.Double
import Canon.Lemmas.LieSuper.Duflo.Evaluation
import Canon.Lemmas.LieSuper.Duflo.OddPart
import Canon.Lemmas.LieSuper.Duflo.OddTrace

/-!
# The Duflo–Kirillov map as a convolution

The symmetrization `S(g) → U(g)` is the convolution exponential of the inclusion of `g`, and the
composition of the symmetrization with a differential operator with constant coefficients is a
convolution product.  This gives the two sides of the multiplicativity of the Duflo–Kirillov map
as products in the convolution algebra of `S(g × g)`.
-/

namespace LieSuper

namespace Duflo

open UniversalEnveloping

variable {k : Type*} [Field k] [CharZero k] {L : Type*} [AddCommGroup L] [Module k L]
  (g : LieSuperalgebraB k L)

variable {A : Type*} [Ring A] [Algebra k A]

/-- The family `X, Y` of degree-one maps `S(g × g) → U(g)`: the `i`-th coordinate of the
degree-one component, read in `U(g)`. -/
noncomputable def genU (i : Fin 2) : (Fin 2 → L) →ₗ[k] UniversalEnveloping g :=
  UniversalEnveloping.ι g ∘ₗ coord i

/-- The symmetrization map is the convolution exponential of the inclusion of `g`, read on
the component of degree one. -/
theorem symmetrization_eq_cexp :
    symmetrization g = (cexp (ab g) (ab_bracket g)
      (WithConv.toConv (UniversalEnveloping.ι g ∘ₗ linearPart (ab g) (ab_bracket g)))).ofConv := by
  rw [ofConv_cexp_of_mem
    (toConv_comp_linearPart_mem (ab g) (ab_bracket g) (UniversalEnveloping.ι g))]
  rfl

/-- The square root of the Duflo function is the convolution exponential of its logarithm. -/
theorem dufloSqrt_eq_cexp [FiniteDimensional k L] :
    dufloSqrt g = (cexp (ab g) (ab_bracket g) (WithConv.toConv (dufloLog g))).ofConv := by
  rw [ofConv_cexp]
  rfl

/-- The symmetrization map after the differential operator `∂_F`: the convolution of `F` with
the symmetrization map. -/
theorem symmetrization_comp_diffOp (F : Sym g →ₗ[k] k) :
    symmetrization g ∘ₗ diffOp g F =
      (WithConv.toConv (Algebra.linearMap k (UniversalEnveloping g) ∘ₗ F :
            Sym g →ₗ[k] UniversalEnveloping g) *
        WithConv.toConv (symmetrization g : Sym g →ₗ[k] UniversalEnveloping g)).ofConv := by
  ext u
  change symmetrization g (LinearMap.mul' k (Sym g) (TensorProduct.map
      (Algebra.linearMap k (Sym g) ∘ₗ F) LinearMap.id (comul (ab g) u))) =
    LinearMap.mul' k (UniversalEnveloping g) (TensorProduct.map
      (Algebra.linearMap k (UniversalEnveloping g) ∘ₗ F) (symmetrization g) (comul (ab g) u))
  generalize comul (ab g) u = t
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul a b =>
    rw [TensorProduct.map_tmul, TensorProduct.map_tmul, LinearMap.mul'_apply,
      LinearMap.mul'_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.id_apply,
      Algebra.linearMap_apply, Algebra.linearMap_apply, ← Algebra.smul_def, ← Algebra.smul_def,
      map_smul]
  | add t t' ht ht' => simp only [map_add, ht, ht']

/-- Composition with the sum map `m : S(g × g) → S(g)`, as an algebra map of convolution
algebras. -/
noncomputable def addComap :
    WithConv (Sym g →ₗ[k] A) →ₐ[k] WithConv (Sym₂ g →ₗ[k] A) :=
  convComap (s := ab (double g)) (s' := ab g) (coord 0 + coord 1)
    (fun j x hx => by
      have h0 : x 0 ∈ g.part j := hx 0 (Set.mem_univ 0)
      have h1 : x 1 ∈ g.part j := hx 1 (Set.mem_univ 1)
      exact Submodule.add_mem (g.part j) h0 h1)
    (fun _ _ => map_zero (coord (k := k) (L := L) 0 + coord 1))

omit [CharZero k] in
/-- Composition with the sum map, as a linear map. -/
theorem ofConv_addComap (f : WithConv (Sym g →ₗ[k] A)) :
    (addComap g f).ofConv = f.ofConv ∘ₗ (addMap g).toLinearMap :=
  rfl

/-- Composition with the projection `pᵢ : S(g × g) → S(g)`, as an algebra map of convolution
algebras. -/
noncomputable def projComap (i : Fin 2) :
    WithConv (Sym g →ₗ[k] A) →ₐ[k] WithConv (Sym₂ g →ₗ[k] A) :=
  convComap (s := ab (double g)) (s' := ab g) (coord i)
    (fun _ _ hx => hx i (Set.mem_univ i)) (fun _ _ => rfl)

omit [CharZero k] in
/-- Composition with a projection, as a linear map. -/
theorem ofConv_projComap (i : Fin 2) (f : WithConv (Sym g →ₗ[k] A)) :
    (projComap g i f).ofConv = f.ofConv ∘ₗ (proj g i).toLinearMap :=
  rfl

omit [CharZero k] in
/-- The sum map commutes with the projections onto the elements of degree one. -/
theorem linearPart_addMap (u : Sym₂ g) :
    linearPart (ab g) (ab_bracket g) (addMap g u) =
      linearPart (ab (double g)) (ab_bracket (double g)) u 0 +
        linearPart (ab (double g)) (ab_bracket (double g)) u 1 :=
  linearPart_map _ _ _ (ab_bracket (double g)) (ab_bracket g) u

omit [CharZero k] in
/-- The projection onto a factor commutes with the projections onto the elements of degree
one. -/
theorem linearPart_proj (i : Fin 2) (u : Sym₂ g) :
    linearPart (ab g) (ab_bracket g) (proj g i u) =
      linearPart (ab (double g)) (ab_bracket (double g)) u i :=
  linearPart_map _ _ _ (ab_bracket (double g)) (ab_bracket g) u

omit [CharZero k] in
/-- The projection onto a factor preserves the parts. -/
theorem proj_mem_part (i : Fin 2) {j : ZMod 2} {u : Sym₂ g}
    (hu : u ∈ UniversalEnveloping.part (ab (double g)) j) :
    proj g i u ∈ UniversalEnveloping.part (ab g) j :=
  map_mem_part _ _ _ hu

/-- The symmetrization map after the sum map is the exponential of `X + Y`. -/
theorem addComap_symmetrization :
    addComap g (WithConv.toConv (symmetrization g : Sym g →ₗ[k] UniversalEnveloping g)) =
      cexp (ab (double g)) (ab_bracket (double g))
        (evGen (ab (double g)) (ab_bracket (double g)) (genU g) 0 +
          evGen (ab (double g)) (ab_bracket (double g)) (genU g) 1) := by
  have h : addComap g (WithConv.toConv
      (UniversalEnveloping.ι g ∘ₗ linearPart (ab g) (ab_bracket g))) =
      evGen (ab (double g)) (ab_bracket (double g)) (genU g) 0 +
        evGen (ab (double g)) (ab_bracket (double g)) (genU g) 1 := by
    apply WithConv.ofConv_injective
    ext u
    change UniversalEnveloping.ι g (linearPart (ab g) (ab_bracket g) (addMap g u)) =
      UniversalEnveloping.ι g (linearPart (ab (double g)) (ab_bracket (double g)) u 0) +
        UniversalEnveloping.ι g (linearPart (ab (double g)) (ab_bracket (double g)) u 1)
    rw [linearPart_addMap, map_add]
  rw [symmetrization_eq_cexp, WithConv.toConv_ofConv, ← h]
  exact (cexp_convComap _ _ _ _).symm

/-- The symmetrization map after the projection `pᵢ` is the exponential of `X` or `Y`. -/
theorem projComap_symmetrization (i : Fin 2) :
    projComap g i (WithConv.toConv (symmetrization g : Sym g →ₗ[k] UniversalEnveloping g)) =
      cexp (ab (double g)) (ab_bracket (double g))
        (evGen (ab (double g)) (ab_bracket (double g)) (genU g) i) := by
  have h : projComap g i (WithConv.toConv
      (UniversalEnveloping.ι g ∘ₗ linearPart (ab g) (ab_bracket g))) =
      evGen (ab (double g)) (ab_bracket (double g)) (genU g) i := by
    apply WithConv.ofConv_injective
    ext u
    change UniversalEnveloping.ι g (linearPart (ab g) (ab_bracket g) (proj g i u)) =
      UniversalEnveloping.ι g (linearPart (ab (double g)) (ab_bracket (double g)) u i)
    rw [linearPart_proj]
  rw [symmetrization_eq_cexp, WithConv.toConv_ofConv, ← h]
  exact (cexp_convComap _ _ _ _).symm

/-- The map `χ ∘ ∂_F ∘ m`, for the sum map `m : S(g × g) → S(g)`, as a product in the
convolution algebra: `F ∘ m` times the exponential of `X + Y`. -/
theorem symmetrization_comp_diffOp_comp_addMap (F : Sym g →ₗ[k] k) :
    (symmetrization g ∘ₗ diffOp g F) ∘ₗ (addMap g).toLinearMap =
      (WithConv.toConv (Algebra.linearMap k (UniversalEnveloping g) ∘ₗ F ∘ₗ
          (addMap g).toLinearMap : Sym₂ g →ₗ[k] UniversalEnveloping g) *
        cexp (ab (double g)) (ab_bracket (double g))
          (evGen (ab (double g)) (ab_bracket (double g)) (genU g) 0 +
            evGen (ab (double g)) (ab_bracket (double g)) (genU g) 1)).ofConv := by
  rw [symmetrization_comp_diffOp, ← ofConv_addComap, map_mul, addComap_symmetrization]
  rfl

/-- The map `χ ∘ ∂_F ∘ pᵢ` as a product in the convolution algebra. -/
theorem symmetrization_comp_diffOp_comp_proj (F : Sym g →ₗ[k] k) (i : Fin 2) :
    WithConv.toConv ((symmetrization g ∘ₗ diffOp g F) ∘ₗ (proj g i).toLinearMap :
          Sym₂ g →ₗ[k] UniversalEnveloping g) =
      WithConv.toConv (Algebra.linearMap k (UniversalEnveloping g) ∘ₗ F ∘ₗ
          (proj g i).toLinearMap : Sym₂ g →ₗ[k] UniversalEnveloping g) *
        cexp (ab (double g)) (ab_bracket (double g))
          (evGen (ab (double g)) (ab_bracket (double g)) (genU g) i) := by
  apply WithConv.ofConv_injective
  rw [WithConv.ofConv_toConv, symmetrization_comp_diffOp, ← ofConv_projComap, map_mul,
    projComap_symmetrization]
  rfl

/-- The convolution of `χ ∘ ∂_F ∘ p₀` and `χ ∘ ∂_F ∘ p₁`, for a functional `F` that vanishes on
the odd part: the two functionals move to the left of the exponentials of `X` and `Y`. -/
theorem symmetrization_comp_diffOp_comp_proj_mul (F : Sym g →ₗ[k] k)
    (hF : ∀ u ∈ UniversalEnveloping.part (ab g) 1, F u = 0) :
    WithConv.toConv ((symmetrization g ∘ₗ diffOp g F) ∘ₗ (proj g 0).toLinearMap :
          Sym₂ g →ₗ[k] UniversalEnveloping g) *
        WithConv.toConv ((symmetrization g ∘ₗ diffOp g F) ∘ₗ (proj g 1).toLinearMap :
          Sym₂ g →ₗ[k] UniversalEnveloping g) =
      WithConv.toConv (Algebra.linearMap k (UniversalEnveloping g) ∘ₗ F ∘ₗ
          (proj g 0).toLinearMap : Sym₂ g →ₗ[k] UniversalEnveloping g) *
        WithConv.toConv (Algebra.linearMap k (UniversalEnveloping g) ∘ₗ F ∘ₗ
          (proj g 1).toLinearMap : Sym₂ g →ₗ[k] UniversalEnveloping g) *
        cexp (ab (double g)) (ab_bracket (double g))
          (evGen (ab (double g)) (ab_bracket (double g)) (genU g) 0) *
        cexp (ab (double g)) (ab_bracket (double g))
          (evGen (ab (double g)) (ab_bracket (double g)) (genU g) 1) := by
  have hc : Commute
      (WithConv.toConv (Algebra.linearMap k (UniversalEnveloping g) ∘ₗ F ∘ₗ
          (proj g 1).toLinearMap : Sym₂ g →ₗ[k] UniversalEnveloping g))
      (cexp (ab (double g)) (ab_bracket (double g))
          (evGen (ab (double g)) (ab_bracket (double g)) (genU g) 0)) :=
    commute_toConv_of_even (ab (double g)) (F ∘ₗ (proj g 1).toLinearMap)
      (fun u hu => hF _ (proj_mem_part g 1 hu)) _
  rw [symmetrization_comp_diffOp_comp_proj, symmetrization_comp_diffOp_comp_proj, mul_assoc,
    ← mul_assoc _ _ (cexp _ _ _), ← hc.eq, mul_assoc, mul_assoc, mul_assoc]

/-- A power series `x ↦ ∑ₙ cₙ str ((ad x)ⁿ)` on `g`, as a functional on `S(g)`, vanishes on the
odd part of `S(g)`. -/
theorem byDegree_smul_supertrace_adPow_of_mem_part_one (c : ℕ → k) {u : Sym g}
    (hu : u ∈ UniversalEnveloping.part (ab g) 1) :
    byDegree (ab g) (ab_bracket g) (fun n => c n • (g.supertrace ∘ₗ adPow g n)) u = 0 := by
  obtain ⟨N, hN⟩ := exists_degreeComp_eq_zero (ab g) (ab_bracket g) u
  rw [byDegree_eq_sum (ab g) (ab_bracket g) _ u hN]
  refine Finset.sum_eq_zero fun n _ => ?_
  rw [LinearMap.smul_apply, LinearMap.comp_apply,
    supertrace_adPow_of_mem_part_one g n (degreeComp_mem_part (ab g) (ab_bracket g) hu n),
    smul_zero]

end Duflo

end LieSuper
