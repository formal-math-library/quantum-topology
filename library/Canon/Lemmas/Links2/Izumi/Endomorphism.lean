import Canon.Lemmas.Links2.Izumi.Family

/-!
# Izumi's endomorphism of the Cuntz algebra

Structure constants that solve Izumi's equations give an endomorphism `ρ` of the Cuntz algebra with
the generators `s` and `t g`, and the group acts by automorphisms `α g` with `α g ρ = ρ α (-g)`.
When the order of the group is odd, `ρ ρ` is the direct sum of the identity and of the endomorphisms
`α g ρ`.
-/

noncomputable section

open Finset

namespace Published2

/-- The direct sum of `*`-homomorphisms `φ i` with respect to a Cuntz family: it sends `x` to the
sum of the elements `v i * φ i x * star (v i)`. -/
def IsCuntzFamily.sumHom {ι 𝔄 𝔅 : Type*} [Fintype ι] [CStarAlgebra 𝔄] [CStarAlgebra 𝔅] {v : ι → 𝔄}
    (hv : IsCuntzFamily v) (φ : ι → 𝔅 →⋆ₐ[ℂ] 𝔄) : 𝔅 →⋆ₐ[ℂ] 𝔄 where
  toFun x := ∑ i, v i * φ i x * star (v i)
  map_one' := by simp [hv.sum_mul_star]
  map_mul' x y := by
    classical
    rw [sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum, sum_eq_single i]
    · rw [map_mul]
      simp only [mul_assoc]
      rw [← mul_assoc (star (v i)) (v i), hv.star_mul_self, one_mul]
    · intro j _ hj
      simp only [mul_assoc]
      rw [← mul_assoc (star (v i)) (v j), hv.star_mul_of_ne hj.symm, zero_mul, mul_zero, mul_zero]
    · simp
  map_zero' := by simp
  map_add' x y := by simp [mul_add, add_mul, sum_add_distrib]
  commutes' c := by
    simp only [Algebra.algebraMap_eq_smul_one, map_smul, map_one, mul_smul_comm, smul_mul_assoc, mul_one,
      ← smul_sum, hv.sum_mul_star]
  map_star' x := by simp [star_sum, map_star, mul_assoc]

theorem IsCuntzFamily.sumHom_apply {ι 𝔄 𝔅 : Type*} [Fintype ι] [CStarAlgebra 𝔄] [CStarAlgebra 𝔅] {v : ι → 𝔄}
    (hv : IsCuntzFamily v) (φ : ι → 𝔅 →⋆ₐ[ℂ] 𝔄) (x : 𝔅) :
    hv.sumHom φ x = ∑ i, v i * φ i x * star (v i) := rfl

namespace Izumi

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {A : G → G → ℂ}

/-- The endomorphism `ρ` of the Cuntz algebra. -/
def endo (hA : IsSolution A) : CuntzAlgebra (Option G) →⋆ₐ[ℂ] CuntzAlgebra (Option G) :=
  CuntzAlgebra.lift (isCuntzFamily_rhoFamily CuntzAlgebra.isCuntzFamily_gen hA)

/-- The automorphism `α g` of the Cuntz algebra. -/
def action (g : G) : CuntzAlgebra (Option G) →⋆ₐ[ℂ] CuntzAlgebra (Option G) :=
  CuntzAlgebra.lift (isCuntzFamily_alphaFamily CuntzAlgebra.isCuntzFamily_gen g)

omit [DecidableEq G] in
/-- Izumi's formulas are compatible with `*`-homomorphisms. -/
theorem map_rhoFamily {𝔄 𝔅 : Type*} [CStarAlgebra 𝔄] [CStarAlgebra 𝔅] (φ : 𝔄 →⋆ₐ[ℂ] 𝔅) (v : Option G → 𝔄)
    (i : Option G) : φ (rhoFamily A v i) = rhoFamily A (fun i => φ (v i)) i := by
  cases i <;> simp [rhoFamily, map_star]

theorem endo_gen (hA : IsSolution A) (i : Option G) :
    endo hA (CuntzAlgebra.gen i) = rhoFamily A CuntzAlgebra.gen i :=
  CuntzAlgebra.lift_gen _ i

omit [DecidableEq G] in
theorem action_gen (g : G) (i : Option G) :
    action g (CuntzAlgebra.gen i) = alphaFamily g CuntzAlgebra.gen i :=
  CuntzAlgebra.lift_gen _ i

omit [DecidableEq G] in
theorem action_zero : action (0 : G) = StarAlgHom.id ℂ _ :=
  CuntzAlgebra.hom_ext fun i => by rw [action_gen, alphaFamily_zero]; rfl

omit [DecidableEq G] in
theorem action_add (g h : G) : action (g + h) = (action g).comp (action h) :=
  CuntzAlgebra.hom_ext fun i => by
    rw [StarAlgHom.comp_apply, action_gen, action_gen, add_comm, alphaFamily_add]
    exact (action_gen g _).symm

/-- The relation `α g ρ = ρ α (-g)`. -/
theorem action_endo (hA : IsSolution A) (g : G) :
    (action g).comp (endo hA) = (endo hA).comp (action (-g)) :=
  CuntzAlgebra.hom_ext fun i => by
    rw [StarAlgHom.comp_apply, StarAlgHom.comp_apply, endo_gen, action_gen, map_rhoFamily]
    simp only [action_gen]
    rw [show (fun i => alphaFamily g CuntzAlgebra.gen i) = alphaFamily g (CuntzAlgebra.gen (ι := Option G)) from rfl,
      rhoFamily_alphaFamily, alphaFamily, alphaFamily, endo_gen]

/-- The product `ρ ρ` is the direct sum of the identity and of the endomorphisms `α g ρ`. -/
theorem endo_endo (hA : IsSolution A) (hG : ∀ g : G, ∃ k, k + k = g) :
    (endo hA).comp (endo hA) = CuntzAlgebra.isCuntzFamily_gen.sumHom fun i : Option G =>
      i.elim (StarAlgHom.id ℂ _) fun g => (action g).comp (endo hA) :=
  CuntzAlgebra.hom_ext fun i => by
    have hv := CuntzAlgebra.isCuntzFamily_gen (ι := Option G)
    have h1 : (endo hA).comp (endo hA) (CuntzAlgebra.gen i) =
        rhoFamily A (rhoFamily A CuntzAlgebra.gen) i := by
      rw [StarAlgHom.comp_apply, endo_gen, map_rhoFamily]
      simp only [endo_gen]
    have h2 : ∀ g, action g (endo hA (CuntzAlgebra.gen i)) =
        alphaFamily (-g) (rhoFamily A CuntzAlgebra.gen) i := fun g => by
      rw [← StarAlgHom.comp_apply, action_endo, StarAlgHom.comp_apply, action_gen, alphaFamily, alphaFamily,
        endo_gen]
    rw [h1, ← mul_one (rhoFamily A _ i), ← hv.sum_mul_star, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [← mul_assoc]
    cases j with
    | none => rw [rho_rho_mul_s hv hA]; rfl
    | some g =>
      rw [rho_rho_mul_t hv hA (hG g), ← h2]
      rfl

end Izumi

end Published2
