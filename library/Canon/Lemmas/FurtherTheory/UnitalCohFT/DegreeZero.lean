/-
The underlying topological field theory of a cohomological field theory.
-/
import Canon.Lemmas.FurtherTheory.UnitalCohFT.HomogeneityWeights

/-!
# The degree-zero part is determined by the product

Every component of a Deligne–Mumford space meets the boundary, where the classes of a cohomological
field theory are those of smaller curves.  So the values of its classes at points, and with them its
classes of degree zero, are determined by the pairing and the quantum product.

## Main results

* `FurtherTheory.CohFT.degreeZero_mul`: the degree-zero part has the same product.
* `FurtherTheory.CohFT.valueAt_omega_eq`, `degreeZero_omega_eq`.
-/

open AlgebraicTopology StableMappingClass.Moduli StableMappingClass.Recon

noncomputable section

namespace FurtherTheory

/-- The value of a product at a point is the product of the values. -/
theorem DeligneMumford.valueAt_mul {X : Type 1} [TopologicalSpace X] (p : X)
    (a b : ComplexCohomology X) : ComplexCohomology.valueAt p (a * b) =
      ComplexCohomology.valueAt p a * ComplexCohomology.valueAt p b := by
  let f : C(PUnit.{2}, X) := ContinuousMap.const _ p
  have h : ∀ c, ComplexCohomology.valueAt p c =
      ComplexCohomology.valueAt PUnit.unit (ComplexCohomology.pullback f c) :=
    fun c => (valueAt_pullback f PUnit.unit c).symm
  rw [h a, h b, h, map_mul, eq_valueAt_smul_one PUnit.unit (ComplexCohomology.pullback f a),
    eq_valueAt_smul_one PUnit.unit (ComplexCohomology.pullback f b), smul_mul_smul_comm, one_mul]
  simp [valueAt_unit]

/-- The value at a point only sees the part of degree zero. -/
theorem DeligneMumford.valueAt_degreeZero {X : Type*} [TopologicalSpace X] (p : X)
    (a : ComplexCohomology X) : ComplexCohomology.valueAt p (ComplexCohomology.degreeZero X a) =
      ComplexCohomology.valueAt p a :=
  congrArg (fun c => singularCohomologyZeroEquiv ℂ X ℂ c (ZerothHomotopy.mk p))
    (DirectSum.component.lof_self ℂ 0 _)

open DeligneMumford

namespace CohFT

/-- **The degree-zero part has the same product.** -/
theorem degreeZero_mul {M : ModuliIntersectionData} {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (F : UnitalCohFT M V) (u w : V) : F.degreeZero.mul u w = F.mul u w := by
  have h : F.degreeZero.threePoint = F.threePoint := by
    rw [UnitalCohFT.threePoint, UnitalCohFT.threePoint]
    split_ifs with h
    · exact MultilinearMap.ext fun v => valueAt_degreeZero _ _
    · rfl
  rw [UnitalCohFT.mul, h]
  rfl

variable {M : ModuliIntersectionData.{1}} {V : Type} [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] {F F' : UnitalCohFT M V}

/-- **Theories with the same Frobenius algebra have the same values at points.** -/
theorem valueAt_omega_eq (hM : M.IsDeligneMumford) (hp : F'.pairing = F.pairing)
    (h : ∀ u w, F'.mul u w = F.mul u w) {g n : ℕ} (v : Fin n → V) (p : M.space g n) :
    ComplexCohomology.valueAt p (F'.omega g n v) = ComplexCohomology.valueAt p (F.omega g n v) := by
  have H := intersectionFacts_of_isDeligneMumford hM
  let b := Module.finBasis ℂ V
  have hd : F'.pairing.dualBasis F'.pairing_nondegenerate b =
      F.pairing.dualBasis F.pairing_nondegenerate b := by
    simp only [hp]
  induction hN : 3 * g + n using Nat.strong_induction_on generalizing g n with
  | _ N ih =>
    subst hN
    have hs : 2 < 2 * g + n := H.stable_of_nonempty g n ⟨p⟩
    rcases (show 3 ≤ 3 * g + n by omega).eq_or_lt with h3 | h3
    · obtain ⟨rfl, rfl⟩ : g = 0 ∧ n = 3 := by omega
      rw [show v = ![v 0, v 1, v 2] from funext fun i => by fin_cases i <;> rfl, omega_three_eq hM,
        omega_three_eq hM, h, hp]
    · obtain ⟨y, hy, hyp⟩ := H.exists_boundary_joined g n h3 p
      refine (valueAt_congr hyp _).symm.trans (Eq.trans ?_ (valueAt_congr hyp _))
      simp only [ModularGluingData.boundary, Set.mem_union, Set.mem_iUnion, Set.mem_range] at hy
      rcases hy with ⟨g₁, n₁, g₂, n₂, h₁, h₂, σ, ⟨x, y⟩, rfl⟩ | ⟨g', h', σ, x, rfl⟩
      · have hs₁ := H.stable_of_nonempty g₁ (n₁ + 1) ⟨x⟩
        have hs₂ := H.stable_of_nonempty g₂ (n₂ + 1) ⟨y⟩
        have key (G : UnitalCohFT M V) := (valueAt_pullback (M.relabel σ).hom _ _).symm.trans
          ((congrArg _ (G.omega_relabel hs σ v)).trans ((valueAt_pullback (M.glueSep h₁ h₂).hom
            (x, y) _).symm.trans (congrArg _ (G.omega_glueSep h₁ h₂ hs₁ hs₂ b (v ∘ σ)))))
        refine (key F').trans (Eq.trans ?_ (key F).symm)
        simp only [map_sum, valueAt_mul, valueAt_pullback, hd]
        exact Finset.sum_congr rfl fun i _ => congrArg₂ _ (ih _ (by omega) _ x rfl)
          (ih _ (by omega) _ y rfl)
      · have hs' := H.stable_of_nonempty g' (n + 2) ⟨x⟩
        have key (G : UnitalCohFT M V) := (valueAt_pullback (M.relabel σ).hom _ _).symm.trans
          ((congrArg _ (G.omega_relabel hs σ v)).trans ((valueAt_pullback (M.glueNonsep h').hom
            x _).symm.trans (congrArg _ (G.omega_glueNonsep h' hs' b (v ∘ σ)))))
        refine (key F').trans (Eq.trans ?_ (key F).symm)
        simp only [map_sum, hd]
        exact Finset.sum_congr rfl fun i _ => ih _ (by omega) _ x rfl

/-- **The underlying topological field theory is determined by the Frobenius algebra.** -/
theorem degreeZero_omega_eq (hM : M.IsDeligneMumford) (hp : F'.pairing = F.pairing)
    (h : ∀ u w, F'.mul u w = F.mul u w) (g n : ℕ) (v : Fin n → V) :
    F'.degreeZero.omega g n v = F.degreeZero.omega g n v := by
  refine eq_of_valueAt_eq ((ComplexCohomology.degreeZero_of 0 _).trans (if_pos rfl))
    ((ComplexCohomology.degreeZero_of 0 _).trans (if_pos rfl)) fun p => ?_
  exact (valueAt_degreeZero p _).trans
    ((valueAt_omega_eq hM hp h v p).trans (valueAt_degreeZero p _).symm)

end CohFT

end FurtherTheory

end
