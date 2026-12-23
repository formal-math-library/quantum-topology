import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.Finiteness.Cardinality

/-!
# Finiteness of the cohomology of a three-term cone

Let `D`, `D'` be the components of a map from a two-term complex `dE : A ⟶ A'` to a two-term
complex `dM : B ⟶ B'` over a Noetherian ring.  If both complexes have finitely generated
cohomology, then so does the complex `A ⟶ A' × B ⟶ B'` of their cone.

## Main results

* `LanglandsSpectral.finite_ker_prod`
* `LanglandsSpectral.finite_middle_of_cone`
* `LanglandsSpectral.finite_cokernel_coprod`
-/

universe u

namespace LanglandsSpectral

variable {R A A' B B' : Type*} [CommRing R] [IsNoetherianRing R] [AddCommGroup A] [Module R A]
  [AddCommGroup A'] [Module R A'] [AddCommGroup B] [Module R B] [AddCommGroup B'] [Module R B']
  (dE : A →ₗ[R] A') (dM : B →ₗ[R] B') (D : A →ₗ[R] B) (D' : A' →ₗ[R] B')

/-- The first cohomology of the cone lies in the kernel of the first complex. -/
theorem finite_ker_prod [Module.Finite R (LinearMap.ker dE)] :
    Module.Finite R (LinearMap.ker (dE.prod D)) := by
  have h : LinearMap.ker (dE.prod D) ≤ LinearMap.ker dE := by
    rw [LinearMap.ker_prod]
    exact inf_le_left
  exact Module.Finite.of_injective (Submodule.inclusion h) (Submodule.inclusion_injective h)

/-- The middle cohomology of the cone is caught between the kernel of the second complex and the
cokernel of the first. -/
theorem finite_middle_of_cone (h : D' ∘ₗ dE = dM ∘ₗ D) [Module.Finite R (LinearMap.ker dM)]
    [Module.Finite R (A' ⧸ LinearMap.range dE)] :
    Module.Finite R (LinearMap.ker (D'.coprod (-dM)) ⧸
      (LinearMap.range (dE.prod D)).comap (LinearMap.ker (D'.coprod (-dM))).subtype) := by
  let N := LinearMap.ker (D'.coprod (-dM))
  let P := (LinearMap.range (dE.prod D)).comap N.subtype
  let pr : N →ₗ[R] A' ⧸ LinearMap.range dE :=
    (LinearMap.range dE).mkQ ∘ₗ LinearMap.fst R A' B ∘ₗ N.subtype
  have hP : P ≤ LinearMap.ker pr := by
    rintro x ⟨a, ha⟩
    exact (Submodule.Quotient.mk_eq_zero _).2 ⟨a, congrArg Prod.fst ha⟩
  let inc : LinearMap.ker dM →ₗ[R] N :=
    ((LinearMap.inr R A' B) ∘ₗ (LinearMap.ker dM).subtype).codRestrict N fun y => by
      simp [N, LinearMap.mem_ker.1 y.2]
  have hex : LinearMap.range (P.mkQ ∘ₗ inc) = LinearMap.ker (P.liftQ pr hP) := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨y, rfl⟩
      exact (Submodule.Quotient.mk_eq_zero _).2 ⟨0, map_zero dE⟩
    · rintro q hq
      obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective P q
      obtain ⟨a, ha⟩ := (Submodule.Quotient.mk_eq_zero _).1 (LinearMap.mem_ker.1 hq)
      have hy : dM (x.1.2 - D a) = 0 := by
        have hx : D' x.1.1 + -dM x.1.2 = 0 := x.2
        rw [map_sub, ← LinearMap.comp_apply dM D, ← h, LinearMap.comp_apply, ha]
        exact sub_eq_zero.2 (eq_of_sub_eq_zero ((sub_eq_add_neg _ _).trans hx)).symm
      refine ⟨⟨_, LinearMap.mem_ker.2 hy⟩, (Submodule.Quotient.eq P).2 ⟨-a, ?_⟩⟩
      refine Prod.ext ((map_neg dE a).trans ?_) ((map_neg D a).trans ?_)
      · change -(dE a) = (0 : A') - x.1.1
        rw [ha, zero_sub]
        rfl
      · change -(D a) = x.1.2 - D a - x.1.2
        abel
  have := isNoetherian_of_range_eq_ker (P.mkQ ∘ₗ inc) (P.liftQ pr hP) hex
  exact inferInstanceAs (Module.Finite R (N ⧸ P))

omit [IsNoetherianRing R] in
/-- The last cohomology of the cone is a quotient of the cokernel of the second complex. -/
theorem finite_cokernel_coprod [Module.Finite R (B' ⧸ LinearMap.range dM)] :
    Module.Finite R (B' ⧸ LinearMap.range (D'.coprod (-dM))) := by
  have h : LinearMap.range dM ≤ LinearMap.range (D'.coprod (-dM)) := by
    rw [LinearMap.range_coprod, LinearMap.range_neg]
    exact le_sup_right
  exact Module.Finite.of_surjective (Submodule.factor h) (Submodule.factor_surjective h)

end LanglandsSpectral
