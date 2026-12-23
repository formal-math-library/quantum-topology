import Canon.Lemmas.FurtherNotions.WeightFiltration.ComplexVariety.Agreement
import Canon.Lemmas.SingularCohomology.Basic

/-!
# Weights of a projective variety

* `FurtherNotions.weightFiltration_eq_top`: the weights of `H^i` are at most `i`.
* `FurtherNotions.map_eq_zero_of_mem_weightFiltration`: classes of `H^i` of weight less than `i` vanish
  on every smooth projective variety over the given one.
-/

open AlgebraicTopology Module Module.Grassmannian

namespace FurtherNotions

attribute [local instance] Grassmannian.classicalTopology

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {a b i k : ℕ}
  {Z : Set (Grassmannian ℂ V a × Grassmannian ℂ V b)} (hZ : IsZariskiClosedPair Z)

/-- The weights of `H^i` of a projective variety are at most `i`. -/
theorem weightFiltration_eq_top (h : i ≤ k) : weightFiltration Z hZ i k = ⊤ := by
  rw [weightFiltration_ofPair]
  refine eq_top_iff.2 fun c _ => (Submodule.mem_iInf _).2 fun r => (Submodule.mem_iInf _).2
    fun hr => (Submodule.mem_iInf _).2 fun D => LinearMap.mem_ker.2 ?_
  obtain rfl : r = 0 := by omega
  have : IsEmpty D.Realisation := ⟨Quot.ind fun u => u.1.elim0⟩
  have : IsEmpty ((TopCat.toSSet.obj (TopCat.of D.Realisation)).obj
      (.op (SimplexCategory.mk i))) :=
    ⟨fun σ => isEmptyElim (α := D.Realisation)
      ((TopCat.toSSetObjEquiv (TopCat.of D.Realisation) _ σ) (stdSimplex.vertex 0))⟩
  obtain ⟨φ, hφ⟩ := singularCohomologyB.exists_mk_eq
    (singularCohomologyB.map ℚ ℚ i D.realisationMap c)
  exact hφ.symm.trans ((congrArg _ (Subtype.ext (funext fun σ => isEmptyElim σ) : φ = 0)).trans
    (Submodule.Quotient.mk_zero _))

/-- A class of `H^i` of weight less than `i` vanishes on every smooth projective variety that maps
to the given variety. -/
theorem map_eq_zero_of_mem_weightFiltration {S : SmoothProjectiveVariety} {g : C(S.points, Z)}
    (hg : IsRegularPairMap S.points Z g) (h : k < i) {c : singularCohomologyB ℚ Z ℚ i}
    (hc : c ∈ weightFiltration Z hZ i k) : singularCohomologyB.map ℚ ℚ i g c = 0 := by
  rw [weightFiltration_ofPair] at hc
  let D : SmoothTruncation Z 1 :=
    { obj := fun _ => S
      face := fun _ hp => absurd hp (by omega)
      isRegular_face := fun _ hp => absurd hp (by omega)
      continuous_face := fun _ hp => absurd hp (by omega)
      face_face := fun _ hp => absurd hp (by omega)
      toBase := fun _ => g
      isRegular_toBase := fun _ => hg
      continuous_toBase := fun _ => g.continuous
      toBase_face := fun _ hp => absurd hp (by omega) }
  let s : C(S.points, D.Realisation) :=
    ⟨fun W => Quot.mk _ ⟨0, W, stdSimplex.vertex 0⟩,
      continuous_quot_mk.comp (continuous_sigmaMk.comp (continuous_id.prodMk continuous_const))⟩
  have h1 := congrArg (singularCohomologyB.map ℚ ℚ i s) (LinearMap.mem_ker.1
    ((Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 hc 1)
      (by omega)) D))
  rwa [map_zero, ← LinearMap.comp_apply, ← singularCohomologyB.map_comp,
    show D.realisationMap.comp s = g from rfl] at h1

end FurtherNotions
