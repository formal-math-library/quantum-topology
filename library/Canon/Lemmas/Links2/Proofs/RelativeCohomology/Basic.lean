import Canon.AlgebraicTopology.SingularHomology.Cohomology
import Canon.Bridge.Proofs.AlgebraicTopology.RelativeCohomologyOne

/-!
# Relative cohomology in degree one

The proofs define the first cohomology `Canon.RelativeCohomologyOne X A S` of a space relative to a
subset by functions on the continuous maps of the standard simplex.  It agrees with the official
relative cohomology, class by class, and the coboundary, the relative cocycles and the relative
coboundaries agree with the official ones under the reading of a map as a singular simplex.  The
official coboundary of degree `n` carries the sign `(-1) ^ n`.

## Main results

* `Published2.Links.RelativeCohomology.existsUnique_cohomologyOne_addEquiv`: the cohomology groups.
* `Published2.Links.RelativeCohomology.singularCochainCoboundary_ofMap`: the coboundaries of a
  cochain.
* `Published2.Links.RelativeCohomology.mem_relativeSingularCocycles_iff`: the relative cocycles.
* `Published2.Links.RelativeCohomology.mem_relativeSingularCoboundaries_iff`: the relative
  coboundaries.
-/

open AlgebraicTopology CategoryTheory Simplicial

namespace Published2.Links.RelativeCohomology

variable {X : Type} [TopologicalSpace X] {A : Type} [AddCommGroup A]

/-- There is exactly one isomorphism of the first relative cohomology groups of the two parts of the library
that takes the class of a cocycle to the class of the same function of singular simplices. -/
theorem existsUnique_cohomologyOne_addEquiv (S : Set X) :
    ∃! e : relativeCohomology ℤ X A S 1 ≃+ Canon.RelativeCohomologyOne X A S,
      ∀ (φ : relativeCocycles ℤ X A S 1) (f : Canon.relativeCocycles X A S),
        (∀ σ : C(stdSimplex ℝ (Fin 2), X),
          (f : Canon.SingularSimplex X 1 → A) σ = φ.1 (SingularSimplex.ofMap σ)) →
        e (Submodule.Quotient.mk φ) = Canon.RelativeCohomologyOne.mk f := by
  refine ⟨relativeCohomology.equivOther S, fun φ f h => ?_, fun e he => AddEquiv.ext fun c => ?_⟩
  · exact congrArg Canon.RelativeCohomologyOne.mk (Subtype.ext (funext fun σ => (h σ).symm))
  · obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    exact he φ (relativeCocyclesEquivOther A S φ) fun σ => rfl

variable (R : Type) [CommRing R] [Module R A]

/-- The official coboundary of a cochain of degree `n` is `(-1) ^ n` times the alternating sum over
the faces, the coboundary of the proofs. -/
theorem singularCochainCoboundary_ofMap (n : ℕ)
    (c : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌ → A) (σ : C(stdSimplex ℝ (Fin (n + 2)), X)) :
    singularCochainCoboundary R A (TopCat.of X) n c (SingularSimplex.ofMap σ) =
      (-1 : ℤ) ^ n •
        Canon.singularCoboundary X A n (fun τ => c (SingularSimplex.ofMap τ)) σ := by
  have h := congrFun (cochainEquivOther_singularCoboundary n c) σ
  refine Eq.trans ?_ (congrArg (fun a => (-1 : ℤ) ^ n • a) h)
  rw [singularCochainCoboundary, LinearMap.smul_apply, Pi.smul_apply, LinearMap.sum_apply,
    Finset.sum_apply]
  rfl

/-- A cochain vanishes on the simplices of the subset in the official sense exactly when the same
function on maps of the standard simplex does in the sense of the proofs. -/
theorem mem_relativeSingularCochains_iff {S : Set X} {n : ℕ}
    (c : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌ → A) :
    c ∈ relativeSingularCochains R A (TopCat.of X) {S} n ↔
      (fun σ => c (SingularSimplex.ofMap σ)) ∈ Canon.relativeCochains X A S n := by
  simp only [relativeSingularCochains, Submodule.mem_iInf, LinearMap.mem_ker,
    LinearMap.proj_apply, Set.mem_singleton_iff, exists_eq_left, Canon.mem_relativeCochains]
  refine ⟨fun h σ hσ => h _ (by rwa [SingularSimplex.ofMap, Equiv.apply_symm_apply]),
    fun h σ hσ => ?_⟩
  exact (congrArg c (SingularSimplex.ofMap_toMap σ)).symm.trans (h (SingularSimplex.toMap σ) hσ)

/-- The official coboundary of a cochain vanishes exactly when that of the proofs does. -/
theorem singularCochainCoboundary_eq_zero_iff {n : ℕ}
    (c : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌ → A) :
    singularCochainCoboundary R A (TopCat.of X) n c = 0 ↔
      Canon.singularCoboundary X A n (fun σ => c (SingularSimplex.ofMap σ)) = 0 := by
  refine ⟨fun h => funext fun σ => ?_, fun h => funext fun s => ?_⟩
  · refine ((isUnit_neg_one (α := ℤ)).pow n).smul_eq_zero.1 ?_
    rw [← singularCochainCoboundary_ofMap R, h]
    rfl
  · rw [← SingularSimplex.ofMap_toMap s, singularCochainCoboundary_ofMap, h]
    exact smul_zero _

/-- A cochain is an official relative cocycle of degree one exactly when the same function on maps
of the standard simplex is a relative cocycle of the proofs. -/
theorem mem_relativeSingularCocycles_iff {S : Set X}
    (c : (TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌ → A) :
    c ∈ relativeSingularCocycles R A (TopCat.of X) {S} 1 ↔
      (fun σ => c (SingularSimplex.ofMap σ)) ∈ Canon.relativeCocycles X A S :=
  and_congr (mem_relativeSingularCochains_iff R c) (singularCochainCoboundary_eq_zero_iff R c)

/-- A cochain is an official relative coboundary of degree one exactly when the same function on
maps of the standard simplex is a relative coboundary of the proofs. -/
theorem mem_relativeSingularCoboundaries_iff {S : Set X}
    (c : (TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌ → A) :
    c ∈ relativeSingularCoboundaries R A (TopCat.of X) {S} 1 ↔
      (fun σ => c (SingularSimplex.ofMap σ)) ∈ Canon.relativeCoboundaries X A S := by
  have h : ∀ b : (TopCat.toSSet.obj (TopCat.of X)) _⦋0⦌ → A,
      singularCochainCoboundary R A (TopCat.of X) 0 b = c ↔
        Canon.singularCoboundary X A 0 (fun σ => b (SingularSimplex.ofMap σ)) =
          fun σ => c (SingularSimplex.ofMap σ) := fun b => by
    refine ⟨fun h => funext fun σ => ?_, fun h => funext fun s => ?_⟩
    · rw [← h, singularCochainCoboundary_ofMap, pow_zero, one_zsmul]
    · rw [← SingularSimplex.ofMap_toMap s, singularCochainCoboundary_ofMap, pow_zero, one_zsmul, h]
  refine ⟨fun ⟨b, hb, hbc⟩ => ⟨_, (mem_relativeSingularCochains_iff R b).1 hb, (h b).1 hbc⟩,
    fun ⟨g, hg, hgc⟩ => ?_⟩
  obtain ⟨b, rfl⟩ := (cochainEquivOther X A 0).surjective g
  exact ⟨b, (mem_relativeSingularCochains_iff R b).2 hg, (h b).2 hgc⟩

end Published2.Links.RelativeCohomology
