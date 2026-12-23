/-
Classes of the plane relative to the punctured plane.
-/
import Canon.Lemmas.OpenCochains.Thom.PositiveSimplex
import Canon.Lemmas.RelativeCohomology.EuclideanFree

/-!
# Classes of the plane relative to the punctured plane

Every class of degree two is a multiple of the class of the origin.  It is the class of the origin
when its cocycles have the value one on a small positive simplex round the origin.

## Main results

* `GromovWitten.exists_eq_smul_complexClass`.
* `GromovWitten.mk_eq_complexClass_iff`.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology Set OpenCochains ModuliIntersectionData

noncomputable section

namespace GromovWitten

/-- **Every class of degree two is a multiple of the class of the origin.** -/
theorem exists_eq_smul_complexClass {R : Type} [CommRing R]
    (c : relativeCohomology R ℂ R ({0}ᶜ : Set ℂ) 2) : ∃ r : R, c = r • complexClass R := by
  let g : C(Fin 2 → ℝ, ℂ) := ⟨fun v => ⟨v 0, v 1⟩,
    Complex.equivRealProdCLM.symm.continuous.comp
      (f := fun v : Fin 2 → ℝ => (v 0, v 1)) (by fun_prop)⟩
  have hg : MapsTo g ({0}ᶜ : Set (Fin 2 → ℝ)) ({0}ᶜ : Set ℂ) := fun v hv h => hv (by
    funext i
    fin_cases i
    · exact congrArg Complex.re h
    · exact congrArg Complex.im h)
  obtain ⟨r, hr, -⟩ := relativeCohomology.existsUnique_eq_smul_euclideanGenerator (R := R) 2
    (relativeCohomology.map R R 2 g hg c)
  refine ⟨-r, ?_⟩
  rw [complexClass_eq_neg_euclideanGenerator, map_neg, smul_neg, neg_smul, neg_neg, ← map_smul,
    ← hr]
  exact (relativeCohomology.map_map_of_comp_eq_id R R 2 _ _ _ _ (ContinuousMap.ext fun z => rfl)
    c).symm

/-- **The value one** on a small positive simplex characterises the class of the origin. -/
theorem mk_eq_complexClass_iff {φ : relativeCocycles ℂ ℂ ℂ ({0}ᶜ : Set ℂ) 2}
    {p : Fin 3 → (Fin 1 → ℂ)} (hp : IsPositiveSimplexAtZero (d := 1) p)
    {s : (TopCat.toSSet.obj (TopCat.of ℂ)) _⦋2⦌}
    (hs : ∀ t, SingularSimplex.toMap s t = SingularSimplex.affine p t 0) :
    (Submodule.Quotient.mk φ : relativeCohomology ℂ ℂ ℂ ({0}ᶜ : Set ℂ) 2) = complexClass ℂ ↔
      φ.1 s = 1 := by
  let s' : (TopCat.toSSet.obj (TopCat.of (Fin 1 → ℂ))) _⦋2⦌ :=
    SingularSimplex.ofMap ⟨SingularSimplex.affine p, by fun_prop⟩
  have hs' : ∀ t, SingularSimplex.toMap s' t = SingularSimplex.affine p t := fun t => by
    rw [SingularSimplex.toMap_ofMap]
    rfl
  have hs0 : singularSimplexMap 2 oneCoord s' = s := SingularSimplex.ext_toMap fun t =>
    (congrFun (hs' t) 0).trans (hs t).symm
  have key : ∀ ψ : relativeCocycles ℂ ℂ ℂ ({0}ᶜ : Set ℂ) 2,
      (Submodule.Quotient.mk ψ : relativeCohomology ℂ ℂ ℂ ({0}ᶜ : Set ℂ) 2) = complexClass ℂ →
        ψ.1 s = 1 := fun ψ hψ => by
    rw [← hs0]
    exact apply_eq_one_of_originClass_zero (relativeCocycleMap ℂ ℂ 2 oneCoord mapsTo_oneCoord ψ)
      (congrArg (relativeCohomology.map ℂ ℂ 2 oneCoord mapsTo_oneCoord) hψ) hp hs'
  refine ⟨key φ, fun h => ?_⟩
  obtain ⟨r, hr⟩ := exists_eq_smul_complexClass
    (Submodule.Quotient.mk φ : relativeCohomology ℂ ℂ ℂ ({0}ᶜ : Set ℂ) 2)
  obtain ⟨ε, hε⟩ := Submodule.Quotient.mk_surjective _ (complexClass ℂ)
  have h0 : (Submodule.Quotient.mk φ : relativeCohomology ℂ ℂ ℂ ({0}ᶜ : Set ℂ) 2) =
      Submodule.Quotient.mk (r • ε) := by rw [hr, ← hε, Submodule.Quotient.mk_smul]
  have h1 := apply_eq_of_mk_eq (d := 1) hp hs'
    (η := relativeCocycleMap ℂ ℂ 2 oneCoord mapsTo_oneCoord φ)
    (η' := relativeCocycleMap ℂ ℂ 2 oneCoord mapsTo_oneCoord (r • ε))
    (congrArg (relativeCohomology.map ℂ ℂ 2 oneCoord mapsTo_oneCoord) h0)
  have h2 : φ.1 s = r * ε.1 s := by
    rw [← hs0]
    exact h1
  rw [h, key ε hε, mul_one] at h2
  rw [hr, ← h2, one_smul]

end GromovWitten
