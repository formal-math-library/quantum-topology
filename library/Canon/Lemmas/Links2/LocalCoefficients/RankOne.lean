import Canon.Lemmas.Links2.LocalCoefficients.Chains

/-!
# Chains with coefficients in a system of rank one

Let `χ` attach a unit of `R` to each homotopy class of paths of `X`, multiplicatively.  A singular
chain with coefficients in the system `ofUnits χ` has its coefficients in `R`, and its boundary is
the usual alternating sum of the faces, but for the first face, whose coefficient is multiplied by
the unit of the edge from the vertex `0` to the vertex `1`.

## Main definitions

* `Published2.LocalCoefficients.unitAlong χ σ p q`: the unit of the straight path from `p` to `q`
  in the singular simplex `σ`.
-/

universe u v

open CategoryTheory

namespace Published2.LocalCoefficients

variable {R : Type v} [CommRing R] {X : Type u} [TopologicalSpace X]
  (χ : FundamentalGroupoid X ⥤ SingleObj Rˣ)

/-- The unit which `χ` attaches to the image under `σ` of the straight path from `p` to `q`. -/
noncomputable def unitAlong {n : ℕ} (σ : C(stdSimplex ℝ (Fin (n + 1)), X))
    (p q : stdSimplex ℝ (Fin (n + 1))) : Rˣ :=
  χ.map (FundamentalGroupoid.fromPath (.mk ((segment p q).map σ.continuous)))

/-- The transport in a system of rank one is the multiplication by the unit of the path. -/
theorem transport_ofUnits {n : ℕ} (σ : C(stdSimplex ℝ (Fin (n + 1)), X))
    (p q : stdSimplex ℝ (Fin (n + 1))) (a : R) :
    (transport (ofUnits χ) σ p q a : R) = (unitAlong χ σ p q : R) * a :=
  rfl

/-- The unit of a constant path is one. -/
theorem unitAlong_self {n : ℕ} (σ : C(stdSimplex ℝ (Fin (n + 1)), X))
    (p : stdSimplex ℝ (Fin (n + 1))) : unitAlong χ σ p p = 1 := by
  have h := LinearMap.congr_fun (transport_self (L := ofUnits χ) σ p) (1 : R)
  exact Units.ext ((mul_one _).symm.trans h)

open scoped Classical in
/-- The boundary of a single simplex `σ` with coefficient `a` in a system of rank one. -/
theorem boundary_ofUnits_single {n : ℕ} (σ : C(stdSimplex ℝ (Fin (n + 2)), X)) (a : R) :
    boundary (ofUnits χ) n (DFinsupp.single σ a) =
      DFinsupp.single (σ.comp (simplexMap (Fin.succAbove 0)))
        ((unitAlong χ σ (stdSimplex.vertex 0) (stdSimplex.vertex 1) : R) * a : R) +
      ∑ i : Fin (n + 1), (-1 : ℤ) ^ (i + 1 : ℕ) •
        (DFinsupp.single (σ.comp (simplexMap i.succ.succAbove)) a : Chain (ofUnits χ) n) := by
  have h (i : Fin (n + 2)) : simplexMap i.succAbove (stdSimplex.vertex 0) =
      stdSimplex.vertex (i.succAbove 0) := stdSimplex.map_vertex _ _
  refine (boundary_single (ofUnits χ) σ a).trans ((Fin.sum_univ_succ _).trans
    (congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun i _ => ?_)))
  · refine (one_smul ℤ _).trans (congrArg (DFinsupp.single _) ?_)
    change ((unitAlong χ σ _ (simplexMap (Fin.succAbove 0) (stdSimplex.vertex 0)) : Rˣ) : R) * a = _
    rw [h]
    rfl
  · refine congrArg _ (congrArg (DFinsupp.single _) ?_)
    change ((unitAlong χ σ _ (simplexMap i.succ.succAbove (stdSimplex.vertex 0)) : Rˣ) : R) * a = _
    rw [h, Fin.succ_succAbove_zero, unitAlong_self, Units.val_one, one_mul]

end Published2.LocalCoefficients
