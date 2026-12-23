/-
The isomorphisms of the local homology of a vector space at a point with the coefficients agree up
to a unit.
-/
import Canon.Lemmas.Links2.Proofs.LocalHomology.Convex
import Canon.Lemmas.Links2.SingularHomology.SimplexFrame
import Canon.Published2.LocalHomology.Frame

/-!
# Local homology of a finite-dimensional space at a point

For a real normed space `F` of dimension `n` the proofs choose an isomorphism
`H_n(F, F ∖ 0; R) ≅ R` and carry it to all points `x` of `F`.  The official isomorphisms
`H_n(F, F ∖ x; R) ≅ R` are fixed by a basis of `F`.  The chosen ones are the official ones times a
unit of `R` that is the same for all points.

## Main results

* `Published2.Links.LocalHomology.pointIso_hom_comp_frameIso_hom`: the official isomorphisms for one
  basis are compatible with the isomorphisms between the local homologies at two points.
* `Published2.Links.LocalHomology.exists_unit_localEquivAt`: the isomorphisms agree up to a unit.
-/

universe u

open CategoryTheory TopCat Set Module AlgebraicTopology
open Published2.LocalHomology Published2.PairHomotopy

namespace Published2.Links.LocalHomology

variable (R : Type u) [CommRing R] {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}

/-- The simplex around `x` spanned by a large multiple of a basis contains a given point `y`. -/
private theorem exists_mem_openSimplex (b : Basis (Fin n) ℝ F) (x y : F) :
    ∃ b' : Basis (Fin n) ℝ F, b'.orientation = b.orientation ∧
      y ∈ openSimplex (frameSimplex b' x) := by
  set S := ∑ i, |b.repr (y - x) i|
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hc : 0 < (S + 1) * ((n : ℝ) + 1) ^ 2 := by positivity
  refine ⟨b.unitsSMul fun _ => Units.mk0 _ hc.ne', ?_, ?_⟩
  · rw [Basis.orientation_unitsSMul, Module.Ray.units_smul_of_pos]
    simp only [Finset.prod_const, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, Units.val_mk0]
    positivity
  · obtain ⟨t, ht, h⟩ := exists_pos_affine_frameSimplex_eq (b.unitsSMul fun _ => Units.mk0 _ hc.ne')
      (p := x) (q := y) fun i => by
        have h1 : |b.repr (y - x) i| ≤ S :=
          Finset.single_le_sum (f := fun i => |b.repr (y - x) i|) (fun i _ => abs_nonneg _)
            (Finset.mem_univ i)
        rw [Basis.repr_unitsSMul, Units.smul_def, Units.val_inv_eq_inv_val, Units.val_mk0,
          smul_eq_mul, abs_mul, abs_of_pos (inv_pos.2 hc), inv_mul_lt_iff₀ hc, mul_assoc, ← mul_pow,
          mul_inv_cancel₀ (by positivity), one_pow, mul_one]
        linarith
    exact ⟨t, ht, h⟩

private theorem frameIso_simplexClass (b : Basis (Fin n) ℝ F) (x : F) :
    (frameIso R b x).hom.hom (simplexClass R (X := of F) {x}ᶜ
      (SingularSimplex.affine (frameSimplex b x))) = (1 : R) :=
  (LinearEquiv.symm_apply_eq _).2 (one_smul R _).symm

/-- The official isomorphisms of the local homologies at two points `x` and `y` with the ring of
coefficients, for one basis, are compatible with the isomorphism between the local homologies. -/
theorem pointIso_hom_comp_frameIso_hom (b : Basis (Fin n) ℝ F) (x y : F) :
    (pointIso R x y n).hom ≫ (frameIso R b y).hom = (frameIso R b x).hom := by
  obtain ⟨b', hb, hy⟩ := exists_mem_openSimplex b x y
  have he : ∀ i, b' i = frameSimplex b' x i.succ - frameSimplex b' x 0 := fun i =>
    (frameSimplex_succ_sub_zero b' x i).symm
  have hseg : segment ℝ x y ⊆ openSimplex (frameSimplex b' x) :=
    (convex_openSimplex _ b' he).segment_subset (mem_openSimplex_frameSimplex b' x) hy
  have hs : IsCompact (segment ℝ x y) := by
    rw [segment_eq_image_lineMap]
    exact isCompact_Icc.image (by fun_prop)
  have hres : ∀ (z : F) (hz : z ∈ segment ℝ x y),
      (convexRestrictIso R hs (convex_segment x y) hz n).hom.hom
        (simplexClass R (X := of F) (segment ℝ x y)ᶜ
          (SingularSimplex.affine (frameSimplex b' x))) =
      simplexClass R (X := of F) {z}ᶜ (SingularSimplex.affine (frameSimplex b z)) := fun z hz =>
    (map_simplexClass R (X := of F) (Y := of F) (A := (segment ℝ x y)ᶜ) (B := {z}ᶜ)
      (TopCat.pairRestrict (of F) (compl_subset_compl.2 (singleton_subset_iff.2 hz))) (𝟙 _) rfl
      (fun t ht h => affine_notMem_openSimplex _ b' he ht (hseg h)) fun t => rfl).trans
      ((simplexClass_affine_eq_frameSimplex R _ b' he (hseg hz)).trans
        (simplexClass_frameSimplex_of_orientation_eq R b' b hb z))
  have h : (pointIso R x y n).hom.hom (simplexClass R (X := of F) {x}ᶜ
      (SingularSimplex.affine (frameSimplex b x))) =
      simplexClass R (X := of F) {y}ᶜ (SingularSimplex.affine (frameSimplex b y)) := by
    rw [← hres x (left_mem_segment ℝ x y), ← hres y (right_mem_segment ℝ x y), pointIso]
    simp
  ext c
  obtain ⟨r, rfl⟩ := (bijective_smul_simplexClass R b x).2 c
  rw [ModuleCat.hom_comp, LinearMap.comp_apply, map_smul, map_smul, map_smul, h,
    frameIso_simplexClass, frameIso_simplexClass]

/-- **Local homology at a point.**  The isomorphisms `H_n(F, F ∖ x; R) ≅ R` of the proofs are, for
every basis of `F`, the official ones times a unit of `R` that does not depend on the point `x`. -/
theorem exists_unit_localEquivAt (R : Type) [CommRing R] {F : Type} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] (hF : finrank ℝ F = n) (b : Basis (Fin n) ℝ F) :
    ∃ u : Rˣ, ∀ (x : F) (a : LocalHomologyPairs.LH R F {x} n),
      ConvexUnionLocalHomology.localEquivAt R hF x a =
        u * (frameIso R b x).hom.hom ((lhIso R {x} n).hom a) := by
  let f : LocalHomologyPairs.LH R F {0} n ≃ₗ[R] R :=
    (lhIso R {0} n ≪≫ frameIso R b 0).toLinearEquiv
  let g : R ≃ₗ[R] R := f.symm.trans (PuncturedEuclidean.localEquiv R hF)
  have hg : ∀ r, g r = g 1 * r := fun r => by
    rw [mul_comm, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  have hg' : g 1 * g.symm 1 = 1 := by rw [← hg, g.apply_symm_apply]
  refine ⟨⟨g 1, g.symm 1, hg', by rw [mul_comm, hg']⟩, fun x a => ?_⟩
  have h : f (ConvexUnionLocalHomology.pointEquiv R x 0 n a) =
      (frameIso R b x).hom.hom ((lhIso R {x} n).hom a) :=
    (congrArg (frameIso R b 0).hom.hom (lhIso_convexPointEquiv R x 0 n a)).trans
      (ConcreteCategory.congr_hom (pointIso_hom_comp_frameIso_hom R b x 0) _)
  refine Eq.trans ?_ ((hg _).trans (congrArg (g 1 * ·) h))
  exact congrArg (PuncturedEuclidean.localEquiv R hF) (f.symm_apply_apply _).symm

end Published2.Links.LocalHomology
