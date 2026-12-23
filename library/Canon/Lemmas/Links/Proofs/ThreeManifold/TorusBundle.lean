import Canon.Lemmas.Alexander.TorusBundleSpace
import Canon.Lemmas.Topology.CompactQuotient
import Canon.Lemmas.TorusBundle.Homeomorphic

/-!
# A torus bundle as a quotient of space and as a mapping torus

The matrix `A = !![0, -1; 1, 1]` of order six is the monodromy of a torus bundle over the circle.
In `Alexander.TorusBundle.Space` this bundle is the quotient of `ℝ² × ℝ` by a group `ℤ² ⋊ ℤ`, whose
generator of infinite order is `(x, s) ↦ (A * x, s + 1)`.  For every matrix `B` of `SL(2, ℤ)` the
library has the torus bundle `Manifold3.TorusBundle B`, the quotient of `T² × ℝ` in which
`(x, s + 1)` is `(B * x, s)`.  The projection of the plane onto the torus identifies the first space
with the torus bundle of `B = A⁻¹`, and reversing the line as well identifies it with that of
`B = A`.

## Main results

* `Published.Links.TorusBundle.spaceHomeomorph`: the homeomorphism between the two constructions.
* `Published.Links.TorusBundle.spaceHomeomorph_proj`: its formula.
* `Published.Links.TorusBundle.exists_homeomorph_torusBundle_monodromy`: the homeomorphism with the
  torus bundle of `A`, and its formula.
-/

open Matrix Topology
open scoped MatrixGroups

noncomputable section

namespace Published.Links.TorusBundle

/-- The matrix `!![0, -1; 1, 1]` of `Alexander.TorusBundle.monodromy` as an element of
`SL(2, ℤ)`. -/
def monodromy : SL(2, ℤ) :=
  ⟨(Alexander.TorusBundle.monodromy : Matrix (Fin 2) (Fin 2) ℤ), by
    simp [Alexander.TorusBundle.monodromy]⟩

/-- The powers of the two forms of the monodromy are the same real matrices. -/
theorem realMatrix_monodromy_zpow (n : ℤ) :
    ((_root_.TorusBundle.realMatrix (monodromy ^ n) : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) =
      Alexander.TorusBundle.realMonodromy n := by
  have h : SpecialLinearGroup.toGL monodromy = Alexander.TorusBundle.monodromy := Units.ext rfl
  rw [Alexander.TorusBundle.realMonodromy, ← h, ← map_zpow]
  rfl

/-- The class of a point of `T² × ℝ` in the torus bundle with the monodromy `B`. -/
abbrev mk (B : SL(2, ℤ)) : (Circle × Circle) × ℝ → Manifold3.TorusBundle B :=
  MappingTorusB.mk (Manifold3.torusAutomorphism B⁻¹).toHomeomorph

/-- The torus bundle with the monodromy `B` is the mapping torus of the automorphism of `B⁻¹`. -/
theorem isPresentation_mk (B : SL(2, ℤ)) :
    MappingTorusB.IsPresentation (Manifold3.torusAutomorphism B⁻¹).toHomeomorph (mk B) :=
  MappingTorusB.isPresentation_mk _

/-- The torus bundle of `B⁻¹` is the quotient of `ℝ² × ℝ` by the maps
`(x, s) ↦ (B ^ n * x + v, s + n)`, for `n` an integer and `v` a vector of the lattice. -/
theorem isQuotientCoveringMap_mk (B : SL(2, ℤ)) :
    IsQuotientCoveringMap (mk B⁻¹ ∘ Prod.map _root_.TorusBundle.torusProj id)
      (_root_.TorusBundle.Deck B) :=
  _root_.TorusBundle.isQuotientCoveringMap_deck _root_.TorusBundle.isOpenQuotientMap_torusProj
    _root_.TorusBundle.torusProj_eq_iff
    (fun x => by rw [inv_inv]; exact _root_.TorusBundle.torusAutomorphism_torusProj B x)
    (isPresentation_mk B⁻¹)

/-- Two points of `ℝ² × ℝ` have the same class in `Alexander.TorusBundle.Space` exactly when their
images in `T² × ℝ` have the same class in the torus bundle of the inverse monodromy. -/
theorem proj_eq_proj_iff (p q : (Fin 2 → ℝ) × ℝ) :
    Alexander.TorusBundle.proj p = Alexander.TorusBundle.proj q ↔
      (mk monodromy⁻¹ ∘ Prod.map _root_.TorusBundle.torusProj id) p =
        (mk monodromy⁻¹ ∘ Prod.map _root_.TorusBundle.torusProj id) q := by
  rw [Alexander.TorusBundle.isQuotientCoveringMap_proj.apply_eq_iff_mem_orbit,
    (isQuotientCoveringMap_mk monodromy).apply_eq_iff_mem_orbit]
  constructor
  · rintro ⟨γ, rfl⟩
    refine ⟨⟨Alexander.TorusBundle.Lattice.vec γ.left.toAdd, γ.right.toAdd⟩, ?_⟩
    change _ • q = γ • q
    rw [_root_.TorusBundle.Deck.smul_def, Alexander.TorusBundle.smul_def,
      realMatrix_monodromy_zpow]
    rfl
  · rintro ⟨g, rfl⟩
    refine ⟨⟨.ofAdd (Alexander.TorusBundle.Lattice.vec.symm g.vec), .ofAdd g.deg⟩, ?_⟩
    change _ • q = g • q
    rw [_root_.TorusBundle.Deck.smul_def, Alexander.TorusBundle.smul_def,
      realMatrix_monodromy_zpow]
    rfl

/-- **The two constructions of the torus bundle agree.** The quotient
`Alexander.TorusBundle.Space` of `ℝ² × ℝ`, made with the matrix `A = !![0, -1; 1, 1]`, is
homeomorphic to the torus bundle `Manifold3.TorusBundle` of `A⁻¹`. The homeomorphism is induced by
the projection of the plane onto the torus (`spaceHomeomorph_proj`). -/
def spaceHomeomorph : Alexander.TorusBundle.Space ≃ₜ Manifold3.TorusBundle monodromy⁻¹ :=
  Alexander.TorusBundle.isQuotientCoveringMap_proj.toIsQuotientMap.homeomorphOfKerEq
    (isQuotientCoveringMap_mk monodromy).toIsQuotientMap proj_eq_proj_iff

/-- The homeomorphism `spaceHomeomorph` sends the class of `(x, s)` to the class of `([x], s)`,
where `[x]` is the point of the torus under `x`. -/
theorem spaceHomeomorph_proj (x : Fin 2 → ℝ) (s : ℝ) :
    spaceHomeomorph (Alexander.TorusBundle.proj (x, s)) =
      mk monodromy⁻¹ (_root_.TorusBundle.torusProj x, s) :=
  IsQuotientMap.homeomorphOfKerEq_apply _ _ proj_eq_proj_iff (x, s)

/-- The automorphisms of the torus of inverse matrices are inverse to each other. -/
theorem toHomeomorph_torusAutomorphism_inv (B : SL(2, ℤ)) :
    (Manifold3.torusAutomorphism B⁻¹).toHomeomorph =
      (Manifold3.torusAutomorphism B).toHomeomorph⁻¹ := by
  ext1 z
  obtain ⟨x, rfl⟩ := _root_.TorusBundle.isOpenQuotientMap_torusProj.surjective z
  refine ((Homeomorph.symm_apply_eq _).2 ?_).symm
  rw [_root_.TorusBundle.torusAutomorphism_torusProj,
    _root_.TorusBundle.torusAutomorphism_torusProj, mulVec_mulVec, ← SpecialLinearGroup.coe_mul,
    ← map_mul, mul_inv_cancel, map_one, SpecialLinearGroup.coe_one, one_mulVec]

/-- The quotient `Alexander.TorusBundle.Space` of `ℝ² × ℝ`, made with the matrix
`A = !![0, -1; 1, 1]`, is also homeomorphic to the torus bundle `Manifold3.TorusBundle` of `A`
itself: the class of `(x, s)` goes to the class of `([x], -s)`, where `[x]` is the point of the
torus under `x`. -/
theorem exists_homeomorph_torusBundle_monodromy :
    ∃ e : Alexander.TorusBundle.Space ≃ₜ Manifold3.TorusBundle monodromy, ∀ x s,
      e (Alexander.TorusBundle.proj (x, s)) =
        mk monodromy (_root_.TorusBundle.torusProj x, -s) := by
  have h := (isPresentation_mk monodromy).inv
  rw [← toHomeomorph_torusAutomorphism_inv] at h
  refine ⟨spaceHomeomorph.trans ((isPresentation_mk monodromy⁻¹).homeomorph h), fun x s => ?_⟩
  rw [Homeomorph.trans_apply, spaceHomeomorph_proj]
  exact (isPresentation_mk monodromy⁻¹).homeomorph_apply h _

end Published.Links.TorusBundle
