import Canon.Lemmas.LanglandsStatement.Semipurity.ChartDual
import Canon.Lemmas.LanglandsStatement.Semipurity.DualChartBound

/-!
# The lower bound on an attracting subspace

On a chart isomorphic to affine space with a one-parameter group of non-zero weights let a
holonomic monodromic module have lattices stable under `d` independent vector fields closed under
brackets. Its dual has such lattices, so the upper bound on the repelling subspace turns into the
lower bound on the attracting one.

## Main results

* `Semipurity.subsingleton_ext_attractingSubspace_of_vectorFields`: the bound.
-/

universe u

open CategoryTheory Limits Abelian AlgebraicGeometry TopologicalSpace Opposite DerivedGeometry
  ClassicalLanglands LanglandsStatement Monodromic

open scoped ModuleCat

noncomputable section

namespace Semipurity

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  {U : X.left.Opens} (hU : IsAffineOpen U) {n : ℕ} (c : CoordinateSystem k Γ(X.left, U) (Fin n))
  (hpoly : Function.Bijective
    (MvPolynomial.aeval c.coord : MvPolynomial (Fin n) k →ₐ[k] Γ(X.left, U)))
  [HasExt.{u} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  [HasExt.{u} (ModuleCat.{u} ((differentialOperatorSheaf X).obj.obj (op U)))]
  [IsNoetherianRing Γ(X.left, U)]
  {d : ℕ} {v : Fin d → (differentialOperatorSheaf X).obj.obj (op U)}
  {θ : Fin d → Derivation ℤ Γ(X.left, U) Γ(X.left, U)}
  (hv : ∀ a f, v a * functionOperators X U f =
    functionOperators X U f * v a + functionOperators X U (θ a f))
  (hord : ∀ a, v a ∈ (differentialFrameOn X hU c).orderLT 2)
  (hbr : ∀ a b, v a * v b - v b * v a ∈ (combination (functionOperators X U) v).range)
  (σ : Fin d ↪ Fin n) (hdet : IsUnit (Matrix.of fun a i => θ a (c.coord (σ i))).det)

include hpoly hv hord hbr hdet in
/-- A holonomic monodromic module with lattices stable under `d` independent vector fields has no
extensions by `O` with supports in the attracting subspace, of codimension `s`, in a degree `s + p`
with `2 n < p + r + d`, `r` being the codimension of the repelling subspace. -/
theorem subsingleton_ext_attractingSubspace_of_vectorFields [Nonempty (Fin n)] {w : Fin n → ℤ}
    (hw : ∀ i, w i ≠ 0) {r s : ℕ} (eneg : Fin s ↪ Fin n) (epos : Fin r ↪ Fin n)
    (heneg : ∀ i, i ∈ Set.range eneg ↔ w i < 0) (hepos : ∀ i, i ∈ Set.range epos ↔ 0 < w i)
    {Yp Ym : Set X.left} (hp : IsLocallyClosed Yp) (hm : IsLocallyClosed Ym)
    (hpeq : Yp = (U : Set X.left) \ ⋃ j, ↑(X.left.basicOpen (c.coord (eneg j))))
    (hmeq : Ym = (U : Set X.left) \ ⋃ j, ↑(X.left.basicOpen (c.coord (epos j))))
    {M : SheafOfModules.{u} (differentialOperatorSheaf X)} (hM : IsHolonomicDModule M)
    (hlat : IsLatticeModule (functionOperators X U) v ((sectionsAt U).obj M))
    (hmono : IsMonodromic k (Weyl.euler fun i => (w i : k))
      ((weylRestrict hU c).obj ((sectionsAt U).obj M)))
    {p : ℕ} (hpn : p ≤ n) (hdeg : 2 * n < p + r + d) :
    Subsingleton (Ext.{u} ((extendByZero hp).obj M) (structureModule X) (s + p)) := by
  obtain ⟨N, hN, R, R', η, hfin, hR, hη, hzero⟩ := exists_dual_chartModule hU c hpoly hM
  have := hfin
  have hlatN := isLatticeModule_dual hU c hpoly (δ := fun a f => θ a f) hv hord hlat hN R R' η hη hR
    (Nat.pos_of_ne_zero fun h => isEmptyElim (h ▸ Classical.arbitrary (Fin n)))
  obtain ⟨q, hq⟩ : ∃ q, p + q = n := ⟨n - p, Nat.add_sub_cancel' hpn⟩
  exact subsingleton_ext_attractingSubspace hU c hpoly hw eneg epos heneg hepos hp hm hpeq hmeq
    (isHolonomicDModule_iff.1 hM).1 hN hmono R R' η hη hzero hq
    (subsingleton_ext_of_vectorFields hU c hv hord hbr σ hdet hN hlatN epos hm hmeq (by omega))

end Semipurity
