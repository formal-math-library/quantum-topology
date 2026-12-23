/-
Massey products on the closure of a homology cylinder and their values on its fundamental class.
-/
import Canon.Bridge.Proofs.HomologyCylinder.ClosureDuality
import Canon.Lemmas.HomologyCylinder.ClosureClass
import Canon.Lemmas.HomologyCylinder.SurfaceIntersection
import Canon.Lemmas.FurtherTheorems.JohnsonMassey.CupCap

/-!
# Massey products on the closure and the fundamental class

When a homology cylinder `M` acts trivially on `H`, a class `m` in a Massey product on the closure
`M̂` is given by the numbers `[M̂] ⌢ (v ⌣ m)`, for the classes `v` of degree one.  They are the values
of the classes `v` on the element of `H` to which Poincaré duality carries `m`.

## Main result

* `HomologyCylinder.mem_masseySet_iff_kronecker_cupProduct`
-/

open AlgebraicTopology

namespace HomologyCylinder

variable {g : ℕ} {S : Surface.OneBoundary g} {M : HomologyCylinder S}

/-- **Massey products on the closure and their values on its fundamental class.**  Let the cylinder
act trivially on `H`.  An element `a` of `H` belongs to the transported product of the classes `u i`
exactly if the numbers `v a`, for all classes `v` of degree one on the closure, are the values of
`v ∪ m` on the fundamental class, for a class `m` in the Massey product. -/
theorem mem_masseySet_iff_kronecker_cupProduct (hM : M.InJohnsonTerm 2)
    {w : (singularHomologyB ℤ (1 + 2)).obj (TopCat.of M.Closure)} (hw : M.IsClosureClass w) {n : ℕ}
    {u : Fin n → ((singularHomologyB ℤ 1).obj (TopCat.of S.carrier) →ₗ[ℤ] ℤ)}
    {U : Fin n → singularCohomologyB ℤ M.Closure ℤ 1}
    (hU : ∀ i h, singularCohomologyB.kronecker ℤ M.Closure ℤ 1 (U i) (M.closurePlus h) = u i h)
    {a : (singularHomologyB ℤ 1).obj (TopCat.of S.carrier)} :
    a ∈ M.masseySet u ↔ ∃ m, IsMasseyProduct U m ∧ ∀ v : singularCohomologyB ℤ M.Closure ℤ 1,
      singularCohomologyB.kronecker ℤ M.Closure ℤ 1 v (M.closurePlus a) =
        singularCohomologyB.kronecker ℤ M.Closure ℤ (1 + 2)
          (cupProductB (LinearMap.mul ℤ ℤ) v m) w := by
  constructor
  · rintro ⟨U', m, w', hU', hm, hw', hc⟩
    obtain rfl : U' = U := funext fun i =>
      (existsUnique_kronecker_closurePlus hM (u i)).unique (hU' i) (hU i)
    obtain rfl := M.existsUnique_isClosureClass.unique hw' hw
    exact ⟨m, hm, fun v =>
      (FurtherTheorems.JohnsonMassey.kronecker_cupProduct_eq_of_isCapProduct v hc).symm⟩
  · rintro ⟨m, hm, h⟩
    obtain ⟨y, hy, -⟩ := hw.existsUnique_isCapProduct m
    obtain ⟨a', rfl⟩ := M.closurePlus_surjective y
    obtain rfl : a = a' := by
      obtain ⟨b⟩ := S.nonempty_freeGroupBasis
      let e := LinearEquiv.ofBijective _ (Surface.OneBoundary.basisClass_bijective b)
      refine e.symm.injective (Finsupp.ext fun x => ?_)
      obtain ⟨v, hv, -⟩ := existsUnique_kronecker_closurePlus hM
        ((Finsupp.lapply x).comp e.symm.toLinearMap)
      exact (hv a).symm.trans (((h v).trans
        (FurtherTheorems.JohnsonMassey.kronecker_cupProduct_eq_of_isCapProduct v hy)).trans (hv a'))
    exact ⟨U, m, w, hU, hm, hw, hy⟩

end HomologyCylinder
