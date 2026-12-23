import Canon.Lemmas.FurtherProofs.GammaExt.Koszul
import Mathlib.Algebra.Category.Grp.Adjunctions
import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.Algebra.FreeAbelianGroup.Finsupp

/-!
# Extensions of the free abelian groups on the tuples of integers

Let `G` be a functor from finite pointed sets to abelian groups whose Segal maps are bijective and
for which `G⟨1⟩` is divisible.  Then the functor of the free abelian groups on the sets `ℤᵐ` has no
extensions of degree five by `G`.

## Main results

* `HigherCat.GammaExt.subsingleton_ext_free`: the extension group of degree five is zero.
-/

universe w

open CategoryTheory Limits Abelian

namespace HigherCat.GammaExt

/-- The group ring of `ℤᵐ`, as the free abelian group on the set `ℤᵐ`. -/
noncomputable def groupRingEquiv (m : ℕ) : GroupRing m ≃+ FreeAbelianGroup (Fin m → ℤ) :=
  AddMonoidAlgebra.coeffAddEquiv.trans (FreeAbelianGroup.equivFinsupp (Fin m → ℤ)).symm

theorem groupRingEquiv_single {m : ℕ} (a : Fin m → ℤ) (n : ℤ) :
    groupRingEquiv m (AddMonoidAlgebra.single a n) = n • FreeAbelianGroup.of a :=
  Finsupp.toFreeAbelianGroup_single a n

/-- The identification of the group ring of `ℤᵐ` with the free abelian group on the set `ℤᵐ`, as a
transformation of functors. -/
noncomputable def groupRingToFree :
    groupRing ⟶ gammaSet.obj (AddCommMonCat.of ℤ) ⋙ AddCommGrpCat.free where
  app := fun m : ℕ => AddCommGrpCat.ofHom (groupRingEquiv m).toAddMonoidHom
  naturality := fun (m k : ℕ) f => AddCommGrpCat.hom_ext <|
    AddMonoidAlgebra.addMonoidHom_ext fun a n => by
      change groupRingEquiv k (ringMap f (AddMonoidAlgebra.single a n)) = FreeAbelianGroup.map
        (gammaPush f.hom.toFun) (groupRingEquiv m (AddMonoidAlgebra.single a n))
      have h : ringMap f (AddMonoidAlgebra.single a n) =
          AddMonoidAlgebra.single (gammaPush f.hom.toFun a) n := AddMonoidAlgebra.mapDomain_single
      rw [h, groupRingEquiv_single, groupRingEquiv_single, map_zsmul, FreeAbelianGroup.map_of_apply]

variable [HasExt.{w} (SegalGamma ⥤ AddCommGrpCat.{0})]

/-- Let `G` be a functor from finite pointed sets to abelian groups with bijective Segal maps such
that `G⟨1⟩` is divisible.  The functor of the free abelian groups on the sets `ℤᵐ` has no extensions
of degree five by `G`. -/
theorem subsingleton_ext_free (G : SegalGamma ⥤ AddCommGrpCat.{0})
    (hG : ∀ m : ℕ, Function.Bijective fun (x : G.obj m) (i : Fin m) =>
      G.map (SegalGamma.segalMorphism m i) x)
    (hdiv : ∀ n : ℕ, n ≠ 0 → Function.Surjective fun x : G.obj (1 : ℕ) => n • x) :
    Subsingleton (Ext.{w} (gammaSet.obj (AddCommMonCat.of ℤ) ⋙ AddCommGrpCat.free) G 5) := by
  have hA : IsSeparated G := fun m x hx => (hG m).1 (funext fun i => (hx i).trans (map_zero _).symm)
  have : DivisibleBy (G.obj (1 : ℕ)) ℕ := divisibleByOfSMulRightSurj _ _ fun hn => hdiv _ hn
  have : DivisibleBy (G.obj (1 : ℕ)) ℤ := AddGroup.divisibleByIntOfDivisibleByNat _
  have hD : Injective (G.obj (1 : ℕ)) := AddCommGrpCat.injective_of_divisible _
  exact subsingleton_of_bijective (J := SegalGamma) (φ := groupRingToFree)
    (fun m => (groupRingEquiv m).bijective) G 5 (subsingleton_ext_groupRing hA hD)

end HigherCat.GammaExt
