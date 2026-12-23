import Canon.LanglandsStatement.Satake.Cohomology

/-!
# Weights seen on the closures of the semi-infinite orbits

For a module at a level and a cocharacter `l`, the classes of degree `⟨2ρ, l⟩` that restrict on the
closure of `S_l` to classes with compact support on `S_l`, and to zero on the closures of the other
orbits of that degree. For the modules of the Satake category of a connected reductive group they
are the classes of weight `l`.

## Main definitions

* `MatrixRealisation.closureWeights`, `MatrixRealisation.closureWeightsTotal`: at a level.
* `MatrixRealisation.closureWeightPart`: in the cohomology of an object of the Satake category.
-/

noncomputable section

universe t w v v' u' u

namespace CategoryTheory.StableSystemCat

variable {R : Type w} [CommRing R] {C : ℕ → Type u'} [∀ n, Category.{v} (C n)]
  [∀ n, Preadditive (C n)] [∀ n, Linear R (C n)] {F : ∀ n, C n ⥤ C (n + 1)}
  [∀ n, (F n).Additive] [∀ n, (F n).Linear R] {D : Type u} [Category.{v'} D]
  {k : Type t} [CommRing k] (H : ∀ n, C n ⥤ ModuleCat.{t} k)
  (τ : ∀ n, H n ⟶ F n ⋙ H (n + 1))

/-- Germs in given submodules only see the submodules from some level on. -/
theorem germsInPrecomp_congr (G : D ⥤ StableSystemCat R F) (A : D)
    {S S' : ∀ n, Submodule k ((H n).obj (StableSystem.obj (G.obj A) n))} {N : ℕ}
    (h : ∀ n, N ≤ n → S n = S' n) :
    germsInPrecomp H τ G A S = germsInPrecomp H τ G A S' :=
  le_antisymm
    (Submodule.map_mono fun _ ⟨m, hm⟩ => ⟨max N m, fun n hn =>
      (h n ((le_max_left _ _).trans hn)).le (hm n ((le_max_right _ _).trans hn))⟩)
    (Submodule.map_mono fun _ ⟨m, hm⟩ => ⟨max N m, fun n hn =>
      (h n ((le_max_left _ _).trans hn)).ge (hm n ((le_max_right _ _).trans hn))⟩)

/-- Two submodules of a value of `K` are equal if they are, with `K`, two equal submodules of a
value of `K'`. -/
theorem eq_of_pair_eq {K K' : D ⥤ ModuleCat.{t} k} {A : D} {S T : Submodule k (K.obj A)}
    {S' T' : Submodule k (K'.obj A)} (h : S' = T')
    (hS : (⟨K, S⟩ : Σ K : D ⥤ ModuleCat.{t} k, Submodule k (K.obj A)) = ⟨K', S'⟩)
    (hT : (⟨K, T⟩ : Σ K : D ⥤ ModuleCat.{t} k, Submodule k (K.obj A)) = ⟨K', T'⟩) : S = T := by
  subst h
  exact eq_of_heq (Sigma.mk.inj (hS.trans hT.symm)).2

end CategoryTheory.StableSystemCat

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry DerivedGeometry ClassicalLanglands

open scoped DirectSum

namespace LanglandsStatement.MatrixRealisation

attribute [local instance] smooth_latticeAmbient isProper_latticeAmbient SheafOfModules.hasExt

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  (ρ : MatrixRealisation k H) (P : HopfAlgebra.BorelTorus k H X)

/-- The classes of degree `⟨2ρ, l⟩` that come from `F_l` on the closure of `S_l` and vanish on the
closures of the other orbits of that degree. -/
def closureWeights (n : ℕ) (l : X →+ ℤ)
    (M : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient n k))) :
    Submodule k ((pointPushforward (ρ.latticeAmbient n k) (l P.twoRho)).obj M) :=
  (LinearMap.range ((ρ.weightFunctorToClosure P n l).app M).hom).comap
      ((deRhamRestriction (ρ.latticeAmbient n k)
        (ρ.isClosed_semiInfiniteClosure P n l) (l P.twoRho)).app M).hom ⊓
    ⨅ (m : X →+ ℤ) (_ : m ≠ l) (_ : m P.twoRho = l P.twoRho),
      LinearMap.ker ((deRhamRestriction (ρ.latticeAmbient n k)
        (ρ.isClosed_semiInfiniteClosure P n m) (l P.twoRho)).app M).hom

/-- Where `F_l` maps onto the cohomology of the closure of its orbit, the subspace is the common
kernel of the restrictions to the other closures of its degree. -/
theorem closureWeights_eq_of_surjective (n : ℕ) (l : X →+ ℤ)
    (M : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient n k)))
    (h : Function.Surjective ((ρ.weightFunctorToClosure P n l).app M).hom) :
    ρ.closureWeights P n l M = ⨅ (m : X →+ ℤ) (_ : m ≠ l) (_ : m P.twoRho = l P.twoRho),
      LinearMap.ker ((deRhamRestriction (ρ.latticeAmbient n k)
        (ρ.isClosed_semiInfiniteClosure P n m) (l P.twoRho)).app M).hom := by
  simp [closureWeights, LinearMap.range_eq_top.2 h]

/-- The subspace of weight `l` in the sum of all degrees. -/
def closureWeightsTotal (n : ℕ) (l : X →+ ℤ)
    (M : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient n k))) :
    Submodule k ((totalPointPushforward (ρ.latticeAmbient n k)).obj M) :=
  (ρ.closureWeights P n l M).map
    (DirectSum.lof k ℤ (fun e => ((pointPushforward (ρ.latticeAmbient n k) e).obj M : Type u))
      (l P.twoRho))

variable [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
  (γ : ∀ n, Abelian.Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n))

set_option maxHeartbeats 1000000 in
-- the two types of germs are compared by unfolding
/-- The germs in the cohomology of an object that lie, from some level on, in these subspaces. -/
def closureWeightPart (A : ρ.SatakeCategory P) (l : X →+ ℤ) :
    Submodule k ((ρ.cohomology P γ).obj A) :=
  StableSystemCat.germsInPrecomp (R := k)
    (F := fun n => pushforwardDModule (ρ.ambientInclusion n k))
    (fun n => totalPointPushforward (ρ.latticeAmbient n k))
    (ρ.levelTransition γ) (ρ.IsSatakeSystem P).ι A
    fun n => ρ.closureWeightsTotal P n l (StableSystem.obj ((ρ.IsSatakeSystem P).ι.obj A) n)

omit [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] in
/-- Where these subspaces are those of the weights, they are so in the sum of all degrees. -/
private theorem weightSubspaceTotal_eq {n : ℕ} {l : X →+ ℤ}
    {M : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient n k))}
    (h : ρ.weightSubspace P n l M = ρ.closureWeights P n l M) :
    ρ.weightSubspaceTotal P n l M = ρ.closureWeightsTotal P n l M := by
  rw [weightSubspaceTotal, h, closureWeightsTotal]

/-- Where these subspaces are those of the weights from some level on, they give the part of
weight `l`. -/
theorem cohomologyWeightPart_eq_of_forall_le (A : ρ.SatakeCategory P) (l : X →+ ℤ) {N : ℕ}
    (h : ∀ n, N ≤ n → ρ.weightSubspace P n l (StableSystem.obj ((ρ.IsSatakeSystem P).ι.obj A) n) =
      ρ.closureWeights P n l (StableSystem.obj ((ρ.IsSatakeSystem P).ι.obj A) n)) :
    ρ.cohomologyWeightPart P γ A l = ρ.closureWeightPart P γ A l :=
  StableSystemCat.eq_of_pair_eq
    (StableSystemCat.germsInPrecomp_congr (R := k)
      (F := fun n => pushforwardDModule (ρ.ambientInclusion n k))
      (fun n => totalPointPushforward (ρ.latticeAmbient n k))
      (ρ.levelTransition γ) (ρ.IsSatakeSystem P).ι A
      (S := fun n => ρ.weightSubspaceTotal P n l
        (StableSystem.obj ((ρ.IsSatakeSystem P).ι.obj A) n))
      (S' := fun n => ρ.closureWeightsTotal P n l
        (StableSystem.obj ((ρ.IsSatakeSystem P).ι.obj A) n))
      fun n hn => ρ.weightSubspaceTotal_eq P (h n hn)) rfl rfl

end LanglandsStatement.MatrixRealisation

end
