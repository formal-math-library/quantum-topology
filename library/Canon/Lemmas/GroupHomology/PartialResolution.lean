/-
Group homology in degrees zero and one from a complex of projective representations that
resolves the trivial representation in low degrees only.
-/
import Canon.Lemmas.Homology.ProjectiveSplice
import Mathlib.RepresentationTheory.Homological.GroupHomology.Basic

/-!
# Group homology in low degrees from a partial resolution

Let `G` be a group, `k` a commutative ring and `K` a chain complex of `k`-linear representations
of `G` whose terms in degrees `0`, `1`, `2` are projective.  Suppose that
`K.X 1 ⟶ K.X 0 ⟶ k ⟶ 0` is exact, for a morphism `ε` onto the trivial representation `k`, and
that `K` is exact in degree `1`.  Then for every representation `A` the complex of coinvariants
`(A ⊗ K.X n)_G` has the group homology of `A` as its homology in degrees `0` and `1`
(`groupHomology.isoOfLowExact`).

The singular chains of a simply connected space with a free action of `G` form such a complex;
so do the cellular chains of the universal cover of a complex with fundamental group `G`.  No
exactness in degrees `≥ 2` is needed, so the space need not be aspherical.

If all terms of `K` are projective and `K` is exact in every positive degree, the same holds in
all degrees (`groupHomology.isoOfExact`).
-/

universe u

open CategoryTheory

namespace groupHomology

variable {k G : Type u} [CommRing k] [Group G]

open Classical in
/-- **Group homology in degrees `0` and `1` from a partial resolution.**  Let `K` be a chain
complex of representations of `G` over `k` whose terms in degrees `0`, `1`, `2` are projective,
`ε : K.X 0 ⟶ k` an epimorphism onto the trivial representation such that `K.X 1 ⟶ K.X 0 ⟶ k` is
exact, and let `K` be exact in degree `1`.  Then for every representation `A` and `i ≤ 1` the
group homology `H_i(G, A)` is the `i`-th homology of the complex `(A ⊗ K.X n)_G`. -/
noncomputable def isoOfLowExact (A : Rep.{u} k G) (K : ChainComplex (Rep.{u} k G) ℕ)
    [Projective (K.X 0)] [Projective (K.X 1)] [Projective (K.X 2)]
    (ε : K.X 0 ⟶ Rep.trivial k G k) [Epi ε] (w : K.d 1 0 ≫ ε = 0)
    (h₀ : (ShortComplex.mk _ _ w).Exact) (h₁ : K.ExactAt 1) (i : ℕ) (hi : i ≤ 1) :
    groupHomology A i ≅ (K.coinvariantsTensorObj A).homology i :=
  groupHomologyIso A i (ProjectiveResolution.splice K ε w h₀ h₁) ≪≫
    ProjectiveResolution.mapSpliceHomologyIso K ((Rep.coinvariantsTensor k G).obj A) i hi

open Classical in
/-- **Group homology from a resolution.**  Let `K` be a chain complex of projective
representations of `G` over `k` that is exact in positive degrees, with an epimorphism
`ε : K.X 0 ⟶ k` onto the trivial representation such that `K.X 1 ⟶ K.X 0 ⟶ k` is exact.  Then
for every representation `A` and every `i` the group homology `H_i(G, A)` is the `i`-th homology
of the complex `(A ⊗ K.X n)_G`. -/
noncomputable def isoOfExact (A : Rep.{u} k G) (K : ChainComplex (Rep.{u} k G) ℕ)
    [∀ n, Projective (K.X n)] (ε : K.X 0 ⟶ Rep.trivial k G k) [Epi ε] (w : K.d 1 0 ≫ ε = 0)
    (h₀ : (ShortComplex.mk _ _ w).Exact) (h : ∀ n, K.ExactAt (n + 1)) (i : ℕ) :
    groupHomology A i ≅ (K.coinvariantsTensorObj A).homology i :=
  groupHomologyIso A i (ProjectiveResolution.ofExact K ε w h₀ h)

end groupHomology
