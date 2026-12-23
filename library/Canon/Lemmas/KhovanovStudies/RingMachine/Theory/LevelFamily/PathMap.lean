/-
The lasagna machine over a commutative ring: path map (theories of links).
-/
import Canon.Lemmas.Lasagna.GlTwo.LevelFamily.PathMap
import Canon.Lemmas.KhovanovStudies.RingMachine.Theory.SpaceTheory

/-!
# Over a commutative ring: path map

The statements of
`Canon.Lemmas.Lasagna.GlTwo.LevelFamily.PathMap`
for theories with coefficients in a commutative ring.

Route: the proofs given there for a field, with signs written as `negOnePow` and the Künneth
maps asked to be injective, and bijective when one factor is flat.

## Main definitions and results

* `SpaceTheory.pathMap`: the map of a transversal path between level links at its ends.
* `SpaceTheory.pathMap_eq`: it is the map of every cobordism of the path.
* `SpaceTheory.pathMap_join`: concatenation composes.
* `SpaceTheory.relabel`: the comparison of two parametrisations of a level.
-/

open scoped Manifold ContDiff

noncomputable section

open Lasagna Lasagna.GlTwo

namespace KhovanovStudies.RingMachine

namespace SpaceTheory

open Lasagna.GlTwo.SpaceTheory

variable {k : Type} [CommRing k] (A : SpaceTheory k) {Q : Type*} [NormedAddCommGroup Q]
  [NormedSpace ℝ Q] {W : LevelFamily Q} {γ γ' : ℝ → Q} {q : Q} {L M N : SpaceLink}

/-- The map of a transversal path between level links at its ends. -/
def pathMap (hγ : W.IsTransversal γ) (hL : W.IsLevelLink (γ 0) L) (hM : W.IsLevelLink (γ 1) M)
    (h : ℤ) : A.space L h →ₗ[k] A.space M h :=
  A.map (LevelFamily.exists_pathCobordism hγ hL hM).choose h

/-- It is the map of every cobordism of the path. -/
theorem pathMap_eq (hγ : W.IsTransversal γ) (hL : W.IsLevelLink (γ 0) L)
    (hM : W.IsLevelLink (γ 1) M) {S : Knot.LinkCobordism L.2 M.2}
    (hS : W.IsPathCobordism γ S) (h : ℤ) : A.pathMap hγ hL hM h = A.map S h := by
  have h' := (LevelFamily.exists_pathCobordism hγ hL hM).choose_spec
  rw [pathMap, A.map_isotopic' _ S (h'.isotopicB hS hγ)]

/-- Concatenation composes. -/
theorem pathMap_join (hγ : W.IsTransversal γ) (hγ' : W.IsTransversal γ') (he : γ 1 = γ' 0)
    (hL : W.IsLevelLink (γ 0) L) (hM : W.IsLevelLink (γ 1) M) (hN : W.IsLevelLink (γ' 1) N)
    (hL' : W.IsLevelLink (pathJoin γ γ' 0) L) (hN' : W.IsLevelLink (pathJoin γ γ' 1) N) (h : ℤ) :
    A.pathMap (hγ.join hγ' he) hL' hN' h =
      A.pathMap hγ' (he ▸ hM) hN h ∘ₗ A.pathMap hγ hL hM h := by
  obtain ⟨S, hS⟩ := LevelFamily.exists_pathCobordism hγ hL hM
  obtain ⟨S', hS'⟩ := LevelFamily.exists_pathCobordism hγ' (he ▸ hM : W.IsLevelLink (γ' 0) M) hN
  rw [A.pathMap_eq _ _ _ (hS.stack hS' hγ hγ' he), A.map_stack', A.pathMap_eq _ _ _ hS,
    A.pathMap_eq _ _ _ hS']

/-- The comparison of two parametrisations of a level. -/
def relabel (hq : W.IsRegular q) (hL : W.IsLevelLink q L) (hM : W.IsLevelLink q M) (h : ℤ) :
    A.space L h →ₗ[k] A.space M h :=
  A.pathMap hq.isTransversal_const hL hM h

/-- A path at rest gives the identity. -/
theorem pathMap_const (hq : W.IsRegular q) (hL : W.IsLevelLink q L) (h : ℤ) :
    A.relabel hq hL hL h = LinearMap.id := by
  rw [relabel, A.pathMap_eq _ _ _ (LevelFamily.isPathCobordism_cylinder hq hL), A.map_cylinder']

/-- Comparisons compose. -/
theorem relabel_relabel (hq : W.IsRegular q) (hL : W.IsLevelLink q L) (hM : W.IsLevelLink q M)
    (hN : W.IsLevelLink q N) (h : ℤ) :
    A.relabel hq hM hN h ∘ₗ A.relabel hq hL hM h = A.relabel hq hL hN h := by
  obtain ⟨S, hS⟩ := LevelFamily.exists_pathCobordism hq.isTransversal_const hL hM
  obtain ⟨S', hS'⟩ := LevelFamily.exists_pathCobordism hq.isTransversal_const hM hN
  have hj : pathJoin (fun _ : ℝ => q) (fun _ : ℝ => q) = fun _ => q := by
    funext t
    unfold pathJoin
    split_ifs <;> rfl
  have h' := hS.stack hS' hq.isTransversal_const hq.isTransversal_const rfl
  rw [hj] at h'
  rw [relabel, relabel, relabel, A.pathMap_eq _ _ _ h', A.map_stack', A.pathMap_eq _ _ _ hS,
    A.pathMap_eq _ _ _ hS']

end SpaceTheory

end KhovanovStudies.RingMachine

end
