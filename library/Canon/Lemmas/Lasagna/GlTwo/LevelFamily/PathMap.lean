/-
The maps of paths of level families in a link homology of space.
-/
import Canon.Lemmas.Lasagna.GlTwo.LevelFamily.LevelLink

/-!
# Maps of paths

In a link homology of space a transversal path of a level family gives a map between the
homologies of the level links at its ends, the map of any of its cobordisms.  A path at rest
between two parametrisations of one level gives their comparison, and concatenation composes.

## Main definitions and results

* `LevelFamily.levelLink`: a chosen level link.
* `Lasagna.GlTwo.SpaceTheory.pathMap`, `.pathMap_eq`, `.pathMap_join`, `.pathMap_const`.
* `Lasagna.GlTwo.SpaceTheory.relabel`: the comparison of two level links at one parameter.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Lasagna.GlTwo

namespace LevelFamily

variable {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] {W : LevelFamily Q} {q : Q}

/-- A chosen level link at a regular parameter. -/
def levelLink (hq : W.IsRegular q) : SpaceLink := (exists_isLevelLink hq).choose

theorem isLevelLink_levelLink (hq : W.IsRegular q) : W.IsLevelLink q (levelLink hq) :=
  (exists_isLevelLink hq).choose_spec

end LevelFamily

namespace SpaceTheory

variable {k : Type} [Field k] (A : SpaceTheory k) {Q : Type*} [NormedAddCommGroup Q]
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

/-- The quantum degree rises by the Euler characteristic of the surface. -/
theorem pathMap_part (hγ : W.IsTransversal γ) (hL : W.IsLevelLink (γ 0) L)
    (hM : W.IsLevelLink (γ 1) M) {S : Knot.LinkCobordism L.2 M.2}
    (hS : W.IsPathCobordism γ S) (h j : ℤ) :
    (A.part L h j).map (A.pathMap hγ hL hM h) ≤
      A.part M h (j + AlgebraicTopology.eulerCharacteristic S.surface) := by
  rw [A.pathMap_eq hγ hL hM hS]
  exact A.map_part' S h j

end SpaceTheory

end Lasagna.GlTwo

end
