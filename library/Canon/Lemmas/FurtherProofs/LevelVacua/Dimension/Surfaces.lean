/-
The dimensions of the spaces of a modular functor at connected surfaces.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.RankZero
import Canon.Lemmas.FurtherProofs.LevelVacua.Dimension.Rank
import Canon.Lemmas.FurtherProofs.LevelVacua.Dimension.Spheres

/-!
# The dimensions of the spaces of connected surfaces

A connected surface of positive genus is glued from a connected surface whose genus is one less
and which has two points more.  So the dimension of its space is an entry of a product of fusion
matrices and of a power of the matrix of a handle.

## Main results

* `LevelVacua.exists_numbering_of_glueing`: the points of a cut surface.
* `LevelVacua.finrank_obj_of_isOfType`: the dimension for a connected surface.
-/

noncomputable section

open AlgebraicTopology BordismB BordismB.MarkedSurface FarTopology.ConformalBlocks Module
open ModularFunctor (LabelSet)
open scoped Manifold ContDiff

namespace LevelVacua

/-- The points of a cut surface are the two new ones and those of the glued surface. -/
theorem exists_numbering_of_glueing {S S' : MarkedSurface} {p q : S.points}
    {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
      Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
    (G : S.Glueing p q c S') {n : ℕ} (e : Fin n ≃ S'.points) :
    ∃ e' : Fin (n + 2) ≃ S.points, e' 0 = p ∧ e' 1 = q ∧
      ∀ j : Fin n, G.collapse (e j) = e' j.succ.succ := by
  have hmem : ∀ y : S'.points, G.collapse y ∈ S.points := fun y => ((G.mem_points_iff y).1 y.2).2
  let f : Fin (n + 2) → S.points := Fin.cons p (Fin.cons q fun j => ⟨G.collapse (e j), hmem _⟩)
  have hp : ∀ y : S'.points, (⟨G.collapse y, hmem y⟩ : S.points) ≠ p := fun y h =>
    G.bijOn_collapse.mapsTo ((G.mem_points_iff y).1 y.2).1 (Or.inl (congrArg Subtype.val h))
  have hq : ∀ y : S'.points, (⟨G.collapse y, hmem y⟩ : S.points) ≠ q := fun y h =>
    G.bijOn_collapse.mapsTo ((G.mem_points_iff y).1 y.2).1 (Or.inr (congrArg Subtype.val h))
  have hf : Function.Bijective f := by
    refine ⟨Fin.cons_injective_iff.2 ⟨?_, Fin.cons_injective_iff.2 ⟨?_, fun i j h => ?_⟩⟩,
      fun x => ?_⟩
    · rintro ⟨j, hj⟩
      refine Fin.cases (fun h => G.isGlueingMap.1 h.symm) (fun j h => hp _ h) j hj
    · rintro ⟨j, hj⟩
      exact hq _ hj
    · exact e.injective (Subtype.ext (G.bijOn_collapse.injOn ((G.mem_points_iff _).1 (e i).2).1
        ((G.mem_points_iff _).1 (e j).2).1 (congrArg Subtype.val h)))
    · by_cases h0 : x = p
      · exact ⟨0, h0.symm⟩
      by_cases h1 : x = q
      · exact ⟨1, h1.symm⟩
      obtain ⟨y, hy, -⟩ := G.existsUnique_collapse_eq x h0 h1
      obtain ⟨j, rfl⟩ := e.surjective y
      exact ⟨j.succ.succ, Subtype.ext hy⟩
  exact ⟨Equiv.ofBijective f hf, rfl, rfl, fun j => rfl⟩

variable {Λ : Type} [LabelSet Λ] [Fintype Λ] [DecidableEq Λ] (V : BordismB.ModularFunctor Λ)

/-- **The dimension of the space of a connected surface** of genus `g`. -/
theorem finrank_obj_of_isOfType {X : MarkedSurface} {g n : ℕ}
    (hX : Surface.IsOfType X.surface.carrier g 0 0) (e : Fin n ≃ X.points) (l : X.points → Λ) :
    finrank ℂ (V.obj (Labeled.mk X l)) =
      ((∑ μ, fusionMatrix V μ * fusionMatrix V (LabelSet.dual μ)) ^ g *
        (List.ofFn fun j => fusionMatrix V (l (e j))).prod) LabelSet.one LabelSet.one := by
  have hpc := hX.pathConnectedSpace
  induction g generalizing X n with
  | zero =>
    have hr : HasRankLE 0 X := fun x => by
      have := finite_singularCohomologyB_one_of_compactSpace (𝓡 2) X.surface.carrier
      exact (Submodule.finrank_le _).trans (finrank_cohomology_of_isOfType hX).le
    obtain ⟨f, hf⟩ := FarTopology.ConformalBlocks.exists_markedDiffeo_standardSphere hr n e
    rw [LinearEquiv.finrank_eq (LinearEquiv.ofBijective
      (V.map (pushHom f l 0)).hom.hom (bijective_map V _)), finrank_standardSphere, pow_zero,
      one_mul, ← sphereRank_eq_prod]
    exact congrArg (sphereRank V) (funext fun j =>
      (congrArg (pushLabel f l) (Subtype.ext (hf j))).symm.trans (pushLabel_apply f l (e j)))
  | succ g ih =>
    have hr : ¬ HasRankLE 0 X := fun h => by
      have := genus_eq_zero_of_hasRankLE h hX
      omega
    obtain ⟨D, hD⟩ := exists_surfaceCut hr
    obtain ⟨g', hg'⟩ := exists_isOfType_of_connected D.source
    have h2 := finrank_cohomology_of_glueing D.glueing
    rw [finrank_cohomology_of_isOfType (hX.of_homeomorph D.diffeo.1.toHomeomorph),
      finrank_cohomology_of_isOfType hg'] at h2
    obtain rfl : g' = g := by omega
    let e₀ : X.points ≃ D.target.points :=
      D.diffeo.1.toEquiv.subtypeEquiv fun x => (D.diffeo.2.apply_mem_points_iff x).symm
    obtain ⟨e', h0, h1, he'⟩ := exists_numbering_of_glueing D.glueing (e.trans e₀)
    rw [LinearEquiv.finrank_eq (LinearEquiv.ofBijective
      (V.map (pushHom D.diffeo l 0)).hom.hom (bijective_map V _)),
      finrank_eq_sum_glueing D.glueing, pow_succ, mul_assoc, Finset.sum_mul, Finset.mul_sum,
      Matrix.sum_apply]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [ih hg' e' _ hg'.pathConnectedSpace, List.ofFn_succ, List.ofFn_succ, List.prod_cons,
      List.prod_cons, h0, D.glueing.label_left, show (0 : Fin (n + 1)).succ = 1 from rfl, h1,
      D.glueing.label_right, mul_assoc (fusionMatrix V μ)]
    have hl : ∀ j : Fin n, D.glueing.label (pushLabel D.diffeo l) μ (e' j.succ.succ) = l (e j) :=
      fun j => (D.glueing.label_collapse _ μ (e₀ (e j)) _ (he' j)).trans
        (pushLabel_apply D.diffeo l (e j))
    simp only [hl]

end LevelVacua
