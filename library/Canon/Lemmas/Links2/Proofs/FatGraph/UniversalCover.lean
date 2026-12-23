/-
The covering of a fat graph by edge paths and the official universal cover.
-/
import Canon.Lemmas.Links2.Covering.NullHomotopicLoops
import Canon.Lemmas.Surface.FatGraph.Faithful
import Canon.Lemmas.Surface.FatGraph.WalkPath
import Mathlib.Topology.Algebra.Module.LocallyConvex

/-!
# The covering of a fat graph by edge paths

The proofs use the covering `Surface.FatGraph.Cover.proj` of the graph of a fat graph: over each
vertex lie the words in the darts without backtracks, and over a dart the words change by this dart.
Each component of this covering is the official universal cover `UniversalCover` of the graph.

## Main results

* `Published2.Links.FatGraph.exists_homeomorph_universalCover`
-/

open Set Surface Surface.FatGraph Topology unitInterval

namespace Published2.Links.FatGraph

variable {G : Surface.FatGraph}

/-- A loop of the covering graph at a point over a vertex runs over a null-homotopic loop. -/
theorem homotopic_map_refl_of_vertex (s : G.ReducedWord) (u : G.Dart)
    (Γ : Path (Cover.mk s u 0) (Cover.mk s u 0)) :
    (Γ.map Cover.continuous_proj).Homotopic (Path.refl (Space.mk u 0)) := by
  have cov : IsCoveringMap (Cover.proj : G.Cover → G.Space) := Cover.isCoveringMap_proj
  obtain ⟨l, h, hl⟩ : ∃ (l : List G.Dart) (h : G.IsWalk u l u),
      (Γ.map Cover.continuous_proj).Homotopic h.toPath :=
    exists_walk_homotopic (Γ.map Cover.continuous_proj)
  obtain ⟨Δ, hΔ, hΔ0, hΔ1⟩ := h.exists_liftMap s
  have h1 : Γ.toContinuousMap = cov.liftPath (Γ.map Cover.continuous_proj).toContinuousMap
      (Cover.mk s u 0) (Γ.map Cover.continuous_proj).source :=
    (cov.eq_liftPath_iff' _).2 ⟨rfl, Γ.source⟩
  have h2 : Δ = cov.liftPath h.toPath.toContinuousMap (Cover.mk s u 0) h.toPath.source :=
    (cov.eq_liftPath_iff' _).2 ⟨hΔ, hΔ0⟩
  have key : Γ.toContinuousMap 1 = Δ 1 := by
    rw [h1, h2]
    exact cov.liftPath_apply_one_eq_of_homotopicRel hl _ _ _
  have hs : s = endWord l s := Cover.mk_injective u (Γ.target.symm.trans (key.trans hΔ1))
  have hls : G.PathEquiv (G.revWalk l ++ s.1) ([] ++ s.1) := by
    refine (pathEquiv_reduce _).trans (PathEquiv.of_eq ?_)
    exact (congrArg Subtype.val hs).symm
  have hl' : G.PathEquiv l [] := by
    have h1 := (hls.append (PathEquiv.refl (G.revWalk s.1)))
    simp only [List.append_assoc, List.nil_append] at h1
    have h2 := (PathEquiv.refl (G.revWalk l)).append (pathEquiv_self_revWalk s.1)
    have h3 := (h2.symm.trans h1).trans (pathEquiv_self_revWalk s.1)
    simpa using h3.revWalk
  refine hl.trans ((h.homotopic_toPath (isWalk_refl u) hl').trans (homotopic_of_forall fun t => ?_))
  exact (isWalk_refl u).toPath_nil t

/-- Every loop of the covering graph runs over a null-homotopic loop. -/
theorem homotopic_map_refl (z : G.Cover) (Γ : Path z z) :
    (Γ.map Cover.continuous_proj).Homotopic (Path.refl z.proj) := by
  obtain ⟨⟨s, d, t⟩, rfl⟩ := Quot.exists_rep z
  -- the path to the point from the start of its dart
  let α : Path (Cover.mk s d 0) (Cover.mk s d t) :=
    { toFun := fun r => Cover.mk s d (t * r)
      continuous_toFun := continuous_quot_mk.comp (continuous_const.prodMk (continuous_const.prodMk
        (continuous_mul_unitInterval.comp (continuous_const.prodMk continuous_id))))
      source' := by simp
      target' := by simp }
  let Γ' : Path (Cover.mk s d t) (Cover.mk s d t) := Γ
  let a := Path.Homotopic.Quotient.mk (α.map Cover.continuous_proj)
  let g := Path.Homotopic.Quotient.mk (Γ'.map Cover.continuous_proj)
  have h : (a.trans g).trans a.symm = Path.Homotopic.Quotient.refl (Cover.mk s d 0).proj := by
    have := Path.Homotopic.Quotient.eq.2
      (homotopic_map_refl_of_vertex s d ((α.trans Γ').trans α.symm))
    rwa [Path.map_trans, Path.map_trans] at this
  refine Path.Homotopic.Quotient.eq.1 (?_ : g = Path.Homotopic.Quotient.refl _)
  have h' : (a.symm.trans ((a.trans g).trans a.symm)).trans a = g := by
    rw [Path.Homotopic.Quotient.trans_assoc a, ← Path.Homotopic.Quotient.trans_assoc,
      Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans,
      Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.trans_refl]
  rw [← h', h, Path.Homotopic.Quotient.trans_refl, Path.Homotopic.Quotient.symm_trans]

/-- **The components of the covering by edge paths are the official universal covers**: for every
point `e₀` of the covering, a homeomorphism over the graph carries the universal cover with the base
point below `e₀` onto the component of `e₀`, and the class of the constant path to `e₀`. -/
theorem exists_homeomorph_universalCover (e₀ : G.Cover) :
    ∃ φ : UniversalCover G.Space e₀.proj ≃ₜ pathComponent e₀,
      (∀ z, (φ z).1.proj = z.proj) ∧ φ (UniversalCover.basepoint e₀.proj) = e₀ := by
  have : LocallyPathConnectedSpace I := (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
  have : LocallyPathConnectedSpace G.Space :=
    inferInstanceAs (LocallyPathConnectedSpace (Quot G.Glue))
  exact Covering.exists_homeomorph_pathComponent Cover.isCoveringMap_proj homotopic_map_refl e₀

end Published2.Links.FatGraph
