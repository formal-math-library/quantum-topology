/-
Triangulations of a surface with given dual marks.
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.System.PatternEnd
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.MoveMarks
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Tiles.ManyFlags
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Duality.Pullback

/-!
# Triangulations with given dual marks

A closed oriented surface with finitely many marked points has an ordered triangulation such that
these lie at the points dual to triangles, with the signs and framings of these.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.exists_flagSimplex_sign`: a triangle of a pattern contains
  flags of both signs.
* `FurtherTheorems.GeneralisedOrbifolds.exists_orderedTriangulation_dualMark`: the triangulation.
-/

open CategoryTheory DefectTQFT DGGPR Set
open FieldTheoryResults.Orbifold (SurfacePattern pullTriangulation map_dualMark_pull)
open scoped Manifold ContDiff

noncomputable section

universe w v u u'

namespace FurtherTheorems.GeneralisedOrbifolds

variable {S : BordismB.ClosedOrientedManifold 2}

/-- Every triangle of a pattern contains flags of both signs. -/
theorem exists_flagSimplex_sign (P : SurfacePattern S) {h : S.carrier ≃ₜ S.carrier}
    (hs : (P.flagComplex.map h).HasSmoothTriangles) (N : (P.flagComplex.map h).VertexNumbering)
    (i : Fin P.card) (ε : ℤˣ) :
    ∃ j, (N.orderedTriangulation hs).sign (N.flagSimplex (i, j)) = ε := by
  by_cases h0 : (N.orderedTriangulation hs).sign (N.flagSimplex (i, 0)) = ε
  · exact ⟨0, h0⟩
  · refine ⟨(P.flagComplex.adj 0 (i, 0)).2, (N.sign_adj hs 0 (i, 0)).trans ?_⟩
    rw [Int.units_ne_iff_eq_neg.1 h0, neg_neg]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C}

/-- **Triangulations with given dual marks.**  Finitely many marked points of a surface, of any
colours, lie at the points dual to different triangles of an ordered triangulation, with the signs
and the framings of these. -/
theorem exists_orderedTriangulation_dualMark (D : SpecialOrbifoldDatum k θ)
    (S : BordismB.ExtendedSurface) {V : Type u'} {ι : Type*} [Finite ι]
    {q : ι → MarkedPoint V S.surface} (hq : Function.Injective fun a => (q a).pt) :
    ∃ (τ : OrderedTriangulation S.surface) (s : ι → τ.toTriangulation.Simplex 2),
      Function.Injective s ∧ ∀ a, q a = ⟨(D.dualMark τ (s a)).pt, (D.dualMark τ (s a)).positive,
        (D.dualMark τ (s a)).vec, (D.dualMark τ (s a)).vec_ne_zero, (q a).colour⟩ := by
  obtain ⟨P, f, hf, hx⟩ := FurtherTheorems.GraphHQFT.exists_pattern_injective fun a => (q a).pt
  obtain ⟨H, h, h0, -, h1, hs, ⟨N⟩⟩ := P.flagComplex.exists_orderedTriangulation
  choose j hj using fun a => exists_flagSimplex_sign P hs N (f a) (if (q a).positive then -1 else 1)
  let τ := N.orderedTriangulation hs
  let s a : τ.toTriangulation.Simplex 2 := N.flagSimplex (f a, j a)
  let p a : MarkedPoint V S.surface := ⟨(D.dualMark τ (s a)).pt, (D.dualMark τ (s a)).positive,
    (D.dualMark τ (s a)).vec, (D.dualMark τ (s a)).vec_ne_zero, (q a).colour⟩
  have hsi : Function.Injective s := fun a b e =>
    hf (congrArg Prod.fst (N.bijective_flagSimplex.1 e))
  have hpos : ∀ a, (p a).positive = (q a).positive := fun a => by
    show decide (τ.sign (s a) = -1) = _
    rw [show τ.sign (s a) = _ from hj a]
    cases (q a).positive <;> decide
  have hc : ∀ a, (q a).pt ∈ connectedComponent (p a).pt := fun a => by
    have hmem : (p a).pt ∈ connectedComponent (q a).pt := by
      show (N.flagSimplex (f a, j a)).toSingular _ ∈ _
      rw [N.flagSimplex_toSingular]
      generalize (stdSimplex.map Fin.rev _ : stdSimplex ℝ (Fin 3)) = y
      have hy : P.flagComplex.tri (f a, j a) y ∈ connectedComponent (q a).pt := hx a _
      rw [connectedComponent_eq hy]
      show h _ ∈ _
      rw [← h1]
      exact (isPreconnected_range (H.continuous.comp (Continuous.prodMk_left _)))
        |>.subset_connectedComponent ⟨0, h0 _⟩ ⟨1, rfl⟩
    rw [← connectedComponent_eq hmem]
    exact mem_connectedComponent
  obtain ⟨g, hg, hgp⟩ := exists_diffeomorph_map_eq
    (fun a b e => hsi (triangleLine_zero_injective e)) hq hpos (fun a => rfl) hc
  have hg' : S.surface.orientation.Preserves S.surface.orientation g.symm := hg.of_inverse
    g.apply_symm_apply (g.mdifferentiable (by simp)) (g.symm.mdifferentiable (by simp))
  refine ⟨pullTriangulation g.symm hg' τ, s, hsi, fun a => ?_⟩
  have key := congrArg (MarkedPoint.map g) (map_dualMark_pull D hg' τ (s a))
  rw [← MarkedPoint.map_trans, Diffeomorph.symm_trans_self, MarkedPoint.map_refl] at key
  exact (hgp a).symm.trans (MarkedPoint.ext_of (congrArg MarkedPoint.pt key).symm
    (congrArg MarkedPoint.positive key).symm
    (congrArg (fun m => (m.vec : EuclideanSpace ℝ (Fin 2))) key).symm rfl)

end FurtherTheorems.GeneralisedOrbifolds
