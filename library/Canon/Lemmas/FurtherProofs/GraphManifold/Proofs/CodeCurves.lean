/-
The signed curves of trees of pieces, and L-spaces among closed trees.
-/
import Canon.Lemmas.BorderedFloer.PuncturedTorus.TorusChange
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Twist.Draw.Diagram
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.CodeHomology
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.FloerInputs
import Canon.Lemmas.FurtherProofs.GraphManifold.Bordered
import Canon.Lemmas.FurtherProofs.GraphManifold.LSpaceInvariance
import Canon.Lemmas.FurtherProofs.GraphManifold.Proofs.BorderedCurves

/-!
# The signed curves of trees of pieces

The manifolds of a rooted tree have signed curves in any basis of the boundary torus.  A closed tree
has L-spaces if and only if its two halves have as many intersections of their curves as the signed
number of them, and this number is not zero.

## Main definitions

* `FurtherProofs.GraphManifold.torusPoint`: the plane over the torus, in a basis.
* `FurtherProofs.GraphManifold.Code.HasCurves`: the curves of a rooted tree.

## Main results

* `FurtherProofs.GraphManifold.Code.exists_hasCurves`: they exist in every basis.
* `FurtherProofs.GraphManifold.Code.HasCurves.noLSpace_iff`: the closed trees without L-spaces.
-/

open scoped Manifold ContDiff Real MatrixGroups
open Set BorderedFloer HeegaardFloer FloerTheory.BorderedUniqueness

noncomputable section

namespace FurtherProofs.GraphManifold

/-- The point of the torus with the coordinates `x` in the basis formed by the columns of `g`. -/
def torusPoint (g : SL(2, ℤ)) (x : ℝ × ℝ) : Circle × Circle :=
  Torus.monomialMap g.1 (Circle.exp (2 * π * x.1), Circle.exp (2 * π * x.2))

/-- The curves `W` belong to the manifolds of the rooted tree, in the basis `g` of the boundary
torus. -/
def Code.HasCurves (c : Code) (g : SL(2, ℤ)) (W : SignedCurves) : Prop :=
  ∃ (M : Type) (_ : TopologicalSpace M) (_ : T2Space M) (_ : ChartedSpace (EuclideanHalfSpace 3) M)
    (_ : IsManifold (𝓡∂ 3) ∞ M) (φ : Circle × Circle → M),
    Nonempty (Manifold.Orientation (𝓡∂ 3) M) ∧ c.Realises M φ ∧
      IsBorderedStructure ((𝓡∂ 3).boundary M) (φ ∘ torusPoint g) ∧
        HasSignedCurves (φ ∘ torusPoint g) W

/-- The coordinates in a basis are linear in the standard coordinates. -/
theorem torusPoint_eq (g : SL(2, ℤ)) (x : ℝ × ℝ) : torusPoint g x =
    torusPoint 1 ((g.1 0 0 : ℝ) * x.1 + g.1 0 1 * x.2, (g.1 1 0 : ℝ) * x.1 + g.1 1 1 * x.2) := by
  have h : ∀ (a b : ℤ) (s t : ℝ), Circle.exp (2 * π * (a * s + b * t)) =
      Circle.exp (2 * π * s) ^ a * Circle.exp (2 * π * t) ^ b := fun a b s t => by
    rw [← Circle.exp_intCast_mul, ← Circle.exp_intCast_mul, ← Circle.exp_add]
    ring_nf
  simp [torusPoint, Torus.monomialMap_apply, h]

/-- **The manifolds of a rooted tree have signed curves** in every basis of the boundary torus. -/
theorem Code.exists_hasCurves (c : Code) (g : SL(2, ℤ)) : ∃ W, c.HasCurves g W := by
  obtain ⟨M, _, _, _, _, φ, ho, hM, hφ⟩ := c.exists_bordered
  obtain ⟨L, hL, hLg⟩ := PuncturedTorus.exists_isTorusChange_latticePoint
    (a := g.1 0 0) (b := g.1 0 1) (c := g.1 1 0) (d := g.1 1 1)
    ((Matrix.det_fin_two g.1).symm.trans g.2)
  have h := parametrisation_comp_torusChange hL ⟨hφ.continuous, hφ.range_eq, hφ.apply_eq_iff⟩
  have e : φ ∘ torusPoint g = (fun x : ℝ × ℝ =>
      φ (Circle.exp (2 * π * x.1), Circle.exp (2 * π * x.2))) ∘ L := funext fun x => by
    rw [Function.comp_apply, torusPoint_eq, Function.comp_apply, hLg]
    simp [torusPoint, Torus.monomialMap_one]
  have hg : IsBorderedStructure ((𝓡∂ 3).boundary M) (φ ∘ torusPoint g) :=
    { hφ with
      continuous := e ▸ h.1
      range_eq := e ▸ h.2.1
      apply_eq_iff := e ▸ h.2.2 }
  obtain ⟨W, hW⟩ := exists_hasSignedCurves ho hg
  exact ⟨W, M, _, _, _, _, φ, ho, hM, hg, hW⟩

/-- Every point of the torus has coordinates. -/
theorem torusPoint_surjective (g : SL(2, ℤ)) : Function.Surjective (torusPoint g) := fun z => by
  obtain ⟨⟨a, b⟩, hz⟩ := (Torus.monomialHomeo (Matrix.SpecialLinearGroup.toGL g)).surjective z
  obtain ⟨s, rfl⟩ := Circle.exp_surjective a
  obtain ⟨t, rfl⟩ := Circle.exp_surjective b
  refine ⟨(s / (2 * π), t / (2 * π)), Eq.trans ?_ hz⟩
  simp only [torusPoint, mul_div_cancel₀ _ Real.two_pi_pos.ne']
  rfl

/-- A gluing that exchanges the axes of two bases. -/
theorem monomialMap_torusPoint {A : Matrix (Fin 2) (Fin 2) ℤ} {g g' : SL(2, ℤ)}
    (h : A * g'.1 = g.1 * !![0, 1; 1, 0]) (x : ℝ × ℝ) :
    Torus.monomialMap A (torusPoint g' x) = torusPoint g x.swap := by
  have h1 := DFunLike.congr_fun (congrArg Torus.monomialMap h)
    (Circle.exp (2 * π * x.1), Circle.exp (2 * π * x.2))
  rw [Torus.monomialMap_mul, Torus.monomialMap_mul] at h1
  refine h1.trans (congrArg (Torus.monomialMap g.1) ?_)
  simp [Torus.monomialMap_apply]

section glued

variable {s t : Code} {A : Gluing} {g g' : SL(2, ℤ)} {W W' : SignedCurves} {Y : Type*}
  [TopologicalSpace Y] [T2Space Y]

/-- **The two numbers of a closed tree**: the dimension of the hat homology and the order of the
first homology, from the curves of its halves in bases that the gluing exchanges. -/
theorem Code.HasCurves.exists_isHatHomology (hs : s.HasCurves g W) (ht : t.HasCurves g' W')
    (hA : A.1 * g'.1 = g.1 * !![0, 1; 1, 0]) (hY : (⟨s, A, t⟩ : ClosedCode).Realises Y) :
    (∃ (V : Type) (_ : AddCommGroup V) (_ : Module (ZMod 2) V), IsHatHomology Y V ∧
      Module.finrank (ZMod 2) V = W'.reflect.intersection W) ∧ ∀ y : Y,
        Nat.card (Abelianization (FundamentalGroup Y y)) = (W'.reflect.cross W).natAbs := by
  obtain ⟨M, _, _, _, _, φ, ho, hM, hφ, hW⟩ := hs
  obtain ⟨M', _, _, _, _, φ', ho', hM', hφ', hW'⟩ := ht
  obtain ⟨i, j, hi, hj, hcov, hij⟩ := hY.exists_embeddings hM hM'
  have hglue : ∀ x y, i x = j y ↔ ∃ u : ℝ × ℝ, x = (φ ∘ torusPoint g) u.swap ∧
      y = (φ' ∘ torusPoint g') u := fun x y => by
    simp only [hij, monomialMap_torusPoint hA, Function.comp_apply,
      (torusPoint_surjective g').exists]
  exact ⟨hW.exists_isHatHomology hW' ho ho' hφ' hi.isEmbedding hj.isEmbedding hcov hglue,
    hW.natCard_abelianization hW' hφ hφ' hi.isEmbedding hj.isEmbedding hcov hglue⟩

/-- **The closed trees with L-spaces** are those for which the curves of the two halves meet as
often as the signed number of intersections tells, and this is not zero. -/
theorem Code.HasCurves.noLSpace_iff (hs : s.HasCurves g W) (ht : t.HasCurves g' W')
    (hA : A.1 * g'.1 = g.1 * !![0, 1; 1, 0]) : (⟨s, A, t⟩ : ClosedCode).NoLSpace ↔
      ¬ (0 < (W'.reflect.cross W).natAbs ∧
        W'.reflect.intersection W = (W'.reflect.cross W).natAbs) := by
  obtain ⟨Y, _, _, _, _, _, _, ⟨o⟩, hY⟩ := ClosedCode.exists_closedManifold ⟨s, A, t⟩
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) Y
  have := pathConnectedSpace_iff_connectedSpace.2 ‹ConnectedSpace Y›
  obtain ⟨⟨V, _, _, hV, hfin⟩, hcard⟩ := hs.exists_isHatHomology ht hA hY
  obtain ⟨y⟩ := (inferInstance : Nonempty Y)
  rw [hY.noLSpace_iff, IsLSpace, firstHomologyOrder_eq_card Y y, hcard y, ← hfin]
  refine not_congr (and_congr_right fun _ => ⟨fun ⟨V', _, _, hV', h⟩ => ?_, fun h => ?_⟩)
  · exact (FloerAnalysis.BDC.finrank_eq_of_isHatHomology FloerAnalysis.BDC.moveInputs
      FloerAnalysis.BDC.countsPolygons_of_nice
      (fun _ => FloerAnalysis.CodeCells.indexOneDomainsArePolygons) o
      (FloerAnalysis.BDC.areJoinedByAdmissibleMoves Y o) hV hV').trans h
  · exact ⟨V, _, _, hV, h⟩

end glued

end FurtherProofs.GraphManifold
