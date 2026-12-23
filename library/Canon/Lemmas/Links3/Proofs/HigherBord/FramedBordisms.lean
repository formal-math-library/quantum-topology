import Canon.Bordism.Higher.FramedAction
import Canon.Bridge.Proofs.HigherBord.MoritaFieldTheory.FramedBridge

/-!
# The point and the orthogonal group on framed bordisms

The simplices of the space of framed bordisms are families over topological simplices in the proofs
and smooth families over extended simplices in the official notion. Restriction to topological
simplices, `HigherBord.framedComparison`, is a weak equivalence at every level. It keeps the point
with its framing and the action of the orthogonal group.

## Main results

* `Published3.Links.HigherBord.framedComparison_point`: the official point with its standard framing
  goes to the positively framed point of the proofs.
* `Published3.Links.HigherBord.framedComparison_smul`: changing a framing by orthogonal matrices and
  then restricting is restricting and then changing the framing by the restricted matrices.
-/

open CategoryTheory Simplicial Opposite Set Canon.Bordism HigherCat HigherCat.Bridge HigherBord

namespace Published3.Links.HigherBord

variable {n m l : ℕ} {k : Fin n → ℕ} {a : SimplexCategory}

/-- **The point.** Restriction to topological simplices sends the official point, the unit cube with
its standard framing, to the positively framed point of the proofs. -/
theorem framedComparison_point (n : ℕ) :
    (((framedComparison n).app (1 : ℕ)).app (op fun _ => ⦋0⦌)).app (op ⦋0⦌)
      (PBordFrGamma.point n) = Canon.PBordFr.point n :=
  toOfDim_point n

/-- An orthogonal matrix sends its `j`-th row to the `j`-th basis vector. -/
theorem orthogonalLinearEquiv_row (g : Matrix.orthogonalGroup (Fin n) ℝ) (j : Fin n) :
    orthogonalLinearEquiv g (WithLp.toLp 2 fun i => (g : Matrix (Fin n) (Fin n) ℝ) j i) =
      EuclideanSpace.single j 1 := by
  rw [orthogonalLinearEquiv_apply]
  refine PiLp.ext fun i => ?_
  have h := congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff _ _).1 g.2) i) j
  rw [Matrix.mul_apply, Matrix.one_apply] at h
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using h

/-- The frame of a rotated framing is the rotated frame. -/
theorem vec_rotate (γ : C(ExtSimplex l, Matrix.orthogonalGroup (Fin n) ℝ)) (p : FramedTuple n m k l)
    {q : Ambient n × ExtSimplex l} (hq : q ∈ (p.rotate γ).forget.toFamily.total)
    (hq' : q ∈ p.forget.toFamily.total) :
    FramedTuple.vec (p.rotate γ) ⟨q, hq⟩ = Canon.frameSMul (γ q.2) (p.vec ⟨q, hq'⟩) := by
  obtain ⟨β, hβ⟩ := mem_iUnion.1 hq'
  funext j
  refine FramedTuple.vec_eq_of_mem (p.rotate γ) ⟨q, hq⟩ (β := β)
    ⟨((FramedTuple.pointInf q, Canon.frameSMul (γ q.2) (p.vec ⟨q, hq'⟩) j),
      ⟨PUnit.unit, WithLp.toLp 2 fun i => (γ q.2 : Matrix (Fin n) (Fin n) ℝ) j i⟩),
      p.mem_graph_iff.2 ⟨hβ, rfl⟩, ?_⟩
  exact Prod.ext rfl (congrArg (fun v : EuclideanSpace ℝ (Fin n) =>
    (⟨PUnit.unit, v⟩ : Bundle.TotalSpace (EuclideanSpace ℝ (Fin n))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))))) (orthogonalLinearEquiv_row (γ q.2) j))

/-- **Rotation.** Restriction to topological simplices commutes with the change of framings by
families of orthogonal matrices. -/
theorem toOfDim_rotate (γ : C(ExtSimplex a.len, Matrix.orthogonalGroup (Fin n) ℝ))
    (p : FramedTuple n m k a.len) :
    FramedTuple.toOfDim (a := a) (p.rotate γ) =
      ⟨p.toOfDim.family, Framing.changeBy (γ.comp (stdIncl a.len)) p.toOfDim.str⟩ := by
  refine framedFamily_ext (bordismFamily_toOfDim_injective ?_) fun q hq hq' => ?_
  · refine (FramedTuple.toOfDim_family (p.rotate γ)).trans ?_
    rw [StableStrTuple.forget_rotate]
    rfl
  · exact vec_rotate γ p _ (FramedParamFamily.mem_total_of_mem_pull (g := stdIncl a.len) hq')

/-- **The action of the orthogonal group.** The official action on framed bordisms, restricted to
topological simplices, is the action of the proofs: a family `γ` of orthogonal matrices over an
extended simplex acts through its restriction to the topological simplex. -/
theorem framedComparison_smul (m : SegalGamma) (K : (Fin n → SimplexCategory)ᵒᵖ)
    (L : SimplexCategoryᵒᵖ) (γ : C(ExtSimplex L.unop.len, Matrix.orthogonalGroup (Fin n) ℝ))
    (p : (((PBordFrGamma n n).obj m).obj K).obj L) :
    (((framedComparison n).app m).app K).app L
        ((((PBordFrGamma.mod n n).obj m).obj K).mod.smul.app L (γ, p)) =
      ((Canon.PBordFr.orthogonalAction n).action (toCanonGamma.obj m, K)).smul
        (γ.comp (stdIncl L.unop.len)) ((((framedComparison n).app m).app K).app L p) :=
  toOfDim_rotate (a := L.unop) γ p

end Published3.Links.HigherBord
