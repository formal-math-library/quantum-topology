import Canon.Bridge.Proofs.FactorizationHomology.CubesDiscs.Manifold
import Canon.Bridge.Proofs.FactorizationHomology.GridValues.Pieces
import Canon.Lemmas.Links3.Proofs.HigherBord.FramedFamilies
import Canon.Published3.Bordism.FramedBordismManifold

/-!
# The manifold of a framed bordism

A framed bordism of the proofs is a family of submanifolds of `ℝ^∞ × ℝ^n` over a point, with a
continuous basis of its tangent spaces.  It lies in some `ℝ^N × ℝ^n`, where it is a framed
submanifold, its thickened manifold.  The official framed bordisms over a point are the same ones,
and their official manifolds are the thickened manifolds.

## Main results

* `bijective_toOfDim`: over a point the two kinds of framed bordisms are the same.
* `framedBordismManifold_eq`: the manifold of an official framed bordism.
* `exists_framedBordismManifold_eq`: every thickened manifold is that of an official framed bordism
  with the same intervals.
-/

open CategoryTheory Opposite Simplicial HigherBord Canon.Bordism

namespace Published3.Links.FramedBordismManifold

variable {n m : ℕ} {k : Fin n → ℕ}

/-- **Framed bordisms.**  Over a point the official tuples of disjoint framed bordisms are those of
the proofs. -/
theorem bijective_toOfDim : Function.Bijective
    (FramedTuple.toOfDim (n := n) (m := m) (k := k) (a := ⦋0⦌)) := by
  let c : C(ExtSimplex 0, Canon.TopologicalSimplex 0) := ContinuousMap.const _ point₀
  have h₁ : (stdIncl 0).comp c = ContinuousMap.id _ :=
    ContinuousMap.ext fun _ => ContinuousBordisms.extSimplex_zero_eq _ _
  have h₂ : c.comp (stdIncl 0) = ContinuousMap.id _ :=
    ContinuousMap.ext fun s => (eq_point₀ s).symm
  refine ⟨fun p q h => FramedTuple.toFamily_injective ?_, fun σ => ?_⟩
  · have h' := congrArg (fun F => F.pull c) (FramedParamFamily.topologicalEquiv.injective h)
    have e (F : FramedParamFamily n m k (ExtSimplex 0)) : (F.pull (stdIncl 0)).pull c = F := by
      rw [FramedParamFamily.pull_pull, h₁]
      rfl
    exact (e _).symm.trans (h'.trans (e _))
  · let F := FramedParamFamily.topologicalEquiv.symm σ
    obtain ⟨p, hp⟩ := FramedTuple.exists_toFamily_eq (F.pull c)
      (ContinuousBordisms.isSmooth_of_point _)
    refine ⟨p, ?_⟩
    rw [FramedTuple.toOfDim, hp]
    refine (congrArg _ ?_).trans (FramedParamFamily.topologicalEquiv.apply_symm_apply σ)
    exact (F.pull_pull c (stdIncl 0)).trans (congrArg F.pull h₂)

/-- **The manifold.**  The manifold of an official framed bordism is the thickened manifold of the
framed bordism of the proofs that it gives. -/
theorem framedBordismManifold_eq {K : Fin n → SimplexCategory}
    (x : (((PBordFrGamma n n).obj (1 : ℕ)).obj (op K)) _⦋0⦌) :
    framedBordismManifold x =
      ((FramedTuple.toOfDim (a := ⦋0⦌) x).family.isBordismFamily_total.thickenedManifold
        (FramedTuple.toOfDim (a := ⦋0⦌) x).str).toFramedManifold
          (ContinuousLinearMap.id ℝ _) Function.injective_id := by
  have h : (framedBordismManifold x).graph = PBordFrGamma.pieceGraph x Set.univ :=
    Set.ext fun g => exists_congr fun z => and_congr_right' (and_iff_right trivial).symm
  refine FactorizationHomology.FramedManifold.ext (h.trans ?_)
  rw [PBordFrGamma.pieceGraph_eq]
  refine Set.ext fun g => exists₂_congr fun p w => (and_iff_right trivial).trans ?_
  rw [← Canon.FramedSubmanifold.frameMap_apply]
  rfl

/-- **Thickened manifolds.**  The thickened manifold of a framed bordism of the proofs is the
manifold of an official framed bordism with the same intervals. -/
theorem exists_framedBordismManifold_eq {I : IntervalGrid k 0} {T : Set (Point n 0)}
    (hT : IsBordismFamily I T) (φ : Framing (a := ⦋0⦌) T) :
    ∃ x : (((PBordFrGamma n n).obj (1 : ℕ)).obj (op fun i => ⦋k i⦌)) _⦋0⦌,
      toGrid x.1.1 = I ∧ framedBordismManifold x =
        (hT.thickenedManifold φ).toFramedManifold (ContinuousLinearMap.id ℝ _)
          Function.injective_id := by
  let F : BordismFamily n 1 k 0 := ⟨I, fun _ => T, fun _ => hT, Subsingleton.pairwise⟩
  have h (T' : Set (Point n 0)) (e : T' = T) (hT' : IsBordismFamily I T') :
      ∃ ψ : Framing (a := ⦋0⦌) T',
        (hT'.thickenedManifold ψ).toFramedManifold (ContinuousLinearMap.id ℝ _)
          Function.injective_id = (hT.thickenedManifold φ).toFramedManifold
            (ContinuousLinearMap.id ℝ _) Function.injective_id := by
    subst e
    exact ⟨φ, rfl⟩
  obtain ⟨ψ, hψ⟩ := h F.total (Set.iUnion_const T) F.isBordismFamily_total
  obtain ⟨x, hx⟩ := bijective_toOfDim.2
    (⟨F, ψ⟩ : StructuredFamily (framingStructure n) 1 k ⦋0⦌)
  exact ⟨x, congrArg (fun σ => σ.family.intervals) hx,
    (framedBordismManifold_eq (K := fun i => ⦋k i⦌) x).trans <| .trans
      (congrArg (fun σ : StructuredFamily (framingStructure n) 1 k ⦋0⦌ =>
        (σ.family.isBordismFamily_total.thickenedManifold σ.str).toFramedManifold
          (ContinuousLinearMap.id ℝ _) Function.injective_id) hx) hψ⟩

end Published3.Links.FramedBordismManifold
