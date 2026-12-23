/-
The space of long manifolds with chains of cuts: two presentations.
-/
import Canon.CobordismProgram.CobordismCategory.Proofs.CutsResolution.Graphs
import Canon.Lemmas.CobordismProgram.StructuredFamily.Support
import Canon.Published.CobordismCategory.LongCuts

/-!
# Long manifolds with chains of cuts

For a tangential structure `θ` the long manifolds with cuts in `ℝ^q × ℝ` are given in two ways.
`CobordismProgram.CutsResolution.longCutsStage` takes families of submanifolds each point of which
carries a value of the structure; `Published.CobordismCategory.longCutSpace` takes the graph of the
structure as a bundle map to `θ^*γ_d`. Passing to the graph is an isomorphism of the two spaces.

## Main definitions and results

* `Published.Links.LongCuts.chain`: the chain of long manifolds with a cut of a smooth family.
* `Published.Links.LongCuts.iso`: the isomorphism of the two spaces.
* `Published.Links.LongCuts.exists_iso`: the isomorphism keeps the cuts and the structures.
-/

noncomputable section

namespace Published.Links.LongCuts

open CategoryTheory Opposite HigherBord CobordismProgram CobordismCategory
  CobordismProgram.CutsResolution CobordismProgram.Smoothing CobordismProgram.Stages
  CobordismProgram.Submanifolds

open scoped Simplicial

variable {d q l m p r : ℕ} {X : Type} [TopologicalSpace X]
  {θ : C(X, TopCat.infiniteGrassmannian d)}
  {v : ExtSimplex l → (Fin (p + 1) → ℝ) × Member (kind θ (q + 1))}

/-- The long manifolds of a smooth family, with their structure, and one of the cuts. -/
def longCut (hv : IsSmoothCuts (kind θ (q + 1)) d p v) (i : Fin (p + 1)) :
    LongCut (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) d q l where
  graph := valueGraph fun s => (v s).2
  isFamily := isStructuredFamily_valueGraph
    (B := ∅) ⟨isMember_longClass_empty_iff.2 hv.1.2.2.2, hv.2.2⟩
  coordinate_eq_zero := by
    rintro _ ⟨e, s, y, w, -, rfl⟩ i hi
    exact dif_neg (Nat.cast_le.1 hi).not_gt
  cut s := (v s).1 i
  isSmooth_cut := hv.2.1 i
  transverse _ hz h := regular_valueGraph_of_isSmoothCuts hv i hz h

/-- The chain of long manifolds with a cut of a smooth family with a chain of cuts. -/
def chain (hv : IsSmoothCuts (kind θ (q + 1)) d p v) :
    Fin (p + 1) →o LongCut (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) d q l where
  toFun := longCut hv
  monotone' i j hij := ⟨rfl, fun s => (hv.1.2.2.1 s).1 hij, hv.1.2.1 i j⟩

/-- A smooth family with cuts is determined by its chain. -/
theorem eq_of_chain_eq {v' : ExtSimplex l → (Fin (p + 1) → ℝ) × Member (kind θ (q + 1))}
    (hv : IsSmoothCuts (kind θ (q + 1)) d p v) (hv' : IsSmoothCuts (kind θ (q + 1)) d p v')
    (h : chain hv = chain hv') : v = v' := by
  have h' i : longCut hv i = longCut hv' i := DFunLike.congr_fun h i
  exact isSmoothCuts_ext hv hv'
    (fun s => funext fun i => congrFun (congrArg LongCut.cut (h' i)) s)
    (congrArg LongCut.graph (h' 0))

/-- Every chain of long manifolds with a cut comes from a smooth family. -/
theorem exists_chain_eq
    (A : Fin (p + 1) →o LongCut (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) d q l) :
    ∃ (v : ExtSimplex l → (Fin (p + 1) → ℝ) × Member (kind θ (q + 1)))
      (hv : IsSmoothCuts (kind θ (q + 1)) d p v), chain hv = A := by
  obtain ⟨M, f, hM, hf, hG⟩ :=
    (A 0).isFamily.exists_isFamily_of_support isOpen_univ fun z hz i hi =>
      (A 0).coordinate_eq_zero z hz i (Nat.cast_le.2 hi)
  obtain ⟨μ, hμ, hμG⟩ := exists_valueGraph_eq hM hf
  have hgraph i : valueGraph μ = (A i).graph :=
    hμG.trans (hG.trans (A.monotone (Fin.zero_le i)).1)
  have hopen i j : IsOpen {s | (A i).cut s = (A j).cut s} := by
    rcases le_total i j with h | h
    · exact (A.monotone h).2.2
    · simpa only [eq_comm] using (A.monotone h).2.2
  refine ⟨fun s => (fun i => (A i).cut s, μ s), ⟨⟨continuous_pi fun i =>
    continuous_of_isSmooth (A i).isSmooth_cut, hopen, fun s => ⟨fun i j h => (A.monotone h).2.1 s,
      fun i => ?_⟩, hμ.1.1⟩, fun i => (A i).isSmooth_cut, hμ.2⟩, ?_⟩
  · refine (isRegularAt_iff_valueGraph hμ.1.1.1 _ _).2 fun z hz hs hb => ?_
    rw [hgraph i] at hz ⊢
    exact (A i).transverse z hz ((show z.1.1.2.1 0 = (A i).cut s from hb).trans (by rw [← hs]; rfl))
  · exact OrderHom.ext _ _ (funext fun i => LongCut.ext (hgraph i) rfl)

variable (θ)

/-- The isomorphism of the two spaces of long manifolds with chains of cuts. -/
def iso (q : ℕ) : longCutsStage θ q ≅
    longCutSpace (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) d q :=
  NatIso.ofComponents
    (fun L => (Equiv.ofBijective (fun v => OrderHom.equivFunctor (chain v.2))
      ⟨fun v v' h => Subtype.ext (eq_of_chain_eq v.2 v'.2 (OrderHom.equivFunctor.injective h)),
        fun σ => by
          obtain ⟨v, hv, h⟩ := exists_chain_eq (OrderHom.equivFunctor.symm σ)
          exact ⟨⟨v, hv⟩, (Equiv.eq_symm_apply _).1 h⟩⟩).toIso)
    fun f => by
      ext v : 3
      refine OrderHom.equivFunctor.symm.injective (OrderHom.ext _ _ (funext fun i => ?_))
      exact LongCut.ext (valueGraph_comp (fun s => (v.1 s).2) f.unop.toOrderHom) rfl

/-- For a tangential structure `θ`, passing from the values of the structure to its graph is an
isomorphism of `CobordismProgram.CutsResolution.longCutsStage θ q` with the space
`Published.CobordismCategory.longCutSpace` for the bundle `θ^*γ_d`. It keeps the cuts. -/
theorem exists_iso (q : ℕ) : ∃ e : longCutsStage θ q ≅
    longCutSpace (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) d q,
      ∀ (p : ℕ) (v : (longCutsStage θ q).obj (op ⦋p⦌)) (i : Fin (p + 1)),
        (OrderHom.equivFunctor.symm (e.hom.app _ v) i).graph = valueGraph (fun s => (v.1 s).2) ∧
          (OrderHom.equivFunctor.symm (e.hom.app _ v) i).cut = fun s => (v.1 s).1 i :=
  ⟨iso θ q, fun _ _ _ => ⟨rfl, rfl⟩⟩

end Published.Links.LongCuts
