import Canon.Bordism.Higher.Structured
import Canon.Lemmas.Bordism.Higher.Cup
import Canon.Lemmas.Bordism.Higher.StrBox

/-!
# A point between the intervals of two directions

The centre of the unit square is a bordism of dimension zero cut along two directions, between the
intervals `[0, 1/4]` and `[3/4, 1]` of each of them: an endomorphism of the empty manifold in both
directions.

## Main results

* `FurtherTheory.exists_squarePoint`: the point as a framed vertex of the level `(1, 1)`.
-/

open CategoryTheory Opposite Simplicial Bundle HigherBord

namespace FurtherTheory

/-- The centre of the unit square as an embedded bordism cut along two directions. -/
theorem exists_squarePoint_simplex : ∃ σ : PBordSimplex 0 0 (1 + 1) (fun _ => 1) 0,
    σ.M = {x | ∀ i, x.2.1 i = 1 / 2} := by
  have hM : IsClosed {x : Total 0 (1 + 1) 0 | ∀ i, x.2.1 i = 1 / 2} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_eq (by fun_prop) (by fun_prop)
  have hbdd : Bornology.IsBounded
      (Prod.fst '' {x : Total 0 (1 + 1) 0 | ∀ i, x.2.1 i = 1 / 2}) :=
    (Set.Subsingleton.finite Set.subsingleton_of_subsingleton).isBounded
  let L : Ambient 0 (1 + 1) 0 →L[ℝ] (Fin 3 → ℝ) :=
    ContinuousLinearMap.pi ![coordT 0 (1 + 1) 0 0, coordT 0 (1 + 1) 0 1, coordS 0 (1 + 1) 0 0]
  have hL : Function.Surjective L := fun y =>
    ⟨(0, ![y 0, y 1], fun _ => y 2), by ext i; fin_cases i <;> simp [L]⟩
  have hlevel : Total.toAmbient '' {x : Total 0 (1 + 1) 0 | ∀ i, x.2.1 i = 1 / 2} ∩ Set.univ =
      {e | L e = ![1 / 2, 1 / 2, 1]} ∩ Set.univ := by
    have himage : Total.toAmbient '' {x : Total 0 (1 + 1) 0 | ∀ i, x.2.1 i = 1 / 2} =
        {e | (∀ i, e.2.1 i = 1 / 2) ∧ ∑ i, e.2.2 i = 1} :=
      image_coords_setOf fun e => ∀ i, e.2.1 i = 1 / 2
    rw [himage]
    ext e
    simp [L, funext_iff, Fin.forall_fin_succ, and_assoc]
  refine ⟨{ I := fun _ => cupIntervals
            M := {x | ∀ i, x.2.1 i = 1 / 2}
            subset_box := ?_
            isBounded := hbdd
            isClosed := fun x hx _ => hM.closure_subset hx
            proper := fun K hK hKc =>
              isCompact_inter_preimage_of_isBounded hbdd (fun x hx _ => hM.closure_subset hx) hK hKc
            submersion := ?_
            cut_submersive := ?_ }, rfl⟩
  · intro x hx i
    simp only [cupIntervals_a, cupIntervals_b, hx i]
    constructor
    · simp
    · simp [Fin.last]
      norm_num
  · intro x hx
    refine isSubmersiveOnAt_affine L ![1 / 2, 1 / 2, 1] hL (by rw [finrank_coords]) isOpen_univ
      trivial hlevel _ _ ((Set.ext_iff.1 hlevel _).1 ⟨⟨x, hx, rfl⟩, trivial⟩).1
      (fun e he => (mem_simplexDirection _).2 (by
        simpa [L, simplexProj, Fin.sum_univ_one] using congrFun he 2))
      fun w hw => ⟨0, map_zero L, ?_⟩
    have hw0 : ∑ i, w i = 0 := (mem_simplexDirection w).1 hw
    rw [map_zero]
    funext i
    rw [Fin.fin_one_eq_zero i]
    simpa using hw0.symm
  · intro i j x hx h1' h2'
    exfalso
    rw [hx i] at h1' h2'
    fin_cases j
    · simp at h2'
      norm_num at h2'
    · simp at h1'
      norm_num at h1'

/-- The centre of the unit square as a vertex of the level `(1, 1)` of the framed bordisms of
dimension zero cut along two directions. -/
theorem exists_squarePoint : ∃ p : ((((PBordStrGamma (EuclideanSpace ℝ (Fin 0))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 0))) 0 (1 + 1)).obj (1 : ℕ)).obj
        (op fun _ => ⦋1⦌))) _⦋0⦌,
    GraphInf.support _ _ (p.1.2 0) = {(0, fun _ => 1 / 2, ExtSimplex.vertex 0)} := by
  obtain ⟨σ, hσ⟩ := exists_squarePoint_simplex
  let τ : StrSimplex (EuclideanSpace ℝ (Fin 0))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 0))) 0 0 (1 + 1) (fun _ => 1) 0 :=
    StrSimplex.ofContinuous σ (fun _ => PUnit.unit) continuous_const
      (fun y =>
        haveI : Subsingleton (verticalSpace σ.M (y : Total 0 (1 + 1) 0)) :=
          Module.finrank_zero_iff.1 (σ.finrank_verticalSpace y.2)
        LinearEquiv.ofSubsingleton _ _)
      (continuous_of_const fun _ _ => congrArg _ (Subsingleton.elim _ _))
  refine ⟨⟨(τ.I, fun _ => τ.graphInf), ⟨0, fun _ => ⟨τ, rfl, rfl⟩⟩, Subsingleton.pairwise⟩,
    τ.image_graphInf.trans ?_⟩
  change Total.toInf '' σ.M = _
  rw [hσ]
  refine Set.ext fun y => ⟨?_, ?_⟩
  · rintro ⟨x, hx, rfl⟩
    exact Prod.ext (funext fun i => by simp [Total.toInf, extendZero])
      (Prod.ext (funext hx) (Subsingleton.elim _ _))
  · rintro rfl
    exact ⟨(0, fun _ => 1 / 2, ExtSimplex.vertex 0), fun _ => rfl,
      Prod.ext (funext fun i => by simp [Total.toInf, extendZero]) rfl⟩

end FurtherTheory
