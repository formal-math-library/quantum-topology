/-
Witnesses that separate the horn-filling condition of Kan complexes from weaker and stronger ones.
-/
import Canon.Lemmas.HigherCat.Nerve
import Mathlib.AlgebraicTopology.SimplicialSet.Horn
import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.AlgebraicTopology.SimplicialSet.Skeleton
import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
import Mathlib.CategoryTheory.CodiscreteCategory
import Mathlib.Topology.Category.TopCat.Basic

/-!
# Witnesses for the condition of a Kan complex

* Fillers of the horns of dimension at most two do not suffice: the two-dimensional skeleton of
  the nerve of the groupoid with two isomorphic objects has all of them and is no Kan complex.
* Fillers are not unique in dimension two either, unlike in the nerve of a groupoid: in the
  singular simplicial set of the real line two different triangles agree on the horn `Λ[2, 1]`.

## Main results

* `FoundationalLemmas.InfinityGroupoid.exists_lowHornFillers_not_kanComplex`
* `FoundationalLemmas.InfinityGroupoid.exists_ne_triangles_eq_on_horn`
-/

open CategoryTheory Simplicial Opposite SSet

noncomputable section

namespace FoundationalLemmas.InfinityGroupoid

/-- The nerve of the groupoid with two isomorphic objects and one map between any two. -/
abbrev boolNerve : SSet.{0} := nerve (Codiscrete Bool)

/-- The simplex of dimension three with vertices `0, 1, 0, 1`, as a map. -/
def alternatingSimplex : (boolNerve) _⦋3⦌ :=
  Codiscrete.functor fun i : Fin 4 => decide (i.val % 2 = 1)

/-- A simplex of the nerve is determined by its vertices. -/
theorem simplex_ext {n : ℕ} {a b : boolNerve _⦋n⦌}
    (h : ∀ i : Fin (n + 1), a.obj i = b.obj i) : a = b :=
  ComposableArrows.ext h fun _ _ => rfl

/-- Its consecutive vertices differ, so it is no degeneracy. -/
theorem alternatingSimplex_mem_nonDegenerate :
    alternatingSimplex ∈ boolNerve.nonDegenerate 3 := by
  rw [mem_nonDegenerate_iff_notMem_degenerate, degenerate_eq_iUnion_range_σ]
  simp only [Set.mem_iUnion, Set.mem_range, not_exists]
  intro i y h
  have h₁ : (boolNerve.σ i y).obj i.castSucc = alternatingSimplex.obj i.castSucc := by rw [h]
  have h₂ : (boolNerve.σ i y).obj i.succ = alternatingSimplex.obj i.succ := by rw [h]
  have hσ : (boolNerve.σ i y).obj i.castSucc = (boolNerve.σ i y).obj i.succ := by
    change y.obj (i.predAbove i.castSucc) = y.obj (i.predAbove i.succ)
    rw [Fin.predAbove_castSucc_self, Fin.predAbove_succ_self]
  have h₃ := congrArg Codiscrete.as (h₁.symm.trans (hσ.trans h₂))
  change decide (i.castSucc.val % 2 = 1) = decide (i.succ.val % 2 = 1) at h₃
  fin_cases i <;> simp at h₃

/-- There is a simplicial set in which every horn of dimension at most two has a filler and which
is not a Kan complex. -/
theorem exists_lowHornFillers_not_kanComplex :
    ∃ X : SSet.{0}, (∀ (n : ℕ), n ≤ 1 → ∀ (k : Fin (n + 2))
      (σ₀ : (Λ[n + 1, k] : SSet.{0}) ⟶ X),
        ∃ σ : Δ[n + 1] ⟶ X, σ₀ = Λ[n + 1, k].ι ≫ σ) ∧ ¬ SSet.KanComplex X := by
  let : Groupoid (Codiscrete Bool) := Groupoid.ofIsIso fun {x y} f => ⟨⟨⟨⟩, rfl, rfl⟩⟩
  have : SSet.KanComplex boolNerve := HigherCat.kanComplex_nerve_of_groupoid (Codiscrete Bool)
  refine ⟨(boolNerve.skeleton 3 : SSet.{0}), fun n hn k σ₀ => ?_, fun hK => ?_⟩
  · obtain ⟨σ, hσ⟩ := SSet.KanComplex.hornFilling (σ₀ ≫ (boolNerve.skeleton 3).ι)
    have hr : Subcomplex.range σ ≤ boolNerve.skeleton 3 := by
      rw [Subcomplex.range_eq_ofSimplex]
      exact boolNerve.ofSimplex_le_skeleton _ (by omega)
    refine ⟨Subcomplex.lift σ hr, (cancel_mono (boolNerve.skeleton 3).ι).1 ?_⟩
    rw [hσ, Category.assoc, Subcomplex.lift_ι]
  · let t : Δ[3] ⟶ boolNerve := yonedaEquiv.symm alternatingSimplex
    have hr : Subcomplex.range (Λ[3, (1 : Fin 4)].ι ≫ t) ≤ boolNerve.skeleton 3 := by
      have htop : (boolNerve.skeleton 3).preimage (Λ[3, (1 : Fin 4)].ι ≫ t) = ⊤ := by
        rw [Subcomplex.eq_top_iff_of_hasDimensionLT _ 3]
        intro i hi x _
        exact boolNerve.mem_skeleton _ hi
      rintro d y ⟨x, rfl⟩
      have hx : x ∈ ((boolNerve.skeleton 3).preimage (Λ[3, (1 : Fin 4)].ι ≫ t)).obj d := by
        rw [htop]; exact Set.mem_univ _
      exact hx
    obtain ⟨σ, hσ⟩ := SSet.KanComplex.hornFilling (Subcomplex.lift _ hr)
    have hσ' : Λ[3, (1 : Fin 4)].ι ≫ t =
        Λ[3, (1 : Fin 4)].ι ≫ σ ≫ (boolNerve.skeleton 3).ι := by
      rw [← Category.assoc, ← hσ, Subcomplex.lift_ι]
    have hv : ∀ j : Fin 4, alternatingSimplex.obj j = (yonedaEquiv σ).1.obj j := by
      intro j
      have hm : stdSimplex.obj₀Equiv.symm j ∈ (Λ[3, (1 : Fin 4)] : Δ[3].Subcomplex).obj _ := by
        rw [horn_obj_eq_univ _ 0 (by omega)]
        exact Set.mem_univ _
      have key : ∀ F : Δ[3] ⟶ boolNerve,
          ((F.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm j)) :
            ComposableArrows (Codiscrete Bool) 0).obj 0 =
          ((yonedaEquiv F : boolNerve _⦋3⦌) : ComposableArrows (Codiscrete Bool) 3).obj j := by
        intro F
        obtain ⟨s, rfl⟩ := yonedaEquiv.symm.surjective F
        rw [show stdSimplex.obj₀Equiv.symm j =
            stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋3⦌ j) from rfl,
          yonedaEquiv_symm_app_objEquiv_symm, Equiv.apply_symm_apply]
        rfl
      have h₀ := congrArg (fun F => ((F.app (op ⦋0⦌) ⟨_, hm⟩) :
        ComposableArrows (Codiscrete Bool) 0).obj 0) hσ'
      calc alternatingSimplex.obj j
          = ((yonedaEquiv t : boolNerve _⦋3⦌) : ComposableArrows (Codiscrete Bool) 3).obj j := by
            simp only [t, Equiv.apply_symm_apply]
        _ = ((t.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm j)) :
              ComposableArrows (Codiscrete Bool) 0).obj 0 := (key t).symm
        _ = (((σ ≫ (boolNerve.skeleton 3).ι).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm j)) :
              ComposableArrows (Codiscrete Bool) 0).obj 0 := h₀
        _ = _ := key _
    refine absurd ((boolNerve.mem_skeleton_obj_iff_of_nonDegenerate
      ⟨_, alternatingSimplex_mem_nonDegenerate⟩ 3).1 ?_) (lt_irrefl 3)
    change alternatingSimplex ∈ _
    rw [simplex_ext hv]
    exact (yonedaEquiv σ).2

/-- In the singular simplicial set of the real line two different triangles agree on the horn
`Λ[2, 1]`: the product of the first and last barycentric coordinates, and zero. -/
theorem exists_ne_triangles_eq_on_horn :
    ∃ a b : Δ[2] ⟶ TopCat.toSSet.obj (TopCat.of ℝ),
      a ≠ b ∧ Λ[2, (1 : Fin 3)].ι ≫ a = Λ[2, (1 : Fin 3)].ι ≫ b := by
  let f : C(stdSimplex ℝ (Fin 3), ℝ) :=
    ⟨fun x => x.1 0 * x.1 2,
      ((continuous_apply 0).comp continuous_subtype_val).mul
        ((continuous_apply 2).comp continuous_subtype_val)⟩
  let g : C(stdSimplex ℝ (Fin 3), ℝ) := ContinuousMap.const _ 0
  refine ⟨yonedaEquiv.symm ((TopCat.toSSetObjEquiv _ (op ⦋2⦌)).symm f),
    yonedaEquiv.symm ((TopCat.toSSetObjEquiv _ (op ⦋2⦌)).symm g), fun h => ?_, ?_⟩
  · have h' := (TopCat.toSSetObjEquiv _ (op ⦋2⦌)).symm.injective (yonedaEquiv.symm.injective h)
    have h₁ := DFunLike.congr_fun h' ⟨![1 / 2, 0, 1 / 2], by
      intro i; fin_cases i <;> norm_num, by simp [Fin.sum_univ_three]; norm_num⟩
    change (![1 / 2, 0, 1 / 2] : Fin 3 → ℝ) 0 * (![1 / 2, 0, 1 / 2] : Fin 3 → ℝ) 2 = 0 at h₁
    norm_num [Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at h₁
  · refine horn.hom_ext _ _ fun j hj => ?_
    change (TopCat.toSSet.obj _).map (SimplexCategory.δ j).op _ =
      (TopCat.toSSet.obj _).map (SimplexCategory.δ j).op _
    rw [TopCat.toSSetObjEquiv_symm_naturality, TopCat.toSSetObjEquiv_symm_naturality]
    refine congrArg _ (ContinuousMap.ext fun x => ?_)
    change (stdSimplex.map (SimplexCategory.δ j) x).1 0 *
      (stdSimplex.map (SimplexCategory.δ j) x).1 2 = 0
    have hval : (stdSimplex.map (SimplexCategory.δ j) x).1 j = 0 := by
      change FunOnFinite.linearMap ℝ ℝ (SimplexCategory.δ j) x.1 j = 0
      rw [FunOnFinite.linearMap_apply_apply]
      refine Finset.sum_eq_zero fun i hi => absurd (Finset.mem_filter.1 hi).2 ?_
      exact Fin.succAbove_ne j i
    fin_cases j
    · exact mul_eq_zero_of_left hval _
    · exact absurd rfl hj
    · exact mul_eq_zero_of_right _ hval

end FoundationalLemmas.InfinityGroupoid
