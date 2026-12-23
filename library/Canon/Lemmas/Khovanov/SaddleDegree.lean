import Canon.Lemmas.Khovanov.InternalDegree

/-!
# The differential of a cube keeps the quantum degree

A merge or a split lowers the internal degree by one, while the height rises by one.
-/

open scoped TensorProduct DirectSum

namespace Khovanov

set_option maxSynthPendingDepth 3

/-- A merge or a split lowers the internal degree by one. -/
theorem IsSaddleMap.map_tensorGrading_le {R : Type*} [CommRing R] {ι κ : Type*} [Fintype ι]
    [Fintype κ] [DecidableEq κ] {g : (⨂[R] _ : ι, DualNumber R) →ₗ[R] ⨂[R] _ : κ, DualNumber R}
    (h : IsSaddleMap R g) (j : ℤ) :
    (tensorGrading R ι j).map g ≤ tensorGrading R κ (j - 1) := by
  rcases h with ⟨f, -, hc, rfl⟩ | ⟨f, σ, -, hc, rfl⟩
  · exact map_mulAlong_tensorGrading_le_sub_one R f hc j
  · exact map_comulAlong_tensorGrading_le R f σ hc j

universe u

variable {R : Type u} [CommRing R] {X : Type u} [Fintype X] [DecidableEq X]
  {res : (X → Bool) → Set (ℝ × ℝ)} [∀ J, Fintype (ConnectedComponents (res J))]
  {edge : ∀ J x, J x = false →
    CubeModule R res J →ₗ[R] CubeModule R res (Function.update J x true)}

/-- The differential keeps the quantum degree. -/
theorem CubeComplex.map_differential_qGrading_le (C : CubeComplex R res edge) (cs : X → ℤˣ)
    (i j : ℤ) :
    (qGrading R res cs i j).map
        (differential R edge C.sign ((Finset.univ.filter fun x => cs x = -1).card) i) ≤
      qGrading R res cs (i + 1) j := by
  classical
  rw [qGrading, Submodule.map_iSup]
  refine iSup_le fun J => ?_
  rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
  rw [differential, DirectSum.toModule_lof, LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun x _ => ?_
  by_cases h : J.1 x = false
  · rw [dif_pos h, LinearMap.smul_apply, LinearMap.comp_apply]
    refine zsmul_mem ?_ _
    have hle := le_iSup (fun J' : Vertex X
        ((Finset.univ.filter fun x => cs x = -1).card : ℤ) (i + 1) =>
      (tensorGrading R _ (j + -(i + 1 + (Finset.univ.filter fun x => cs x = 1).card -
        (Finset.univ.filter fun x => cs x = -1).card))).map
        (DirectSum.lof R _ (fun J => CubeModule R res J.1) J'))
      ⟨Function.update J.1 x true, Vertex.update_mem J h⟩
    refine hle (Submodule.mem_map_of_mem ?_)
    have he := (C.isSaddleMap J.1 x h).map_tensorGrading_le _ (Submodule.mem_map_of_mem hv)
    convert he using 2
    ring
  · rw [dif_neg h, LinearMap.zero_apply]
    exact Submodule.zero_mem _

end Khovanov
