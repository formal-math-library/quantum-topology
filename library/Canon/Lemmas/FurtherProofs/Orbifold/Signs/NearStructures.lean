/-
Complex signs of operators for two complex structures which are near to each other.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.SquareSigns
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.MovingStructures

/-!
# Complex signs for near complex structures

A straight line of operators leads from the identity to an operator which is complex linear from one
complex structure to another.  If these operators are invertible, then the complex structures have
the same complex signs.  So isomorphisms which are nearly complex linear keep complex signs.

## Main results

* `FurtherProofs.InstantonKnot.IsOperatorClass.isMultiple_complexSigns_of_isInvertible`: two
  complex structures.
* `FurtherProofs.InstantonKnot.IsOperatorClass.isMultiple_carried_complexSigns`: isomorphisms.
-/

open Filter Topology Set

noncomputable section

namespace FurtherProofs.InstantonKnot

open PropertyP

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

private theorem isAlmostComplex_comp {A B : E →L[ℝ] E} {A' B' : F →L[ℝ] F} {T : E →L[ℝ] F}
    (h : IsAlmostComplex A A' T) (h' : IsAlmostComplex B B' T) :
    IsAlmostComplex (A ∘L B) (A' ∘L B') T := by
  have h1 : T ∘L A ∘L B - (A' ∘L B') ∘L T =
      (T ∘L A - A' ∘L T) ∘L B + A' ∘L (T ∘L B - B' ∘L T) := by
    ext u
    simp
  rw [IsAlmostComplex, h1]
  exact add_mem (mem_approximable_comp h B) (comp_mem_approximable A' h')

private theorem isAlmostComplex_inverse {A : E →L[ℝ] E} {A' : F →L[ℝ] F} {T : E →L[ℝ] F}
    (hA : A.IsInvertible) (hA' : A'.IsInvertible) (h : IsAlmostComplex A A' T) :
    IsAlmostComplex A.inverse A'.inverse T := by
  have h1 : T ∘L A.inverse - A'.inverse ∘L T =
      -(A'.inverse ∘L (T ∘L A - A' ∘L T) ∘L A.inverse) := by
    ext u
    simp [hA.self_apply_inverse, hA'.inverse_apply_self]
  rw [IsAlmostComplex, h1]
  exact neg_mem (comp_mem_approximable _ (mem_approximable_comp h _))

/-- An isomorphism which becomes complex linear from `J` to `K` as `s` grows to one. -/
private def turned (J K : E →L[ℝ] E) (s : ℝ) : E →L[ℝ] E := .id ℝ E - s • K ∘L J

/-- The complex structures on the way from `K` to `J`. -/
private def structureAt (J K : E →L[ℝ] E) (s : ℝ) : E →L[ℝ] E :=
  (turned J K s).inverse ∘L K ∘L turned J K s

private theorem structureAt_zero (J K : E →L[ℝ] E) : structureAt J K 0 = K := by
  have h : turned J K 0 = .id ℝ E := by rw [turned, zero_smul, sub_zero]
  rw [structureAt, h, ContinuousLinearMap.inverse_id, ContinuousLinearMap.id_comp,
    ContinuousLinearMap.comp_id]

private theorem structureAt_one {J K : E →L[ℝ] E} (hJ : J ∘L J = -.id ℝ E)
    (hK : K ∘L K = -.id ℝ E) (h : (turned J K 1).IsInvertible) : structureAt J K 1 = J := by
  have h1 : K ∘L turned J K 1 = turned J K 1 ∘L J := by
    ext u
    have h1 := DFunLike.congr_fun hJ u
    have h2 := DFunLike.congr_fun hK (J u)
    simp only [ContinuousLinearMap.comp_apply, neg_apply, ContinuousLinearMap.id_apply] at h1 h2
    simp [turned, h1, h2, add_comm]
  ext u
  rw [structureAt, h1]
  exact h.inverse_apply_self _

private theorem structureAt_comp_self {J K : E →L[ℝ] E} (hK : K ∘L K = -.id ℝ E) {s : ℝ}
    (h : (turned J K s).IsInvertible) : structureAt J K s ∘L structureAt J K s = -.id ℝ E := by
  ext u
  have h1 := DFunLike.congr_fun hK (turned J K s u)
  simp only [ContinuousLinearMap.comp_apply, neg_apply, ContinuousLinearMap.id_apply] at h1
  simp only [structureAt, ContinuousLinearMap.comp_apply, h.self_apply_inverse, h1, map_neg,
    h.inverse_apply_self, neg_apply, ContinuousLinearMap.id_apply]

private theorem continuous_structureAt [CompleteSpace E] {J K : E →L[ℝ] E}
    (h : ∀ s ∈ Icc (0 : ℝ) 1, (turned J K s).IsInvertible) :
    Continuous fun s : Icc (0 : ℝ) 1 => structureAt J K s := by
  have h1 : Continuous fun s : Icc (0 : ℝ) 1 => turned J K s := by
    unfold turned
    fun_prop
  have h2 : Continuous fun s : Icc (0 : ℝ) 1 => (turned J K s).inverse :=
    continuous_iff_continuousAt.2 fun s => by
      obtain ⟨e, he⟩ := h s s.2
      have h3 := (contDiffAt_map_inverse (𝕜 := ℝ) (n := 0) e).continuousAt
      rw [he] at h3
      exact ContinuousAt.comp (f := fun s : Icc (0 : ℝ) 1 => turned J K s)
        (g := ContinuousLinearMap.inverse) h3 h1.continuousAt
  exact h2.clm_comp (continuous_const.clm_comp h1)

/-- **The complex signs of operators** are the same for two complex structures if a straight line
of isomorphisms leads from one to the other. -/
theorem IsOperatorClass.isMultiple_complexSigns_of_isInvertible [CompleteSpace E] [CompleteSpace F]
    {J K : E →L[ℝ] E} {J' K' : F →L[ℝ] F} (hJ : J ∘L J = -.id ℝ E) (hK : K ∘L K = -.id ℝ E)
    (hJ' : J' ∘L J' = -.id ℝ F) (hK' : K' ∘L K' = -.id ℝ F) {𝒟 : Set (E →L[ℝ] F)}
    (h𝒟 : IsOperatorClass 𝒟) (h : ∀ T ∈ 𝒟, IsAlmostComplex J J' T)
    (h' : ∀ T ∈ 𝒟, IsAlmostComplex K K' T)
    (hi : ∀ s ∈ Icc (0 : ℝ) 1, (.id ℝ E - s • K ∘L J : E →L[ℝ] E).IsInvertible)
    (hi' : ∀ s ∈ Icc (0 : ℝ) 1, (.id ℝ F - s • K' ∘L J' : F →L[ℝ] F).IsInvertible) :
    IsMultiple 1 𝒟 (complexSigns K K') (complexSigns J J') := by
  have : PreconnectedSpace (Icc (0 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Icc
  have h1 := h𝒟.isMultiple_complexSigns_of_continuous (Z := Icc (0 : ℝ) 1)
    (J := fun s => structureAt J K s) (J' := fun s => structureAt J' K' s)
    (fun s => structureAt_comp_self hK (hi s s.2)) (fun s => structureAt_comp_self hK' (hi' s s.2))
    (continuous_structureAt hi) (continuous_structureAt hi') (fun s T hT => ?_) 0 1
  · have h2 := structureAt_one hJ hK (hi 1 ⟨zero_le_one, le_rfl⟩)
    have h3 := structureAt_one hJ' hK' (hi' 1 ⟨zero_le_one, le_rfl⟩)
    simpa only [Icc.coe_zero, Icc.coe_one, structureAt_zero, h2, h3] using h1
  · have h2 : IsAlmostComplex (turned J K s) (turned J' K' s) T := by
      have h3 : T ∘L turned J K s - turned J' K' s ∘L T =
          (-(s : ℝ)) • (T ∘L K ∘L J - (K' ∘L J') ∘L T) := by
        ext u
        simp [turned, smul_sub]
        abel
      rw [IsAlmostComplex, h3]
      exact Submodule.smul_mem _ _ (isAlmostComplex_comp (h' T hT) (h T hT))
    exact isAlmostComplex_comp (isAlmostComplex_inverse (hi s s.2) (hi' s s.2) h2)
      (isAlmostComplex_comp (h' T hT) h2)

private theorem carried_comp_self {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {J : E →L[ℝ] E} (hJ : J ∘L J = -.id ℝ E) (c : G ≃L[ℝ] E) :
    ((c.symm : E →L[ℝ] G) ∘L J ∘L (c : G →L[ℝ] E)) ∘L
      ((c.symm : E →L[ℝ] G) ∘L J ∘L (c : G →L[ℝ] E)) = -.id ℝ G := by
  ext u
  simpa using congrArg c.symm (DFunLike.congr_fun hJ (c u))

/-- **Isomorphisms which are nearly complex linear** keep complex signs. -/
theorem IsOperatorClass.isMultiple_carried_complexSigns {E' F' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [NormedAddCommGroup F'] [NormedSpace ℝ F'] [CompleteSpace E]
    [CompleteSpace F] {J : E →L[ℝ] E} {K : F →L[ℝ] F} {J' : E' →L[ℝ] E'} {K' : F' →L[ℝ] F'}
    (hJ : J ∘L J = -.id ℝ E) (hK : K ∘L K = -.id ℝ F) (hJ' : J' ∘L J' = -.id ℝ E')
    (hK' : K' ∘L K' = -.id ℝ F') {𝒟 : Set (E →L[ℝ] F)} (h𝒟 : IsOperatorClass 𝒟)
    (h : ∀ T ∈ 𝒟, IsAlmostComplex J K T) {a : E ≃L[ℝ] E'} {b : F ≃L[ℝ] F'}
    (h' : ∀ T ∈ 𝒟, IsAlmostComplex J' K' ((b : F →L[ℝ] F') ∘L T ∘L (a.symm : E' →L[ℝ] E)))
    (hi : ∀ s ∈ Icc (0 : ℝ) 1, (.id ℝ E - s • J ∘L (a.symm : E' →L[ℝ] E) ∘L J' ∘L
      (a : E →L[ℝ] E') : E →L[ℝ] E).IsInvertible)
    (hi' : ∀ s ∈ Icc (0 : ℝ) 1, (.id ℝ F - s • K ∘L (b.symm : F' →L[ℝ] F) ∘L K' ∘L
      (b : F →L[ℝ] F') : F →L[ℝ] F).IsInvertible) :
    IsMultiple 1 𝒟 (complexSigns J K) ((complexSigns J' K').carried a.symm b.symm) := by
  have h2 (T) (hT : T ∈ 𝒟) : IsAlmostComplex ((a.symm : E' →L[ℝ] E) ∘L J' ∘L (a : E →L[ℝ] E'))
      ((b.symm : F' →L[ℝ] F) ∘L K' ∘L (b : F →L[ℝ] F')) T := by
    have h2 := comp_mem_approximable (b.symm : F' →L[ℝ] F)
      (mem_approximable_comp (h' T hT) (a : E →L[ℝ] E'))
    refine (congrArg (· ∈ approximable E F) ?_).mp h2
    ext u
    simp
  have h3 := InstantonKnot.isMultiple_complexSigns (𝒟 := 𝒟) (K := J') (K' := K') (a := a) (b := b)
    (carried_comp_self hJ' a) (carried_comp_self hK' b) (fun u => a.apply_symm_apply _)
    (fun u => b.apply_symm_apply _) h2
  have h4 := h𝒟.isMultiple_complexSigns_of_isInvertible (carried_comp_self hJ' a) hJ
    (carried_comp_self hK' b) hK h2 h hi hi'
  intro p q S hS i
  rw [h3 S hS i, h4 S hS i, one_mul]

end FurtherProofs.InstantonKnot
