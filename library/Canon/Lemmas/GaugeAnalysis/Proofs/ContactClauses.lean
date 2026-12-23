/-
The spin-c structure of a contact form and the translates of Euler structures by first homology.
-/
import Canon.Lemmas.EulerStructure.ConjBoundaryless
import Canon.Lemmas.GaugeAnalysis.Proofs.TranslateEquiv
import Canon.Lemmas.Manifold.OneFormBracket
import Canon.Lemmas.Manifold.TangentSection
import Canon.Lemmas.Manifold3.ReebVector
import Canon.Manifold3.ContactSpinClass

/-!
# Contact spin-c structures and translates

On a closed connected oriented three-manifold a positive contact form has exactly one spin-c
structure, and first homology acts freely and transitively on the structures: every structure has
exactly one translate by each class, and any two structures differ by exactly one class.

## Main results

* `GaugeAnalysis.existsUnique_isContactSpinClass`: the spin-c structure of a contact form.
* `GaugeAnalysis.existsUnique_isTranslate`: the translate of a structure by a class.
* `GaugeAnalysis.existsUnique_class_isTranslate`: the class between two structures.
* `GaugeAnalysis.exists_isTranslate_conj_eq`: every structure is the conjugate of a translate.
-/

open scoped Manifold ContDiff
open Set AlgebraicTopology SmoothEulerStructure

noncomputable section

namespace GaugeAnalysis

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]

/-- **A contact form has exactly one spin-c structure.** The field with the coordinates `α (e i)`
in a frame `e` is positive on `α`; two positive fields are joined by their segment. -/
theorem existsUnique_isContactSpinClass (o : Manifold.Orientation (𝓡 3) M)
    {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} (hα : Manifold3.IsContactForm o α) :
    ∃! s, Manifold3.IsContactSpinClass o α s := by
  obtain ⟨e, he, -⟩ := InstantonFloer.Closed.nonempty_orientedFrame o
  let A : ∀ x : M, TangentSpace (𝓡 3) x →L[ℝ] ℝ := fun x =>
    (ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace (𝓡 3) x) ℝ (0 : Fin 1)).symm (α x)
  have hA : ∀ x w, A x w = α x (fun _ => w) := fun x w =>
    congrArg (α x) (funext fun i => by fin_cases i; rfl)
  have hsm : ∀ i, ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      fun x => (⟨x, e i x⟩ : TangentBundle (𝓡 3) M) := fun i =>
    contMDiffOn_univ.1 (he.contMDiffOn i)
  let a : Fin 3 → M → ℝ := fun i x => A x (e i x)
  have hac : ∀ i, Continuous (a i) := fun i =>
    ((hα.1.contMDiff_apply_vectorField (hsm i)).continuous).congr fun x =>
      ((hA x _).trans (congrArg (α x) (funext fun j => by fin_cases j; rfl))).symm
  let u : ∀ x : M, TangentSpace (𝓡 3) x := fun x =>
    (1 : ℝ) • (a 0 x • e 0 x + a 1 x • e 1 x) + a 2 x • e 2 x
  have huc : Continuous fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) M) :=
    Manifold.continuous_tangent_smul_add_smul
      (Manifold.continuous_tangent_smul_add_smul (hsm 0).continuous (hsm 1).continuous (hac 0)
        (hac 1))
      (hsm 2).continuous continuous_const (hac 2)
  have hval : ∀ x, A x (u x) = a 0 x * a 0 x + a 1 x * a 1 x + a 2 x * a 2 x := fun x => by
    simp only [u, map_add, map_smul, smul_eq_mul, one_smul, a]
  have hpos : ∀ x, 0 < A x (u x) := fun x => by
    rw [hval]
    by_contra h
    have h0 : a 0 x = 0 ∧ a 1 x = 0 ∧ a 2 x = 0 := by
      refine ⟨?_, ?_, ?_⟩ <;>
        nlinarith [mul_self_nonneg (a 0 x), mul_self_nonneg (a 1 x), mul_self_nonneg (a 2 x)]
    obtain ⟨R, hR, -⟩ := Manifold3.Reeb.existsUnique_isReebVector hα x
    have hz : A x = 0 := by
      refine ContinuousLinearMap.coe_injective
        ((he.toBasisAt (mem_univ x)).ext fun i => ?_)
      rw [IsLocalFrameOn.toBasisAt_coe]
      fin_cases i
      exacts [h0.1, h0.2.1, h0.2.2]
    have h1 : A x R = 1 := (hA x R).trans hR.1
    rw [hz] at h1
    exact zero_ne_one h1
  have hu : IsRelativeVectorField (𝓡 3) u := ⟨huc, fun x h => (hpos x).ne' (by
    rw [h, map_zero]), fun x hx => by
      rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx
      exact hx.elim⟩
  refine ⟨_, ⟨hα, u, hu, fun x => (hA x _) ▸ hpos x, rfl⟩, ?_⟩
  rintro s ⟨-, v, hv, hvpos, rfl⟩
  refine Quotient.sound fun x => ⟨fun t y => (1 - t) • v y + t • u y, ?_, fun t ht y _ => ?_,
    fun y _ => by simp⟩
  · exact Manifold.continuousOn_tangent_smul_add_smul (hv.1.comp continuous_snd).continuousOn
      (huc.comp continuous_snd).continuousOn (by fun_prop) (by fun_prop)
  · refine ⟨fun h0 => ?_, fun hy => ?_⟩
    · have h1 := congrArg (A y) h0
      rw [map_zero, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hA y (v y)] at h1
      have h2 := hvpos y
      have h3 := hpos y
      rcases ht.1.eq_or_lt with rfl | h4
      · simp at h1
        linarith
      · nlinarith [mul_pos h4 h3, mul_nonneg (sub_nonneg.2 ht.2) h2.le]
    · rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hy
      exact hy.elim

/-- **Every structure has exactly one translate by each class.** -/
theorem existsUnique_isTranslate (o : Manifold.Orientation (𝓡 3) M)
    (h : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)) (s : SmoothEulerStructure (𝓡 3) M) :
    ∃! t, IsTranslate h s t := by
  obtain ⟨δ, hδ⟩ := exists_equiv_isTranslate o
  exact ⟨δ.symm (δ s + h), (hδ h s _).2 (δ.apply_symm_apply _), fun t ht =>
    δ.injective (((hδ h s t).1 ht).trans (δ.apply_symm_apply _).symm)⟩

/-- **Two structures differ by exactly one class.** -/
theorem existsUnique_class_isTranslate (o : Manifold.Orientation (𝓡 3) M)
    (s t : SmoothEulerStructure (𝓡 3) M) : ∃! h, IsTranslate h s t := by
  obtain ⟨δ, hδ⟩ := exists_equiv_isTranslate o
  exact ⟨δ t - δ s, (hδ _ s t).2 (add_sub_cancel _ _).symm, fun h hh =>
    eq_sub_of_add_eq' ((hδ h s t).1 hh).symm⟩

/-- **Every structure is the conjugate of a translate of a given one.** -/
theorem exists_isTranslate_conj_eq [TopologicalSpace.MetrizableSpace M]
    (o : Manifold.Orientation (𝓡 3) M) (s₀ s : SmoothEulerStructure (𝓡 3) M) :
    ∃ h t, IsTranslate h s₀ t ∧ conj t = s :=
  ⟨_, conj s, (existsUnique_class_isTranslate o s₀ (conj s)).exists.choose_spec,
    conj_conj_of_boundaryless s⟩

end GaugeAnalysis
