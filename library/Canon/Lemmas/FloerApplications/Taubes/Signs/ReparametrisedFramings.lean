/-
Framings and functions on the surface along reparametrised holomorphic curves.
-/
import Canon.Lemmas.FloerApplications.Taubes.GivenSign
import Canon.Lemmas.FloerApplications.Taubes.Gluing.SectionModel
import Canon.Lemmas.FloerApplications.Taubes.Signs.Reparametrisation

/-!
# Framings along reparametrised curves

A biholomorphic map of the closed surfaces that carries one holomorphic curve to another carries the
framings of the normal operator that are positive on translation, and the complex framings of its
complex linear part, to framings of the same kind.  So functions on the surface of the first curve
can be read as normal sections along the second one.

## Main results

* `FarFloer.Taubes.IsTranslationBorder.exists_isReading`,
  `FarFloer.Taubes.IsComplexNormalFraming.exists_isReading`: the framings.
* `FarFloer.Taubes.SectionModel.isIdentification_reparametrisation`,
  `FarFloer.Taubes.SectionModel.normalOperator_reparametrisation`: functions as normal sections.
-/

universe u

open EmbeddedContact Manifold3 Set
open FarTopology.InstantonClosed (BorderEquiv)
open SingularInstanton (Border)
open scoped ContDiff Manifold

noncomputable section

namespace FarFloer.Taubes

section Push

variable {U T U' T' : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T]
  [AddCommGroup U'] [Module ℝ U'] [AddCommGroup T'] [Module ℝ T'] {U0 : Set U} {T0 : Set T}
  {Q0 : Set (U → ℝ)} {U0' : Set U'} {T0' : Set T'} {Q0' : Set (U' → ℝ)}
  (E : BorderEquiv U0 T0 Q0 U0' T0' Q0')

/-- A border carried along linear equivalences, read backwards. -/
private theorem isReading_push (b : Border U T) :
    IsReading E.unknown.toLinearMap E.rhs.toLinearMap b (E.push b) :=
  ⟨fun u => b.Q (E.unknown.symm u), rfl, fun u => congrArg b.Q (E.unknown.symm_apply_apply u)⟩

/-- Each border is carried from another one. -/
private theorem exists_push_eq (b' : Border U' T') : ∃ b, E.push b = b' :=
  ⟨⟨b'.m, b'.n, fun j => E.rhs.symm (b'.ψ j), fun u => b'.Q (E.unknown u), b'.M⟩,
    congrArg (Sigma.mk b'.m) (congrArg (Sigma.mk b'.n) (congrArg₂ Prod.mk
      (funext fun j => E.rhs.apply_symm_apply (b'.ψ j))
      (congrArg (·, b'.M) (funext fun u => congrArg b'.Q (E.unknown.apply_symm_apply u)))))⟩

end Push

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x} {ι : Type*}
  {u u' : ι → Parametrisation M} {n : ℕ} {o : Manifold.Orientation (𝓡 3) M}
  (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J) (hu : ∀ k, (u k).IsCurve α J)
  (hu' : ∀ k, (u' k).IsCurve α J) {φ : (k : ι) → (u k).Domain ≃ₜ (u' k).Domain}
  (hφ : ∀ k, IsReparametrisation (u k) (u' k) (φ k))
include hα hJ hu hu'

/-- Normal sections, forms and forms on sections along reparametrised curves. -/
private theorem exists_borderEquiv :
    ∃ E : BorderEquiv (normalSections α J u) (normalTargets α J u) (normalForms u)
        (normalSections α J u') (normalTargets α J u') (normalForms u'),
      E.unknown = sectionEquiv φ ∧ E.rhs = formEquiv hφ ∧
      (∀ η ∈ normalSections α J u,
        E.unknown (rotateSection α J u η) = rotateSection α J u' (E.unknown η)) ∧
      (∀ f ∈ normalTargets α J u, E.rhs (rotateForm α J u f) = rotateForm α J u' (E.rhs f)) ∧
      E.unknown (translationField α J u) = translationField α J u' := by
  obtain ⟨E, h1, h2, -, h3⟩ := exists_borderEquiv_reparametrisation hα hJ hu hu' hφ
  refine ⟨E, LinearEquiv.ext fun η => (sectionEquiv φ).symm.injective ?_,
    LinearEquiv.ext fun f => (formEquiv hφ).symm.injective ?_, h3⟩
  · exact (funext fun k => funext (h1 η k)).trans ((sectionEquiv φ).symm_apply_apply η).symm
  · exact (funext fun k => funext (h2 f k)).trans ((formEquiv hφ).symm_apply_apply f).symm

/-- Reparametrised curves have the same translation borders. -/
theorem IsTranslationBorder.exists_isReading {b' : Border (SectionAlong u') (FormAlong u')}
    (hb : IsTranslationBorder α J u' b') : ∃ b, IsTranslationBorder α J u b ∧
      IsReading (sectionEquiv φ).toLinearMap (formEquiv hφ).toLinearMap b b' := by
  obtain ⟨E, h1, h2, -, -, h3⟩ := exists_borderEquiv hα hJ hu hu' hφ
  obtain ⟨b, rfl⟩ := exists_push_eq E b'
  obtain ⟨hm, hn, hb, h0⟩ := hb
  have h4 (η : SectionAlong u) : normalOperator α J u' 0 (E.unknown η) =
      E.rhs (normalOperator α J u 0 η) := by
    rw [h1, h2]
    exact normalOperator_sectionEquiv hα hJ hu hu' hφ 0 η
  refine ⟨b, ⟨hm, hn, (E.isFraming_push_iff h4 b).1 hb, fun i => (h0 i).trans_eq ?_⟩, ?_⟩
  · rw [← h3]
    exact congrArg (b.Q · i) (E.unknown.symm_apply_apply _)
  · rw [← h1, ← h2]
    exact isReading_push E b

/-- Reparametrised curves have the same complex framings. -/
theorem IsComplexNormalFraming.exists_isReading {c' : Border (SectionAlong u') (FormAlong u')}
    (hc : IsComplexNormalFraming α J u' c') : ∃ c, IsComplexNormalFraming α J u c ∧
      IsReading (sectionEquiv φ).toLinearMap (formEquiv hφ).toLinearMap c c' := by
  obtain ⟨E, h1, h2, h3, h3', -⟩ := exists_borderEquiv hα hJ hu hu' hφ
  obtain ⟨k, l, ψ, Q, A, rfl, hQ, hc⟩ := hc
  have h4 (η : SectionAlong u) : normalOperator α J u' 1 (E.unknown η) =
      E.rhs (normalOperator α J u 1 η) := by
    rw [h1, h2]
    exact normalOperator_sectionEquiv hα hJ hu hu' hφ 1 η
  have hψ (a : Fin k) : ψ a ∈ normalTargets α J u' := by
    have h5 := hc.1 (finProdFinEquiv (a, (0 : Fin 2)))
    have h6 := finProdFinEquiv.symm_apply_apply (a, (0 : Fin 2))
    have h7 : (finProdFinEquiv (a, (0 : Fin 2))).divNat = a := congrArg Prod.fst h6
    have h8 : (finProdFinEquiv (a, (0 : Fin 2))).modNat = 0 := congrArg Prod.snd h6
    replace h5 : (if ((finProdFinEquiv (a, (0 : Fin 2))).modNat : ℕ) = 0 then
      ψ (finProdFinEquiv (a, (0 : Fin 2))).divNat else _) ∈ normalTargets α J u' := h5
    rwa [h8, h7, Fin.val_zero, if_pos rfl] at h5
  have h5 : E.push (.ofComplex (rotateForm α J u) k l (fun a => E.rhs.symm (ψ a))
      (fun η => Q (E.unknown η)) A) = .ofComplex (rotateForm α J u') k l ψ Q A := by
    refine congrArg (Sigma.mk _) (congrArg (Sigma.mk _) (congrArg₂ Prod.mk (funext fun j => ?_)
      (congrArg (·, _) (funext fun η => ?_))))
    · change E.rhs (if (j.modNat : ℕ) = 0 then _ else _) = if (j.modNat : ℕ) = 0 then _ else _
      split
      · exact E.rhs.apply_symm_apply _
      · rw [h3' _ ((E.mem_rhs _).1 ((E.rhs.apply_symm_apply _).symm ▸ hψ _)),
          E.rhs.apply_symm_apply]
    · change (fun i : Fin (l * 2) => if (i.modNat : ℕ) = 0 then
        (Q (E.unknown (E.unknown.symm η)) i.divNat).re else
          (Q (E.unknown (E.unknown.symm η)) i.divNat).im) = _
      rw [E.unknown.apply_symm_apply]
  refine ⟨_, ⟨k, l, _, _, A, rfl, fun η hη i => ?_, (E.isFraming_push_iff h4 _).1 (h5.symm ▸ hc)⟩,
    ?_⟩
  · rw [h3 η hη]
    exact hQ _ ((E.mem_unknown η).2 hη) i
  · rw [← h1, ← h2, ← h5]
    exact isReading_push E _

variable {d : OrientationData α J} {lab : EndLabels u} {e : Fin n ≃ ι} (S : SectionModel d lab e)

/-- Functions on the surface of the curves `u` as normal sections along the curves `u'`. -/
theorem SectionModel.isIdentification_reparametrisation :
    IsIdentification ((sectionEquiv φ).toLinearMap ∘ₗ S.toSection)
      ((formEquiv hφ).toLinearMap ∘ₗ S.toForm) (surfaceSpace (sumCurve e u) (onSum e lab.sign))
      (surfaceSpace (sumCurve e u) (onSum e lab.sign)) (surfaceForms (sumCurve e u))
      (normalSections α J u') (normalTargets α J u') (normalForms u') := by
  obtain ⟨E, h1, h2, -⟩ := exists_borderEquiv hα hJ hu hu' hφ
  rw [← h1, ← h2]
  obtain ⟨h3, h4, h5⟩ := S.isIdentification
  have h7 : BijOn E.unknown (normalSections α J u) (normalSections α J u') :=
    ⟨fun η hη => (E.mem_unknown η).2 hη, E.unknown.injective.injOn, fun η hη =>
      ⟨E.unknown.symm η, (E.mem_unknown _).1 ((E.unknown.apply_symm_apply η).symm ▸ hη),
        E.unknown.apply_symm_apply η⟩⟩
  have h8 : BijOn E.rhs (normalTargets α J u) (normalTargets α J u') :=
    ⟨fun η hη => (E.mem_rhs η).2 hη, E.rhs.injective.injOn, fun η hη =>
      ⟨E.rhs.symm η, (E.mem_rhs _).1 ((E.rhs.apply_symm_apply η).symm ▸ hη),
        E.rhs.apply_symm_apply η⟩⟩
  have h6 : (fun q η => q (E.unknown η)) '' normalForms u' = normalForms u := by
    ext q
    refine ⟨?_, fun hq => ⟨_, (E.mem_form q).2 hq,
      funext fun η => congrArg q (E.unknown.symm_apply_apply η)⟩⟩
    rintro ⟨q, hq, rfl⟩
    exact (E.mem_form _).1 ((funext fun η => congrArg q (E.unknown.apply_symm_apply η)) ▸ hq)
  exact ⟨h7.comp h3, h8.comp h4, (image_image (fun (q : SectionAlong u → ℝ) f =>
    q (S.toSection f)) (fun (q : SectionAlong u' → ℝ) η => q (E.unknown η)) _).symm.trans
      ((congrArg (image _) h6).trans h5)⟩

/-- The normal operator of the curves `u'` on functions on the surface of the curves `u`. -/
theorem SectionModel.normalOperator_reparametrisation (b : (k : ι) → (u' k).Domain → ℝ)
    {f : (sumCurve e u).Domain → ℂ} (hf : f ∈ surfaceSpace (sumCurve e u) (onSum e lab.sign)) :
    normalOperator α J u' b (((sectionEquiv φ).toLinearMap ∘ₗ S.toSection) f) =
        ((formEquiv hφ).toLinearMap ∘ₗ S.toForm) (S.operator (fun k z => b k (φ k z)) f) ∧
      (((formEquiv hφ).toLinearMap ∘ₗ S.toForm) (S.operator (fun k z => b k (φ k z)) f) ∈
        normalTargets α J u' → S.operator (fun k z => b k (φ k z)) f ∈
          surfaceSpace (sumCurve e u) (onSum e lab.sign)) := by
  obtain ⟨E, -, h2, -⟩ := exists_borderEquiv hα hJ hu hu' hφ
  have h3 := S.normalOperator_toSection_and hα hJ (b := fun k z => b k (φ k z)) hf
  refine ⟨(normalOperator_sectionEquiv hα hJ hu hu' hφ b _).trans (congrArg (formEquiv hφ) h3.1),
    fun h => h3.2 ((E.mem_rhs _).1 ?_)⟩
  rw [h2]
  exact h

end FarFloer.Taubes
