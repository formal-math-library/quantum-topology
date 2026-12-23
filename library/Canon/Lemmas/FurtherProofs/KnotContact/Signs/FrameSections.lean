/-
Changes of frame of the half plane as changes of sections.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Conjugation
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.GaugeFraming

/-!
# Changes of frame as changes of sections

A change of frame of the half plane that is the identity far out is a change of sections, from those
with the boundary condition of `top` to those with the carried one.  So it keeps relative and
transported signs.

## Main definitions

* `KnotContact.frameMul`: multiplication by a field of complex linear maps.

## Main results

* `KnotContact.EndRealisation.exists_sectionChange`: the change of sections.
-/

open FloerAnalysis.Orientation Set SingularInstanton
open scoped ContDiff

noncomputable section

namespace KnotContact

/-- On the half plane without punctures nothing is removed. -/
theorem puncturedHalf_elim0 : puncturedHalf (Fin.elim0 : Fin 0 → ℝ) = upperHalf := by
  simp [puncturedHalf, upperHalf]

/-- A form of the half plane is a finite sum of linear functions of values. -/
theorem mem_discForms_iff {q : (ℂ → Vec) → ℝ} : q ∈ discForms (Fin.elim0 : Fin 0 → ℝ) ↔
    ∃ (N : ℕ) (z : Fin N → ℂ) (l : Fin N → Vec →L[ℝ] ℝ), (∀ k, z k ∈ upperHalf) ∧
      ∀ ξ, q ξ = ∑ k, l k (ξ (z k)) := by
  constructor
  · intro hq
    obtain ⟨N, c, g, rfl⟩ := Submodule.mem_span_set'.1 hq
    choose z hz ℓ hℓ using fun k => (g k).2
    exact ⟨N, z, fun k => c k • ℓ k, fun k => (hz k).1, fun ξ => by simp [hℓ]⟩
  · rintro ⟨N, z, l, hz, h⟩
    rw [show q = ∑ k, fun ξ : ℂ → Vec => l k (ξ (z k)) from funext fun ξ => by simp [h]]
    exact Submodule.sum_mem _ fun k _ => Submodule.subset_span
      ⟨z k, puncturedHalf_elim0 ▸ hz k, l k, rfl⟩

/-- Multiplication by a field of complex linear maps. -/
def frameMul (Φ : ℂ → Vec →L[ℂ] Vec) : (ℂ → Vec) →ₗ[ℝ] ℂ → Vec where
  toFun ξ z := Φ z (ξ z)
  map_add' _ _ := funext fun z => (Φ z).map_add _ _
  map_smul' c _ := funext fun z => ((Φ z).restrictScalars ℝ).map_smul c _

theorem frameMul_apply (Φ : ℂ → Vec →L[ℂ] Vec) (ξ : ℂ → Vec) (z : ℂ) :
    frameMul Φ ξ z = Φ z (ξ z) :=
  rfl

/-- Multiplication by a field of invertible maps and then by its inverse. -/
theorem frameMul_inverse_frameMul {Φ : ℂ → Vec →L[ℂ] Vec}
    (hb : ∀ z ∈ upperHalf, Function.Bijective (Φ z)) {ξ : ℂ → Vec}
    (h : ∀ z ∉ upperHalf, ξ z = 0) : frameMul (fun z => (Φ z).inverse) (frameMul Φ ξ) = ξ :=
  funext fun z => by
    by_cases hz : z ∈ upperHalf
    · exact (isInvertible_of_bijective (hb z hz)).inverse_apply_self _
    · simp [frameMul_apply, h z hz]

/-- Multiplication by the inverse of a field of invertible maps and then by the field. -/
theorem frameMul_frameMul_inverse {Φ : ℂ → Vec →L[ℂ] Vec}
    (hb : ∀ z ∈ upperHalf, Function.Bijective (Φ z)) {ξ : ℂ → Vec}
    (h : ∀ z ∉ upperHalf, ξ z = 0) : frameMul Φ (frameMul (fun z => (Φ z).inverse) ξ) = ξ :=
  funext fun z => by
    by_cases hz : z ∈ upperHalf
    · exact (isInvertible_of_bijective (hb z hz)).self_apply_inverse _
    · simp [frameMul_apply, h z hz]

variable {W E : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup E]
  [NormedSpace ℝ E] {top : EndOperator} {r : Vec}

/-- **Changes of frame as changes of sections**, from those with the boundary condition of `top`. -/
theorem EndRealisation.exists_sectionChange (R : EndRealisation top r W E)
    {F : ℝ → (Fin 3 → ℝ) →L[ℝ] Vec} {Φ : ℂ → Vec →L[ℂ] Vec} (hΦ : ContDiffOn ℝ ∞ Φ upperHalf)
    (hb : ∀ z ∈ upperHalf, Function.Bijective (Φ z)) (hfar : IsIdFarOut Φ)
    (hF : ∀ (s : ℝ) v, F s v = Φ s (top.frame s v)) :
    ∃ (U : Submodule ℝ (ℂ → Vec)) (C : SectionChange R.source R.target (discForms Fin.elim0) U
      R.target (discForms Fin.elim0)), (U : Set (ℂ → Vec)) = discSections Fin.elim0 F r ∧
        C.out = frameMul Φ ∧ C.back = frameMul (fun z => (Φ z).inverse) ∧
          ∀ B, gaugePotential Φ B ∈ top.potentials → C.Intertwines
            (dbarOperator Fin.elim0 (gaugePotential Φ B)) (dbarOperator Fin.elim0 B) := by
  have hΨ := contDiffOn_frame_inverse hΦ hb
  have hF' : ∀ (s : ℝ) v, top.frame s v = (Φ s).inverse (F s v) := fun s v => by
    rw [hF, (isInvertible_of_bijective
      (hb s (le_of_eq (Complex.ofReal_im s).symm))).inverse_apply_self]
  have hoff : ∀ {F : ℝ → (Fin 3 → ℝ) →L[ℝ] Vec} {ξ : ℂ → Vec}, ξ ∈ discSections Fin.elim0 F r →
      ∀ z ∉ upperHalf, ξ z = 0 := fun h z hz => h.1 z (by rwa [puncturedHalf_elim0])
  have hoff' : ∀ {f : ℂ → Vec}, f ∈ discTargets Fin.elim0 → ∀ z ∉ upperHalf, f z = 0 :=
    fun h z hz => h.1 z (by rwa [puncturedHalf_elim0])
  have hU : ((R.source.map (frameMul Φ) : Submodule ℝ (ℂ → Vec)) : Set (ℂ → Vec)) =
      discSections Fin.elim0 F r := by
    rw [Submodule.map_coe, R.coe_source]
    exact Subset.antisymm (image_subset_iff.2 fun ξ hξ => gauge_mem_discSections hΦ hfar hF hξ)
      fun ξ hξ => ⟨_, gauge_mem_discSections hΨ hfar.inverse hF' hξ,
        frameMul_frameMul_inverse hb (hoff hξ)⟩
  let C : SectionChange R.source R.target (discForms Fin.elim0) (R.source.map (frameMul Φ)) R.target
      (discForms Fin.elim0) :=
    { out := frameMul Φ
      back := frameMul fun z => (Φ z).inverse
      bijOn_out := by
        rw [R.coe_target]
        exact InvOn.bijOn ⟨fun f hf => frameMul_inverse_frameMul hb (hoff' hf),
          fun f hf => frameMul_frameMul_inverse hb (hoff' hf)⟩
          (fun f hf => gauge_mem_discTargets hΦ hfar hf)
          fun f hf => gauge_mem_discTargets hΨ hfar.inverse hf
      bijOn_back := by
        rw [hU, R.coe_source]
        exact InvOn.bijOn ⟨fun f hf => frameMul_frameMul_inverse hb (hoff hf),
          fun f hf => frameMul_inverse_frameMul hb (hoff hf)⟩
          (fun f hf => gauge_mem_discSections hΨ hfar.inverse hF' hf)
          fun f hf => gauge_mem_discSections hΦ hfar hF hf
      form_mem := fun q hq => gauge_mem_discForms _ hq
      exists_form := fun q hq => ⟨_, gauge_mem_discForms Φ hq, fun u hu => by
        rw [← SetLike.mem_coe, hU] at hu
        exact congrArg q (frameMul_frameMul_inverse hb (hoff hu)).symm⟩ }
  refine ⟨_, C, hU, rfl, rfl, fun B hB => ⟨(R.realises _ hB).isLinearMap,
    fun u hu => (R.realises _ hB).mapsTo ⟨u, hu⟩, fun u hu => ?_⟩⟩
  rw [← SetLike.mem_coe, hU] at hu
  have h := gauge_mem_discSections hΨ hfar.inverse hF' hu
  show _ = frameMul Φ (dbarOperator Fin.elim0 (gaugePotential Φ B) _)
  rw [dbarOperator_gaugePotential hΦ hb _ (puncturedHalf_elim0 ▸ h.2.1)]
  exact ((frameMul_frameMul_inverse hb fun z hz => if_neg (by rwa [puncturedHalf_elim0])).trans
    (congrArg (dbarOperator Fin.elim0 B) (frameMul_frameMul_inverse hb (hoff hu)))).symm

end KnotContact

end
