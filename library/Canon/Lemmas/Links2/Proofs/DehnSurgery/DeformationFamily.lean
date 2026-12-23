/-
Families of deformations of a complete hyperbolic structure.
-/
import Canon.Bridge.Proofs.Hyperbolic.DeformedEnds
import Canon.Bridge.Proofs.Hyperbolic.Developing
import Canon.Published2.DehnSurgery.DeformationFamily

/-!
# Families of deformations parametrised by the lengths of the meridians

The proof of the theorem on hyperbolic Dehn surgery uses families of deformations that develop near
the cusps by an explicit model, `Canon.DeformedEnd.IsDeformationFamily`. The official families are
not normalised in this way.

## Main result

* `Published2.Links.DehnSurgery.exists_isDeformationFamily_iff`: the families of the proof are the
  official ones that develop near the cusps by the model.
-/

noncomputable section

open Hyperbolic DevelopingPair Set Topology
open scoped MatrixGroups

namespace Published2.Links.DehnSurgery

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X} {ι : Type*} {g : ι → SL(2, ℂ)}
  {h : ι → ℝ} {m l : ι → S.Γ} {τ : ι → ℂ} {H : ι → ℝ}
  {F : (ι → ℂ) → Canon.HyperbolicDevelopingPair (otherGroup S.Γ)} {k : (ι → ℂ) → ι → SL(2, ℂ)}
  {T : (ι → ℂ) → ι → ℂ}

/-- **Families of deformations**: a family `F` of hyperbolic structures is a family of deformations
in the sense of the proof, with some neighbourhood `U` of `0`, if and only if it is a family of
deformations in the official sense and develops near the cusps by the model that the proof
prescribes. Here `m i` and `l i` are generators of the groups of the cusps, which are normalised as
the translations by `1` and `τ i`, and the matrices `k u i` and the numbers `T u i` are the
parameters of the model. -/
theorem exists_isDeformationFamily_iff
    (hD : Canon.IsCuspData (otherGroup S.Γ) g h (fun i => otherGroupEquiv S.Γ (m i))
      (fun i => otherGroupEquiv S.Γ (l i)) τ) :
    (∃ U, Canon.DeformedEnd.IsDeformationFamily g τ H U F k T) ↔
      Published2.DehnSurgery.IsDeformationFamily m l (fun u => ofOther S (F u)) ∧ T 0 = τ ∧
      ∃ U, IsOpen U ∧ 0 ∈ U ∧ (∀ i a b, ContinuousOn (fun u => k u i a b) U) ∧
        ContinuousOn T U ∧ ∀ u ∈ U, ∀ i, (T u i).im ≠ 0 ∧
          ∀ p : Canon.UpperHalfSpace3, H i < p.height → (F u).developingMap (g i • p) =
            k u i • Canon.DeformedEnd.endModel (τ i) (T u i) (u i) p := by
  have hdev (u : ι → ℂ) (p : UpperHalfSpace) :
      UpperHalfSpace.toOther ((ofOther S (F u)).dev p) =
        (F u).developingMap (UpperHalfSpace.toOther p) := by
    rw [ofOther_dev, IsometryEquiv.apply_symm_apply]
  constructor
  · rintro ⟨U, hF⟩
    refine ⟨⟨congrArg _ (ofOther_eq_developingPair S hF.developingMap_zero), U,
      hF.isOpen.mem_nhds hF.zero_mem, continuousOn_ofOther S hF.continuousOn, fun u hu i =>
        ⟨_, _, isComplexLength_of_isDeformationFamily hD hF hu (hdev u) rfl rfl, ?_⟩⟩,
      hF.modulus_zero, U, hF.isOpen, hF.zero_mem, hF.continuousOn_conjugator,
      hF.continuousOn_modulus, fun u hu i => ⟨hF.modulus_im_ne_zero u hu i,
        hF.developingMap_eq u hu i⟩⟩
    simp [endLength_apply]
  · rintro ⟨⟨h0, V, hV, hc, -⟩, hT, U, hU, hU0, hk, hTc, hend⟩
    refine ⟨interior V ∩ U, isOpen_interior.inter hU, ⟨mem_interior_iff_mem_nhds.2 hV, hU0⟩, ?_, ?_,
      fun i a b => (hk i a b).mono inter_subset_right, hTc.mono inter_subset_right, hT,
      fun u hu i => (hend u hu.2 i).1, fun u hu i => (hend u hu.2 i).2⟩
    · funext p
      rw [← UpperHalfSpace.toOther.apply_symm_apply p, ← hdev]
      exact (congrArg _ (congrFun h0 _)).trans (UpperHalfSpace.toOther.apply_symm_apply p)
    · have h1 := continuous_induced_dom.comp (continuousOn_iff_continuous_domRestrict.1
        (hc.mono (inter_subset_left.trans interior_subset : interior V ∩ U ⊆ V)))
      have h2 := ContinuousMap.continuous_uncurry_of_continuous ⟨_, h1⟩
      have h3 : Continuous fun x : (interior V ∩ U) ×ˢ (univ : Set Canon.UpperHalfSpace3) =>
          ((⟨x.1.1, x.2.1⟩ : (interior V ∩ U : Set (ι → ℂ))), UpperHalfSpace.toOther.symm x.1.2) :=
        .prodMk (.subtype_mk (continuous_fst.comp continuous_subtype_val) _)
          (UpperHalfSpace.toOther.symm.continuous.comp
            (continuous_snd.comp continuous_subtype_val))
      refine continuousOn_iff_continuous_domRestrict.2
        ((UpperHalfSpace.toOther.continuous.comp (h2.comp h3)).congr fun x => ?_)
      exact (hdev _ _).trans (congrArg _ (UpperHalfSpace.toOther.apply_symm_apply _))

end Published2.Links.DehnSurgery

end
