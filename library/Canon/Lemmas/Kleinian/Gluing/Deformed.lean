/-
Discreteness of a group conjugate to a discrete one.
-/
import Canon.Lemmas.Kleinian.Deformation.Representation
import Canon.Lemmas.Kleinian.Deformation.Reversing

/-!
# Conjugate groups of isometries

Let a homeomorphism of the sphere conjugate the action at infinity of a group of isometries of
hyperbolic space to that of the image of a homomorphism.  If the group is discrete, so is the
image.

## Main results

* `Kleinian.Gluing.discreteTopology_range_comap_moebius`: discreteness passes to conjugate groups.
-/

noncomputable section

open Filter Function Hyperbolic MeasureTheory Set Topology
open Kleinian.Deformation MeasurableRiemann
open scoped MatrixGroups ComplexConjugate OnePoint

namespace Kleinian.Gluing

variable {G : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)}

/-- **Discreteness passes to conjugate groups.** -/
theorem discreteTopology_range_comap_moebius (Φ : OnePoint ℂ ≃ₜ OnePoint ℂ)
    (ρ : G →* (UpperHalfSpace ≃ᵢ UpperHalfSpace))
    (hconj : ∀ (g : G) x, Φ (sphereMap (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) x) =
      sphereMap (ρ g) (Φ x))
    (horient : ∀ g : G, ρ g ∈ orientationPreserving →
      (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) ∈ orientationPreserving)
    (hdisc : DiscreteTopology (G.comap moebius)) : DiscreteTopology (ρ.range.comap moebius) := by
  rw [discreteTopology_iff_isOpen_singleton_one] at hdisc ⊢
  obtain ⟨U, hU, hUG⟩ := isOpen_induced_iff.1 hdisc
  have h1U : (1 : SL(2, ℂ)) ∈ U := by
    have : (1 : G.comap moebius) ∈ Subtype.val ⁻¹' U := hUG.symm ▸ mem_singleton 1
    exact this
  have hlift : ∀ M : ρ.range.comap moebius,
      ∃ A : SL(2, ℂ), ∃ hA : moebius A ∈ G, ρ ⟨_, hA⟩ = moebius (M : SL(2, ℂ)) := fun M => by
    obtain ⟨g, hg⟩ := M.2
    obtain ⟨A, hA⟩ := horient g (hg ▸ ⟨_, rfl⟩)
    exact ⟨A, hA ▸ g.2, (congrArg ρ (Subtype.ext hA)).trans hg⟩
  choose A hA hρ using hlift
  have hconv : Tendsto
      (fun M => (A M : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ)) (𝓝 1) (𝓝 1) := by
    have key : ∀ x, Tendsto (fun M => moebiusAtInfinity (A M) x) (𝓝 1) (𝓝 x) := fun x => by
      have h : Tendsto (fun M : ρ.range.comap moebius =>
          moebiusAtInfinity (M : SL(2, ℂ)) (Φ x)) (𝓝 1) (𝓝 (Φ x)) :=
        ((OnePoint.continuous_sl_smul_left (Φ x)).comp continuous_subtype_val).tendsto' 1 (Φ x)
          (moebiusAtInfinity_one _)
      have h' := (Φ.symm.continuous.tendsto _).comp h
      rw [Φ.symm_apply_apply] at h'
      refine h'.congr fun M => Φ.injective ?_
      have e := hconj ⟨_, hA M⟩ x
      rw [hρ, sphereMap_moebius, sphereMap_moebius] at e
      simp only [comp_apply, Homeomorph.apply_symm_apply]
      exact e.symm
    refine tendsto_one_of_three ?_ ?_ ?_ <;> simpa only [sphereMoebius_mk] using key _
  have hmem := (QuotientGroup.isOpenMap_coe (N := Subgroup.center SL(2, ℂ))).image_mem_nhds
    (hU.mem_nhds h1U)
  obtain ⟨O, hO, hOo, h1O⟩ := mem_nhds_iff.1 (hconv.eventually_mem hmem)
  obtain ⟨W, hW, hWeq⟩ := isOpen_induced_iff.1 hOo
  refine isOpen_induced_iff.2 ⟨W ∩ {M | (0 : ℝ) < (M 1 1).re}, hW.inter
    (isOpen_lt continuous_const (Complex.continuous_re.comp
      ((continuous_subtype_val.matrix_elem 1 1)))), ?_⟩
  refine Subset.antisymm (fun M hM => ?_) ?_
  · obtain ⟨u, huU, hu⟩ := hO (hWeq ▸ hM.1 : M ∈ O)
    have hmu : moebius u = moebius (A M) := by
      rcases eq_or_eq_neg_of_moebiusAtInfinity_eq (g := u) (h := A M) fun p => by
        rw [← sphereMoebius_mk, hu, sphereMoebius_mk] with rfl | rfl
      · rfl
      · rw [neg_eq_neg_one_mul, map_mul, moebius_neg_one, one_mul]
    have huG : u ∈ G.comap moebius := by
      rw [Subgroup.mem_comap, hmu]
      exact hA M
    have hu1 : (⟨u, huG⟩ : G.comap moebius) ∈ ({1} : Set _) := hUG ▸ huU
    have hu1' : u = 1 := congrArg Subtype.val (mem_singleton_iff.1 hu1)
    have hM1 : moebius (M : SL(2, ℂ)) = 1 := by
      rw [← hρ M, ← map_one ρ]
      exact congrArg ρ (Subtype.ext (hmu.symm.trans (by rw [hu1', map_one]; rfl)))
    rcases (moebius_eq_one_iff _).1 hM1 with h | h
    · exact Subtype.ext h
    · have hre : (0 : ℝ) < ((M : SL(2, ℂ)) 1 1).re := hM.2
      rw [h] at hre
      norm_num at hre
  · rintro _ rfl
    exact ⟨(hWeq.symm ▸ h1O : (1 : ρ.range.comap moebius) ∈ Subtype.val ⁻¹' W), by simp⟩

end Kleinian.Gluing
