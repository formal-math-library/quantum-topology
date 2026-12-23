/-
A section whose argument is constant along a bouquet of Legendrian loops.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.LegendrianPage.BouquetPhase
import Canon.Lemmas.FurtherProofs.ContactClass.LegendrianPage.GraphProjection
import Canon.Lemmas.FurtherProofs.ContactClass.LegendrianPage.Tilt

/-!
# A section that is real along a bouquet

## Main result

* `FurtherProofs.ContactClass.IsLegendrianBouquet.exists_section`: a transverse section with
  negative values on the loops.
-/

open scoped ContDiff ComplexConjugate Topology
open Set Filter ContactOpenBook

noncomputable section

namespace FurtherProofs.ContactClass

/-- **A section that is real along a bouquet.**  There is a function near the manifold whose
differential is positive on the contact planes where the function is small, whose argument the Reeb
field turns forward where it is not, and which is a negative real number at each point of the
loops.  At the centre of the disc it is real to first order on the disc. -/
theorem IsLegendrianBouquet.exists_section {N : ℕ} {A : Ambient N} {κ : Type*} [Finite κ]
    [Nonempty κ] {c : κ → ℝ → Space N} {w : Space N} {X : ℂ → Space N} {a : κ × Bool → ℂ}
    (h : IsLegendrianBouquet A c w X a) :
    ∃ (ε : ℝ) (S : Space N → ℂ), 0 < ε ∧ (∀ y ∈ A.carrier, ContDiffAt ℝ ∞ S y) ∧
      (∀ y ∈ A.carrier, ‖S y‖ < ε → 0 < A.pairing y (fderiv ℝ S y)) ∧
      (∀ y ∈ A.carrier, ε / 2 ≤ ‖S y‖ → 0 < (conj (S y) * fderiv ℝ S y (A.reeb y)).im) ∧
      (∀ i, ∀ u ∈ Icc (0 : ℝ) 1, S (c i u) = -(‖S (c i u)‖ : ℂ) ∧ ε ≤ ‖S (c i u)‖) ∧
      ((∀ᶠ z in 𝓝 0, X z ∈ A.carrier) → ∀ v, (fderiv ℝ S w (fderiv ℝ X 0 v)).im = 0) := by
  obtain ⟨C, δ, hB⟩ := A.exists_bounds
  obtain ⟨D, hD, h1, h2⟩ := h.exists_phase_le hB
  obtain ⟨V, pr, hV, hGV, hpr, hprA, h3, hX, h4⟩ := h.exists_projection
  have hG : ∀ {P : Space N → Prop}, (∀ i, ∀ u ∈ Icc (0 : ℝ) 1, P (c i u)) →
      ∀ y ∈ ⋃ i, c i '' Icc (0 : ℝ) 1, P y := fun hP y hy => by
    obtain ⟨i, u, hu, rfl⟩ := mem_iUnion.1 hy
    exact hP i u hu
  have hw : w ∈ ⋃ i, c i '' Icc (0 : ℝ) 1 :=
    mem_iUnion.2 ⟨Classical.arbitrary κ, 0, ⟨le_rfl, zero_le_one⟩, h.apply_zero _⟩
  obtain ⟨ε, S, h5, h6, h7, h8, h9, h10⟩ := exists_real_section A
    (isCompact_iUnion fun i => isCompact_Icc.image (h.contDiff i).continuous)
    (iUnion_subset fun i => image_subset_iff.2 fun u _ => h.mem_carrier i u) hw hD
    (hG fun i u hu => hG fun k v hv => h1 i k u hu v hv) (hG h2) hV (iUnion_subset hGV) hpr hprA
    (hG h3) (hG h4)
  refine ⟨ε, S, h5, h6, h7, h8, fun i u hu => h9 _ (mem_iUnion.2 ⟨i, u, hu, rfl⟩),
    fun hXA v => h10 w hw _ ?_⟩
  have h11 : DifferentiableAt ℝ pr (X 0) := by
    rw [h.disc_zero]
    exact (hpr.contDiffAt (hV.mem_nhds (iUnion_subset hGV hw))).differentiableAt (by simp)
  have h12 : pr ∘ X =ᶠ[𝓝 0] X := by
    filter_upwards [hXA, hX] with z hz hz' using hz' hz
  have h13 := fderiv_comp 0 h11 (h.contDiffAt.self_of_nhds.differentiableAt (by simp))
  rw [h12.fderiv_eq, h.disc_zero] at h13
  exact (congrArg (fun L : ℂ →L[ℝ] Space N => L v) h13).symm

end FurtherProofs.ContactClass
