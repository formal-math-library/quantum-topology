/-
Data of instanton homology with a group of automorphisms.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.NormalDegrees
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.NormalSlice
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.LabelSigns

/-!
# Slices with a group of automorphisms

A group of automorphisms which keeps a regular perturbation over a closed three-orbifold also keeps
signs in normal form of all limits.  The orientations of the data of instanton homology may be
chosen to be given by these signs.

## Main results

* `FurtherProofs.Orbifold.SliceDatum.IsSymmetryGroup.exists_normalSigns`: **signs which a group of
  automorphisms keeps**.
* `FurtherProofs.Orbifold.SliceDatum.IsSymmetryGroup.exists_floerSlice`: **data of instanton
  homology with a group of automorphisms**.
-/

open scoped Manifold Quaternion
open Set Manifold
open FurtherProofs.InstantonKnot (hull)

noncomputable section

namespace FurtherProofs.Orbifold.SliceDatum

open OrbifoldSpace

section Signs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  [J.Boundaryless] {N : SliceDatum J}

/-- **Signs which a group of automorphisms keeps** exist for all limits, and coherent orientations
over the cylinder which are given by them. -/
theorem IsSymmetryGroup.exists_normalSigns {G : Subgroup (N.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])}
    (hG : N.IsSymmetryGroup G) (hr : N.term.IsRegular) (u : N.UnitForm) :
    ∃ D : N.NormalSigns, D.unitForm = u ∧ (∀ g ∈ G, D.IsKeptBy g) ∧
      ∃ (d : N.CriticalClass → ZMod 2) (o : N.Signs), (∀ B, D.degree (.inl B) = d ⟦B⟧) ∧
        N.cylinder.HasParity (N.family Unit) (fun x => d (x (.inl 0)) + d (x (.inr 0))) ∧
        N.IsCoherent d o ∧ ∀ x : ∀ j, {B // (Sum.elim (fun _ : Fin 1 => N)
          (fun _ : Fin 1 => N) j).term.IsCritical B}, ((N.cylinder.nearSigns o univ x).comap
            (continuous_subtype_val (p := fun y => N.bundle.cylinder.theory.IsField
              y.1.2))).IsGivenBy (fun _ => hull (N.lines 1 (N.term.limitTerm (x (.inl 0)).2.1)
                (N.term.limitTerm (x (.inr 0)).2.1)))
                  fun _ => D.signs (.inl (x (.inr 0))) (.inl (x (.inl 0))) := by
  obtain ⟨d, hd, e, h0, h1, h2⟩ := exists_normalDegree hr u
  obtain ⟨σ, hσ, hσG⟩ := hG.exists_isKeptBy hr u (by norm_num)
  obtain ⟨σ', o, h3, h4, h5, h6⟩ :=
    exists_isCoherent hσ hr h2 (fun C C' => (h0 C).trans (h0 C').symm) h1
  exact ⟨⟨u, e, h0, σ', h4⟩, rfl, hσG e h0 σ' h4 h3, d, o, h1, hd, h6, h5⟩

end Signs

/-- **Data of instanton homology with a group of automorphisms** exist over a slice with a regular
perturbation which the group keeps. -/
theorem IsSymmetryGroup.exists_floerSlice {N : SliceDatum (𝓡 3)} [ConnectedSpace N.Slice]
    {G : Subgroup (N.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])} (hG : N.IsSymmetryGroup G)
    (hJ : IsLocallyDouble (𝓡 3) N.Slice)
    (hs : IsSlight (𝓡 3) (regular : Set (Cover (𝓡 3) N.Slice))ᶜ)
    (hN : N.term.IsSmoothTerm) (hr : N.term.IsRegular)
    (hR : ∀ x : ∀ k, (Sum.elim (fun _ : Fin 1 => N) (fun _ : Fin 1 => N) k).CriticalClass,
      N.perturbation.problem.IsRegularTo {z | z.2 ∈ N.cylinder.withLimits x} 2)
    (hT : ∃ 𝓣 : Set (SliceTerm N.bundle), 𝓣.Countable ∧ (∀ S ∈ 𝓣, S.IsSmoothTerm) ∧
      SliceTerm.Detects 𝓣)
    (hc : ∀ s, ∃ S : SliceTerm N.bundle, S.IsSmoothTerm ∧ N.IsClock S s) {u : N.UnitForm}
    (hu : u.IsSmooth) : ∃ (M : FloerSlice) (S : M.Symmetry),
      (⟨M.datum, S.group, S.signs.unitForm⟩ : Σ N : SliceDatum (𝓡 3),
        Subgroup (N.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) × N.UnitForm) = ⟨N, G, u⟩ := by
  obtain ⟨D, hDu, hD, d, o, h1, hd, ho, h2⟩ := hG.exists_normalSigns hr u
  have h3 : ∃ σ, N.IsNormal D.unitForm o σ := ⟨D.signs, D.areNormalSigns.isNormal h2⟩
  rw [hDu] at h3
  obtain ⟨M, hM⟩ := exists_floerSlice_of_isNormal hJ hN hr hR hT hc hu hd h3 ho
  cases hM
  exact ⟨M, ⟨G, hG, hs, D, h1, h2, hD _⟩, by rw [hDu]⟩

end FurtherProofs.Orbifold.SliceDatum
