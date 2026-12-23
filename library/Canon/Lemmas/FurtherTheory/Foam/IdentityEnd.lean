/-
Foams of degree at most zero from an identity web to itself.
-/
import Canon.Lemmas.FoamCategories.BulletClosed.Scalars

/-!
# Closed foams of degree at most zero on arbitrary uprights

On uprights with any labels in `{1, …, n}` a foam from the identity web to itself is the foam of a
closed diagram of the categorified quantum group of `gl_m`, and such a diagram of degree at most
zero is a scalar.  This is the second half of Proposition `id_end` of Queffelec and Rose.

* `FurtherTheory.exists_closed_scalar_of_degree_le_zero`: the statement.
-/

universe u

open PresentedBicategory KacMoody

noncomputable section

namespace FurtherTheory

open FoamCat

variable {k : Type u} [CommRing k] [IsDomain k] {n : ℕ} {l : List ℕ} {ρ : FoamCell k}

/-- A foam of degree `d ≤ 0` between identity webs on uprights labelled in `{1, …, n}` is a
multiple of the identity in `nFoam`, and zero for `d < 0`. -/
theorem exists_closed_scalar_of_degree_le_zero (hl : ∀ a ∈ l, 0 < a ∧ a ≤ n) {d : ℤ} (hd : d ≤ 0)
    (hρ : ρ ∈ foamCells k n (some l) [] [])
    (hdeg : ρ ∈ PreCell.homogeneousPart k FoamGen.degree d) :
    ∃ c : k, FoamEq k n (some l) [] [] ρ (c • 1) ∧
      (d < 0 → FoamEq k n (some l) [] [] ρ 0) := by
  have hf : FitLabels n (2 * l.sum) l := ⟨hl, rfl⟩
  obtain ⟨γ, hγ, e⟩ := (translatableCell_of_mem hf (x := []) (y := []) rfl rfl hρ).trans
  have ho := hf.weightLabels_eq
  have e' : FoamEq k n (some l) [] [] ρ (diagramFoam n k (spreadWeight (2 * l.sum) l) γ) := by
    simpa [webLift, rungWord, ho] using e
  set lam := spreadWeight (2 * l.sum) l
  have hγ' : γ ∈ glCells k lam [] [] := by simpa [webLift] using hγ
  have hc := PresentedBicategory.proj_mem_cells (glDegree (2 * l.sum)) hγ' d
  obtain ⟨r, hr, hz⟩ := exists_eq_smul_one_of_mem_degree (QuantumGroup.glCartan (2 * l.sum))
    (c := glBubble k (2 * l.sum))
    (fun i j => (QuantumGroup.ReductiveDatum.gl (2 * l.sum)).coroot_root i j)
    (fun i => glQ_self k i) (glQ_isWeightedHomogeneous k) (glQ_eq_rename_swap k)
    (isUnit_coeff_glQ k) hd (Hom₂.mk _ _ hc)
    (Hom₂.mk_mem_degree hc (proj_diagramFoam (n := n) hγ' d).2)
  have e₁ := e'.proj d
  rw [PresentedBicategory.proj_of_mem hdeg, if_pos rfl, (proj_diagramFoam hγ' d).1] at e₁
  refine ⟨r, ?_, fun hlt => ?_⟩
  · have h₁ : r • (1 : GlCell k (2 * l.sum)) ∈ glCells k lam [] [] :=
      Submodule.smul_mem _ r (one_mem_cells _ _)
    have e₂ := foamEq_diagramFoam_of_mem_ideal (n := n) (γ' := r • 1)
      (Hom₂.mk_eq_mk_iff.1 (hr.trans (Hom₂.mk_smul r (one_mem_cells _ _)).symm))
    rw [map_smul, map_one, ho] at e₂
    exact e₁.trans e₂
  · have e₂ := foamEq_diagramFoam_of_mem_ideal (n := n) (γ' := 0)
      (by simpa using Hom₂.mk_eq_zero_iff.1 (hz hlt))
    rw [map_zero, ho] at e₂
    exact e₁.trans e₂

end FurtherTheory
