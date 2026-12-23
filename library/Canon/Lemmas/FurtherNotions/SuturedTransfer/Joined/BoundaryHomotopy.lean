/-
Homotopies of fields of a sutured manifold that stand still near the boundary.
-/
import Canon.Lemmas.Sutured.Spinc.RelBoundary

/-!
# Homotopies that stand still near the boundary

Homologous fields of a sutured manifold without toral sutures that agree outside a compact part of
the interior are joined, off a point, by a homotopy that stands still outside such a part.

## Main results

* `FurtherNotions.SuturedTransfer.exists_homotopy_eq_off_compact`: the homotopy.
-/

open scoped Manifold ContDiff Topology
open Set Manifold

noncomputable section

namespace FurtherNotions.SuturedTransfer

open Sutured

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {u v : ∀ q : M, TangentSpace (𝓡∂ 3) q}

/-- **Homologous fields that agree near the boundary** are joined, off a point, by a homotopy that
stands still outside a compact part of the interior. -/
theorem exists_homotopy_eq_off_compact (hT : γ.tori = ∅) (hu : γ.IsBoundaryCompatible u)
    (hv : γ.IsBoundaryCompatible v) (h : γ.AreHomologousFields u v) {K : Set M} (hK : IsCompact K)
    (hKi : K ⊆ (𝓡∂ 3).interior M) (huv : ∀ y ∉ K, u y = v y) {x : M}
    (hx : x ∈ (𝓡∂ 3).interior M) :
    ∃ F : ℝ → ∀ y : M, TangentSpace (𝓡∂ 3) y,
      ContinuousOn (fun p : ℝ × M => (⟨p.2, F p.1 p.2⟩ : TangentBundle (𝓡∂ 3) M))
        (Icc 0 1 ×ˢ (connectedComponent x \ {x})) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ connectedComponent x \ {x}, F t y ≠ 0) ∧
      (∀ y ∈ connectedComponent x \ {x}, F 0 y = u y ∧ F 1 y = v y) ∧
      ∃ L : Set M, IsCompact L ∧ L ⊆ (𝓡∂ 3).interior M ∧
        ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ connectedComponent x \ {x}, y ∉ L → F t y = u y := by
  classical
  have hbd : ∀ y ∈ (𝓡∂ 3).boundary M, y ∉ K := fun y hy hyK => by
    rw [← ModelWithCorners.compl_interior] at hy
    exact hy (hKi hyK)
  obtain ⟨F, hF, hF0, hF01, hFb⟩ := h.exists_homotopy_fixed_boundary hT hu hv
    (fun y hy => huv y (hbd y hy)) hx
  have : SecondCountableTopology (EuclideanHalfSpace 3) :=
    (inferInstance : SecondCountableTopology {x : EuclideanSpace ℝ (Fin 3) // 0 ≤ x 0})
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) M
  set D := connectedComponent x \ {x}
  let cl : ℝ → ℝ := fun σ => (projIcc (0 : ℝ) 1 zero_le_one σ : ℝ)
  have hcl : Continuous cl := continuous_subtype_val.comp continuous_projIcc
  have hclI : ∀ σ, cl σ ∈ Icc (0 : ℝ) 1 := fun σ => (projIcc (0 : ℝ) 1 zero_le_one σ).2
  have hcl' : ∀ σ ∈ Icc (0 : ℝ) 1, cl σ = σ := fun σ hσ => by simp [cl, projIcc_of_mem _ hσ]
  let S : ℝ → ∀ y : M, TangentSpace (𝓡∂ 3) y := fun σ y => (1 - σ) • u y + σ • v y
  have hS : ∀ σ, ∀ y ∉ K, S σ y = u y := fun σ y hy => by
    simp only [S, ← huv y hy]
    module
  let Q : ℝ → ℝ → ∀ y : D, TangentSpace (𝓡∂ 3) (y : M) := fun r σ y =>
    (1 - min 1 (2 * r)) • F (cl σ) y + min 1 (2 * r) • S σ y
  have hQ : Continuous fun z : ℝ × ℝ × D =>
      (⟨z.2.2, Q z.1 z.2.1 z.2.2⟩ : TangentBundle (𝓡∂ 3) M) :=
    continuous_tangent_smul_add_smul (p := fun z : ℝ × ℝ × D => (z.2.2 : M))
      (hF.comp_continuous (f := fun z : ℝ × ℝ × D => (cl z.2.1, (z.2.2 : M))) (by fun_prop)
        fun z => ⟨hclI _, z.2.2.2⟩)
      (continuous_tangent_smul_add_smul (p := fun z : ℝ × ℝ × D => (z.2.2 : M))
        (hu.1.comp (by fun_prop)) (hv.1.comp (by fun_prop)) (by fun_prop) (by fun_prop))
      (by fun_prop) (by fun_prop)
  obtain ⟨ρ, hρ, hρI, hρ1, hρ0⟩ := exists_cutoff_tangent_ne_zero (p := ((↑) : D → M))
    (A := ((↑) : D → M) ⁻¹' (𝓡∂ 3).boundary M)
    ((ModelWithCorners.isClosed_boundary (n := ∞) (by simp)).preimage continuous_subtype_val)
    (Q := Q) hQ (fun σ hσ y => by simpa [Q, hcl' σ hσ] using (hF0 σ hσ y y.2).1)
    fun r _ σ hσ y hy => by
      simp only [Q, hcl' σ hσ, hFb σ hσ y y.2 hy, hS σ y (hbd y hy)]
      rw [← add_smul, sub_add_cancel, one_smul]
      exact hu.2.1 y
  let G : ℝ → ∀ y : M, TangentSpace (𝓡∂ 3) y := fun t y =>
    if hy : y ∈ D then Q (ρ ⟨y, hy⟩) t ⟨y, hy⟩ else u y
  have hG : ∀ t y (hy : y ∈ D), G t y = Q (ρ ⟨y, hy⟩) t ⟨y, hy⟩ := fun t y hy => dif_pos hy
  obtain ⟨Z, hZ, hZρ⟩ := isClosed_induced_iff.1 (isClosed_le hρ (continuous_const (y := 1 / 2)))
  refine ⟨G, ?_, fun t ht y hy => by rw [hG t y hy]; exact hρ0 t ht ⟨y, hy⟩, fun y hy => ?_,
    (Z ∩ connectedComponent x ∪ {x}) ∪ K,
    ((hZ.inter isClosed_connectedComponent).isCompact.union isCompact_singleton).union hK, ?_,
    fun t ht y hy hyL => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    refine (hQ.comp (f := fun q : ↥(Icc (0 : ℝ) 1 ×ˢ D) =>
      (ρ ⟨(q.1).2, q.2.2⟩, (q.1).1, (⟨(q.1).2, q.2.2⟩ : D))) (by fun_prop)).congr fun q => ?_
    show _ = (⟨(q.1).2, G (q.1).1 (q.1).2⟩ : TangentBundle (𝓡∂ 3) M)
    rw [hG _ _ q.2.2]
    rfl
  · rw [hG 0 y hy, hG 1 y hy]
    simp only [Q, S, hcl' 0 ⟨le_rfl, zero_le_one⟩, hcl' 1 ⟨zero_le_one, le_rfl⟩, (hF01 y hy).1,
      (hF01 y hy).2]
    constructor <;> module
  · rintro y ((⟨hyZ, hyc⟩ | rfl) | hyK)
    · by_cases hyx : y = x
      · exact hyx ▸ hx
      have hyD : y ∈ D := ⟨hyc, hyx⟩
      rw [← ModelWithCorners.compl_boundary]
      intro hyb
      have h1 : ρ ⟨y, hyD⟩ ≤ 1 / 2 :=
        hZρ.subset (show (⟨y, hyD⟩ : D) ∈ ((↑) : D → M) ⁻¹' Z from hyZ)
      rw [hρ1 ⟨y, hyD⟩ hyb] at h1
      norm_num at h1
    · exact hx
    · exact hKi hyK
  · simp only [mem_union, mem_inter_iff, not_or, not_and] at hyL
    have h1 : 1 / 2 < ρ ⟨y, hy⟩ := not_le.1 fun hle =>
      hyL.1.1 (hZρ.symm.subset (show (⟨y, hy⟩ : D) ∈ {y | ρ y ≤ 1 / 2} from hle)) hy.1
    rw [hG t y hy]
    simp only [Q, hS t y hyL.2, min_eq_left (show (1 : ℝ) ≤ 2 * ρ ⟨y, hy⟩ by linarith), sub_self,
      zero_smul, zero_add, one_smul]

end FurtherNotions.SuturedTransfer

end
