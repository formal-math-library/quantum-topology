/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.AlcoveFiltration
import Canon.Lemmas.KTheory.Sections.HalfSpace
import Canon.Lemmas.Lie.CompactStrata.HalfCell

/-!
# The boundary from a facet to a face of the alcove

On a space that embeds in the alcove by invariant coordinates, an open face together with one of
its open facets is a closed half space, so it has no suspended groups and the boundary from the
facet to the face is bijective.

## Main results

* `LieStrata.IsFactorFrame.cell_sup_facet_eq_zero`: a face with a facet has no groups.
* `LieStrata.IsFactorFrame.bijective_cellBoundary`: the boundary is bijective.
-/

open Function Set Topology Module LieAlgebra QuantumGroup Verlinde.AlcoveComplex KTheory
  KTheory.CompactOperatorBundle
open scoped Matrix.Norms.L2Operator ZeroAtInfty

noncomputable section

namespace LieStrata

variable {J : Type*} [Fintype J] [DecidableEq J] {I : J → Type*} [∀ j, Fintype (I j)]
  [∀ j, DecidableEq (I j)] {C : ∀ j, CartanDatum (I j)} {L : Type*} [LieRing L]
  [LieAlgebra ℂ L] [IsKilling ℂ L] [FiniteDimensional ℂ L] {H : LieSubalgebra ℂ L}
  {n : Type*} [Fintype n] [DecidableEq n] {S : Submonoid (Matrix n n ℂ)}
  {φ : L →ₗ[ℂ] Matrix n n ℂ} {B : LieAlgebra.Basis (Σ j, I j) H}
  {θ : L →ₛₗ[starRingEnd ℂ] L}

namespace IsFactorFrame

variable (h : IsFactorFrame S φ C B θ)

include h

/-- **An open face with an open facet is a closed half space.** -/
theorem exists_homeomorph_cellSet_union_facet {c : Finset (Σ j, Option (I j))}
    {i : Σ j, Option (I j)} (hi : i ∉ c) (hr : IsCell (insert i c)) :
    ∃ (m : ℕ) (e : ↥(h.cellSet c ∪ h.cellSet (insert i c)) → Option (Fin m) → ℝ),
      IsClosedEmbedding e ∧ range e = {v | 0 ≤ v none} := by
  obtain ⟨x₀, hx₀c, hx₀⟩ := h.exists_cellSet_eq_openFace (isFaceSystem_product.antitone hr)
  obtain ⟨y, hyr, hy⟩ := h.exists_cellSet_eq_openFace hr
  have hsub : y ∈ h.toIsCompactFrame.closedFace x₀ := by
    rw [h.closedFace_eq hx₀c.1]
    exact ⟨hyr.1, by rw [hx₀c.2, hyr.2]; exact Finset.subset_insert i c⟩
  have hdim : h.toIsCompactFrame.faceDim y + 1 = h.toIsCompactFrame.faceDim x₀ := by
    have h₁ := h.faceDim_add_card hx₀c.1
    have h₂ := h.faceDim_add_card hyr.1
    rw [hx₀c.2] at h₁
    rw [hyr.2, Finset.card_insert_of_notMem hi] at h₂
    omega
  obtain ⟨e, -⟩ :=
    h.toIsCompactFrame.exists_homeomorph_openFace_union_facet hx₀c.1 hsub hdim
  let V := h.toIsCompactFrame.faceDir y
  let b : V ≃L[ℝ] (Fin (finrank ℝ V) → ℝ) := (Module.finBasis ℝ V).equivFun.toContinuousLinearEquiv
  let o : ℝ × (Fin (finrank ℝ V) → ℝ) ≃ₜ (Option (Fin (finrank ℝ V)) → ℝ) :=
    { toFun := fun p k => k.elim p.1 p.2
      invFun := fun v => (v none, fun k => v (some k))
      left_inv := fun _ => rfl
      right_inv := fun v => funext fun k => by cases k <;> rfl
      continuous_toFun := continuous_pi fun k => by
        cases k
        · exact continuous_fst
        · exact (continuous_apply _).comp continuous_snd
      continuous_invFun := (continuous_apply none).prodMk
        (continuous_pi fun k => continuous_apply (some k)) }
  let e' : ↥(h.cellSet c ∪ h.cellSet (insert i c)) ≃ₜ V × Ici (0 : ℝ) :=
    (Homeomorph.setCongr (by rw [hx₀, hy])).trans e
  let q : V × Ici (0 : ℝ) → ℝ × (Fin (finrank ℝ V) → ℝ) := fun p => ((p.2 : ℝ), b p.1)
  have hq : IsClosedEmbedding q := by
    have h₁ : IsClosedEmbedding (Prod.map ((↑) : Ici (0 : ℝ) → ℝ) b) :=
      (isClosed_Ici.isClosedEmbedding_subtypeVal).prodMap b.toHomeomorph.isClosedEmbedding
    exact h₁.comp (Homeomorph.prodComm V (Ici (0 : ℝ))).isClosedEmbedding
  refine ⟨_, o ∘ q ∘ e', o.isClosedEmbedding.comp (hq.comp e'.isClosedEmbedding),
    Set.ext fun v => ⟨?_, fun hv => ?_⟩⟩
  · rintro ⟨z, rfl⟩
    exact (e' z).2.2
  · refine ⟨e'.symm (b.symm fun k => v (some k), ⟨v none, hv⟩), ?_⟩
    show o (q (e' (e'.symm _))) = v
    rw [e'.apply_symm_apply]
    show o (v none, b (b.symm fun k => v (some k))) = v
    rw [b.apply_symm_apply]
    exact o.apply_symm_apply v

variable {K X Hs P : Type*} [Group K] [TopologicalSpace K] [TopologicalSpace X] [MulAction K X]
  [ContinuousSMul K X] [IsTopologicalGroup K] [CompactSpace K]
  [NormedAddCommGroup Hs] [InnerProductSpace ℂ Hs] [CompleteSpace Hs] [Nontrivial Hs]
  [TopologicalSpace P] [MulAction K P] {f : X → (Σ j, I j) → ℝ}
  (hinv : ∀ (g : K) x, f (g • x) = f x) (hf : IsEmbedding f)
  (hrange : h.toIsCompactFrame.alcoveSystem.alcove ⊆ range f)

omit [TopologicalSpace K] [ContinuousSMul K X] [IsTopologicalGroup K] [CompactSpace K] in
include hf in
/-- A face with a facet is cut into the face and the facet. -/
theorem isCut_cell_facet {c : Finset (Σ j, Option (I j))} {i : Σ j, Option (I j)} (hi : i ∉ c)
    (hr : IsCell (insert i c)) :
    IsCut (invariantPart f hinv (h.cellSet c))
      (invariantPart f hinv (h.cellSet c) ⊔ invariantPart f hinv (h.cellSet (insert i c)))
      (invariantPart f hinv (h.cellSet (insert i c))) := by
  obtain ⟨y, hy, -⟩ := h.exists_cellSet_eq_openFace hr
  have hcl := h.closedFace_eq hy.1
  refine isCut_of_isOpen (W := (f ⁻¹' h.toIsCompactFrame.closedFace y)ᶜ)
    ((h.toIsCompactFrame.isCompact_closedFace y).isClosed.preimage hf.continuous).isOpen_compl
    ?_ ?_
  · refine Subset.antisymm (fun x hx => ⟨Or.inl hx, fun hxy => ?_⟩)
      fun x hx => hx.1.resolve_right fun hxr => hx.2 ?_
    · rw [mem_preimage, hcl, hy.2] at hxy
      exact hi (hx.2 ▸ hxy.2 (Finset.mem_insert_self i c))
    · rw [mem_preimage, hcl, hy.2]
      exact ⟨hxr.1, hxr.2.ge⟩
  · refine Subset.antisymm (fun x hx => ⟨Or.inr hx, fun hn => hn ?_⟩)
      fun x hx => hx.1.resolve_left fun hxc => hx.2 fun hxy => ?_
    · rw [mem_preimage, hcl, hy.2]
      exact ⟨hx.1, hx.2.ge⟩
    · rw [mem_preimage, hcl, hy.2] at hxy
      exact hi (hxc.2 ▸ hxy.2 (Finset.mem_insert_self i c))

omit [TopologicalSpace K] [ContinuousSMul K X] [IsTopologicalGroup K] [CompactSpace K] in
include hf hrange in
/-- The coordinates of a face with a facet as a closed half space. -/
theorem exists_halfSpaceCoord {c : Finset (Σ j, Option (I j))} {i : Σ j, Option (I j)}
    (hi : i ∉ c) (hr : IsCell (insert i c)) :
    ∃ (m : ℕ) (e : ↥(invariantPart f hinv (h.cellSet c) ⊔
        invariantPart f hinv (h.cellSet (insert i c))) → Option (Fin m) → ℝ),
      IsClosedEmbedding e ∧ range e = {v | 0 ≤ v none} ∧ ∀ (g : K) x, e (g • x) = e x := by
  obtain ⟨m, e, he, hre⟩ := h.exists_homeomorph_cellSet_union_facet hi hr
  let U := invariantPart f hinv (h.cellSet c) ⊔ invariantPart f hinv (h.cellSet (insert i c))
  let r : U → ↥(h.cellSet c ∪ h.cellSet (insert i c)) := fun x => ⟨f x.1, x.2⟩
  have hr_emb : IsEmbedding r := (hf.comp IsEmbedding.subtypeVal).codRestrict _ fun x => x.2
  have hsurj : Surjective r := fun z => by
    obtain ⟨x, hx⟩ := hrange (z.2.elim (fun hz => hz.1) fun hz => hz.1)
    exact ⟨⟨x, show f x ∈ h.cellSet c ∪ h.cellSet (insert i c) by rw [hx]; exact z.2⟩,
      Subtype.ext hx⟩
  have hr_closed : IsClosedEmbedding r := ⟨hr_emb, by rw [hsurj.range_eq]; exact isClosed_univ⟩
  exact ⟨m, e ∘ r, he.comp hr_closed, by rw [hsurj.range_comp, hre],
    fun g x => congrArg e (Subtype.ext (hinv g x.1))⟩

omit [TopologicalSpace K] [ContinuousSMul K X] [IsTopologicalGroup K] [CompactSpace K] in
include hf hrange in
/-- A face with a facet is locally compact. -/
theorem locallyCompactSpace_cell_facet {c : Finset (Σ j, Option (I j))} {i : Σ j, Option (I j)}
    (hi : i ∉ c) (hr : IsCell (insert i c)) :
    LocallyCompactSpace ↥(invariantPart f hinv (h.cellSet c) ⊔
      invariantPart f hinv (h.cellSet (insert i c))) :=
  let ⟨_, _, he, _, _⟩ := h.exists_halfSpaceCoord hinv hf hrange hi hr
  he.locallyCompactSpace

variable [T2Space X] [T2Space K] (τ : CompactOperatorBundle K X Hs P)

include hf hrange

/-- **A face with a facet has no groups.** -/
theorem cell_sup_facet_eq_zero {c : Finset (Σ j, Option (I j))} {i : Σ j, Option (I j)}
    (hi : i ∉ c) (hr : IsCell (insert i c)) {j : ℕ}
    (x : τ.PartK (invariantPart f hinv (h.cellSet c) ⊔
      invariantPart f hinv (h.cellSet (insert i c))) j) : x = 0 := by
  obtain ⟨m, e, he, hre, heg⟩ := h.exists_halfSpaceCoord hinv hf hrange hi hr
  exact suspended_eq_zero_of_halfSpace (τ.restrict _) heg he.isEmbedding hre x

/-- **The boundary from a facet to a face is bijective.** -/
theorem bijective_cellBoundary {c : Finset (Σ j, Option (I j))} {i : Σ j, Option (I j)}
    (hi : i ∉ c) (hr : IsCell (insert i c)) (j : ℕ) :
    Bijective (τ.cellBoundary (fun c => invariantPart f hinv (h.cellSet c)) j (insert i c) c) := by
  have := h.locallyCompactSpace_cell_facet hinv hf hrange hi hr
  have hcut := h.isCut_cell_facet hinv hf hi hr
  have hbij := hcut.bijective_boundary_of_eq_zero (τ := τ)
    (fun _ => h.cell_sup_facet_eq_zero hinv hf hrange τ hi hr) j
  rw [show τ.cellBoundary (fun c => invariantPart f hinv (h.cellSet c)) j (insert i c) c =
    hcut.boundary (τ := τ) j from dif_pos ⟨hcut, this⟩]
  exact hbij

end IsFactorFrame

end LieStrata
