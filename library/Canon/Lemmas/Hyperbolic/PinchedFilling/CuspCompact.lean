/-
The complement of the cusps of a complete hyperbolic structure is compact.
-/
import Canon.Lemmas.Hyperbolic.PinchedFilling.Setup
import Canon.Lemmas.Hyperbolic.CuspModel

/-!
# Compactness of the complement of the cusps

Let `S` be a complete hyperbolic structure on a space `X` with finitely many cusp
charts `C i`, the chart `C i` parametrising the projection of the closed horoball with
coordinate `g i`, level by level.

* `Hyperbolic.CompleteStructure.isOpen_image_setOf_lt`: the part of a cusp above a height
  `c ≥ 1` is open in `X`.
* `Hyperbolic.CompleteStructure.isCompact_setOf_forall_notMem_image`: if the translates of a
  compact set and of the open horoballs cover `H³`, the set of the points of `X` outside the
  parts of height greater than `c ≥ 1` of the cusps is compact.

For `c < 1` the set `{q | c < q.2.2}` is the whole cusp, whose image is closed and in general
not open, so the bound `1 ≤ c` is needed in both statements.
-/

open Metric Set Topology

noncomputable section

namespace Hyperbolic

namespace CompleteStructure

variable {X : Type*} [TopologicalSpace X]

/-- The part of a cusp above a height `c ≥ 1` is open: it is the projection of an open
horoball. -/
theorem isOpen_image_setOf_lt (S : CompleteStructure X) (C : S.CuspChart)
    (g : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (hC : ∀ I : Set ℝ, C.E '' {x | (x.2.2 : ℝ) ∈ I} =
      S.proj '' ((fun P : UpperHalfSpace => g • P) '' {P | 1 ≤ P.t ∧ P.t ∈ I}))
    {c : ℝ} (hc : 1 ≤ c) : IsOpen (C.E '' {q | c < (q.2.2 : ℝ)}) := by
  have h := hC (Ioi c)
  simp only [mem_Ioi] at h
  rw [h]
  refine S.proj_isOpenMap _ (isOpenMap_smul g _ ?_)
  have : {P : UpperHalfSpace | 1 ≤ P.t ∧ c < P.t} = {P | c < P.t} :=
    Set.ext fun P => ⟨fun h => h.2, fun h => ⟨hc.trans h.le, h⟩⟩
  rw [this]
  exact isOpen_lt continuous_const (continuous_snd.comp UpperHalfSpace.continuous_coords)

/-- The complement of the cusps is compact: if the translates of a compact set and of the
open horoballs of the cusps cover `H³`, the points of `X` outside the parts of height greater
than `c ≥ 1` of the cusps form a compact set. -/
theorem isCompact_setOf_forall_notMem_image (S : CompleteStructure X)
    {ι : Type*} [Finite ι]
    (C : ι → S.CuspChart) (g : ι → Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (hC : ∀ (i : ι) (I : Set ℝ), (C i).E '' {x | (x.2.2 : ℝ) ∈ I} =
      S.proj '' ((fun P : UpperHalfSpace => g i • P) '' {P | 1 ≤ P.t ∧ P.t ∈ I}))
    {K : Set UpperHalfSpace} (hK : IsCompact K)
    (hcover : ∀ P, ∃ γ ∈ S.Γ, γ P ∈ K ∪ ⋃ i, horoball (g i)) {c : ℝ} (hc : 1 ≤ c) :
    IsCompact {x : X | ∀ i, x ∉ (C i).E '' {q | c < (q.2.2 : ℝ)}} := by
  have hclosed : IsClosed {x : X | ∀ i, x ∉ (C i).E '' {q | c < (q.2.2 : ℝ)}} := by
    have : {x : X | ∀ i, x ∉ (C i).E '' {q | c < (q.2.2 : ℝ)}} =
        ⋂ i, ((C i).E '' {q | c < (q.2.2 : ℝ)})ᶜ := by
      ext x
      simp
    rw [this]
    exact isClosed_iInter fun i => (S.isOpen_image_setOf_lt (C i) (g i) (hC i) hc).isClosed_compl
  have hcpt : IsCompact (S.proj '' K ∪ ⋃ i, (C i).E '' {q | (q.2.2 : ℝ) ≤ c}) := by
    refine (hK.image S.proj_continuous).union (isCompact_iUnion fun i => ?_)
    refine IsCompact.image ?_ (C i).isClosedEmbedding.continuous
    have : {q : Circle × Circle × Ici (1 : ℝ) | (q.2.2 : ℝ) ≤ c} =
        univ ×ˢ univ ×ˢ (Subtype.val ⁻¹' Icc 1 c) := by
      ext q
      simp only [mem_prod, mem_univ, true_and, mem_preimage, mem_Icc]
      exact ⟨fun h => ⟨q.2.2.2, h⟩, fun h => h.2⟩
    rw [this]
    exact isCompact_univ.prod (isCompact_univ.prod
      ((isClosed_Ici.isClosedEmbedding_subtypeVal).isCompact_preimage isCompact_Icc))
  refine hcpt.of_isClosed_subset hclosed fun x hx => ?_
  obtain ⟨P, rfl⟩ := S.proj_surj x
  obtain ⟨γ, hγ, hP⟩ := hcover P
  rw [← S.proj_apply_of_mem hγ P]
  rcases hP with hP | hP
  · exact Or.inl ⟨_, hP, rfl⟩
  · obtain ⟨i, Q, hQ, hQP⟩ := mem_iUnion.1 hP
    have hmem : S.proj (γ P) ∈ (C i).E '' {x | (x.2.2 : ℝ) ∈ ({Q.t} : Set ℝ)} := by
      rw [hC i]
      exact ⟨_, ⟨Q, ⟨le_of_lt hQ, rfl⟩, hQP⟩, rfl⟩
    obtain ⟨q, hq, hqe⟩ := hmem
    refine Or.inr (mem_iUnion.2 ⟨i, q, ?_, hqe⟩)
    by_contra hlt
    have hlt' : c < (q.2.2 : ℝ) := lt_of_not_ge hlt
    exact hx i ⟨q, hlt', hqe.trans (S.proj_apply_of_mem hγ P)⟩

end CompleteStructure

end Hyperbolic
