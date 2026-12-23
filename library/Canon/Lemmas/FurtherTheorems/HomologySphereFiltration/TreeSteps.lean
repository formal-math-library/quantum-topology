/-
Surgery along tree claspers in 3-manifolds without boundary.
-/
import Canon.Lemmas.Clasper.FramedSurgeryResult
import Canon.Lemmas.Clasper.SurgeryHausdorff
import Canon.Lemmas.Clasper.YSurgery
import Canon.Lemmas.FurtherTheorems.FiniteTypeHomologySphere.CapSurgery
import Canon.Manifold3.YdEquivalence

/-!
# Chains of surgeries along tree claspers

A 3-manifold without boundary is compact if the result of a surgery is, so a chain of surgeries
between closed connected 3-manifolds passes through such manifolds only.

## Main results

* `FurtherTheorems.HomologySphereFiltration.compactSpace_of_isSurgeryResult`.
* `FurtherTheorems.HomologySphereFiltration.compactSpace_iff_of_ydEquivalent` and
  `FurtherTheorems.HomologySphereFiltration.connectedSpace_iff_of_ydEquivalent`.
-/

open Set Topology Manifold Manifold3 Metric Clasper
open scoped ContDiff

noncomputable section

namespace FurtherTheorems.HomologySphereFiltration

/-- **Surgery along a tree clasper**, in manifolds without boundary, is surgery on this clasper. -/
theorem isTreeSurgery_iff {d : ℕ} {M N : OrientedManifold.{0} (𝓡 3)} :
    YdEquivalent.IsTreeSurgery d M N ↔ ∃ G : GraphClasper M.orientation (∅ : Set M.carrier),
      G.IsTree ∧ G.IsAllowable ∧ G.numNodes = d ∧ G.IsSurgeryResult N.orientation := by
  simp only [YdEquivalent.IsTreeSurgery, GraphClasper.isSurgeryResult_iff_exists_isFramedSurgery]

/-- **A manifold with a compact surgery result is compact**: it consists of the solid tori and of
the part that goes to the complement of the new ones. -/
theorem compactSpace_of_isSurgeryResult {M N : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    {o : Manifold.Orientation (𝓡 3) M} {o' : Manifold.Orientation (𝓡 3) N}
    {G : GraphClasper o (∅ : Set M)} (h : G.IsSurgeryResult o') [CompactSpace N] :
    CompactSpace M := by
  have : IsManifold (𝓡 3) 1 M := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold (𝓡 3) 1 N := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨U, κ, f, ν, -, h, he⟩ := GraphClasper.isSurgeryResult_iff_exists_isFramedSurgery.1 h
  -- the points whose images avoid the new solid tori
  have hK : IsCompact (⋃ x, ν x '' (univ ×ˢ ball (0 : ℂ) 1))ᶜ :=
    (isOpen_iUnion fun x => h.isOpen_image_newTube x (isOpen_univ.prod isOpen_ball)
      Subset.rfl).isClosed_compl.isCompact
  have hsub : (⋃ x, ν x '' (univ ×ˢ ball (0 : ℂ) 1))ᶜ ⊆
      range ((GraphClasper.tubeCores κ)ᶜ.domRestrict f) := fun y hy => by
    rcases h.2.2.2.2.2.2.2.2.1.ge (mem_univ y) with ⟨p, hp, rfl⟩ | hy'
    · exact ⟨⟨p, hp⟩, rfl⟩
    · exact absurd hy' hy
  have hA := ((he.isInducing.isCompact_preimage_iff hsub).2 hK).image continuous_subtype_val
  refine ⟨(hA.union (FiniteTypeHomologySphere.isCompact_iUnion_tubes h.1)).of_isClosed_subset
    isClosed_univ fun p _ => ?_⟩
  by_contra hp
  have hpt : ∀ x, ∀ q ∈ univ ×ˢ closedBall (0 : ℂ) 1, κ x q ≠ p := fun x q hq e =>
    hp (.inr (mem_iUnion.2 ⟨x, q, hq, e⟩))
  have hpc : p ∈ (GraphClasper.tubeCores κ)ᶜ := fun hm => by
    obtain ⟨x, t, e⟩ := mem_iUnion.1 hm
    exact hpt x _ ⟨mem_univ _, mem_closedBall_self zero_le_one⟩ e
  refine hp (.inl ⟨⟨p, hpc⟩, fun hm => ?_, rfl⟩)
  obtain ⟨x, ⟨s, v⟩, ⟨-, hv⟩, e⟩ := mem_iUnion.1 hm
  replace e : ν x (s, v) = f p := e
  obtain ⟨hκ, -, hinj, -, -, -, -, hcore, -, hswap⟩ := h
  have hv0 : v ≠ 0 := by
    rintro rfl
    exact hcore x s ⟨p, hpc, e.symm⟩
  have hr : ‖v‖ ∈ Ioo (0 : ℝ) 1 := ⟨norm_pos_iff.2 hv0, by simpa using hv⟩
  have h1 := hswap x (Complex.arg v) (-s) ‖v‖ hr
  rw [neg_neg, Complex.norm_mul_exp_arg_mul_I, e] at h1
  have hn : ‖(‖v‖ : ℂ) * Complex.exp (((-s : ℝ) : ℂ) * Complex.I)‖ = ‖v‖ := by
    rw [norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one, norm_norm]
  have hle : ‖(‖v‖ : ℂ) * Complex.exp (((-s : ℝ) : ℂ) * Complex.I)‖ ≤ 1 := hn.trans_le hr.2.le
  exact hpt x _ ⟨mem_univ _, mem_closedBall_zero_iff.2 hle⟩ (hinj (hκ.notMem_tubeCores x _
    (norm_pos_iff.1 (hr.1.trans_eq hn.symm)) hle) hpc h1)

variable {d : ℕ} {M N : OrientedManifold.{0} (𝓡 3)}

/-- Compactness is kept along chains of surgeries. -/
theorem compactSpace_iff_of_ydEquivalent (h : YdEquivalent d M N) :
    CompactSpace M.carrier ↔ CompactSpace N.carrier := by
  induction h with
  | rel M N h =>
    rcases h with h | ⟨f, -⟩
    · obtain ⟨G, -, -, -, hS⟩ := isTreeSurgery_iff.1 h
      exact ⟨hS.t2Space_and_compactSpace.2, fun _ => compactSpace_of_isSurgeryResult hS⟩
    · exact ⟨fun _ => f.toHomeomorph.compactSpace, fun _ => f.symm.toHomeomorph.compactSpace⟩
  | refl M => exact Iff.rfl
  | symm M N _ ih => exact ih.symm
  | trans M N P _ _ ih ih' => exact ih.trans ih'

/-- Connectedness is kept along chains of surgeries. -/
theorem connectedSpace_iff_of_ydEquivalent (h : YdEquivalent d M N) :
    ConnectedSpace M.carrier ↔ ConnectedSpace N.carrier := by
  induction h with
  | rel M N h =>
    rcases h with h | ⟨f, -⟩
    · obtain ⟨G, -, -, -, hS⟩ := isTreeSurgery_iff.1 h
      exact hS.connectedSpace_iff
    · exact ⟨fun _ => f.toHomeomorph.surjective.connectedSpace f.toHomeomorph.continuous,
        fun _ => f.symm.toHomeomorph.surjective.connectedSpace f.symm.toHomeomorph.continuous⟩
  | refl M => exact Iff.rfl
  | symm M N _ ih => exact ih.symm
  | trans M N P _ _ ih ih' => exact ih.trans ih'

end FurtherTheorems.HomologySphereFiltration

end
