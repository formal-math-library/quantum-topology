import Canon.Lemmas.LatticeConjectures.Skein.CellSpace.CentreBalls
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Realisation.System

/-!
# The covering of a cellulated space

A chart and slabs of the space of a cellulation that reach an open set containing the two-skeleton
and all points whose last two coordinates add up to at most `ρ < 1` are completed by balls, one
for each three-cell, to a covering of the space in which the balls avoid those points.

## Main results

* `LatticeConjectures.Skein.isOpen_thinPart_of_embeddings`: the thin part of topological charts is
  open.
* `LatticeConjectures.PlaquetteCurves.exists_covering`: the balls.
-/

noncomputable section

namespace LatticeConjectures

open Set Topology

namespace Skein

/-- The thin part of topological open embeddings is open. -/
theorem isOpen_thinPart_of_embeddings {X P : Type*} [TopologicalSpace X]
    {j : ℝ × ℝ × ℝ → X} {N Ω : Set (ℝ × ℝ × ℝ)} (hN : IsOpen N) (hΩ : IsOpen Ω) (hΩN : Ω ⊆ N)
    (hj : IsOpenEmbedding (N.domRestrict j)) {slab : P → ℝ × ℝ × ℝ → X}
    {W : Set (ℝ × ℝ × ℝ)} (hW : IsOpen W) (hWD : slabDom ⊆ W)
    (hslab : ∀ p, IsOpenEmbedding (W.domRestrict (slab p))) :
    IsOpen (thinPart j Ω slab) := by
  have himage : ∀ {f : ℝ × ℝ × ℝ → X} {A B : Set (ℝ × ℝ × ℝ)}, IsOpen A → IsOpen B → B ⊆ A →
      IsOpenEmbedding (A.domRestrict f) → IsOpen (f '' B) := by
    intro f A B hA hB hBA hf
    have h := hf.isOpenMap _ (hB.preimage continuous_subtype_val)
    rwa [domRestrict_eq, image_comp, image_preimage_eq_inter_range, Subtype.range_coe,
      inter_eq_self_of_subset_left hBA] at h
  exact (himage hN hΩ hΩN hj).union (isOpen_iUnion fun p => himage hW
    (isOpen_slabDom.inter (isOpen_lt (continuous_snd.comp continuous_snd).abs continuous_const))
    ((sep_subset _ _).trans hWD) (hslab p))

end Skein

namespace PlaquetteCurves

open SimplexGluing

universe u

variable {D : Type u} {V E F : Type*} [Fintype D] [DecidableEq D] [Finite V] [Fintype E]
  {Γ : CombinatorialMapB D V E F} {P : Type*} (L : PlaquetteCurves Γ P) (hL : L.IsCellulation)

omit [Finite V] [Fintype E] in
/-- There are finitely many three-cells. -/
theorem finite_threeCells : Finite (Quotient (changeSetoid L.change {i | i ≠ 3})) :=
  Quotient.finite _

include hL

/-- **The covering.** An open part of the space of a cellulation that contains the two-skeleton
and the points whose last two coordinates add up to at most `ρ < 1` and one ball for each
three-cell cover the space; the balls avoid those points. -/
theorem exists_covering {ρ : ℝ} (hρ : ρ < 1) {T : Set L.cellulatedSpace} (hT : IsOpen T)
    (htwo : ∀ y, coordinate (c := L.change) 3 y = 0 → y ∈ T)
    (hlow : ∀ y, coordinate (c := L.change) 2 y + coordinate (c := L.change) 3 y ≤ ρ → y ∈ T) :
    ∃ ball : Quotient (changeSetoid L.change {i | i ≠ 3}) → ℝ × ℝ × ℝ → L.cellulatedSpace,
      (∀ K, IsOpenEmbedding (ball K)) ∧
      (Pairwise fun K K' => Disjoint (range (ball K)) (range (ball K'))) ∧
      (∀ K, Disjoint (range (ball K))
        {y | coordinate (c := L.change) 2 y + coordinate (c := L.change) 3 y ≤ ρ}) ∧
      ∀ y, y ∈ T ∨ ∃ K, y ∈ ball K '' {q | Skein.spaceNorm q ≤ 1} := by
  have hZ : ∀ y ∈ Tᶜ, ∃ f t, 0 < (t : stdSimplex ℝ (Fin 4)).1 3 ∧ ρ < t.1 2 + t.1 3 ∧
      L.toCellulatedSpace f t = y := fun y hy => by
    obtain ⟨f, t, rfl⟩ := SimplexGluing.exists_mk_eq L.change y
    exact ⟨f, t, (t.2.1 3).lt_of_ne fun e => hy (htwo _ e.symm),
      not_le.1 fun h => hy (hlow _ h), rfl⟩
  obtain ⟨ball, hopen, hdisj, hrange, hcover⟩ :=
    L.exists_centreBalls hL hρ hT.isClosed_compl.isCompact hZ
  refine ⟨ball, hopen, hdisj, fun K => Set.disjoint_left.2 ?_, fun y => ?_⟩
  · rintro y hy hy'
    rw [hrange] at hy
    obtain ⟨f, t, -, -, hsum, rfl⟩ := hy
    exact not_le.2 hsum hy'
  · exact or_iff_not_imp_left.2 (hcover y)

end PlaquetteCurves

end LatticeConjectures
