/-
One-handles attached all at once.
-/
import Canon.Lemmas.Manifold.Orientation.DiffeomorphFamily
import Canon.Lemmas.FurtherNotions.KnotFloer.Knotification.Handles.Slide
import Canon.Lemmas.FurtherNotions.KnotFloer.Knotification.Handles.Step

/-!
# All handles at once

Handles that are attached one after another can be attached all at once: their feet are moved off
the earlier handles.

## Main results

* `FurtherNotions.KnotFloer.IsKnotification.exists_isOrientedNecks`: the handles of `κ(L)`, all at once.
-/

open Set Function Metric Filter
open scoped Manifold ContDiff Topology

namespace FurtherNotions.KnotFloer

universe u

/-- A link without handles. -/
private theorem isLinkNecks_refl {N : Type*} [TopologicalSpace N] [T2Space N] [ChartedSpace V3 N]
    {l : ℕ} (L : Knot.Link (𝓡 3) N l) :
    IsLinkNecks id (Empty.elim : Empty → ℝ × S2 → N) (Empty.elim : Empty → Bool → V3 → N) L L := by
  have hm : middles (Empty.elim : Empty → ℝ × S2 → N) = ∅ := iUnion_of_empty _
  refine
    { isLocalDiffeomorphAt_neck := fun j => j.elim
      eq_of_neck_eq := fun j => j.elim
      isLocalDiffeomorphAt_ball := fun j => j.elim
      eq_of_ball_eq := fun j => j.elim
      isLocalDiffeomorphAt := fun x _ => (Diffeomorph.refl (𝓡 3) N ∞).isLocalDiffeomorph x
      injOn := injective_id.injOn
      image := ?_
      apply_neck := fun j => j.elim
      ball_mem_link := fun j => j.elim
      runsAlong_ball := fun j => j.elim
      carrier_eq := ?_
      runsAlong := fun c s _ => ⟨c, id, by simp, Eventually.of_forall fun _ => rfl⟩ }
  · rw [hm, image_id, centres, range_eq_empty]
  · rw [hm, sdiff_empty, preimage_id, L.isClosed_carrier.closure_eq]

/-- **The handles of `κ(L)`, attached all at once.** -/
theorem IsKnotification.exists_isOrientedNecks {M N : Type u} [TopologicalSpace M] [T2Space M]
    [ChartedSpace V3 M] [IsManifold (𝓡 3) ∞ M] [TopologicalSpace N] [T2Space N] [ChartedSpace V3 N]
    [IsManifold (𝓡 3) ∞ N] {o : Manifold.Orientation (𝓡 3) M} {o' : Manifold.Orientation (𝓡 3) N}
    {l : ℕ} {L : Knot.Link (𝓡 3) M l} {K : Knot.Link (𝓡 3) N 1} (h : IsKnotification o' K o L) :
    ∃ (ι : Type) (_ : Fintype ι) (i : N → M) (G : ι → ℝ × S2 → N) (b : ι → Bool → V3 → M),
      Fintype.card ι + 1 = l ∧ IsOrientedNecks o L o' K i G b := by
  induction h with
  | knot => exact ⟨Empty, inferInstance, id, _, _, rfl, isLinkNecks_refl K, fun x _ =>
      Manifold.Orientation.Preserves.id o' x, fun j => j.elim⟩
  | @join l Y _ _ _ _ o L Y₁ _ _ _ _ o₁ L₁ h _ ih =>
    obtain ⟨i₁, G₁, b₁, h₁, -⟩ := joinsComponents_iff_exists_isOrientedNecks.1 h
    obtain ⟨ι, _, i₂, G₂, b₂, hcard, h₂⟩ := ih
    have : Nonempty N := ⟨K 0 0⟩
    obtain ⟨Φ, hΦ, hΦL, hΦF⟩ := h₁.exists_slide (F := centres b₂) (finite_range _)
    obtain ⟨r, -, G, h⟩ := h₁.exists_comp (h₂.map (Ψ := Φ 1)
      ⟨o₁.preserves_of_diffeomorph_family Φ hΦ.1 hΦ.2.1 1, hΦL 1, L₁.runsAlong_of_isotopy hΦ.1
        (fun x => by rw [hΦ.2.1]; rfl) (fun t x => (hΦL t x).2) 1⟩) fun j k => hΦF _ ⟨(j, k), rfl⟩
    exact ⟨Unit ⊕ ι, inferInstance, _, G, _, by simp; omega, h⟩

end FurtherNotions.KnotFloer
