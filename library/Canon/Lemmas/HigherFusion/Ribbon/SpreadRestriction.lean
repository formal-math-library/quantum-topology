/-
Restriction of spread tubes along operators on the parameters.
-/
import Canon.Lemmas.HigherFusion.Ribbon.ParameterRestriction
import Canon.Lemmas.HigherFusion.Ribbon.SpreadTube

/-!
# Restricting spread tubes

A spread tube in a restricted cell restricts further along operators on the parameters, by
preimages.

## Main definitions

* `HigherFusion.overParam α`: the map of space over the simplices of parameters.

## Main results

* `HigherFusion.IsSpreadTube.restrict`
-/

open scoped ContDiff
open Set HigherBord

noncomputable section

namespace HigherFusion

/-- The map of space times the extended simplices induced by a map of vertices. -/
def overParam {p q : ℕ} (α : Fin (q + 1) → Fin (p + 1)) (x : SpacePoint q) : SpacePoint p :=
  (x.1, ExtSimplex.map α x.2)

variable {J : Cell} {p q r : ℕ}

/-- The map over the simplices is continuous. -/
theorem continuous_overParam (α : Fin (q + 1) → Fin (p + 1)) :
    Continuous (overParam (p := p) α) :=
  continuous_fst.prodMk ((ExtSimplex.continuous_map α).comp' continuous_snd)

/-- The maps over the simplices compose. -/
theorem overParam_comp (α : Fin (q + 1) → Fin (p + 1)) (β : Fin (r + 1) → Fin (q + 1))
    (x : SpacePoint r) : overParam (α ∘ β) x = overParam α (overParam β x) :=
  Prod.ext rfl (ExtSimplex.map_comp β α x.2)

/-- The identity of vertices gives the identity. -/
theorem overParam_id (x : SpacePoint p) : overParam (id : Fin (p + 1) → Fin (p + 1)) x = x :=
  Prod.ext rfl (ExtSimplex.map_id x.2)

/-- A map that is smooth on a set stays smooth on the preimage over the simplices. -/
theorem contDiffOn_comp_overParam {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (α : Fin (q + 1) → Fin (p + 1)) {U : Set (SpacePoint p)} {f : SpacePoint p → F}
    (hf : ContDiffOn ℝ ∞ (fun v => f (spaceRetract v)) (spaceRetract ⁻¹' U)) :
    ContDiffOn ℝ ∞ (fun v => f (overParam α (spaceRetract v)))
      (spaceRetract ⁻¹' (overParam α ⁻¹' U)) := by
  have hΦ : ContDiff ℝ ∞ fun v : (Fin 3 → ℝ) × (Fin (q + 1) → ℝ) =>
      (v.1, ExtSimplex.pushforward α (retractToSimplex v.2).1) :=
    contDiff_fst.prodMk ((ExtSimplex.pushforward α).contDiff.comp
      ((contDiff_retractToSimplex _).comp contDiff_snd))
  have heq : ∀ v : (Fin 3 → ℝ) × (Fin (q + 1) → ℝ),
      spaceRetract (v.1, ExtSimplex.pushforward α (retractToSimplex v.2).1) =
        overParam α (spaceRetract v) := fun v =>
    Prod.ext rfl (retractToSimplex_val (ExtSimplex.map α (retractToSimplex v.2)))
  refine (hf.comp hΦ.contDiffOn fun v hv => ?_).congr fun v _ => ?_
  · rw [mem_preimage, heq]
    exact hv
  · rw [Function.comp_apply, heq]

/-- The box of a further restricted cell is the preimage. -/
theorem mem_box_restrictParam_comp (θ : Fin (p + 1) →o Fin (J.dim + 1))
    (α : Fin (q + 1) →o Fin (p + 1)) (x : SpacePoint q) :
    x ∈ boxFamily (J.restrictParam (θ.comp α)).I ↔
      overParam α x ∈ boxFamily (J.restrictParam θ).I := by
  change (∀ i, (J.I i).a 0 (ExtSimplex.map (θ ∘ α) x.2) < x.1 i ∧
      x.1 i < (J.I i).b (Fin.last _) (ExtSimplex.map (θ ∘ α) x.2)) ↔
    ∀ i, (J.I i).a 0 (ExtSimplex.map θ (ExtSimplex.map α x.2)) < x.1 i ∧
      x.1 i < (J.I i).b (Fin.last _) (ExtSimplex.map θ (ExtSimplex.map α x.2))
  rw [ExtSimplex.map_comp]

/-- The slabs of a further restricted cell are the preimages. -/
theorem inSlab_restrictParam_comp (θ : Fin (p + 1) →o Fin (J.dim + 1))
    (α : Fin (q + 1) →o Fin (p + 1)) (i : Fin 3) (x : SpacePoint q) :
    (J.restrictParam (θ.comp α)).InSlab i x ↔
      (J.restrictParam θ).InSlab i (overParam α x) := by
  change (∃ j, (J.I i).a j (ExtSimplex.map (θ ∘ α) x.2) ≤ x.1 i ∧
      x.1 i ≤ (J.I i).b j (ExtSimplex.map (θ ∘ α) x.2)) ↔
    ∃ j, (J.I i).a j (ExtSimplex.map θ (ExtSimplex.map α x.2)) ≤ x.1 i ∧
      x.1 i ≤ (J.I i).b j (ExtSimplex.map θ (ExtSimplex.map α x.2))
  rw [ExtSimplex.map_comp]

/-- The strand region of a further restricted cell is the preimage. -/
theorem mem_tubeSpace_restrictParam_comp (θ : Fin (p + 1) →o Fin (J.dim + 1))
    (α : Fin (q + 1) →o Fin (p + 1)) (x : SpacePoint q) :
    x ∈ (J.restrictParam (θ.comp α)).tubeSpace ↔
      overParam α x ∈ (J.restrictParam θ).tubeSpace := by
  exact and_congr (mem_box_restrictParam_comp θ α x)
    (and_congr (not_congr (inSlab_restrictParam_comp θ α 0 x))
      (not_congr (inSlab_restrictParam_comp θ α 1 x)))

/-- **A spread tube restricts along operators on the parameters.** -/
theorem IsSpreadTube.restrict {θ : Fin (p + 1) →o Fin (J.dim + 1)} {W : Set (SpacePoint p)}
    {φ : SpacePoint p → Fin 2 → ℝ} {δ : SpacePoint p → ℝ}
    (h : IsSpreadTube (J.restrictParam θ) W φ δ) (α : Fin (q + 1) →o Fin (p + 1)) :
    IsSpreadTube (J.restrictParam (θ.comp α)) (overParam α ⁻¹' W)
      (fun x => φ (overParam α x)) fun x => δ (overParam α x) where
  isOpen := h.isOpen.preimage (continuous_overParam α)
  subset _ hx := (mem_tubeSpace_restrictParam_comp θ α _).2 (h.subset hx)
  eq_zero _ hx := h.eq_zero _ hx
  smooth := contDiffOn_comp_overParam (α : Fin (q + 1) → Fin (p + 1)) h.smooth
  smooth_log := (contDiffOn_comp_overParam (α : Fin (q + 1) → Fin (p + 1)) h.smooth_log).mono
    fun _ hv => (mem_box_restrictParam_comp θ α _).1 hv
  submersion x hx w := (h.submersion (overParam α x) hx w).imp fun _ hv =>
    ⟨hv.1, fun hs => hv.2 ((inSlab_restrictParam_comp θ α 2 x).1 hs)⟩
  closed x hx hcl := h.closed (overParam α x) ((mem_box_restrictParam_comp θ α x).1 hx)
    (Continuous.closure_preimage_subset (continuous_overParam (α : Fin (q + 1) → Fin (p + 1)))
      _ hcl)
  onto x hx hle := h.onto (overParam α x) hx hle
  onto_horizontal x hx hle hs :=
    h.onto_horizontal (overParam α x) hx hle ((inSlab_restrictParam_comp θ α 2 x).1 hs)

end HigherFusion
