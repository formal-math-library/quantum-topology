/-
The face where all the legs run together.
-/
import Canon.Lemmas.Jacobi.Invariance.BlockTerm

/-!
# All the legs collide

When all the legs run together, the weight of the cyclic order is one on the screens that increase
from one of the legs on around the circle.  In the gauge of the span of the offsets these sectors
can be read from the leg that comes first, and then the gauge is the logarithm of the offset of
the last one.

## Main results

* `Jacobi.Invariance.Face.setIntegral_window_eq_sum_legSector`
* `Jacobi.Invariance.faceValue_eq_sum_blockTerm`

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter MeasureTheory
open scoped ContDiff Topology Classical

noncomputable section

namespace Jacobi.Invariance

namespace Face

open Convergence (Config)

variable {t m : ℕ} {Γ : CurveFamily} {u₀ : ℝ} {F F' : Face t (m + 2)} {j g : Fin (m + 2)}

/-- From the leg that comes first the gauge is the logarithm of the offset of the last one. -/
theorem spanGauge_eq_log (hall : ∀ l, Sum.inr l ∈ F.A) (ha : F.a = Sum.inr g)
    {c : Config t (m + 2)} (hc : c ∈ F.legSector g) :
    F.spanGauge c = Real.log (c.1 (g - 1)) := by
  have hL : Fin.last (m + 1) + g = g - 1 :=
    eq_sub_of_add_eq ((add_right_comm _ _ _).trans
      ((congrArg (· + g) (Fin.last_add_one (m + 1))).trans (zero_add g)))
  have hmono : Monotone fun i => F.legOffset c (i + g) := StrictMono.monotone hc
  rw [F.spanGauge_eq (a := g - 1) (b := g)
    (fun l => by simpa [hL] using hmono (Fin.le_last (l - g)))
    (fun l => by simpa using hmono (Fin.zero_le (l - g))), legOffset, legOffset,
    if_pos ((moving_leg_iff ha _).2 ⟨hall _, sub_one_ne g⟩),
    if_neg (ha ▸ F.anchor_not_moving), sub_zero]

variable (V : Variation Γ u₀) {D : Diagram (Fin t) (Fin (m + 2))}
  {T : Finset (HalfEdge (Fin t) (Fin (m + 2)))} (hT : D.IsEdgeDirection T)
  (hall : ∀ l, Sum.inr l ∈ F.A) (ha : F.a = Sum.inr j)

include hall ha

/-- A sector read from its first leg. -/
theorem setIntegral_legSector_eq (hA : F'.A = F.A) (ha' : F'.a = Sum.inr g) :
    ∫ c in F.window (Γ.curve u₀) F.spanGauge ∩ F.legSector g,
        F.density V D hT F.spanGauge c =
      ∫ c in F'.window (Γ.curve u₀) (fun c => Real.log (c.1 (g - 1))) ∩ F'.legSector g,
        F'.density V D hT (fun c => Real.log (c.1 (g - 1))) c := by
  have hall' : ∀ l, Sum.inr l ∈ F'.A := fun l => hA ▸ hall l
  obtain ⟨Φ, hΦ, hΦc, hoff, hwin, hden⟩ :=
    exists_anchorMap V hT (F := F) (F' := F') hA ha ha'
  have hpre' : ∀ c, Φ c ∈ F'.legSector g ↔ c ∈ F.legSector g := fun c => by
    simp only [legSector, mem_ofPred_eq, StrictMono, hoff c _ (hall _), sub_lt_sub_iff_right]
  have hρ : ∀ c, F'.spanGauge (Φ c) = F.spanGauge c := fun c => by
    obtain ⟨a, ha⟩ := Finite.exists_max (F.legOffset c)
    obtain ⟨b, hb⟩ := Finite.exists_min (F.legOffset c)
    rw [F.spanGauge_eq ha hb, F'.spanGauge_eq (a := a) (b := b)
      (fun l => by simpa [hoff c _ (hall _)] using ha l)
      (fun l => by simpa [hoff c _ (hall _)] using hb l), hoff c _ (hall _), hoff c _ (hall _),
      sub_sub_sub_cancel_right]
  have hpre : Φ ⁻¹' (F'.window (Γ.curve u₀) (fun c => Real.log (c.1 (g - 1))) ∩ F'.legSector g) =
      F.window (Γ.curve u₀) F.spanGauge ∩ F.legSector g := by
    ext c
    simp only [mem_preimage, mem_inter_iff, hpre']
    refine and_congr_left fun hc => hwin c _ _ fun _ => ?_
    rw [← hρ c, spanGauge_eq_log hall' ha' ((hpre' c).2 hc)]
  refine Eq.trans ?_ (hΦ.setIntegral_preimage_emb Φ.measurableEmbedding _ _)
  rw [hpre]
  refine setIntegral_congr_fun ((measurableSet_window (F.isOpen_domain Γ u₀)
    (isGauge_spanGauge (by omega) hall _)).inter (isOpen_legSector g).measurableSet)
    fun c hc => ?_
  have hev : F'.spanGauge =ᶠ[𝓝 (Φ c)] fun c => Real.log (c.1 (g - 1)) :=
    eventually_of_mem ((isOpen_legSector g).mem_nhds ((hpre' c).2 hc.2))
      fun _ h => spanGauge_eq_log hall' ha' h
  have hdiff : DifferentiableAt ℝ F'.spanGauge (Φ c) :=
    ((isGauge_spanGauge (by omega) hall' _).smooth _
      ((hwin c _ _ fun _ => hρ c).2 hc.1).1).differentiableAt (by simp)
  refine hden c _ _ ?_ (hdiff.congr_of_eventuallyEq hev.symm)
  filter_upwards [(isOpen_legSector g).mem_nhds hc.2] with c' hc'
  rw [Function.comp_apply, ← hρ c', spanGauge_eq_log hall' ha' ((hpre' c').2 hc')]

/-- **When all the legs collide the face is the sum over the leg that comes first of the screens
increasing from it, in the gauge of the offset of the last leg.** -/
theorem setIntegral_window_eq_sum_legSector (G : Fin (m + 2) → Face t (m + 2))
    (hG : ∀ g, (G g).A = F.A) (hGa : ∀ g, (G g).a = Sum.inr g)
    (hint : IntegrableOn (fun c => F.cyclicFaceWeight c * F.density V D hT F.spanGauge c)
      (F.window (Γ.curve u₀) F.spanGauge)) :
    ∫ c in F.window (Γ.curve u₀) F.spanGauge,
        F.cyclicFaceWeight c * F.density V D hT F.spanGauge c =
      ∑ g, ∫ c in (G g).window (Γ.curve u₀) (fun c => Real.log (c.1 (g - 1))) ∩ (G g).legSector g,
        (G g).density V D hT (fun c => Real.log (c.1 (g - 1))) c := by
  rw [(setIntegral_weight_allLegs (by omega) hall hint).2]
  exact Finset.sum_congr rfl fun g _ => setIntegral_legSector_eq V hT hall ha (hG g) (hGa g)

end Face

/-- **When all the legs collide the value of the face is the sum of the block terms over the leg
that comes first.** -/
theorem faceValue_eq_sum_blockTerm {t m : ℕ} {Γ : CurveFamily} {u₀ : ℝ} (V : Variation Γ u₀)
    {D : Diagram (Fin t) (Fin (m + 2))} (hD : D.IsLoopFree) {S : Finset (Fin t ⊕ Fin (m + 2))}
    (hS : ∀ l, Sum.inr l ∈ S) :
    faceValue V D (cyclicWeight (m + 2)) S = ∑ j, blockTerm V D S.toLeft j m := by
  have hset : ∀ j : Fin (m + 2), (blockFace (m := m) S.toLeft j le_rfl).A = S := fun j => by
    ext (v | l) <;> simp [blockFace, blockSet, hS]
  obtain ⟨F, hF⟩ : ∃ F : Face t (m + 2), F = blockFace (m := m) S.toLeft 0 le_rfl := ⟨_, rfl⟩
  have hall : ∀ l, Sum.inr l ∈ F.A := fun l => by rw [hF, hset]; exact hS l
  have ha : F.a = Sum.inr 0 := by rw [hF]; rfl
  rw [show faceValue V D (cyclicWeight (m + 2)) S = faceValue V D (cyclicWeight (m + 2)) F.A by
      rw [hF, hset], faceValue_eq V hD (isSectorWeight_cyclicWeight Γ u₀ t (m + 2)) F
      (Face.isGauge_spanGauge (by omega) hall _) (F.hasWeight_cyclicFaceWeight _)
      (isEdgeDirection_edgeTails D),
    Face.setIntegral_window_eq_sum_legSector V (isEdgeDirection_edgeTails D) hall ha
      (fun j => blockFace (m := m) S.toLeft j le_rfl) (fun j => by rw [hF, hset, hset])
      (fun j => rfl) (F.integrableOn_window V hD (isEdgeDirection_edgeTails D)
        (Face.isGauge_spanGauge (by omega) hall _) (isSectorWeight_cyclicWeight Γ u₀ t (m + 2))
        (F.hasWeight_cyclicFaceWeight _))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [blockTerm, dif_pos le_rfl]
  set G := blockFace (m := m) S.toLeft j le_rfl
  have hleg : ∀ i, blockLeg j (le_refl (m + 2)) i = i + j := fun i => by simp [blockLeg]
  have hgauge : blockLogGauge (t := t) j (le_refl (m + 2)) = fun c => Real.log (c.1 (j - 1)) := by
    funext c
    rw [blockLogGauge, hleg, eq_sub_of_add_eq ((add_right_comm _ _ _).trans
      ((congrArg (· + j) (Fin.last_add_one (m + 1))).trans (zero_add j)))]
  have horder : blockOrder S.toLeft j (le_refl (m + 2)) = G.legSector j := by
    simp only [blockOrder, Face.legSector, hleg]
    rfl
  have hG : G.IsGauge (Γ.curve u₀) (fun c => Real.log (c.1 (j - 1))) :=
    hgauge ▸ isGauge_blockLogGauge S.toLeft j le_rfl (Γ.curve u₀)
  rw [hgauge, horder]
  refine setIntegral_congr_fun ((Face.measurableSet_window (G.isOpen_domain Γ u₀) hG).inter
    (G.isOpen_legSector j).measurableSet) fun c hc => ?_
  rw [Face.cyclicFaceWeight_univ hc.1.1 (j := j) rfl (fun l => by rw [hset]; exact hS l),
    if_pos ⟨j, hc.2⟩, one_mul]

end Jacobi.Invariance
