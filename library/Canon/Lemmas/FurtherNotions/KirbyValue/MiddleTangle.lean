/-
The value of the part of a picture that shows a framed tangle.
-/
import Canon.Lemmas.FurtherNotions.KirbySteps.Floor
import Canon.Lemmas.FurtherNotions.KirbyStack.Slab
import Canon.Lemmas.FurtherNotions.KirbyValue.DrawnTangle
import Canon.Lemmas.FurtherNotions.RelativeHandlebody.StandardPieces

/-!
# The tangle between the legs

A framed tangle in its box, raised by `1`, is the part of a relative 2-handlebody in standard form
between its legs.  When the part of a picture in this slab of space shows a framed tangle, its value
is the class of the undotted tangle which draws this framed tangle.

## Main results

* `FurtherNotions.RelativeHandlebody.arrow_mk_presentedVal_of_slabFigure`
-/

open Set CategoryTheory RibbonGraphB
open scoped ContDiff

universe w

noncomputable section

namespace FurtherNotions.RelativeHandlebody

/-- The map of space to a slab of the cube is smooth. -/
theorem contDiff_toSlab (a h : ℝ) : ContDiff ℝ ∞ (toSlab a h) := by
  have hp : ∀ i : Fin 3, ContDiff ℝ ∞ fun p : Space => p i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  exact (contDiff_toUnitInterval.comp (hp 1).neg).prodMk
    ((contDiff_toUnitInterval.comp (hp 0)).prodMk (((hp 2).sub contDiff_const).div_const _))

/-- The box of a framed tangle is squeezed into the cube. -/
theorem toBox_toSlab_boxPoint (h : ℝ) (P : ℝ × ℝ × ℝ) :
    toBox (toSlab 1 h (boxPoint P)) = KirbyValue.squeeze h P := by
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · show 1 / 2 - toUnitInterval (-P.2.1) = toUnitInterval P.2.1 - 1 / 2
    simp only [toUnitInterval, Real.arctan_neg]
    ring
  · show (P.2.2 + 1 - 1) / h = P.2.2 / h
    rw [add_sub_cancel_right]

/-- The differentials of the two ways to squeeze the box of a framed tangle into the cube agree. -/
theorem toBoxL_fderiv_toSlab (h : ℝ) (P v : ℝ × ℝ × ℝ) :
    toBoxL (fderiv ℝ (toSlab 1 h) (boxPoint P) !₂[v.1, v.2.1, v.2.2]) =
      fderiv ℝ (KirbyValue.squeeze h) P v := by
  have h1 : HasDerivAt (fun x : ℝ => P + x • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add P
  have h2 : HasDerivAt (fun x : ℝ => boxPoint (P + x • v)) !₂[v.1, v.2.1, v.2.2] 0 := by
    have h3 : (fun x : ℝ => boxPoint (P + x • v)) =
        fun x => boxPoint P + x • !₂[v.1, v.2.1, v.2.2] := by
      funext x
      ext j
      fin_cases j <;> simp [boxPoint]
      ring
    rw [h3]
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const !₂[v.1, v.2.1, v.2.2]).const_add (boxPoint P)
  have h3 : HasFDerivAt (toSlab 1 h) (fderiv ℝ (toSlab 1 h) (boxPoint P))
      (boxPoint (P + (0 : ℝ) • v)) := by
    rw [zero_smul, add_zero]
    exact ((contDiff_toSlab _ _).differentiable (by simp) _).hasFDerivAt
  have h4 : HasFDerivAt (KirbyValue.squeeze h) (fderiv ℝ (KirbyValue.squeeze h) P)
      (P + (0 : ℝ) • v) := by
    rw [zero_smul, add_zero, ← funext (toBox_toSlab_boxPoint h)]
    exact ((hasFDerivAt_toBox _).differentiableAt.comp P
      (((contDiff_toSlab _ _).differentiable (by simp) _).comp P
        (contDiff_boxPoint.differentiable (by simp) P))).hasFDerivAt
  have h5 := (hasFDerivAt_toBox _).comp_hasDerivAt (0 : ℝ) (h3.comp_hasDerivAt (0 : ℝ) h2)
  exact h5.unique ((h4.comp_hasDerivAt (0 : ℝ) h1).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun x => toBox_toSlab_boxPoint h (P + x • v)))

open Kirby KirbyHandles KirbyPlug

attribute [local instance] KirbyValue.rightRigidCategory Kirby.KirbyTangleCat.strandPairing

variable {a c : ℕ} {E : Enlargement.{w} kirbyRings}

/-- **The value of the tangle between the legs.** -/
theorem arrow_mk_presentedVal_of_slabFigure {A B : Undotted} {T : A ⟶ B} {S : FramedTangleB a c}
    (hT : Undotted.Draws T S) {P : Space → Space → Space → Prop}
    (h1 : ∀ p τ ν, P p τ ν → p 2 ∈ Icc 1 (1 + S.height) → ∃ q ∈ S.framing, p = boxPoint q.1)
    (h2 : ∀ q ∈ S.framing, ∃ τ, ∃ y > (0 : ℝ), P (boxPoint q.1) τ (y • !₂[q.2.1, q.2.2.1, q.2.2.2]))
    {A' B' : Boundary E.Obj} {D : Diagram A' B'} (hA : A'.IsCentred) (hB : B'.IsCentred)
    (hD : D.figure = slabFigure 1 S.height P (⟨KirbyTangleCat.strand⟩ : E.Obj) ∅) :
    Arrow.mk (D.presentedVal (E.isRibbon_twistIso KirbyValue.isRibbon_twist) hA hB) =
      Arrow.mk (Enlargement.incl (Undotted.toKirby.map T) : (⟨_⟩ : E.Obj) ⟶ ⟨_⟩) := by
  have h0 : D.graph.coupons = 0 := by
    by_contra h0
    have h3 : _ ∈ D.figure.2 := ⟨⟨0, Nat.pos_of_ne_zero h0⟩, rfl⟩
    rw [hD] at h3
    obtain ⟨x, hx, -⟩ := h3
    exact hx
  have hcar : ∀ p, p ∈ S.carrier ↔ ∃ ν, (p, ν) ∈ S.framing := fun p => by
    rw [← S.toTangleB.image_fst_orientedCarrier, KirbySteps.exists_mem_framing_iff]
    exact ⟨fun ⟨q, hq, e⟩ => ⟨q.2, e ▸ hq⟩, fun ⟨v, hv⟩ => ⟨_, hv, rfl⟩⟩
  have hmem : ∀ q ∈ S.framing, ∃ z ∈ D.figure.1, (KirbyValue.squeeze S.height q.1,
      fderiv ℝ (KirbyValue.squeeze S.height) q.1 q.2) = (toBox z.1, toBoxL z.2.2.1) := by
    intro q hq
    obtain ⟨τ, y, hy, hF⟩ := h2 q hq
    obtain ⟨v, hv⟩ := (KirbySteps.exists_mem_framing_iff S).1 ⟨q.2, hq⟩
    have h3 := S.toTangleB.snd_snd_mem_Icc_of_mem_orientedCarrier hv
    have hz : boxPoint q.1 2 = q.1.2.2 + 1 := rfl
    rw [hD]
    refine ⟨_, ⟨_, _, _, hF, ⟨by rw [hz]; linarith [h3.1], by rw [hz]; linarith [h3.2]⟩, 1, one_pos,
      y⁻¹, inv_pos.2 hy, 0, rfl⟩, Prod.ext (toBox_toSlab_boxPoint _ _).symm ?_⟩
    simp only [zero_smul, add_zero, map_smul, inv_smul_smul₀ hy.ne', toBoxL_fderiv_toSlab]
  refine KirbyValue.arrow_mk_presentedVal_of_draws hT h0 ?_ hA hB (Subset.antisymm ?_ ?_) hmem
  · rw [KirbyValue.IsColoured, hD]
    rintro _ ⟨p, τ, ν, -, -, a, -, b, -, k, rfl⟩
    rfl
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨ν, hν⟩ := (hcar p).1 hp
    obtain ⟨z, hz, e⟩ := hmem _ hν
    exact ⟨z, hz, (congrArg Prod.fst e).symm⟩
  · rw [hD]
    rintro _ ⟨_, ⟨p, τ, ν, hF, hp, a, -, b, -, k, rfl⟩, rfl⟩
    obtain ⟨q, hq, rfl⟩ := h1 p τ ν hF hp
    exact ⟨q.1, (hcar _).2 ⟨_, hq⟩, (toBox_toSlab_boxPoint _ _).symm⟩

end FurtherNotions.RelativeHandlebody

end
