/-
The lasagna machine over a commutative ring: glue value (the lasagna machine).
-/
import Canon.Lemmas.FloerLinks.LasagnaMachine.Reading.GlueValue
import Canon.Lemmas.KhovanovStudies.RingMachine.Machine.Coned.GluedValue
import Canon.Lemmas.KhovanovStudies.RingMachine.Machine.Reading.Rescaled
import Canon.Lemmas.KhovanovStudies.RingMachine.Theory.Reading.GlueValue

/-!
# Over a commutative ring: glue value

The statements of
`Canon.Lemmas.FloerLinks.LasagnaMachine.Reading.GlueValue`
for theories with coefficients in a commutative ring.

Route: the proofs given there for a field, with signs written as `negOnePow` and the Künneth
maps asked to be injective, and bijective when one factor is flat.

## Main definitions and results

* `GlueSize.inner_value_class`: **The value of the inner part is the class at the middle sphere of
  the value of its reading.**
* `GlueSize.ends_sphereValue_glue`: the value of a glued reading, for any compatible orders of the
  balls.
* `GlueSize.sphereValue_glue`: **The value of a glued reading** is the value of the outer reading
  with the value of the inner one at the middle sphere.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

open Lasagna Lasagna.GlTwo

namespace KhovanovStudies.RingMachine

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {ι₁ ι₂ : Type} [Fintype ι₁]
  [Fintype ι₂] {L₁ : ι₁ → SphereLink} {L₂ : ι₂ → SphereLink} {K T : SphereLink}
  {D₁ : Lasagna.Diagram L₁ K} {D₂ : Lasagna.Diagram (fun i : Option ι₂ => i.elim K L₂) T}
  {D : Lasagna.Diagram (Sum.elim L₁ L₂) T} {Ψ₂ : Reading P D₂} {Ψ₁ : Reading P D₁}

namespace GlueSize

open Lasagna.GlTwo.GlueSize

variable (G : GlueSize Ψ₂ Ψ₁) (hio : ∀ p, Ψ₁.output p = Ψ₂.input none p)
  (h : IsInsertion D₁ D₂.ball D₂.surface D.ball D.surface)

section

variable [DecidableEq ι₁] [FiniteDimensional ℝ P] {k : Type} [CommRing k] {A : SpaceTheory k}
  (B : SphereTheory A) (Bp : BallProduct A) {rZ : ι₁ → ℕ} {h₁ : ι₁ → ℤ} {m₁ : ℤ}

/-- **The value of the inner part is the class at the middle sphere of the value of its
reading.** -/
theorem inner_value_class (hrZ : Function.Injective rZ) (e₁ : ∑ i, h₁ i = m₁)
    (v₁ : ∀ i, B.space (mirrorRound (L₁ i)) (h₁ i)) {p : P} {aZ : ι₁ → ℝ} {a : ℝ}
    (hZ : ∀ j, (p, aZ j) ∈ ((G.isGlued hio h).innerSystem.sect j).dom)
    (hlev : (G.isGlued hio h).innerSystem.IsLevel ∅ (p, a))
    (ha₁ : (Ψ₂.centre none p).2 + G.size p * (1 + G.ratio p * (3 / 4)) < a)
    (ha₂ : a < (Ψ₂.centre none p).2 + G.size p * (1 + G.ratio p)) :
    ∃ hi : RoundLink.IsImage (Ψ₁.scaledTop (G.isGlued hio h).scaling id (p, a))
        ((G.isGlued hio h).innerSystem.link hlev).round (mirrorRound K),
      B.chart _ m₁ ((B.transport _ (Ψ₁.preserves_scaledTop _ id (p, a)) _ _ hi m₁).symm
          (CappedSystem.SphereEnds.sphereValue Ψ₁.ends B Bp p rZ e₁ v₁)) =
        CappedSystem.value ((G.isGlued hio h).innerSystem) Bp hZ hlev rZ e₁ fun j =>
          (CappedSystem.SphereEnds.sectClass (Ψ₁.scaledEnds (G.isGlued hio h).scaling contDiff_id
              (G.isGlued hio h).spread_of_lt 1
            (G.time_one_pos hio h))) B (hZ j) (h₁ j) (v₁ j) := by
  set hG := G.isGlued hio h
  have hpos : 0 < hG.scaling.time (p, a) := by
    rw [LevelScaling.lt_time_iff, mul_zero, add_zero]
    show (Ψ₂.centre none p).2 + G.size p < a
    nlinarith [mul_pos (G.size_pos' p) (G.ratio_pos' p).1]
  have hi := Ψ₁.isImage_scaledTop hG.scaling contDiff_id hG.spread_of_lt hpos
    (hG.innerSystem.isLevelLink_link hlev)
  refine ⟨hi, ?_⟩
  have key := Reading.sphereValue_eq_scaled Ψ₁ hG.scaling contDiff_id hG.spread_of_lt B Bp
    (G.time_one_pos hio h) p hpos (ha₂.le.trans (G.add_size_le_one p)) hZ hrZ e₁ v₁
  refine (B.chart _ m₁).symm.injective
    ((B.transport _ (Ψ₁.preserves_scaledTop hG.scaling id (p, a)) _ _ hi m₁).injective ?_)
  rw [LinearEquiv.symm_apply_apply, LinearEquiv.apply_symm_apply]
  exact key

variable [DecidableEq ι₂] {r : ι₁ ⊕ ι₂ → ℕ} {rY : Option ι₂ → ℕ} {h₂ : ι₂ → ℤ} {m : ℤ}

/-- The value of a glued reading, for any compatible orders of the balls. -/
theorem ends_sphereValue_glue (hr : Function.Injective r) (hrY : Function.Injective rY)
    (hrZ : Function.Injective rZ) (hrl : ∀ j j', r (.inl j) < r (.inl j') ↔ rZ j < rZ j')
    (hrr : ∀ i i', r (.inr i) < r (.inr i') ↔ rY (some i) < rY (some i'))
    (hrm : ∀ j i, r (.inl j) < r (.inr i) ↔ rY none < rY (some i))
    (e₁ : ∑ i, h₁ i = m₁) (e₂ : ∑ i : Option ι₂, i.elim m₁ h₂ = m)
    (e : ∑ i, Sum.elim h₁ h₂ i = m) (v₁ : ∀ i, B.space (mirrorRound (L₁ i)) (h₁ i))
    (v₂ : ∀ i, B.space (mirrorRound (L₂ i)) (h₂ i)) (p : P) :
    CappedSystem.SphereEnds.sphereValue ((G.glue hio h).ends) B Bp p r e (fun i => match i with
        | .inl j => v₁ j
        | .inr j => v₂ j) =
      CappedSystem.SphereEnds.sphereValue Ψ₂.ends B Bp p rY e₂ fun i : Option ι₂ => match i with
        | none => CappedSystem.SphereEnds.sphereValue Ψ₁.ends B Bp p rZ e₁ v₁
        | some j => v₂ j := by
  set hG := G.isGlued hio h
  set EX := (G.glue hio h).ends
  set EY := Ψ₂.ends
  set EI := Ψ₁.scaledEnds hG.scaling contDiff_id hG.spread_of_lt 1 (G.time_one_pos hio h)
  obtain ⟨aZ, aY, H⟩ := hG.exists_goodHeights (EX.isLevel' p)
  have hlev : hG.innerSystem.IsLevel ∅ (p, aY none) := H.isLevel_inner hG
  obtain ⟨hi, hval⟩ := GlueSize.inner_value_class G hio h B Bp hrZ e₁ v₁ H.mem_inner hlev H.top.1
      H.top.2
  have key := IsGlued.value_eq_outer hG H (G.add_size_le_one p) Bp (dY := fun i => i.elim m₁ h₂)
    (d₁ := h₁)
    (fun q => CappedSystem.SphereEnds.sectClass EX B (H.mem_whole q) _ (match q with
      | .inl j => v₁ j
      | .inr j => v₂ j))
    (fun q => CappedSystem.SphereEnds.sectClass EY B (H.mem_outer q) _ (match q with
      | none => CappedSystem.SphereEnds.sphereValue Ψ₁.ends B Bp p rZ e₁ v₁
      | some j => v₂ j))
    (fun j => CappedSystem.SphereEnds.sectClass EI B (H.mem_inner j) _ (v₁ j))
    (fun j => (B.relabel_class _
      (G.scaledInput_eq hio h (H.mem_inner j) (H.mem_whole (.inl j)).1)
      (EI.input_preserves' j _ (H.mem_inner j))
      (EX.input_preserves' (.inl j) _ (H.mem_whole (.inl j))) _ _
      (EI.input_image' j _ (H.mem_inner j) _ (hG.innerSystem.isLevelLink_sectLink (H.mem_inner j)))
      (EX.input_image' (.inl j) _ (H.mem_whole (.inl j)) _
        ((G.glue hio h).toConed.toCapped.isLevelLink_sectLink _)) (h₁ j) (v₁ j)).symm)
    (fun i => (B.relabel_class _ (g := EY.input (some i) (p, aY (some i))) rfl
      (EY.input_preserves' (some i) _ (H.mem_outer (some i)))
      (EX.input_preserves' (.inr i) _ (H.mem_whole (.inr i))) _ _
      (EY.input_image' (some i) _ (H.mem_outer (some i)) _
        (Ψ₂.toConed.toCapped.isLevelLink_sectLink (H.mem_outer (some i))))
      (EX.input_image' (.inr i) _ (H.mem_whole (.inr i)) _
        ((G.glue hio h).toConed.toCapped.isLevelLink_sectLink _)) (h₂ i) (v₂ i)).symm)
    hr hrY hrZ hrl hrr hrm (EX.isLevel' p) (EY.isLevel' p) e e₂ e₁ ?_
  · refine (CappedSystem.SphereEnds.sphereValue_eq EX B Bp hr e H.mem_whole _).trans
      (Eq.trans ?_ (CappedSystem.SphereEnds.sphereValue_eq EY B Bp hrY e₂ H.mem_outer _).symm)
    refine (congrArg (CappedSystem.SphereEnds.topClass EX B p m) key).trans ?_
    exact B.transport_relabel_congr (EX.isLevel' p).isRegular (EY.output_preserves' p)
      (EX.output_preserves' p) (AgreeRound.refl_level (EY.output p) (EX.isLevel' p).isRegular) _ _
      (EY.output_image' p _ (Ψ₂.toConed.toCapped.isLevelLink_link (EY.isLevel' p))) _ m _
  · refine Eq.trans ?_ (congrArg _ hval)
    exact (B.relabel_class _ (G.scaledTop_eq hio h H.top.1) _
      (EY.input_preserves' none _ (H.mem_outer none)) _ _ hi
      (EY.input_image' none _ (H.mem_outer none) _
        (Ψ₂.toConed.toCapped.isLevelLink_sectLink (H.mem_outer none))) m₁ _).symm

end

variable [LinearOrder ι₁] [LinearOrder ι₂] [FiniteDimensional ℝ P] {k : Type} [CommRing k]
  {A : SpaceTheory k} (B : SphereTheory A) (Bp : BallProduct A)

/-- **The value of a glued reading** is the value of the outer reading with the value of the inner
one at the middle sphere. -/
theorem sphereValue_glue {h₁ : ι₁ → ℤ} {h₂ : ι₂ → ℤ} {m₁ m : ℤ} (e₁ : ∑ i, h₁ i = m₁)
    (e₂ : ∑ i : Option ι₂, i.elim m₁ h₂ = m) (e : ∑ i, Sum.elim h₁ h₂ i = m)
    (v₁ : ∀ i, B.space (mirrorRound (L₁ i)) (h₁ i))
    (v₂ : ∀ i, B.space (mirrorRound (L₂ i)) (h₂ i)) (p : P) :
    letI := sumOrder ι₁ ι₂
    letI := optionOrder ι₂
    Reading.sphereValue (G.glue hio h) B Bp p e (fun i => match i with
        | .inl j => v₁ j
        | .inr j => v₂ j) =
      Reading.sphereValue Ψ₂ B Bp p e₂ fun i : Option ι₂ => match i with
        | none => Reading.sphereValue Ψ₁ B Bp p e₁ v₁
        | some j => v₂ j := by
  let := sumOrder ι₁ ι₂
  let := optionOrder ι₂
  have key := GlueSize.ends_sphereValue_glue G hio h B Bp (r := orderRank (ι := ι₁ ⊕ ι₂))
    (rY := orderRank (ι := Option ι₂)) (rZ := orderRank (ι := ι₁)) orderRank_injective
    orderRank_injective orderRank_injective orderRank_inl_lt_inl
    (fun i i' => (orderRank_inr_lt_inr i i').trans (orderRank_some_lt_some i i').symm)
    (fun j i => iff_of_true (orderRank_inl_lt_inr j i) (orderRank_none_lt_some i))
    e₁ e₂ e v₁ v₂ p
  unfold Reading.sphereValue
  convert key

end GlueSize

end KhovanovStudies.RingMachine

end
