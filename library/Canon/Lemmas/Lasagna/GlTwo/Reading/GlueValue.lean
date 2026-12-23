/-
Values of glued readings.
-/
import Canon.Lemmas.Lasagna.GlTwo.Coned.GluedValue
import Canon.Lemmas.Lasagna.GlTwo.Reading.GlueConed
import Canon.Lemmas.Lasagna.GlTwo.Reading.Rescaled

/-!
# Values of glued readings

The value of a glued reading is the value of the outer reading, with the value of the inner one at
the sphere of the middle ball.  Space sees the sections of the glued reading as those of its two
parts, and the top of the inner part, put in place, as the middle sphere.

## Main results

* `SphereTheory.relabel_class`: one class for two parametrisations of a level seen alike.
* `GlueSize.scaledInput_eq`, `GlueSize.scaledTop_eq`: the views.
* `GlueSize.sphereValue_glue`: the value of a glued reading.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Lasagna.GlTwo

/-- Parametrisations of one level that are seen alike have the same class of a class of the
sphere. -/
theorem SphereTheory.relabel_class {k : Type} [Field k] {A : SpaceTheory k} (B : SphereTheory A)
    {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] {W : LevelFamily Q} {q : Q}
    (hq : W.IsRegular q) {g g' : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3} (e : g = g')
    (hg : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) g)
    (hg' : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) g')
    {L M : SpaceLink} (hL : W.IsLevelLink q L) (hM : W.IsLevelLink q M) {K : RoundLink}
    (iL : RoundLink.IsImage g L.round K) (iM : RoundLink.IsImage g' M.round K) (n : ℤ)
    (x : B.space K n) :
    A.relabel hq hL hM n (B.chart L n ((B.transport g hg L.round K iL n).symm x)) =
      B.chart M n ((B.transport g' hg' M.round K iM n).symm x) := by
  refine (B.chart M n).symm.injective ((B.transport g' hg' M.round K iM n).injective ?_)
  refine (B.transport_relabel_congr hq hg hg' (e ▸ AgreeRound.refl_level g hq) hL hM iL iM
    n _).trans ?_
  simp

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {ι₁ ι₂ : Type} [Fintype ι₁]
  [Fintype ι₂] {L₁ : ι₁ → SphereLink} {L₂ : ι₂ → SphereLink} {K T : SphereLink}
  {D₁ : Lasagna.Diagram L₁ K} {D₂ : Lasagna.Diagram (fun i : Option ι₂ => i.elim K L₂) T}
  {D : Lasagna.Diagram (Sum.elim L₁ L₂) T} {Ψ₂ : Reading P D₂} {Ψ₁ : Reading P D₁}

namespace GlueSize

variable (G : GlueSize Ψ₂ Ψ₁) (hio : ∀ p, Ψ₁.output p = Ψ₂.input none p)
  (h : IsInsertion D₁ D₂.ball D₂.surface D.ball D.surface)

/-- Height `1` is above the glued piece. -/
theorem add_size_le_one (p : P) :
    (Ψ₂.centre none p).2 + G.size p * (1 + G.ratio p) ≤ 1 := by
  linarith [G.size_lt' p, Ψ₂.centre_add_neg' p none,
    show 8 * Ψ₂.toConed.capOf p ≤ Ψ₂.eta p from (Ψ₂.toConed.capOf_le p).1,
    Ψ₂.toConed.capOf_pos p]

/-- The time of height `1` in the inner part is positive. -/
theorem time_one_pos (p : P) : 0 < (G.isGlued hio h).scaling.time (p, 1) := by
  rw [LevelScaling.lt_time_iff, mul_zero, add_zero]
  show (Ψ₂.centre none p).2 + G.size p < 1
  nlinarith [G.add_size_le_one p, mul_pos (G.size_pos' p) (G.ratio_pos' p).1]

/-- The sections of the inner part, put in place, are seen as those of the glued reading. -/
theorem scaledInput_eq [DecidableEq ι₁] {p : P} {j : ι₁} {a : ℝ}
    (hI : (p, a) ∈ ((G.isGlued hio h).innerSystem.sect j).dom)
    (hlt : ((G.glue hio h).centre (.inl j) p).2 < a) :
    Ψ₁.scaledInput (G.isGlued hio h).scaling id j (p, a) =
      (G.glue hio h).inputView (.inl j) (p, a) := by
  set hG := G.isGlued hio h
  obtain ⟨h₁', h₂'⟩ := (Ψ₁.toConed.toCapped.dom_sect' j).subset hI
  change (Ψ₁.centre j p).2 < hG.scaling.time (p, a) at h₁'
  change hG.scaling.time (p, a) < _ at h₂'
  have e₁ : ((G.glue hio h).centre (.inl j) p).1 =
      (hG.scaling.origin p).1 + hG.scaling.factor p • (Ψ₁.centre j p).1 :=
    (hG.innerSystem_centre j p).symm
  have e₂ : ((G.glue hio h).centre (.inl j) p).2 =
      (hG.scaling.origin p).2 + hG.scaling.factor p * (Ψ₁.centre j p).2 :=
    (hG.innerSystem_height j p).symm
  have hs : hG.scaling.spread (p, hG.scaling.time (p, a)) = hG.scaling.factor p :=
    hG.spread_of_lt p j _ h₂'
  have hf := hG.scaling.factor_pos' p
  show (similarity _ _ _).trans (Ψ₁.inputView j (p, hG.scaling.time (p, a))) = _
  rw [Ψ₁.inputView_eq h₁', (G.glue hio h).inputView_eq hlt]
  simp only [Reading.sectionView]
  rw [show ∀ f g g' : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3, f.trans (g.trans g') = (f.trans g).trans g' from
    fun _ _ _ => Diffeomorph.ext fun _ => rfl, similarity_trans]
  show (similarity _ _ _).trans (mirrorConj (Ψ₁.input j p)) =
    (similarity _ _ _).trans (mirrorConj (Ψ₁.input j p))
  congr 1
  refine similarity_congr ?_ ?_
  · rw [inv_inv, hs, e₁]
  · rw [hs, e₂, ← mul_inv]
    congr 1
    simp only [LevelScaling.time]
    field_simp
    ring

/-- High in the cap the top of the inner part is seen as the middle sphere. -/
theorem scaledTop_eq {p : P} {a : ℝ}
    (ha : (Ψ₂.centre none p).2 + G.size p * (1 + G.ratio p * (3 / 4)) < a) :
    Ψ₁.scaledTop (G.isGlued hio h).scaling id (p, a) = Ψ₂.inputView none (p, a) := by
  set hG := G.isGlued hio h
  have hb := G.size_pos' p
  have hδ := (G.ratio_pos' p).1
  have hlt : (Ψ₂.centre none p).2 < a := by nlinarith [mul_pos hb hδ]
  have ht : 3 / 4 < hG.scaling.time (p, a) := by
    rw [LevelScaling.lt_time_iff]
    show (Ψ₂.centre none p).2 + G.size p + G.size p * G.ratio p * (3 / 4) < a
    linarith
  rw [Ψ₂.inputView_eq hlt]
  simp only [Reading.scaledTop, Reading.sectionView, id_eq, hio]
  refine congrArg (fun f : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3 => f.trans (mirrorConj (Ψ₂.input none p))) ?_
  refine similarity_congr rfl ?_
  congr 1
  show G.size p * G.ratio p * glueSpread (G.ratio p) (hG.scaling.time (p, a)) =
    a - (Ψ₂.centre none p).2
  rw [glueSpread_of_ge ht.le]
  show G.size p * G.ratio p * ((1 + G.ratio p *
    ((a - ((Ψ₂.centre none p).2 + G.size p)) / (G.size p * G.ratio p))) / G.ratio p) = _
  field_simp
  ring

section

variable [DecidableEq ι₁] [FiniteDimensional ℝ P] {k : Type} [Field k] {A : SpaceTheory k}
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
          (Ψ₁.ends.sphereValue B Bp p rZ e₁ v₁)) =
        (G.isGlued hio h).innerSystem.value Bp hZ hlev rZ e₁ fun j =>
          (Ψ₁.scaledEnds (G.isGlued hio h).scaling contDiff_id (G.isGlued hio h).spread_of_lt 1
            (G.time_one_pos hio h)).sectClass B (hZ j) (h₁ j) (v₁ j) := by
  set hG := G.isGlued hio h
  have hpos : 0 < hG.scaling.time (p, a) := by
    rw [LevelScaling.lt_time_iff, mul_zero, add_zero]
    show (Ψ₂.centre none p).2 + G.size p < a
    nlinarith [mul_pos (G.size_pos' p) (G.ratio_pos' p).1]
  have hi := Ψ₁.isImage_scaledTop hG.scaling contDiff_id hG.spread_of_lt hpos
    (hG.innerSystem.isLevelLink_link hlev)
  refine ⟨hi, ?_⟩
  have key := Ψ₁.sphereValue_eq_scaled hG.scaling contDiff_id hG.spread_of_lt B Bp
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
    (G.glue hio h).ends.sphereValue B Bp p r e (fun i => match i with
        | .inl j => v₁ j
        | .inr j => v₂ j) =
      Ψ₂.ends.sphereValue B Bp p rY e₂ fun i : Option ι₂ => match i with
        | none => Ψ₁.ends.sphereValue B Bp p rZ e₁ v₁
        | some j => v₂ j := by
  set hG := G.isGlued hio h
  set EX := (G.glue hio h).ends
  set EY := Ψ₂.ends
  set EI := Ψ₁.scaledEnds hG.scaling contDiff_id hG.spread_of_lt 1 (G.time_one_pos hio h)
  obtain ⟨aZ, aY, H⟩ := hG.exists_goodHeights (EX.isLevel' p)
  have hlev : hG.innerSystem.IsLevel ∅ (p, aY none) := H.isLevel_inner hG
  obtain ⟨hi, hval⟩ := G.inner_value_class hio h B Bp hrZ e₁ v₁ H.mem_inner hlev H.top.1 H.top.2
  have key := hG.value_eq_outer H (G.add_size_le_one p) Bp (dY := fun i => i.elim m₁ h₂)
    (d₁ := h₁)
    (fun q => EX.sectClass B (H.mem_whole q) _ (match q with
      | .inl j => v₁ j
      | .inr j => v₂ j))
    (fun q => EY.sectClass B (H.mem_outer q) _ (match q with
      | none => Ψ₁.ends.sphereValue B Bp p rZ e₁ v₁
      | some j => v₂ j))
    (fun j => EI.sectClass B (H.mem_inner j) _ (v₁ j))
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
  · refine (EX.sphereValue_eq B Bp hr e H.mem_whole _).trans
      (Eq.trans ?_ (EY.sphereValue_eq B Bp hrY e₂ H.mem_outer _).symm)
    refine (congrArg (EX.topClass B p m) key).trans ?_
    exact B.transport_relabel_congr (EX.isLevel' p).isRegular (EY.output_preserves' p)
      (EX.output_preserves' p) (AgreeRound.refl_level (EY.output p) (EX.isLevel' p).isRegular) _ _
      (EY.output_image' p _ (Ψ₂.toConed.toCapped.isLevelLink_link (EY.isLevel' p))) _ m _
  · refine Eq.trans ?_ (congrArg _ hval)
    exact (B.relabel_class _ (G.scaledTop_eq hio h H.top.1) _
      (EY.input_preserves' none _ (H.mem_outer none)) _ _ hi
      (EY.input_image' none _ (H.mem_outer none) _
        (Ψ₂.toConed.toCapped.isLevelLink_sectLink (H.mem_outer none))) m₁ _).symm

end

variable [LinearOrder ι₁] [LinearOrder ι₂] [FiniteDimensional ℝ P] {k : Type} [Field k]
  {A : SpaceTheory k} (B : SphereTheory A) (Bp : BallProduct A)

/-- **The value of a glued reading** is the value of the outer reading with the value of the inner
one at the middle sphere. -/
theorem sphereValue_glue {h₁ : ι₁ → ℤ} {h₂ : ι₂ → ℤ} {m₁ m : ℤ} (e₁ : ∑ i, h₁ i = m₁)
    (e₂ : ∑ i : Option ι₂, i.elim m₁ h₂ = m) (e : ∑ i, Sum.elim h₁ h₂ i = m)
    (v₁ : ∀ i, B.space (mirrorRound (L₁ i)) (h₁ i))
    (v₂ : ∀ i, B.space (mirrorRound (L₂ i)) (h₂ i)) (p : P) :
    letI := sumOrder ι₁ ι₂
    letI := optionOrder ι₂
    (G.glue hio h).sphereValue B Bp p e (fun i => match i with
        | .inl j => v₁ j
        | .inr j => v₂ j) =
      Ψ₂.sphereValue B Bp p e₂ fun i : Option ι₂ => match i with
        | none => Ψ₁.sphereValue B Bp p e₁ v₁
        | some j => v₂ j := by
  let := sumOrder ι₁ ι₂
  let := optionOrder ι₂
  have key := G.ends_sphereValue_glue hio h B Bp (r := orderRank (ι := ι₁ ⊕ ι₂))
    (rY := orderRank (ι := Option ι₂)) (rZ := orderRank (ι := ι₁)) orderRank_injective
    orderRank_injective orderRank_injective orderRank_inl_lt_inl
    (fun i i' => (orderRank_inr_lt_inr i i').trans (orderRank_some_lt_some i i').symm)
    (fun j i => iff_of_true (orderRank_inl_lt_inr j i) (orderRank_none_lt_some i))
    e₁ e₂ e v₁ v₂ p
  unfold Reading.sphereValue
  convert key

end GlueSize

end Lasagna.GlTwo

end
