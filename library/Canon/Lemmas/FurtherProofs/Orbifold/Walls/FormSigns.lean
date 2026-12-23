/-
The signs of the parts between walls, chosen by one two-form.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.NormalDegrees
import Canon.Lemmas.FurtherProofs.Orbifold.Faces.SingleData
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.FormNeckSigns
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.SerialDegree
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.ReindexedForms
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.PassageSigns

/-!
# One two-form for all parts between walls

A self-dual two-form of length one on a four-orbifold chooses orientations on all parts between
walls.  Near the walls it does not depend on the place.  Then the orientations on a part with a long
neck are the products of those on both sides, without a further sign.

## Main definition

* `FurtherProofs.Orbifold.Passage.BelongsTo`: orientations which belong to a two-form on the
  four-orbifold.

## Main results

* `FurtherProofs.Orbifold.WallPart.exists_passage`: **such orientations exist.**
* `FurtherProofs.Orbifold.Passage.Neck.isSign_one`: **the signs of necks are one.**
-/

open scoped Manifold NNReal
open Set Manifold Filter TopologicalSpace
open FurtherProofs.InstantonKnot (IsThin Slab hull)

noncomputable section

namespace FurtherProofs.Orbifold

open Bordism OrbifoldSpace Passage QuaternionBundle.Ends

variable {M : Type} [TopologicalSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) M] {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4}
  {F : QuaternionBundle T} {r : ℝ} {N N' N'' : FloerSlice} {w : Wall F N.datum r}
  {w' : Wall F N'.datum r} {w'' : Wall F N''.datum r} {D : N.datum.NormalSigns}
  {D' : N'.datum.NormalSigns} {D'' : N''.datum.NormalSigns}

/-- The signs of the limits at both walls. -/
def Passage.wallSigns (D : N.datum.NormalSigns) (D' : N'.datum.NormalSigns) :
    ∀ k, (slice (fun _ : Unit => N) (fun _ : Unit => N') k).NormalSigns
  | .inl _ => D
  | .inr _ => D'

/-- The orientations of the passage **belong to the two-form `Ω`** on the four-orbifold. -/
def Passage.BelongsTo (p : Passage w w') (D : N.datum.NormalSigns) (D' : N'.datum.NormalSigns)
    (Ω : M → PiLp 2 fun _ : Fin 3 => ℝ) : Prop :=
  ∃ u : p.bundle.TwoForm, (∀ x, u.toFun x = Ω x) ∧
    p.ends.IsAtEnds (fun k => (wallSigns D D' k).unitForm) u ∧
      p.signs.BelongsTo (wallSigns D D') u ∧ ∃ (C : Set p.part) (c : ℝ≥0),
        p.frame.IsRoughTwoForm C c u.toFun ∧
          ∀ K, IsCompact K → IsThin p.frame.cover (proj ⁻¹' (K ∩ C))

variable {Ω : M → PiLp 2 fun _ : Fin 3 => ℝ}

/-- **Orientations which belong to a two-form exist.** -/
theorem WallPart.exists_passage (X : WallPart (N := slice (fun _ : Unit => N) fun _ : Unit => N')
      (Sum.rec (fun _ => w) fun _ => w') (endSign Unit Unit))
    (hN : N.HasNormalSigns D) (hN' : N'.HasNormalSigns D') {u : X.bundle.TwoForm}
    (hu : ∀ x, u.toFun x = Ω x) (hue : X.ends.IsAtEnds (fun k => (wallSigns D D' k).unitForm) u)
    {C : Set X.part} {c : ℝ≥0} (hC : X.frame.IsRoughTwoForm C c u.toFun)
    (hCt : ∀ K, IsCompact K → IsThin X.frame.cover (proj ⁻¹' (K ∩ C))) :
    ∃ p : Passage w w', p.toWallPart = X ∧ p.BelongsTo D D' Ω := by
  obtain ⟨σ, hσ⟩ : ∃ σ : SignSystem X.ends X.late (fun _ => 0) fun _ => 0,
      σ.BelongsTo (wallSigns D D') u :=
    hue.exists_signSystem (Sum.rec (fun _ => N.isRegular) fun _ => N'.isRegular)
      (by rintro (_ | _) (_ | _) <;> norm_num [endSign])
      (Sum.rec (fun _ => hN.degree_inl) fun _ => hN'.degree_inl)
      (Sum.rec (fun _ => hN.isNormal.isGivenBy N.isRegular) fun _ =>
        hN'.isNormal.isGivenBy N'.isRegular) X.late
  exact ⟨⟨X, σ⟩, rfl, u, hu, hue, hσ, C, c, hC, hCt⟩

variable {p : Passage w w''} {a : Passage w w'} {b : Passage w' w''}

/-- **The neck has the sign one** if the orientations belong to one two-form which does not depend
on the place near the wall. -/
theorem Passage.Neck.isSign_one (n : p.Neck a b) (S : Slab r) (hp : p.BelongsTo D D'' Ω)
    (ha : a.BelongsTo D D' Ω) (hb : b.BelongsTo D' D'' Ω) (hN : N.HasNormalSigns D)
    (hN'' : N''.HasNormalSigns D'')
    (hΩ : ∀ s t y, (s, y) ∈ w'.map.source → (t, y) ∈ w'.map.source →
      Ω (w'.map (s, y)) = Ω (w'.map (t, y))) : n.IsSign S fun _ => 1 := by
  obtain ⟨χ, σ, hσ, h1⟩ := n.exists_isSign S
  refine ⟨σ, hσ, ?_⟩
  obtain ⟨u, hu, hue, huσ, C, c, hC, hCt⟩ := hp
  obtain ⟨u', hu', hue', huσ', -⟩ := ha
  obtain ⟨u'', hu'', hue'', huσ'', -⟩ := hb
  have hK := p.ends.isEndSystem.isCompact_le 0
  have hG (x) (hx : x ∉ {x | p.ends.time x ≤ 0}) := n.metric_eq_one x (not_le.1 hx)
  obtain ⟨v, hv⟩ := QuaternionBundle.TwoForm.exists_stretch hC hCt hK hG
  obtain ⟨c', hC'⟩ := hC.exists_stretch u.norm_eq_one hK hG
  have hr := n.neck.pos.le
  have h2 : LongNeck.AreStaticForms n.neck n.leftEnds n.rightEnds u' u'' v := by
    refine ⟨fun x hx => ?_, fun x hx => ?_, fun k t t' y ht ht' => ?_, fun k t t' y ht ht' => ?_⟩
    · rw [hv, hu, hu', n.coe_left _ (n.neck.isNeckHalf_left.source_eq ▸ hx)]
    · rw [hv, hu, hu'', n.coe_right _ (n.neck.isNeckHalf_right.source_eq ▸ hx)]
    · have h3 (t : ℝ) (ht : 0 < t) : ((n.leftEnds.endAt (.inl k)).map (t, y) : M) =
          w'.map (1 * endPlace r t, y) := by
        have h4 := a.isPiece.coe_map_sign_mul (.inr ()) ht y
        have h5 : n.leftEnds.endAt (.inl k) = a.ends.endAt (.inr ()) :=
          eq_of_heq (n.isReindexed_leftEnds.endAt_heq (.inl k))
        have h6 : endSign Unit Unit (.inr ()) * t = t := one_mul t
        rw [h6] at h4
        exact (congrArg (fun e => (e.map (t, y) : M)) h5).trans h4
      rw [hu', hu', h3 t ht, h3 t' ht']
      exact hΩ _ _ _ (w'.sign_mul_mem_source hr (one_mul 1) ht y)
        (w'.sign_mul_mem_source hr (one_mul 1) ht' y)
    · have h3 (t : ℝ) (ht : t < 0) : ((n.rightEnds.endAt (.inl k)).map (t, y) : M) =
          w'.map (-1 * endPlace r (-t), y) := by
        have h4 := b.isPiece.coe_map_sign_mul (.inl ()) (neg_pos.2 ht) y
        have h5 : n.rightEnds.endAt (.inl k) = b.ends.endAt (.inl ()) :=
          eq_of_heq (n.isReindexed_rightEnds.endAt_heq (.inl k))
        have h6 : endSign Unit Unit (.inl ()) * -t = t := neg_mul_neg 1 t |>.trans (one_mul t)
        rw [h6] at h4
        exact (congrArg (fun e => (e.map (t, y) : M)) h5).trans h4
      rw [hu'', hu'', h3 t ht, h3 t' ht']
      exact hΩ _ _ _ (w'.sign_mul_mem_source hr (by norm_num) (neg_pos.2 ht) y)
        (w'.sign_mul_mem_source hr (by norm_num) (neg_pos.2 ht') y)
  have h3 : σ.BelongsTo (wallSigns D D'') v := by
    obtain ⟨P, hP, -, h4⟩ := p.isLateTerm.exists_isOver (Λ := Unit) one_pos one_le_two
      p.isSliceTermAfter (G := n.metric) (fun x => n.metric_eq x ▸ w'.isStraight x) hK hG
      n.metric_eq_one
    exact hσ.belongsTo hv n.metric_eq_one huσ
      (Sum.rec (fun _ => N.isRegular) fun _ => N''.isRegular)
      (by rintro (_ | _) (_ | _) <;> norm_num [endSign])
      (Sum.rec (fun _ => hN.degree_inl) fun _ => hN''.degree_inl)
      (Sum.rec (fun _ => hN.isNormal.isGivenBy N.isRegular) fun _ =>
        hN''.isNormal.isGivenBy N''.isRegular) hue hC hCt hP (h4 ()).1
  have hQ := p.isLateTerm
  have ht : n.outerEnds.time = p.ends.time :=
    n.isReindexed_outerEnds.time_eq.trans (funext fun _ => sub_zero _)
  intro Λ' Λ'' _ _ _ _ _ _ P' P'' hP' hP'' i' i''
  refine h2.isNeckSign (DK := fun _ => D') (DN := fun _ => D) (DN' := fun _ => D'')
    (NNReal.tendsto_coe_atTop.2 tendsto_id) one_pos (ht ▸ hQ.le_time)
    (ht ▸ hQ.isLocalOver.stretch _ _) (n.isReindexed_outerEnds.isSliceTermAfter_iff.2 fun k =>
      isSliceTermAfter_stretch _ le_rfl n.metric_eq_one (p.isSliceTermAfter k))
    (fun _ => N'.isRegular) (fun _ => N.isRegular) (fun _ => N''.isRegular)
    (by rintro (_ | _) (_ | _) <;> norm_num)
    (LongNeck.isFormDegree_serial (fun _ _ => .rfl) (fun _ _ => .rfl) fun _ _ => .rfl)
    ?_ ?_ ?_ ?_ ?_ ?_ (hv ▸ hC') (MetricFrame.isThin_stretch hCt hK hG) h1 hP' hP'' i' i''
  · exact fun hP => n.isReindexed_outerEnds.isOrientedBy (Sum.rec (fun _ => .rfl) fun _ => .rfl)
      (Sum.rec (fun _ => rfl) fun _ => rfl) (h3 (n.isReindexed_outerEnds.isOver_iff.1 hP))
  · exact fun hP => n.isReindexed_leftEnds.isOrientedBy (Sum.rec (fun _ => .rfl) fun _ => .rfl)
      (Sum.rec (fun _ => rfl) fun _ => rfl) (huσ' (n.isReindexed_leftEnds.isOver_iff.1 hP))
  · exact fun hP => n.isReindexed_rightEnds.isOrientedBy (Sum.rec (fun _ => .rfl) fun _ => .rfl)
      (Sum.rec (fun _ => rfl) fun _ => rfl) (huσ'' (n.isReindexed_rightEnds.isOver_iff.1 hP))
  · exact n.isReindexed_outerEnds.isAtEnds (Sum.rec (fun _ => .rfl) fun _ => .rfl)
      (hue.inFrames hv n.metric_eq_one)
  · exact n.isReindexed_leftEnds.isAtEnds (Sum.rec (fun _ => .rfl) fun _ => .rfl) hue'
  · exact n.isReindexed_rightEnds.isAtEnds (Sum.rec (fun _ => .rfl) fun _ => .rfl) hue''

end FurtherProofs.Orbifold
