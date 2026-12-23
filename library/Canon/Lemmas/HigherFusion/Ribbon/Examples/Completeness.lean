import Canon.Lemmas.HigherFusion.Ribbon.Examples.Calculus
import Canon.Lemmas.HigherFusion.Ribbon.Examples.Cup
import Canon.Lemmas.HigherFusion.Ribbon.Examples.GapSheets
import Canon.Lemmas.HigherFusion.Ribbon.Examples.SheetSplitting

/-!
# The ribbon category of a group is complete

The pictures of a cell with one gap have the element of flat data at the middle height.  Flat data
are stretched until they lie near the points over the centres of the gaps and cut into their parts
near these points, each of which is one sheet over one gap.  So a natural family of labellings that
vanishes at the identity vanishes.

## Main results

* `HigherFusion.GroupExample.IsNatural.eq_zero`: natural families are determined at the identity.
* `HigherFusion.GroupExample.isWeakEquivalence_reindex_ribbon`: the values of the ribbon category of
  a group on framed pictures are right Kan extended from the operators.
-/

open Set Filter Topology CategoryTheory HigherBord HigherCat

noncomputable section

namespace HigherFusion.GroupExample

variable {A : Type} [AddCommGroup A] {K : Cell}

/-- Flat data have the element zero for a natural family vanishing at the identity. -/
theorem IsNatural.squareValue_eq_zero {δ : Family A K} (h : IsNatural δ)
    (h1 : ∀ P Q, (δ K (𝟙 _)).1 P Q = 0) (D : FlatSheets K) : squareValue δ D = 0 := by
  set k := D.vertex
  set Z := D.finite_centred.toFinset
  have hZ : ∀ p, p ∈ Z ↔ p ∈ D.centred := fun p => Set.Finite.mem_toFinset _
  -- the neighbourhood of a centred point on which the gap and the height are those of the point
  let S : (Fin 2 → ℝ) → Set (Fin 2 → ℝ) := fun p => {x | x ∈ D.U ∧
    (K.gapMiddle k (D.φ x) = K.gapMiddle k (D.φ p) ∧
      K.gapRadius k (D.φ x) = K.gapRadius k (D.φ p)) ∧ D.height x = D.height p}
  have hS : ∀ p ∈ D.centred, ∀ᶠ ρ in 𝓝[>] (0 : ℝ), Metric.ball p ρ ⊆ S p := fun p hp => by
    have hev : S p ∈ 𝓝 p := inter_mem (D.isOpen.mem_nhds hp.1)
      (inter_mem (D.eventually_gapMiddle_eq hp.1) (D.eventually_height_eq hp.1))
    obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.1 hev
    filter_upwards [nhdsWithin_le_nhds (eventually_lt_nhds hr)] with ρ hρ
    exact (Metric.ball_subset_ball hρ.le).trans hsub
  obtain ⟨ρ, ⟨hsep, hball⟩, hρ⟩ := (((exists_separation D.finite_centred).and
    (D.finite_centred.eventually_all.2 hS)).and self_mem_nhdsWithin).exists
  obtain ⟨κ, hκ, hsub⟩ := D.exists_shrink_subset (O := ⋃ p ∈ Z, Metric.ball p ρ)
    (isOpen_biUnion fun _ _ => Metric.isOpen_ball)
    fun p hp => mem_biUnion ((hZ p).2 hp) (Metric.mem_ball_self hρ)
  rw [← h.squareValue_shrink D hκ]
  refine h.squareValue_eq_zero_of_balls Z hρ (fun p hp => D.mem_gap p ((hZ p).1 hp).1)
    (fun p hp q hq => hsep p ((hZ p).1 hp) q ((hZ q).1 hq)) _ (fun x hx => ?_) ?_
  · exact hsub κ le_rfl x hx.1 fun i => by simpa [FlatSheets.factor] using hx.2 i
  intro p hp V hV hV' hpart
  replace hp := (hZ p).1 hp
  set E := (D.shrink hκ).restrict V hV hV'
  have hEU : ∀ x ∈ E.U, x ∈ D.U ∧ x ∈ Metric.ball p ρ ∧
      ∀ i, κ * |D.φ x i - K.gapMiddle k (D.φ x) i| < K.gapRadius k (D.φ x) i := fun x hx => by
    obtain ⟨hx1, hx2⟩ := hpart.le hx
    exact ⟨hx1.1, hx2, fun i => by simpa [FlatSheets.factor] using hx1.2 i⟩
  have hφ : ∀ x, E.φ x = fun i => K.gapMiddle k (D.φ x) i +
      κ * (D.φ x i - K.gapMiddle k (D.φ x) i) := fun x => funext fun i => by
    simp [E, FlatSheets.restrict, FlatSheets.shrink, FlatFamily.atTime, FlatSheets.shrinkFamily,
      FlatSheets.shrinkMap, FlatSheets.factor, k]
  obtain ⟨q, hq⟩ := D.exists_inGap hp.1
  obtain ⟨j, hj⟩ := D.inSlab p hp.1
  have hEq : ∀ x ∈ E.U, K.InGap q (E.φ x) (ExtSimplex.vertex k) := fun x hx => by
    obtain ⟨-, hxb, hlt⟩ := hEU x hx
    obtain ⟨hm, hr⟩ := (hball p hp hxb).2.1
    refine hq.inGap_iff.2 fun i => ?_
    rw [hφ x, ← hm, ← hr]
    simp only [add_sub_cancel_left, abs_mul, abs_of_nonneg (zero_le_one.trans hκ)]
    exact hlt i
  have hEj : ∀ x ∈ E.U, E.height x = K.slabHeight j (ExtSimplex.vertex k) := fun x hx => by
    obtain ⟨hxU, hxb, -⟩ := hEU x hx
    have hh := (hball p hp hxb).2.2
    rw [← Cell.slabMiddle_eq (z := D.height p) (by simpa [targetPoint, Fin.snoc, k] using hj), ← hh]
    simp [E, FlatSheets.restrict, FlatSheets.shrink, FlatFamily.atTime, FlatSheets.shrinkFamily,
      FlatSheets.slideHeight, k]
  rw [squareValue_toSquare δ E q j hEq hEj]
  obtain ⟨hn, hn1⟩ := h.pullback_gapPicture h1 q k j
  have hhalf : ∀ i, E.halfWidth q i ≠ 0 := fun i => (E.halfWidth_pos q i).ne'
  have hpE : p ∈ E.U := by
    refine hpart.ge ⟨⟨hp.1, fun i => ?_⟩, Metric.mem_ball_self hρ⟩
    change FlatSheets.factor κ (1 : unitInterval) * |D.φ p i - K.gapMiddle k (D.φ p) i| < _
    rw [← congrFun hp.2 i, sub_self, abs_zero, mul_zero, hq.gapMiddle_eq.2]
    exact E.halfWidth_pos q i
  obtain ⟨a, ha, -⟩ := hn.exists_linearValue (E.toSquare q j hEq hEj) (p := p) hpE
    (funext fun i => by
      change (E.φ p i - K.gapCentre q (ExtSimplex.vertex k) i) / E.halfWidth q i = 0
      rw [← hq.gapMiddle_eq.1, hφ p, ← hp.2]
      simp)
    fun x hx hx0 => by
      obtain ⟨hxU, hxb, -⟩ := hEU x hx
      have hm := (hball p hp hxb).2.1.1
      have hxc : x ∈ D.centred := ⟨hxU, funext fun i => by
        have h0 : (E.φ x i - K.gapCentre q (ExtSimplex.vertex k) i) / E.halfWidth q i = 0 :=
          congrFun hx0 i
        rw [div_eq_zero_iff, or_iff_left (hhalf i), sub_eq_zero, ← hq.gapMiddle_eq.1, ← hm,
          hφ x] at h0
        simp only [add_eq_left, mul_eq_zero, (zero_lt_one.trans_le hκ).ne', false_or,
          sub_eq_zero] at h0
        exact h0⟩
      by_contra hne
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
      linarith [hsep x hxc p hp i hi, abs_apply_sub_lt_of_mem_ball hxb i]
  exact ha.trans (hn.linearValue_zero hn1 a)

/-- A natural family of labellings vanishing at the identity vanishes. -/
theorem IsNatural.eq_zero {δ : Family A K} (h : IsNatural δ) (h1 : ∀ P Q, (δ K (𝟙 _)).1 P Q = 0)
    (J : Cell) (f : FramedPictureCell.mk J ⟶ FramedPictureCell.mk K) (P Q : J.GridPoint) :
    (δ J f).1 P Q = 0 := by
  by_cases hd : ∃ i, Q i ≤ P i
  · exact (δ J f).2.1 P Q hd
  · push Not at hd
    rw [← h.value_ofCorners 0 P Q hd 0 f, ← h.squareValue_straighten]
    exact h.squareValue_eq_zero h1 _

/-- The values of the ribbon category of a group on framed pictures are right Kan extended from the
operators. -/
theorem isWeakEquivalence_reindex_ribbon (K : FramedPictureCell) :
    IsWeakEquivalence (coherentNat.reindex BoxCell.toFramed.op
      (yoneda.obj K ⋙ SimplicialObject.const Type)
      (FramedPictureCell.incl.op ⋙ (ribbon A).G)) :=
  isWeakEquivalence_reindex_of_forall_eq_zero (fun _ _ h h1 => h.eq_zero h1) K

end HigherFusion.GroupExample
