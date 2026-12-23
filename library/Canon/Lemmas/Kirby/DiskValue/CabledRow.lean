/-
Rows of vertical strands, some of which are doubled.
-/
import Canon.Lemmas.Kirby.DiskValue.CabledWindow

/-!
# Rows of doubled strands

In a row of vertical strands some strands have the colour of two strands.  Two strands side by side,
in opposite directions, take their places.

## Main results

* `Kirby.DiskValue.exists_isCabledRow`: the row with two strands in place of one.
* `Kirby.DiskValue.IsCabledRow.evalObj_eq`: both rows have the same object.
-/

open CategoryTheory MonoidalCategory Set Filter Metric
open RibbonGraphB hiding strands
open FurtherNotions FurtherNotions.CubeReplace FurtherNotions.KirbyCable FurtherNotions.KirbyPlug
open scoped Topology

noncomputable section

namespace Kirby.DiskValue

attribute [local instance] KirbyValue.rightRigidCategory

variable {N : ℕ} {κ : Type*} {δ : ℝ} {s : Set κ} {dir : κ → Bool} {y η : κ → ℝ}
  {P Q : Boundary (KirbyFeet N)}

/-- A product of bundles of strands is a bundle of strands. -/
theorem tensorList_eq_strands (L : List (KirbyFeet N)) :
    tensorList L = strands (L.map fun X => X.1.1).sum := by
  induction L with
  | nil => rfl
  | cons X L ih =>
    cases L with
    | nil => rfl
    | cons Y L =>
      change X ⊗ tensorList (Y :: L) = _
      rw [ih]
      rfl

/-- The object of a row is the bundle of all its strands. -/
theorem evalObj_eq_strands (P : Boundary (KirbyFeet N)) :
    P.evalObj = strands (∑ᶠ a ∈ P.pts, a.2.2.1.1.1) := by
  classical
  have h1 : P.pointList.Nodup := P.pairwise_pointList.imp fun {a b} h =>
    show a ≠ b from fun e => Boundary.Before.irrefl a (e ▸ h)
  have h2 : P.pts = P.pointList.toFinset := by
    ext a
    rw [List.coe_toFinset, mem_ofPred_eq, Boundary.mem_pointList]
  rw [Boundary.evalObj, tensorList_eq_strands, List.map_map, h2, finsum_mem_coe_finset,
    List.sum_toFinset _ h1]
  refine congrArg (fun L => strands (List.sum L)) (List.map_congr_left fun a _ => ?_)
  obtain ⟨p, v, X, d⟩ := a
  cases d <;> rfl

/-- Two strands in place of a bundle of two strands do not change the object of a row. -/
theorem IsCabledRow.evalObj_eq [Finite κ] (h : IsCabledRow δ s dir y η P Q) :
    Q.evalObj = P.evalObj := by
  obtain ⟨R, hR, hP, hQ⟩ := h.exists_rest
  have hs : s.Finite := s.toFinite
  have hRf : R.Finite := P.finite.subset (hP ▸ subset_union_left)
  -- the sum over the places of the doubled strands
  have key : ∀ (T : κ → Set ((ℝ × ℝ) × (ℝ × ℝ) × KirbyFeet N × Bool)),
      (∀ k ∈ s, (T k).Finite) → (∀ k ∈ s, ∀ a ∈ T k, a.1.2 ∈ endRange (dir k) (y k) (η k)) →
      (∀ k ∈ s, ∑ᶠ a ∈ T k, a.2.2.1.1.1 = 2) →
      ∑ᶠ a ∈ R ∪ ⋃ k ∈ s, T k, a.2.2.1.1.1 = ∑ᶠ a ∈ R, a.2.2.1.1.1 + ∑ᶠ k ∈ s, 2 := by
    intro T hT hTy h2
    rw [finsum_mem_union ?_ hRf (hs.biUnion hT), finsum_mem_biUnion ?_ hs hT,
      finsum_mem_congr rfl h2]
    · intro k hk l hl hkl
      exact disjoint_left.2 fun a ha hb =>
        (h.disjoint hk hl hkl).ne_of_mem (hTy k hk a ha) (hTy l hl a hb) rfl
    · refine disjoint_left.2 fun a ha hb => ?_
      obtain ⟨k, hk, hb⟩ := mem_iUnion₂.1 hb
      exact (hR a ha).2 k hk (hTy k hk a hb)
  have hmem := fun k hk => mem_endStrip (d := dir k) (y := y k) (h.width_pos k hk)
  have hsub := fun k hk => endStrip_subset (d := dir k) (y := y k) (h.width_pos k hk)
  rw [evalObj_eq_strands, evalObj_eq_strands, hP, hQ, key _ _ _ _, key _ _ _ _]
  · exact fun k _ => finite_singleton _
  · rintro k hk _ rfl
    exact hsub k hk (hmem k hk).1
  · intro k _
    rw [finsum_mem_singleton]
    rfl
  · exact fun k _ => toFinite _
  · rintro k hk _ (rfl | rfl)
    exacts [hsub k hk (hmem k hk).1, hsub k hk (hmem k hk).2]
  · intro k _
    rw [finsum_mem_pair]
    · rfl
    · intro h4
      have h5 := congrArg (fun a => a.2.2.2) h4
      cases h6 : dir k <;> simp [h6] at h5

/-- **A row with two strands in place of some bundles of two strands.** -/
theorem exists_isCabledRow [Finite κ] {μ : κ → ℝ} {ρ : ℝ} (hP : P.IsCentred)
    (hPδ : ∀ a ∈ P.pts, a.1.2 ∈ Ioo δ (1 - δ) ∧ |a.1.2 - 1 / 2| < ρ) (hμ : ∀ k ∈ s, 0 < μ k)
    (hy : InjOn y s) (hs : ∀ k ∈ s, ((1 / 2, y k), (1, 0), strands 2, dir k) ∈ P.pts) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀, ∃ Q : Boundary (KirbyFeet N), Q.IsCentred ∧
      IsCabledRow δ s dir y (fun k => 2 * ε * μ k) P Q ∧ (∀ a ∈ Q.pts, |a.1.2 - 1 / 2| < ρ) ∧
      Q.pts = {a ∈ P.pts | ∀ k ∈ s, a.1.2 ≠ y k} ∪
        ⋃ k ∈ s, {((1 / 2, y k), (1, 0), strands 1, dir k),
          ((1 / 2, y k - outward (dir k) * (ε * μ k)), (1, 0), strands 1, !dir k)} := by
  -- the places near a doubled strand
  have h1 : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ k, k ∈ s → ∀ p, |p - y k| ≤ r →
      (p ∈ Ioo δ (1 - δ) ∧ p ∈ Ioo (0 : ℝ) 1 ∧ |p - 1 / 2| < ρ) ∧
        ∀ a ∈ P.pts, a.1.2 ≠ y k → a.1.2 ≠ p := by
    refine eventually_all.2 fun k => ?_
    by_cases hk : k ∈ s
    swap
    · exact .of_forall fun r h => absurd h hk
    have h2 := hPδ _ (hs k hk)
    have h3 : ∀ᶠ p in 𝓝 (y k), (p ∈ Ioo δ (1 - δ) ∧ p ∈ Ioo (0 : ℝ) 1 ∧ |p - 1 / 2| < ρ) ∧
        ∀ a ∈ P.pts, a.1.2 ≠ y k → a.1.2 ≠ p := by
      refine .and (.and (isOpen_Ioo.mem_nhds h2.1)
        (.and (isOpen_Ioo.mem_nhds (P.mem_openSquare _ (hs k hk)).2) ?_)) ?_
      · exact ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) h2.2
      · refine (eventually_all_finite P.finite).2 fun a _ => ?_
        by_cases h : a.1.2 = y k
        · exact .of_forall fun p h' => absurd h h'
        · exact (eventually_ne_nhds (Ne.symm h)).mono fun p hp _ => Ne.symm hp
    obtain ⟨r, hr, h3⟩ := Metric.eventually_nhds_iff_ball.1 h3
    filter_upwards [Ioo_mem_nhdsGT hr] with r' hr' _ p hp
    exact h3 p (mem_ball.2 (hp.trans_lt hr'.2))
  obtain ⟨r, hr, hr0⟩ := (h1.and self_mem_nhdsWithin).exists
  have hr0 : 0 < r := hr0
  have h2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ k, 3 * (ε * μ k) < r := by
    refine eventually_all.2 fun k => nhdsWithin_le_nhds ?_
    exact ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simpa)
  obtain ⟨ε₀, hε₀, h2⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h2
  refine ⟨ε₀, hε₀, fun ε hε => ?_⟩
  have hη : ∀ k ∈ s, 0 < 2 * ε * μ k := fun k hk => mul_pos (by linarith [hε.1]) (hμ k hk)
  have h3 : ∀ k ∈ s, ∀ p ∈ endRange (dir k) (y k) (2 * ε * μ k), |p - y k| ≤ r / 2 := by
    intro k hk p hp
    have h4 := h2 hε k
    have h5 := hη k hk
    have h6 : |p - y k| ≤ 3 / 4 * (2 * ε * μ k) := by
      cases h : dir k <;>
        simp only [h, endRange, if_true, if_false, Bool.false_eq_true, mem_Icc] at hp <;>
        exact abs_le.2 ⟨by linarith, by linarith⟩
    linarith
  have h4 : ∀ k ∈ s, ∀ p ∈ endRange (dir k) (y k) (2 * ε * μ k),
      (p ∈ Ioo δ (1 - δ) ∧ p ∈ Ioo (0 : ℝ) 1 ∧ |p - 1 / 2| < ρ) ∧
        ∀ a ∈ P.pts, a.1.2 ≠ y k → a.1.2 ≠ p := fun k hk p hp =>
    hr k hk p ((h3 k hk p hp).trans (by linarith))
  have h5 : s.Pairwise fun k l => Disjoint (endRange (dir k) (y k) (2 * ε * μ k))
      (endRange (dir l) (y l) (2 * ε * μ l)) := by
    intro k hk l hl hkl
    refine disjoint_left.2 fun p hp hp' => ?_
    refine (hr k hk (y l) ?_).2 _ (hs l hl) (fun h => hkl (hy hk hl h.symm)) rfl
    have h6 := abs_le.1 (h3 k hk p hp)
    have h7 := abs_le.1 (h3 l hl p hp')
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hmem : ∀ k ∈ s, ∀ a ∈ ({((1 / 2, y k), (1, 0), strands 1, dir k),
      ((1 / 2, y k - outward (dir k) * (ε * μ k)), (1, 0), strands 1, !dir k)} :
        Set ((ℝ × ℝ) × (ℝ × ℝ) × KirbyFeet N × Bool)),
      (a.1.1 = 1 / 2 ∧ a.2.1 = (1, 0)) ∧ a.1.2 ∈ endRange (dir k) (y k) (2 * ε * μ k) := by
    intro k hk a ha
    have h6 := mem_endStrip (d := dir k) (y := y k) (hη k hk)
    rw [show 2 * ε * μ k / 2 = ε * μ k by ring] at h6
    obtain rfl | rfl := ha
    exacts [⟨⟨rfl, rfl⟩, endStrip_subset (hη k hk) h6.1⟩,
      ⟨⟨rfl, rfl⟩, endStrip_subset (hη k hk) h6.2⟩]
  have hR : ∀ a ∈ {a ∈ P.pts | ∀ k ∈ s, a.1.2 ≠ y k}, ∀ k ∈ s,
      a.1.2 ∉ endRange (dir k) (y k) (2 * ε * μ k) := fun a ha k hk h =>
    (h4 k hk _ h).2 a ha.1 (ha.2 k hk) rfl
  let Q : Boundary (KirbyFeet N) :=
    { pts := {a ∈ P.pts | ∀ k ∈ s, a.1.2 ≠ y k} ∪
        ⋃ k ∈ s, {((1 / 2, y k), (1, 0), strands 1, dir k),
          ((1 / 2, y k - outward (dir k) * (ε * μ k)), (1, 0), strands 1, !dir k)}
      finite := (P.finite.subset fun a ha => ha.1).union
        (s.toFinite.biUnion fun k _ => toFinite _)
      mem_openSquare := by
        rintro a (ha | ha)
        · exact P.mem_openSquare a ha.1
        · obtain ⟨k, hk, ha⟩ := mem_iUnion₂.1 ha
          obtain ⟨⟨h6, -⟩, h7⟩ := hmem k hk a ha
          exact ⟨by rw [h6]; norm_num, (h4 k hk _ h7).1.2.1⟩
      framing_ne_zero := by
        rintro a (ha | ha)
        · exact P.framing_ne_zero a ha.1
        · obtain ⟨k, hk, ha⟩ := mem_iUnion₂.1 ha
          rw [(hmem k hk a ha).1.2]
          simp
      position_injective := by
        rintro a (ha | ha) b (hb | hb) hab
        · exact P.position_injective a ha.1 b hb.1 hab
        · obtain ⟨k, hk, hb⟩ := mem_iUnion₂.1 hb
          exact absurd (hab ▸ (hmem k hk b hb).2) (hR a ha k hk)
        · obtain ⟨k, hk, ha⟩ := mem_iUnion₂.1 ha
          exact absurd (hab ▸ (hmem k hk a ha).2) (hR b hb k hk)
        · obtain ⟨k, hk, ha⟩ := mem_iUnion₂.1 ha
          obtain ⟨l, hl, hb⟩ := mem_iUnion₂.1 hb
          obtain rfl : k = l := by
            by_contra hkl
            exact (h5 hk hl hkl).ne_of_mem (hmem k hk a ha).2 (hmem l hl b hb).2 (by rw [hab])
          have h6 : outward (dir k) * (ε * μ k) ≠ 0 := by
            have h7 := hη k hk
            cases dir k <;> simp only [outward, if_true, if_false, Bool.false_eq_true] <;>
              intro h8 <;> linarith
          obtain rfl | rfl := ha <;> obtain rfl | rfl := hb
          · rfl
          · exact absurd (congrArg Prod.snd hab.symm) (by simpa using h6)
          · exact absurd (congrArg Prod.snd hab) (by simpa using h6)
          · rfl }
  refine ⟨Q, ?_, ⟨hη, fun k hk p hp => (h4 k hk p hp).1.1, h5,
    {a ∈ P.pts | ∀ k ∈ s, a.1.2 ≠ y k}, fun a ha => ⟨(hPδ a ha.1).1, hR a ha⟩, ?_, ?_⟩, ?_, rfl⟩
  · rintro a (ha | ha)
    · exact hP a ha.1
    · obtain ⟨k, hk, ha⟩ := mem_iUnion₂.1 ha
      exact (hmem k hk a ha).1
  · ext a
    constructor
    · intro ha
      by_cases h : ∀ k ∈ s, a.1.2 ≠ y k
      · exact .inl ⟨ha, h⟩
      · push Not at h
        obtain ⟨k, hk, h⟩ := h
        exact .inr (mem_iUnion₂.2 ⟨k, hk, P.position_injective _ ha _ (hs k hk)
          (Prod.ext (hP a ha).1 h)⟩)
    · rintro (ha | ha)
      · exact ha.1
      · obtain ⟨k, hk, rfl⟩ := mem_iUnion₂.1 ha
        exact hs k hk
  · simp only [Q, show ∀ k, 2 * ε * μ k / 2 = ε * μ k from fun k => by ring]
  · rintro a (ha | ha)
    · exact (hPδ a ha.1).2
    · obtain ⟨k, hk, ha⟩ := mem_iUnion₂.1 ha
      exact (h4 k hk _ (hmem k hk a ha).2).1.2.2

end Kirby.DiskValue

end
