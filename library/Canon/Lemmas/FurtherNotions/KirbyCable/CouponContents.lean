/-
The contents of the cube of a coupon, with the ends of the boxes at its legs.
-/
import Canon.Lemmas.FurtherNotions.KirbyCable.Ends

/-!
# The contents of the cube of a coupon

Near a coupon a ribbon is split into two parallel ribbons, and a box along the ribbon begins there.
The contents of the cube of the coupon consist of a part outside the boxes and of the ends of the
boxes.

## Main results

* `FurtherNotions.KirbyCable.eq_outside_inside`: the contents of the cube of a coupon.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB
open FurtherNotions.KirbyPlug FurtherNotions.CubeReplace FurtherNotions.KirbyValue
open scoped ContDiff Topology

noncomputable section

namespace FurtherNotions.KirbyCable

/-- The coordinates of the end of a box are differentiable. -/
theorem differentiable_endMap (e up : Bool) (y η ε : ℝ) : Differentiable ℝ (endMap e up y η ε) := by
  unfold endMap
  fun_prop

/-- The points of the middle plane of the cube in the lowest or the highest third belong to the part
near that end. -/
theorem mem_endPart {e : Bool} {y h : ℝ} (hy : y ∈ Icc (0 : ℝ) 1)
    (hh : h ∈ (if e then Icc (2 / 3) 1 else Icc 0 (1 / 3) : Set ℝ)) :
    ((1 / 2 : ℝ), y, h) ∈ endPart e := by
  cases e
  · obtain ⟨h1, h2⟩ := hh
    refine ⟨⟨⟨by norm_num, hy.1, h1⟩, ⟨by norm_num, hy.2, h2.trans (by norm_num)⟩⟩, ?_⟩
    show 1 * (h - 0) ≤ 1 / 3
    linarith
  · obtain ⟨h1, h2⟩ := hh
    refine ⟨⟨⟨by norm_num, hy.1, le_trans (by norm_num) h1⟩, ⟨by norm_num, hy.2, h2⟩⟩, ?_⟩
    show -1 * (h - 1) ≤ 1 / 3
    linarith

/-- The ends of boxes along a ribbon lie in the unit cube. -/
theorem endMap_mem {e up : Bool} {y η ε : ℝ} (hη : 0 ≤ η) (hε : ε ∈ Icc (0 : ℝ) 1)
    (hy : endRange (xor e up) y η ⊆ Icc 0 1) {q : ℝ × ℝ × ℝ} (hq : q ∈ endPart e) :
    endMap e up y η ε q ∈ Icc (0 : ℝ × ℝ × ℝ) 1 := by
  obtain ⟨⟨⟨h1, h2, h3⟩, h4, h5, h6⟩, h7⟩ := hq
  simp only [Prod.fst_zero, Prod.snd_zero, Prod.fst_one, Prod.snd_one] at h1 h2 h3 h4 h5 h6
  have h8 : 0 ≤ outward (!e) * (q.2.2 - level e) := by
    cases e <;> simp [outward, level] <;> linarith
  have h9 : y + outward (xor e up) * (η * (q.2.1 - 3 / 4)) ∈ Icc (0 : ℝ) 1 := by
    refine hy ?_
    cases xor e up <;> simp only [endRange, outward, if_true, Bool.false_eq_true, if_false] <;>
      constructor <;> nlinarith
  have h10 : level (!up) + outward up * (1 / 6 + 5 / 2 * (outward (!e) * (q.2.2 - level e))) ∈
      Icc (0 : ℝ) 1 := by
    generalize outward (!e) * (q.2.2 - level e) = x at h7 h8
    cases up <;> simp only [outward, level, Bool.not_true, Bool.not_false, if_true,
      Bool.false_eq_true, if_false] <;> constructor <;> linarith
  have h11 : 1 / 2 + ε * (q.1 - 1 / 2) ∈ Icc (0 : ℝ) 1 := by
    constructor <;> nlinarith [hε.1, hε.2]
  exact ⟨⟨h11.1, h9.1, h10.1⟩, h11.2, h9.2, h10.2⟩

attribute [local instance] KirbyValue.rightRigidCategory

variable {N : ℕ}

/-- The figure at the end of a box lies in this end. -/
theorem armEnd_subset (e up : Bool) : (∀ z ∈ (armEnd N e up).1, z.1 ∈ endPart e) ∧
    ∀ w ∈ (armEnd N e up).2, range w.1 ⊆ endPart e := by
  have key : ∀ {y : ℝ} {X : KirbyFeet N} {b : Bool} {J : Set ℝ}, y ∈ Icc (0 : ℝ) 1 →
      J ⊆ (if e then Icc (2 / 3) 1 else Icc 0 (1 / 3) : Set ℝ) →
        ∀ z ∈ (lineFigure y X b J).1, z.1 ∈ endPart e := by
    rintro y X b J hy hJ _ ⟨h, hh, -, -, -, -, -, rfl⟩
    exact mem_endPart hy (hJ hh)
  constructor
  · rintro z ((hz | hz) | hz)
    · refine key (by norm_num) ?_ z hz
      cases e
      exacts [Icc_subset_Icc le_rfl (by norm_num), Icc_subset_Icc (by norm_num) le_rfl]
    · rw [Prod.fst_iSup, iSup_eq_iUnion, mem_iUnion] at hz
      obtain ⟨i, hz⟩ := hz
      refine key ?_ ?_ z hz
      · fin_cases i <;> norm_num
      · cases e
        exacts [Icc_subset_Icc (by norm_num) le_rfl, Icc_subset_Icc le_rfl (by norm_num)]
    · exact hz.elim
  · rintro w ((hw | hw) | hw)
    · exact hw.elim
    · rw [Prod.snd_iSup, iSup_eq_iUnion, mem_iUnion] at hw
      obtain ⟨i, hw⟩ := hw
      exact hw.elim
    · obtain rfl := hw
      rintro _ ⟨q, rfl⟩
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := q.2
      show (if up then _ else _ : ℝ × ℝ × ℝ) ∈ endPart e
      cases up <;> cases e <;> refine mem_endPart ⟨?_, ?_⟩ ⟨?_, ?_⟩ <;> norm_num <;> linarith

variable {κ σ : Type*} {Θ : σ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {up : σ → Bool} {side : κ × Bool → σ}
  {y η : κ × Bool → ℝ} {ε : σ → ℝ} {Ψ : κ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}

/-- **The contents of the cube of a coupon.** -/
theorem eq_outside_inside {S : Set σ} {K : Set (ℝ × ℝ × ℝ)} {T D rest : Figure (KirbyFeet N)}
    (hΘ : ∀ s ∈ S, Differentiable ℝ (Θ s)) (hinj : ∀ s ∈ S, InjOn (Θ s) (Icc 0 1))
    (hdisj : S.Pairwise fun s s' => Disjoint (Θ s '' Icc 0 1) (Θ s' '' Icc 0 1))
    (hΨ : ∀ x ∈ side ⁻¹' S, ∀ q ∈ endPart x.2,
      Ψ x.1 =ᶠ[𝓝 q] Θ (side x) ∘ endMap x.2 (up (side x)) (y x) (η x) (ε (side x)))
    (hε : ∀ s ∈ S, ε s ∈ Ioc (0 : ℝ) 1)
    (hK : (⋃ k, Ψ k '' Icc 0 1) ∩ K = ⋃ x ∈ side ⁻¹' S, Ψ x.1 '' endPart x.2)
    {P Q : σ → Boundary (KirbyFeet N)} (hP : ∀ s ∈ S, (P s).IsCentred)
    (hQ : ∀ s ∈ S, (Q s).IsCentred) (hPQ : ∀ s ∈ S, IsSide (ι := {x // side x = s}) (up s)
      (fun x => x.1.2) (fun x => y x) (fun x => η x) (P s) (Q s)) {L : σ → List (ℝ × ℝ)}
    (hL : ∀ s ∈ S, ∀ x, x ∈ L s ↔ ∃ x', side x' = s ∧ x = endStrip (xor x'.2 (up s)) (y x') (η x'))
    (hrest : ∀ z ∈ rest.1, z.1 ∉ ⋃ k, Ψ k '' Icc 0 1)
    (hrest' : ∀ w ∈ rest.2, Disjoint (range w.1) (⋃ k, Ψ k '' Icc 0 1))
    (hD : inside K D = rest ⊔ ⨆ s ∈ S, (P s).cylinder.map (Θ s))
    (hT : T = rest ⊔ ⨆ s ∈ S, (if up s then splitFigure (P s) (Q s) (L s) (1 / 3) (2 / 3) else
      splitFigure (Q s) (P s) (L s) (1 / 3) (2 / 3)).map (Θ s)) :
    T = outside (⋃ k, Ψ k '' Icc 0 1) (inside K D) ⊔
      ⨆ x ∈ side ⁻¹' S, (armEnd N x.2 (xor x.2 (up (side x)))).map (Ψ x.1) := by
  set W := ⋃ k, Ψ k '' Icc 0 1 with hW
  have key : ∀ s ∈ S, (if up s then splitFigure (P s) (Q s) (L s) (1 / 3) (2 / 3) else
      splitFigure (Q s) (P s) (L s) (1 / 3) (2 / 3)).map (Θ s) =
        outside W ((P s).cylinder.map (Θ s)) ⊔ ⨆ i : {x // side x = s},
          (armEnd N i.1.2 (xor i.1.2 (up (side i.1)))).map (Ψ i.1.1) := by
    intro s hs
    have hmem : ∀ v ∈ (P s).cylinder.1, Θ s v.1 ∈ W ↔ v.1 ∈ ⋃ i : {x // side x = s},
        endMap i.1.2 (up s) (y i) (η i) (ε s) '' endPart i.1.2 := by
      intro v hv
      have h2 : v.1 ∈ Icc (0 : ℝ × ℝ × ℝ) 1 := by
        obtain ⟨a, ha, t, ht, -, -, -, -, -, rfl⟩ := hv
        have h3 := (P s).mem_openSquare a ha
        exact ⟨⟨h3.1.1.le, h3.2.1.le, ht.1⟩, h3.1.2.le, h3.2.2.le, ht.2⟩
      have h3 : Θ s v.1 ∈ K := by
        have h4 : (Θ s v.1, fderiv ℝ (Θ s) v.1 v.2.1, fderiv ℝ (Θ s) v.1 v.2.2.1, v.2.2.2) ∈
            (inside K D).1 := by
          rw [hD]
          refine Or.inr ?_
          simp only [Prod.fst_iSup, iSup_eq_iUnion, mem_iUnion]
          exact ⟨s, hs, v, hv, rfl⟩
        exact h4.2
      refine Iff.trans ⟨fun h4 => ?_, ?_⟩ mem_iUnion.symm
      · have h5 : Θ s v.1 ∈ ⋃ x ∈ side ⁻¹' S, Ψ x.1 '' endPart x.2 := hK ▸ ⟨h4, h3⟩
        obtain ⟨x, hx, q, hq, e⟩ := mem_iUnion₂.1 h5
        have h6 := (hΨ x hx q hq).eq_of_nhds
        have h7 := hPQ _ hx
        have h8 := endMap_mem (h7.width_pos ⟨x, rfl⟩).le (Ioc_subset_Icc_self (hε _ hx))
          ((h7.range_subset ⟨x, rfl⟩).trans Ioo_subset_Icc_self) hq
        by_cases hxs : side x = s
        · subst hxs
          exact ⟨⟨x, rfl⟩, q, hq, hinj _ hs h8 h2 (h6.symm.trans e)⟩
        · exact (disjoint_left.1 (hdisj hx hs hxs) ⟨_, h8, h6.symm.trans e⟩ ⟨_, h2, rfl⟩).elim
      · rintro ⟨⟨x, rfl⟩, q, hq, e⟩
        exact mem_iUnion.2 ⟨x.1, q, hq.1, by rw [(hΨ x hs q hq).eq_of_nhds, ← e]; rfl⟩
    rw [(hPQ s hs).splitFigure_eq (hP s hs) (hQ s hs) (hε s hs) (L := L s) fun x => by
      rw [hL s hs]
      simp, Figure.map_sup, Figure.map_iSup]
    refine congrArg₂ (· ⊔ ·) ?_ (iSup_congr fun i => ?_)
    · refine Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) ?_
      · rintro ⟨v, ⟨hv, hvE⟩, rfl⟩
        exact ⟨⟨v, hv, rfl⟩, fun h => hvE ((hmem v hv).1 h)⟩
      · rintro ⟨⟨v, hv, rfl⟩, hvW⟩
        exact ⟨v, ⟨hv, fun h => hvW ((hmem v hv).2 h)⟩, rfl⟩
      · simp [outside, Figure.map, Boundary.cylinder]
    · obtain ⟨x, rfl⟩ := i
      have h1 := armEnd_subset (N := N) x.2 (xor x.2 (up (side x)))
      rw [Figure.map_map (differentiable_endMap _ _ _ _ _) (hΘ _ hs)]
      exact Figure.map_congr (fun z hz => (hΨ x hs _ (h1.1 z hz)).symm)
        fun w hw q => (hΨ x hs _ (h1.2 w hw ⟨q, rfl⟩)).symm.eq_of_nhds
  have hout : outside W rest = rest := outside_eq_self hrest hrest'
  rw [hT, hD, outside_sup, hout, sup_assoc]
  refine congrArg (rest ⊔ ·) ?_
  rw [biSup_congr key]
  simp only [iSup_sup_eq, outside_iSup]
  refine congrArg _ (le_antisymm (iSup₂_le fun s hs => iSup_le fun i => ?_)
    (iSup₂_le fun x hx => ?_))
  · exact le_iSup₂_of_le (f := fun x (_ : x ∈ side ⁻¹' S) =>
      (armEnd N x.2 (xor x.2 (up (side x)))).map (Ψ x.1)) i.1 (by rwa [mem_preimage, i.2]) le_rfl
  · exact le_iSup₂_of_le (side x) hx (le_iSup_of_le ⟨x, rfl⟩ le_rfl)

end FurtherNotions.KirbyCable

end
