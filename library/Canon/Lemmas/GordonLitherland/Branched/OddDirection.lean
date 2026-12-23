/-
The odd direction over the side region of a branched double cover.
-/
import Canon.Lemmas.GordonLitherland.Branched.CutSides
import Canon.Lemmas.GordonLitherland.Branched.Sheets

/-!
# The odd direction

A double cover of the ball branched along a pushed surface exchanges its two sheets across the
cut: otherwise one sheet would extend to a section off the pushed surface near one of its points.
So the unit vector
from the nearest-point retraction to the point of `ℝ³` under a point, taken with opposite signs
on the two sheets, extends continuously over the cut.

## Main definitions

* `Knot.GordonLitherland.IsOddDirection F f δ p π s e`: `e` is this direction.

## Main results

* `Knot.GordonLitherland.exists_isOddDirection`.
* `Knot.GordonLitherland.IsOddDirection.tendsto_lift`: a map into the cover is continuous where
  its projection and its odd direction are.
-/

open scoped Topology InnerProductSpace
open Set Metric Filter

noncomputable section

namespace Knot.GordonLitherland

variable {M : Type*} [TopologicalSpace M] {F C : Set E3} {f : E3 → ℝ} {δ : ℝ} {p : E3 → E3}
  {π : M → E4} {s : Fin 2 → E4 → M} {B' : Set E4}

/-- Near a point off the branch set the cover has two continuous sections. -/
theorem IsBranchedCover.exists_sections (hπ : IsBranchedCover B' π) {y : E4}
    (hy : y ∈ closedBall (0 : E4) 1 \ B') :
    ∃ Ω ∈ 𝓝 y, ∃ t : Fin 2 → E4 → M,
      (∀ j, ContinuousOn (t j) (Ω ∩ (closedBall 0 1 \ B'))) ∧
      (∀ j, ∀ z ∈ Ω ∩ (closedBall 0 1 \ B'), π (t j z) = z) ∧
      (∀ z ∈ Ω ∩ (closedBall 0 1 \ B'), t 0 z ≠ t 1 z) ∧
      ∀ q, π q ∈ Ω ∩ (closedBall 0 1 \ B') → ∃ j, q = t j (π q) := by
  classical
  set Y := closedBall (0 : E4) 1 \ B' with hY
  set I := Y.restrictPreimage π ⁻¹' {(⟨y, hy⟩ : Y)}
  obtain ⟨hdisc, U, hyU, hU, -, H, hH⟩ := hπ.isCoveringMap ⟨y, hy⟩
  obtain ⟨Ω, hΩ, rfl⟩ := isOpen_induced_iff.1 hU
  have hcard : Nat.card I = 2 := by
    rw [← hπ.natCard_fiber y hy]
    exact Nat.card_congr
      { toFun := fun q => ⟨q.1.1, congrArg Subtype.val q.2⟩
        invFun := fun q => ⟨⟨q.1, by rw [mem_preimage, show π q.1 = y from q.2]; exact hy⟩,
          Subtype.ext q.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have : Finite I := Nat.finite_of_card_ne_zero (by omega)
  obtain ⟨E⟩ : Nonempty (Fin 2 ≃ I) := ⟨(Finite.equivFinOfCardEq hcard).symm⟩
  obtain ⟨q₀, -⟩ := hπ.exists_eq hy.1
  set t : Fin 2 → E4 → M := fun j z =>
    if hz : z ∈ Ω ∩ Y then (H.symm (⟨⟨z, hz.2⟩, hz.1⟩, E j)).1.1 else q₀ with ht
  have htv : ∀ j z (hz : z ∈ Ω ∩ Y), t j z = (H.symm (⟨⟨z, hz.2⟩, hz.1⟩, E j)).1.1 :=
    fun j z hz => dif_pos hz
  have key : ∀ j z (hz : z ∈ Ω ∩ Y), π (t j z) = z := fun j z hz => by
    have e := congrArg Subtype.val (hH (H.symm (⟨⟨z, hz.2⟩, hz.1⟩, E j)))
    rw [Homeomorph.apply_symm_apply] at e
    rw [htv j z hz]
    exact e.symm
  refine ⟨Ω, hΩ.mem_nhds hyU, t, fun j => ?_, key, fun z hz he => ?_, fun q hq => ?_⟩
  · refine continuousOn_iff_continuous_domRestrict.2 ?_
    have : Continuous fun z : ↥(Ω ∩ Y) => (H.symm (⟨⟨z.1, z.2.2⟩, z.2.1⟩, E j)).1.1 := by fun_prop
    exact this.congr fun z => (htv j z.1 z.2).symm
  · rw [htv 0 z hz, htv 1 z hz] at he
    have h01 := congrArg Prod.snd (H.symm.injective (Subtype.ext (Subtype.ext he)))
    exact absurd (E.injective h01) (by decide)
  · set a : Y.restrictPreimage π ⁻¹' (Subtype.val ⁻¹' Ω) := ⟨⟨q, hq.2⟩, hq.1⟩
    refine ⟨E.symm (H a).2, ?_⟩
    rw [htv _ _ hq, Equiv.apply_symm_apply]
    have e : ((⟨⟨π q, hq.2⟩, hq.1⟩ : Subtype.val ⁻¹' Ω), (H a).2) = H a :=
      Prod.ext (Subtype.ext (hH a).symm) rfl
    rw [e, Homeomorph.symm_apply_apply]

/-- Over a connected set in the cut ball a continuous section is one of the sheets. -/
theorem IsSheets.exists_eqOn_sheet [T2Space M] (hs : IsSheets F f π s) {P : Set E4}
    (hP : IsPreconnected P) (hPU : P ⊆ cutBall F f) {t : E4 → M} (ht : ContinuousOn t P)
    (hπt : ∀ z ∈ P, π (t z) = z) : ∃ i, EqOn t (s i) P := by
  have hcl : ∀ i : Fin 2, ∃ K, IsClosed K ∧ ∀ z ∈ P, z ∈ K ↔ t z = s i z := fun i => by
    obtain ⟨K, hK, he⟩ := continuousOn_iff_isClosed.1
      (ht.prodMk ((hs.continuousOn i).mono fun z hz => Or.inl (hPU hz))) _ isClosed_diagonal
    refine ⟨K, hK, fun z hz => ?_⟩
    have := Set.ext_iff.1 he z
    simp only [mem_inter_iff, hz, and_true, mem_preimage, mem_diagonal_iff] at this
    exact this.symm
  choose K hK hKe using hcl
  have hor : ∀ z ∈ P, t z = s 0 z ∨ t z = s 1 z := fun z hz => by
    obtain ⟨i, hi⟩ := hs.exists_eq (t z) (by rw [hπt z hz]; exact hPU hz)
    rw [hπt z hz] at hi
    fin_cases i
    exacts [Or.inl hi, Or.inr hi]
  rcases isPreconnected_iff_subset_of_disjoint_closed.1 hP (K 0) (K 1) (hK 0) (hK 1)
    (fun z hz => (hor z hz).imp (hKe 0 z hz).2 (hKe 1 z hz).2)
    (eq_empty_of_forall_notMem fun z hz => hs.ne_of_mem z (hPU hz.1)
      (((hKe 0 z hz.1).1 hz.2.1).symm.trans ((hKe 1 z hz.1).1 hz.2.2))) with h | h
  · exact ⟨0, fun z hz => (hKe 0 z hz).1 (h hz)⟩
  · exact ⟨1, fun z hz => (hKe 1 z hz).1 (h hz)⟩

/-- The unit displacement with opposite signs on the two sheets. -/
def sheetDirection (p : E3 → E3) (π : M → E4) (s : Fin 2 → E4 → M) (q : M) : E3 :=
  open scoped Classical in
  if q = s 0 (π q) then unitDisplacement p (π q) else -unitDisplacement p (π q)

/-- The sign on a sheet. -/
theorem IsSheets.sheetDirection_eq (hs : IsSheets F f π s) {q : M} (hq : π q ∈ cutBall F f)
    {i : Fin 2} (hi : q = s i (π q)) :
    sheetDirection p π s q = (-1 : ℝ) ^ (i : ℕ) • unitDisplacement p (π q) := by
  classical
  fin_cases i
  · simpa [sheetDirection] using fun h => absurd hi h
  · have : q ≠ s 0 (π q) := fun h => hs.ne_of_mem _ hq (h.symm.trans hi)
    simp [sheetDirection, this]

/-- Over the cut ball the sheet direction is continuous. -/
theorem IsSheets.continuousOn_sheetDirection [T2Space M] (hs : IsSheets F f π s)
    (h : IsDepth F C f) (hF : IsCompact F) (hπ : IsBranchedCover (branchSet F f) π)
    (hr : IsNearestRetraction F δ p) :
    ContinuousOn (sheetDirection p π s) (π ⁻¹' (cutBall F f ∩ sideRegion F f δ p)) := by
  intro q hq
  obtain ⟨i, hi⟩ := hs.exists_eq q hq.1
  have hu : ContinuousOn (unitDisplacement p) (cutBall F f ∩ sideRegion F f δ p) := by
    obtain ⟨-, hrc⟩ := continuousOn_radialPoint
    have h1 : ContinuousOn radialPoint (cutBall F f ∩ sideRegion F f δ p) := hrc.mono fun z hz => by
      obtain ⟨-, -, -, h3, he⟩ := radialPoint_of_mem_sideRegion hz.2
      exact ⟨h3, by rw [he]; exact apply_three_smul_stereoInv_ne h3 _⟩
    have h2 : ContinuousOn (fun z => radialPoint z - p (radialPoint z))
        (cutBall F f ∩ sideRegion F f δ p) :=
      h1.sub (hr.continuousOn.comp h1 fun z hz => (radialPoint_of_mem_sideRegion hz.2).1)
    refine (h2.norm.inv₀ fun z hz => norm_ne_zero_iff.2 fun h0 => ?_).smul h2
    refine (hr.mem_cutBall_iff h hz.2).1 hz.1 ?_
    rw [sub_eq_zero.1 h0]
    exact hr.mem _ (radialPoint_of_mem_sideRegion hz.2).1
  have hc : ContinuousWithinAt (fun q' => (-1 : ℝ) ^ (i : ℕ) • unitDisplacement p (π q'))
      (π ⁻¹' (cutBall F f ∩ sideRegion F f δ p)) q :=
    ((hu.comp hπ.continuous.continuousOn fun _ h => h) q hq).const_smul ((-1 : ℝ) ^ (i : ℕ))
  refine hc.congr_of_eventuallyEq ?_ (hs.sheetDirection_eq hq.1 hi)
  filter_upwards [nhdsWithin_le_nhds ((hs.isOpen_sheet h hF hπ i).mem_nhds
    (show q ∈ {q | π q ∈ cutBall F f ∧ q = s i (π q)} from ⟨hq.1, hi⟩))] with q' hq'
  exact hs.sheetDirection_eq hq'.1 hq'.2

/-- The map `e` is the **odd direction**: the unit displacement with opposite signs on the two
sheets, continued over the cut. -/
structure IsOddDirection (F : Set E3) (f : E3 → ℝ) (δ : ℝ) (p : E3 → E3) (π : M → E4)
    (s : Fin 2 → E4 → M) (e : M → E3) : Prop where
  /-- It is continuous over the side region. -/
  continuousOn : ContinuousOn e (π ⁻¹' sideRegion F f δ p)
  /-- On the sheets it is the unit displacement with signs. -/
  eq_smul : ∀ i, ∀ y ∈ cutBall F f ∩ sideRegion F f δ p,
    e (s i y) = (-1 : ℝ) ^ (i : ℕ) • unitDisplacement p y
  /-- It is a unit vector. -/
  norm_eq : ∀ q, π q ∈ sideRegion F f δ p → ‖e q‖ = 1
  /-- It is normal to the surface at the foot. -/
  inner_eq : ∀ q, π q ∈ sideRegion F f δ p →
    ∀ w ∈ posTangentConeAt F (p (radialPoint (π q))), ⟪e q, w⟫_ℝ = 0
  /-- At the two points over one point it is opposite. -/
  eq_neg : ∀ q q', π q ∈ sideRegion F f δ p → π q' = π q → q' ≠ q → e q' = -e q

/-- At the point `y` of the cut the sheet direction has opposite unit normal limits at the two
points over `y`. -/
def HasOppositeLimits (F : Set E3) (f : E3 → ℝ) (p : E3 → E3) (π : M → E4)
    (s : Fin 2 → E4 → M) (y : E4) : Prop :=
  ∀ q q', π q = y → π q' = y → q ≠ q' → ∃ v : E3, ‖v‖ = 1 ∧
    (∀ w ∈ posTangentConeAt F (p (radialPoint y)), ⟪v, w⟫_ℝ = 0) ∧
    Tendsto (sheetDirection p π s) (𝓝[π ⁻¹' cutBall F f] q) (𝓝 v) ∧
    Tendsto (sheetDirection p π s) (𝓝[π ⁻¹' cutBall F f] q') (𝓝 (-v))

/-- At the point `y` of the cut the first sheet has a limit. -/
def HasSheetLimit (F : Set E3) (f : E3 → ℝ) (π : M → E4) (s : Fin 2 → E4 → M) (y : E4) : Prop :=
  ∃ q, π q = y ∧ Tendsto (s 0) (𝓝[cutBall F f] y) (𝓝 q)

/-- The side region misses the pushed surface. -/
theorem IsNearestRetraction.notMem_branchSet (hr : IsNearestRetraction F δ p) (h : IsDepth F C f)
    {y : E4} (hy : y ∈ sideRegion F f δ p) : y ∉ branchSet F f := by
  rintro ⟨x, hx, rfl⟩
  obtain ⟨x', -, h1, -, h0, he⟩ := hy
  obtain ⟨h2, rfl⟩ := smul_stereoInv_inj (h.pos_of_le hx le_rfl) h0.le he
  rw [hr.apply_self hx] at h1
  linarith

/-- Near a point of the cut one of the two holds, and not both. -/
theorem IsSheets.eventually_limits [T2Space M] (hs : IsSheets F f π s) (h : IsDepth F C f)
    (hπ : IsBranchedCover (branchSet F f) π) (hr : IsNearestRetraction F δ p)
    (hint : ∀ q ∈ F \ C, IsSurfaceAt F q) (hedge : ∀ q ∈ C, IsSurfaceWithEdgeAt F C q) {y : E4}
    (hy : y ∈ cutSet F f \ branchSet F f) :
    (∀ᶠ z in 𝓝[cutSet F f \ branchSet F f] y,
        HasSheetLimit F f π s z ∧ ¬HasOppositeLimits F f p π s z) ∨
      ∀ᶠ z in 𝓝[cutSet F f \ branchSet F f] y, HasOppositeLimits F f p π s z := by
  have hyY : y ∈ closedBall (0 : E4) 1 \ branchSet F f := ⟨h.cutSet_subset_closedBall hy.1, hy.2⟩
  obtain ⟨Ω, hΩ, t, htc, htπ, htne, hte⟩ := hπ.exists_sections hyY
  obtain ⟨Nb, P, N, ν, hNbo, hyNb, hsub, hνc, hP, hN, hPN, hνP, hνN, hcut⟩ :=
    hr.exists_sides h hint hedge hy hΩ
  set R := Nb ∩ closedBall (0 : E4) 1
  have hRY : ∀ z ∈ R, z ∈ Ω ∩ (closedBall 0 1 \ branchSet F f) := fun z hz =>
    ⟨(hsub hz).1, hz.2, hr.notMem_branchSet h (hsub hz).2⟩
  have hUR : Nb ∩ cutBall F f ⊆ R := fun z hz => ⟨hz.1, hz.2.1⟩
  have hPR : P ⊆ Nb ∩ cutBall F f := fun z hz => hPN.symm ▸ Or.inl hz
  have hNR : N ⊆ Nb ∩ cutBall F f := fun z hz => hPN.symm ▸ Or.inr hz
  have htc' : ∀ j, ContinuousOn (t j) R := fun j => (htc j).mono hRY
  obtain ⟨a, ha⟩ := hs.exists_eqOn_sheet hP (fun z hz => (hPR hz).2)
    ((htc' 0).mono (hPR.trans hUR)) (fun z hz => htπ 0 z (hRY z (hUR (hPR hz))))
  obtain ⟨b, hb⟩ := hs.exists_eqOn_sheet hN (fun z hz => (hNR hz).2)
    ((htc' 0).mono (hNR.trans hUR)) (fun z hz => htπ 0 z (hRY z (hUR (hNR hz))))
  have hindex : ∀ z ∈ R, z ∈ cutBall F f → ∀ k, t 0 z = s k z → ∀ j, t j z = s (k + j) z := by
    intro z hz hzc k hk j
    obtain ⟨i, hi⟩ := hs.exists_eq (t j z) (by rw [htπ j z (hRY z hz)]; exact hzc)
    rw [htπ j z (hRY z hz)] at hi
    fin_cases j
    · simpa using hk
    · have hik : i ≠ k := fun e => htne z (hRY z hz) ((e ▸ hk).trans hi.symm)
      rw [(by decide : ∀ i k : Fin 2, i ≠ k → i = k + 1) i k hik] at hi
      exact hi
  have hnear : {z | z ∈ Nb} ∈ 𝓝[cutSet F f \ branchSet F f] y :=
    nhdsWithin_le_nhds (hNbo.mem_nhds hyNb)
  have hzR : ∀ z ∈ Nb, z ∈ cutSet F f → z ∈ R := fun z hz hzc =>
    ⟨hz, h.cutSet_subset_closedBall hzc⟩
  rcases eq_or_ne a b with rfl | hab
  · -- the first sheet has a limit
    refine Or.inl ?_
    filter_upwards [hnear, self_mem_nhdsWithin] with z hz hzc
    have hzR' := hzR z hz hzc.1
    have hlim : Tendsto (s 0) (𝓝[cutBall F f] z) (𝓝 (t a z)) := by
      have h1 : Tendsto (t a) (𝓝[cutBall F f] z) (𝓝 (t a z)) :=
        (htc' a z hzR').tendsto.mono_left (le_inf inf_le_left (le_principal_iff.2
          (mem_of_superset (inter_mem_nhdsWithin _ (hNbo.mem_nhds hz)) fun w hw => hUR hw.symm)))
      refine h1.congr' ?_
      filter_upwards [inter_mem_nhdsWithin (cutBall F f) (hNbo.mem_nhds hz)] with w hw
      have hw0 : t 0 w = s a w := by
        rcases (hPN ▸ (hw.symm : w ∈ Nb ∩ cutBall F f) : w ∈ P ∪ N) with h' | h'
        exacts [ha h', hb h']
      rw [hindex w (hUR hw.symm) hw.1 a hw0 a, (by decide : ∀ a : Fin 2, a + a = 0)]
    refine ⟨⟨t a z, htπ a z (hRY z hzR'), hlim⟩, fun hopp => ?_⟩
    have hne : t a z ≠ t (a + 1) z := by
      intro e
      fin_cases a
      exacts [htne z (hRY z hzR') e, htne z (hRY z hzR') e.symm]
    obtain ⟨v, -, -, hv, -⟩ := hopp _ _ (htπ a z (hRY z hzR')) (htπ _ z (hRY z hzR')) hne
    obtain ⟨hzP, hzN, hnν, -⟩ := hcut z ⟨hz, hzc.1⟩
    have key : ∀ S ⊆ Nb ∩ cutBall F f, z ∈ closure S → ∀ c : ℝ,
        (∀ w ∈ S, unitDisplacement p w = c • ν w) → c • ν z = v := by
      intro S hS hzS c hc
      have : (𝓝[S] z).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hzS
      have hSU : S ⊆ cutBall F f := fun w hw => (hS hw).2
      have h1 : Tendsto (fun w => sheetDirection p π s (s 0 w)) (𝓝[S] z) (𝓝 v) :=
        hv.comp (tendsto_nhdsWithin_iff.2 ⟨hlim.mono_left (nhdsWithin_mono _ hSU),
          eventually_nhdsWithin_of_forall fun w hw => show π (s 0 w) ∈ cutBall F f by
            rw [hs.proj 0 w (Or.inl (hSU hw))]; exact hSU hw⟩)
      have h2 : Tendsto (fun w => c • ν w) (𝓝[S] z) (𝓝 (c • ν z)) :=
        ((hνc z hzR').tendsto.mono_left (nhdsWithin_mono _ (hS.trans hUR))).const_smul c
      refine tendsto_nhds_unique h2 (h1.congr' (eventually_nhdsWithin_of_forall fun w hw => ?_))
      have hw := hSU hw
      rw [hs.sheetDirection_eq (i := 0) (by rw [hs.proj 0 w (Or.inl hw)]; exact hw)
        (by rw [hs.proj 0 w (Or.inl hw)]), hs.proj 0 w (Or.inl hw)]
      simp [hc w ‹_›]
    have hp1 := key P hPR hzP 1 fun w hw => by rw [one_smul, hνP w hw]
    have hn1 := key N hNR hzN (-1) fun w hw => by rw [neg_one_smul, hνN w hw]
    rw [one_smul] at hp1
    rw [neg_one_smul, ← hp1, neg_eq_iff_add_eq_zero, ← two_smul ℝ, smul_eq_zero] at hn1
    simp [hn1.resolve_left two_ne_zero] at hnν
  · -- the limits are opposite
    refine Or.inr ?_
    filter_upwards [hnear, self_mem_nhdsWithin] with z hz hzc
    have hzR' := hzR z hz hzc.1
    obtain ⟨-, -, hnν, hperp⟩ := hcut z ⟨hz, hzc.1⟩
    have hlim : ∀ j, Tendsto (sheetDirection p π s) (𝓝[π ⁻¹' cutBall F f] (t j z))
        (𝓝 ((-1 : ℝ) ^ ((a + j : Fin 2) : ℕ) • ν z)) := by
      intro j
      have hjπ := htπ j z (hRY z hzR')
      have hto : Tendsto π (𝓝[π ⁻¹' cutBall F f] (t j z)) (𝓝[R] z) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · have := (hπ.continuous.tendsto (t j z)).mono_left
            (nhdsWithin_le_nhds (s := π ⁻¹' cutBall F f))
          rwa [hjπ] at this
        · filter_upwards [inter_mem_nhdsWithin (π ⁻¹' cutBall F f)
            ((hNbo.preimage hπ.continuous).mem_nhds (show π (t j z) ∈ Nb by rw [hjπ]; exact hz))]
            with q hq using ⟨hq.2, hq.1.1⟩
      have hev : ∀ᶠ q in 𝓝[π ⁻¹' cutBall F f] (t j z),
          π q ∈ Nb ∩ cutBall F f ∧ q = t j (π q) := by
        have hne : ∀ k, k ≠ j → ∀ᶠ q in 𝓝[π ⁻¹' cutBall F f] (t j z), q ≠ t k (π q) := by
          intro k hk
          have h1 : Tendsto (fun q => (q, t k (π q))) (𝓝[π ⁻¹' cutBall F f] (t j z))
              (𝓝 (t j z, t k z)) :=
            (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).prodMk_nhds
              ((htc' k z hzR').tendsto.comp hto)
          refine h1.eventually (isClosed_diagonal.isOpen_compl.mem_nhds ?_)
          intro e
          have := htne z (hRY z hzR')
          fin_cases j <;> fin_cases k <;> first | exact hk rfl | exact this e | exact this e.symm
        filter_upwards [hto (self_mem_nhdsWithin (s := R)), self_mem_nhdsWithin, hne (j + 1)
          ((by decide : ∀ j : Fin 2, j + 1 ≠ j) j)] with q hq hqc hqne
        refine ⟨⟨hq.1, hqc⟩, ?_⟩
        obtain ⟨k, hk⟩ := hte q (hRY _ hq)
        rcases eq_or_ne k j with rfl | hkj
        · exact hk
        · exact absurd ((by decide : ∀ k j : Fin 2, k ≠ j → k = j + 1) k j hkj ▸ hk) hqne
      have h2 : Tendsto (fun q => (-1 : ℝ) ^ ((a + j : Fin 2) : ℕ) • ν (π q))
          (𝓝[π ⁻¹' cutBall F f] (t j z)) (𝓝 ((-1 : ℝ) ^ ((a + j : Fin 2) : ℕ) • ν z)) :=
        ((hνc z hzR').tendsto.comp hto).const_smul _
      refine h2.congr' ?_
      filter_upwards [hev] with q ⟨hqN, hq⟩
      rcases (hPN ▸ hqN : π q ∈ P ∪ N) with h' | h'
      · rw [hs.sheetDirection_eq hqN.2 (i := a + j)
          (hq.trans (hindex _ (hUR hqN) hqN.2 a (ha h') j)), hνP _ h']
      · rw [hs.sheetDirection_eq hqN.2 (i := b + j)
          (hq.trans (hindex _ (hUR hqN) hqN.2 b (hb h') j)), hνN _ h']
        fin_cases a <;> fin_cases b <;> fin_cases j <;> simp at hab ⊢
    intro q q' hq hq' hqq
    obtain ⟨j, rfl⟩ : ∃ j, q = t j z := by
      simpa [hq] using hte q (by rw [hq]; exact hRY z hzR')
    obtain ⟨k, rfl⟩ : ∃ k, q' = t k z := by
      simpa [hq'] using hte q' (by rw [hq']; exact hRY z hzR')
    refine ⟨_, ?_, fun w hw => ?_, hlim j, ?_⟩
    · simp [norm_smul, hnν]
    · rw [real_inner_smul_left, hperp w hw, mul_zero]
    · convert hlim k using 2
      fin_cases a <;> fin_cases j <;> fin_cases k <;> simp at hqq ⊢

/-- The side region is open in the ball. -/
theorem IsNearestRetraction.exists_isOpen_sideRegion (hr : IsNearestRetraction F δ p)
    (h : IsDepth F C f) : ∃ O, IsOpen O ∧ sideRegion F f δ p = O ∩ closedBall 0 1 := by
  obtain ⟨hO, hrc⟩ := continuousOn_radialPoint
  set D : Set E4 := {y | 0 < ‖y‖ ∧ y 3 ≠ ‖y‖} ∩ radialPoint ⁻¹' thickening δ F
  have hD : IsOpen D := hrc.isOpen_inter_preimage hO isOpen_thickening
  have hc : ContinuousOn (fun y => ‖y‖ - (1 - f (p (radialPoint y)))) D :=
    continuous_norm.continuousOn.sub (continuousOn_const.sub (h.continuous.comp_continuousOn
      (hr.continuousOn.comp (hrc.mono inter_subset_left) fun y hy => hy.2)))
  refine ⟨_, hc.isOpen_inter_preimage hD (isOpen_Ioi (a := 0)), Set.ext fun y => ⟨fun hy => ?_, ?_⟩⟩
  · obtain ⟨hth, h1, h2, h3, he⟩ := radialPoint_of_mem_sideRegion hy
    refine ⟨⟨⟨⟨h3, ?_⟩, hth⟩, sub_pos.2 h1⟩, by simpa using h2⟩
    rw [he]
    exact apply_three_smul_stereoInv_ne h3 _
  · rintro ⟨⟨⟨⟨h3, h4⟩, hth⟩, h1⟩, h2⟩
    exact ⟨_, hth, sub_pos.1 h1, by simpa using h2, h3, eq_smul_stereoInv_radialPoint h3 h4⟩

/-- Over the cut ball the unit displacement is a unit normal at the foot. -/
theorem IsNearestRetraction.unitDisplacement_spec (hr : IsNearestRetraction F δ p)
    (h : IsDepth F C f) (hint : ∀ q ∈ F \ C, IsSurfaceAt F q) {y : E4}
    (hy : y ∈ cutBall F f ∩ sideRegion F f δ p) :
    ‖unitDisplacement p y‖ = 1 ∧
      ∀ w ∈ posTangentConeAt F (p (radialPoint y)), ⟪unitDisplacement p y, w⟫_ℝ = 0 := by
  have hth := (radialPoint_of_mem_sideRegion hy.2).1
  refine ⟨norm_smul_inv_norm fun h0 => (hr.mem_cutBall_iff h hy.2).1 hy.1 ?_, fun w hw => ?_⟩
  · rw [sub_eq_zero.1 h0]
    exact hr.mem _ hth
  · rw [unitDisplacement, real_inner_smul_left, hr.inner_eq_zero hth
      (hint _ ⟨hr.mem _ hth, h.retraction_notMem_edge hy.2⟩) hw, mul_zero]

/-- Everywhere on the cut the sheet direction has opposite limits at the two points over it. -/
theorem IsSheets.hasOppositeLimits [T2Space M] [CompactSpace M] (hs : IsSheets F f π s)
    (h : IsDepth F C f) (hπ : IsBranchedCover (branchSet F f) π) (hr : IsNearestRetraction F δ p)
    (hint : ∀ q ∈ F \ C, IsSurfaceAt F q) (hedge : ∀ q ∈ C, IsSurfaceWithEdgeAt F C q)
    (hclU : closedBall (0 : E4) 1 \ branchSet F f ⊆ closure (cutBall F f)) {y : E4}
    (hy : y ∈ cutSet F f \ branchSet F f) : HasOppositeLimits F f p π s y := by
  set T := cutSet F f \ branchSet F f
  set A : Set E4 := interior {z | z ∈ T →
    HasSheetLimit F f π s z ∧ ¬HasOppositeLimits F f p π s z}
  set B : Set E4 := interior {z | z ∈ T → HasOppositeLimits F f p π s z}
  have hAB : T ⊆ A ∪ B := fun z hz => by
    refine (hs.eventually_limits h hπ hr hint hedge hz).imp (fun he => ?_) fun he => ?_ <;>
      exact mem_interior_iff_mem_nhds.2 (mem_of_superset (mem_nhdsWithin_iff_eventually.1 he)
        fun w hw => hw)
  refine (hAB hy).elim (fun hyA => ?_) fun hyB => interior_subset hyB hy
  -- the part of the cut over a connected piece of the surface
  obtain ⟨x, hx, h1, h2, he⟩ := h.exists_of_mem_cutSet_diff hy
  obtain ⟨V, hV, hxV, hVf, hVc⟩ := exists_isPreconnected_inter (hint x hx)
    ((isOpen_lt continuous_const h.continuous).mem_nhds (h.mem_Ioo x hx).1)
  have hS : IsDepth (F ∩ V) ∅ f := ⟨empty_subset _, h.continuous, fun _ => False.elim, fun q hq =>
    h.mem_Ioo q ⟨hq.1.1, fun hC => (hVf hq.1.2).ne' (h.eq_zero q hC)⟩⟩
  have hmem : ∀ z ∈ T, radialPoint z ∈ V → z ∈ cutSet (F ∩ V) f \ branchSet (F ∩ V) f := by
    intro z hz hzV
    obtain ⟨q, hq, h3, h4, he'⟩ := h.mem_cutSet_iff.1 hz.1
    have hpos := h.pos_of_le hq h3
    rw [he', radialPoint_smul hpos] at hzV
    exact ⟨hS.mem_cutSet_iff.2 ⟨q, ⟨hq, hzV⟩, h3, h4, he'⟩,
      fun hb => hz.2 (image_mono inter_subset_left hb)⟩
  have hsub : cutSet (F ∩ V) f \ branchSet (F ∩ V) f ⊆ T := fun z hz => by
    obtain ⟨q, hq, h3, h4, he'⟩ := hS.exists_of_mem_cutSet_diff hz
    refine ⟨h.mem_cutSet_iff.2 ⟨q, hq.1.1, h3.le, h4, he'⟩, fun hb => ?_⟩
    rw [he'] at hb
    exact h3.ne' ((h.smul_mem_branchSet_iff (h.pos_of_le hq.1.1 h3.le)).1 hb).2
  have hpos := h.pos_of_le hx.1 h1.le
  have hyV : radialPoint y ∈ V := by rwa [he, radialPoint_smul hpos]
  have hA : cutSet (F ∩ V) f \ branchSet (F ∩ V) f ⊆ A := by
    rcases isPreconnected_iff_subset_of_disjoint.1 (hS.isPreconnected_cutSet_diff
      (sdiff_empty.symm ▸ hVc)) A B isOpen_interior isOpen_interior (hsub.trans hAB)
      (eq_empty_of_forall_notMem fun z ⟨hz, hzA, hzB⟩ => (interior_subset hzA (hsub hz)).2
        (interior_subset hzB (hsub hz))) with h' | h'
    · exact h'
    · exact absurd (interior_subset (h' (hmem y hy hyV)) hy) (interior_subset hyA hy).2
  -- a section near the point of the pushed surface under it
  obtain ⟨hO, hrc⟩ := continuousOn_radialPoint
  have hb := h.pos_of_le hx.1 le_rfl
  refine absurd ⟨extendFrom (cutBall F f) (s 0), ?_, fun z hz => ?_⟩ (hπ.not_exists_section
    ((1 - f x) • (stereoInv x : E4)) (mem_image_of_mem _ hx.1) _
    ((hrc.isOpen_inter_preimage hO hV).mem_nhds
      ⟨⟨by rwa [norm_smul_stereoInv hb.le], apply_three_smul_stereoInv_ne hb x⟩,
        by rwa [mem_preimage, radialPoint_smul hb]⟩))
  · refine continuousOn_extendFrom (inter_subset_right.trans hclU) fun z hz => ?_
    by_cases hc : z ∈ cutSet F f
    · obtain ⟨q, -, hq⟩ := (interior_subset (hA (hmem z ⟨hc, hz.2.2⟩ hz.1.2)) ⟨hc, hz.2.2⟩).1
      exact ⟨q, hq⟩
    · exact ⟨_, ((hs.continuousOn 0).mono fun w hw => Or.inl hw) z ⟨hz.2.1, hc⟩⟩
  · have : (𝓝[cutBall F f] z).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hclU hz.2)
    by_cases hc : z ∈ cutSet F f
    · obtain ⟨q, hqz, hq⟩ :=
        (interior_subset (hA (hmem z ⟨hc, hz.2.2⟩ hz.1.2)) ⟨hc, hz.2.2⟩).1
      rw [extendFrom_eq (hclU hz.2) hq, hqz]
    · rw [extendFrom_eq (hclU hz.2)
        (((hs.continuousOn 0).mono fun w hw => Or.inl hw) z ⟨hz.2.1, hc⟩),
        hs.proj 0 z (Or.inl ⟨hz.2.1, hc⟩)]

/-- **The odd direction exists.** -/
theorem exists_isOddDirection [T2Space M] [CompactSpace M] (hs : IsSheets F f π s)
    (h : IsDepth F C f) (hF : IsCompact F) (hπ : IsBranchedCover (branchSet F f) π)
    (hr : IsNearestRetraction F δ p) (hint : ∀ q ∈ F \ C, IsSurfaceAt F q)
    (hedge : ∀ q ∈ C, IsSurfaceWithEdgeAt F C q) : ∃ e, IsOddDirection F f δ p π s e := by
  set T := cutSet F f \ branchSet F f
  have hclU : ∀ z ∈ closedBall (0 : E4) 1 \ branchSet F f, z ∈ closure (cutBall F f) :=
      fun z hz => by
    by_cases hc : z ∈ cutSet F f
    · obtain ⟨Nb, P, N, _, _, hzN, _, _, _, _, hPN, _, _, hcut⟩ :=
        hr.exists_sides h hint hedge ⟨hc, hz.2⟩ univ_mem
      exact closure_mono (fun w hw => ((hPN.symm ▸ Or.inl hw : w ∈ Nb ∩ cutBall F f)).2)
        (hcut z ⟨hzN, hc⟩).1
    · exact subset_closure ⟨hz.1, hc⟩
  -- the extension
  have hopp : ∀ z ∈ T, HasOppositeLimits F f p π s z := fun z hz =>
    hs.hasOppositeLimits h hπ hr hint hedge hclU hz
  obtain ⟨O, hO, hOeq⟩ := hr.exists_isOpen_sideRegion h
  have hsY : ∀ z ∈ sideRegion F f δ p, z ∈ closedBall (0 : E4) 1 \ branchSet F f := fun z hz =>
    ⟨(hOeq ▸ hz : z ∈ O ∩ _).2, hr.notMem_branchSet h hz⟩
  have hclM : ∀ q, π q ∈ sideRegion F f δ p → q ∈ closure (π ⁻¹' cutBall F f) := fun q hq => by
    obtain ⟨Ω, hΩ, t, htc, htπ, -, hte⟩ := hπ.exists_sections (hsY _ hq)
    have hmem : π q ∈ Ω ∩ (closedBall 0 1 \ branchSet F f) := ⟨mem_of_mem_nhds hΩ, hsY _ hq⟩
    obtain ⟨j, hj⟩ := hte q hmem
    rw [hj]
    have hY : ∀ w ∈ cutBall F f, w ∈ closedBall (0 : E4) 1 \ branchSet F f := fun w hw =>
      ⟨hw.1, h.notMem_branchSet hw⟩
    have : (𝓝[cutBall F f] π q).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.1 (hclU _ (hsY _ hq))
    have hev : ∀ᶠ w in 𝓝[cutBall F f] π q, w ∈ Ω ∩ (closedBall 0 1 \ branchSet F f) := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds hΩ, self_mem_nhdsWithin] with w h1 h2
        using ⟨h1, hY w h2⟩
    refine mem_closure_of_tendsto ((htc j _ hmem).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨tendsto_id'.2 nhdsWithin_le_nhds, hev⟩)) ?_
    filter_upwards [hev, self_mem_nhdsWithin] with w h1 h2
    show π (t j w) ∈ cutBall F f
    rwa [htπ j w h1]
  have hcutBall : ∀ q, π q ∈ cutBall F f → π q ∈ sideRegion F f δ p →
      Tendsto (sheetDirection p π s) (𝓝[π ⁻¹' cutBall F f] q) (𝓝 (sheetDirection p π s q)) := by
    intro q hq hqs
    refine ((hs.continuousOn_sheetDirection h hF hπ hr) q ⟨hq, hqs⟩).tendsto.mono_left ?_
    refine nhdsWithin_le_iff.2 ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      ((hO.preimage hπ.continuous).mem_nhds (hOeq ▸ hqs : π q ∈ O ∩ _).1)] with w h1 h2
    exact ⟨h1, hOeq.symm ▸ ⟨h2, h1.1⟩⟩
  have hother : ∀ q, π q ∈ sideRegion F f δ p → ∃ q', π q' = π q ∧ q' ≠ q := fun q hq => by
    obtain ⟨a, b, hab, -⟩ := Nat.card_eq_two_iff.1 (hπ.natCard_fiber _ (hsY _ hq))
    by_cases ha : a.1 = q
    · exact ⟨b.1, b.2, fun hb => hab (Subtype.ext (ha.trans hb.symm))⟩
    · exact ⟨a.1, a.2, ha⟩
  set e := extendFrom (π ⁻¹' cutBall F f) (sheetDirection p π s) with he
  have heU : ∀ q, π q ∈ cutBall F f → π q ∈ sideRegion F f δ p →
      e q = sheetDirection p π s q := fun q hq hqs =>
    extendFrom_eq (subset_closure hq) (hcutBall q hq hqs)
  have heT : ∀ q q', π q ∈ sideRegion F f δ p → π q ∈ cutSet F f → π q' = π q → q' ≠ q →
      ‖e q‖ = 1 ∧ e q' = -e q ∧
        ∀ w ∈ posTangentConeAt F (p (radialPoint (π q))), ⟪e q, w⟫_ℝ = 0 := by
    intro q q' hqs hqc hq' hne'
    obtain ⟨v, hv1, hv2, hv, hv'⟩ := hopp _ ⟨hqc, (hsY _ hqs).2⟩ q q' rfl hq' hne'.symm
    have e1 : e q = v := extendFrom_eq (hclM q hqs) hv
    rw [e1]
    exact ⟨hv1, extendFrom_eq (hclM q' (hq' ▸ hqs)) hv', hv2⟩
  have hsheet : ∀ q, π q ∈ cutBall F f → π q ∈ sideRegion F f δ p → ∃ i,
      q = s i (π q) ∧ e q = (-1 : ℝ) ^ (i : ℕ) • unitDisplacement p (π q) := fun q hq hqs => by
    obtain ⟨i, hi⟩ := hs.exists_eq q hq
    exact ⟨i, hi, (heU q hq hqs).trans (hs.sheetDirection_eq hq hi)⟩
  refine ⟨e, continuousOn_extendFrom (fun q hq => hclM q hq) fun q hq => ?_,
    fun i y hy => ?_, fun q hq => ?_, fun q hq => ?_, fun q q' hq hq' hne' => ?_⟩
  · by_cases hc : π q ∈ cutSet F f
    · obtain ⟨q', hq', hne'⟩ := hother q hq
      obtain ⟨v, -, -, hv, -⟩ := hopp _ ⟨hc, (hsY _ hq).2⟩ q q' rfl hq' hne'.symm
      exact ⟨v, hv⟩
    · exact ⟨_, hcutBall q ⟨(hsY _ hq).1, hc⟩ hq⟩
  · have hi := hs.proj i y (Or.inl hy.1)
    rw [heU _ (by rw [hi]; exact hy.1) (by rw [hi]; exact hy.2),
      hs.sheetDirection_eq (i := i) (by rw [hi]; exact hy.1) (by rw [hi]), hi]
  · by_cases hc : π q ∈ cutSet F f
    · obtain ⟨q', hq', hne'⟩ := hother q hq
      exact (heT q q' hq hc hq' hne').1
    · obtain ⟨i, -, hi⟩ := hsheet q ⟨(hsY _ hq).1, hc⟩ hq
      simp [hi, norm_smul, (hr.unitDisplacement_spec h hint ⟨⟨(hsY _ hq).1, hc⟩, hq⟩).1]
  · by_cases hc : π q ∈ cutSet F f
    · obtain ⟨q', hq', hne'⟩ := hother q hq
      exact (heT q q' hq hc hq' hne').2.2
    · obtain ⟨i, -, hi⟩ := hsheet q ⟨(hsY _ hq).1, hc⟩ hq
      intro w hw
      rw [hi, real_inner_smul_left,
        (hr.unitDisplacement_spec h hint ⟨⟨(hsY _ hq).1, hc⟩, hq⟩).2 w hw, mul_zero]
  · by_cases hc : π q ∈ cutSet F f
    · exact (heT q q' hq hc hq' hne').2.1
    · obtain ⟨i, hi', hi⟩ := hsheet q ⟨(hsY _ hq).1, hc⟩ hq
      obtain ⟨k, hk', hk⟩ := hsheet q' (by rw [hq']; exact ⟨(hsY _ hq).1, hc⟩) (by rwa [hq'])
      rw [hq'] at hk hk'
      have hik : i ≠ k := fun e => hne' (hk'.trans (e ▸ hi'.symm))
      rw [hi, hk]
      fin_cases i <;> fin_cases k <;> simp at hik ⊢

/-- A map into the cover converges over the side region when its projection and its odd direction
converge. -/
theorem IsOddDirection.tendsto_lift [CompactSpace M] {e : M → E3}
    (he : IsOddDirection F f δ p π s e) (hπ : IsBranchedCover B' π) {Z : Type*} {l : Filter Z}
    {g : Z → M} {q : M} (hq : π q ∈ sideRegion F f δ p) (hπg : Tendsto (π ∘ g) l (𝓝 (π q)))
    (hside : ∀ᶠ z in l, π (g z) ∈ sideRegion F f δ p) (heg : Tendsto (e ∘ g) l (𝓝 (e q))) :
    Tendsto g l (𝓝 q) := by
  refine hπ.tendsto_lift hπg fun q' hq' hcl => ?_
  by_contra hne
  obtain ⟨u, hu, hu'⟩ := mapClusterPt_iff_ultrafilter.1 hcl
  have h1 : Tendsto (e ∘ g) u (𝓝 (e q')) :=
    (he.continuousOn q' (show π q' ∈ _ by rwa [hq'])).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨hu', hu hside⟩)
  have h2 := tendsto_nhds_unique h1 (heg.mono_left hu)
  rw [he.eq_neg q q' hq hq' hne, neg_eq_iff_add_eq_zero, ← two_smul ℝ, smul_eq_zero] at h2
  have := he.norm_eq q hq
  simp [h2.resolve_left two_ne_zero] at this

end Knot.GordonLitherland
