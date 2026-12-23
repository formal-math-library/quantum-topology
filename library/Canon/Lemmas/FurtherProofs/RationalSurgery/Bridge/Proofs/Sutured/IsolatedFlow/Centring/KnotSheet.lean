/-
The carried sheet of a knot end in the diagram read on a middle surface.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.SaddlePattern.BranchAxis
import Canon.Lemmas.FurtherProofs.RationalSurgery.Bridge.Proofs.Sutured.IsolatedFlow.Centring.KnotEnd

/-!
# The sheet of a knot end in the diagram

On a sheet with a flow along it the separatrices out of the saddles end where `0 < s` on the rim
and those into them where `s < 0`, and `s` has finitely many zeros on the rim.  For a knot end,
carried to the diagram on a middle surface of the completed flow, the closed sheet is compact,
the circles that meet the open sheet are those of the middle zeros, the middle pairs of circles
meet once, at the foot of their saddle, and next to the rim the middle lower circles leave through
positive and the middle upper ones through negative sign.

## Main results

* `Canon.Sutured.SheetFlow.finite_rim_zeros`
* `Canon.Sutured.SheetFlow.sign_neg_of_mem_closure`, `sign_pos_of_mem_closure`
* `Canon.Sutured.KnotEnd.back_saddle_mem`, `lowIndex_mem_range`, `highIndex_mem_range`,
  `eq_of_back_mem`, `lower_inter_upper`
* `Canon.Sutured.KnotEnd.sign_pos_of_mem_closure_lower`, `sign_neg_of_mem_closure_upper`
* `Canon.Sutured.KnotEnd.finite_sutures`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace FurtherProofs.RationalSurgery.Canon.Sutured

open _root_.Canon _root_.Canon.Sutured
open FurtherProofs.RationalSurgery

@[reducible] private def E3 := EuclideanSpace ℝ (Fin 3)

namespace SheetFlow

open _root_.Canon.Sutured.SheetFlow

variable {N : Type} [TopologicalSpace N] [ChartedSpace E3 N] [IsManifold (𝓡 3) ∞ N] [T2Space N]
  [CompactSpace N] {o : Manifold.Orientation (𝓡 3) N} {P : Sutured.Piece N} {s : N → ℝ} {φ : N → ℂ}
  (G : SheetFlow o P.height s φ)

/-- A saddle lies on the separatrices out of it and on those into it. -/
theorem saddle_mem_separatrices (z : Fin G.size) :
    G.saddle z ∈ unstableIn P.height G.field (G.saddle z) ∧
      G.saddle z ∈ stableIn P.height G.field (G.saddle z) := by
  obtain ⟨θ, hθ⟩ := exists_isFlowOf G.contMDiff_field
  have hc := hθ.eq_self_of_field_eq_zero G.contMDiff_field (G.saddle_mem z).2.2
  refine ⟨(mem_unstableIn_iff G.contMDiff_field hθ).2 ⟨fun t _ => ?_, ?_⟩,
    (mem_stableIn_iff G.contMDiff_field hθ).2 ⟨fun t _ => ?_, ?_⟩⟩
  · rw [hc]; exact (G.saddle_mem z).1
  · simp only [hc]; exact tendsto_const_nhds
  · rw [hc]; exact (G.saddle_mem z).1
  · simp only [hc]; exact tendsto_const_nhds

/-- On the sheet a separatrix out of a saddle meets one into a saddle only at that saddle. -/
theorem eq_of_mem_separatrices {x : N} (hx1 : φ x = 1) {j k : Fin G.size}
    (hj : x ∈ unstableIn P.height G.field (G.saddle j))
    (hk : x ∈ stableIn P.height G.field (G.saddle k)) : j = k ∧ x = G.saddle j := by
  obtain ⟨θ, hθ⟩ := exists_isFlowOf G.contMDiff_field
  have hx := G.no_connection j k x ⟨hj, hk⟩ hx1
  subst hx
  exact ⟨eq_of_mem_stableIn G hθ (G.saddle_mem_separatrices j).2 hk, rfl⟩

/-- **The separatrices into a saddle end where the sign is negative.** -/
theorem sign_neg_of_mem_closure (hφ : P.IsSheet φ) (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s)
    (z : Fin G.size) {x : N} (hx : x ∈ closure
      {p | (0 < P.height p ∧ φ p = 1) ∧ p ∈ stableIn P.height G.field (G.saddle z)})
    (h0 : P.height x = 0) : s x < 0 := by
  obtain ⟨θ, hθ⟩ := exists_isFlowOf G.contMDiff_field
  obtain ⟨a, b, Φ, hΦ⟩ := G.exists_branchChart hφ hs hθ z
  have hK : IsCompact ((fun v => Φ (point 0 v 0)) '' Icc b a) :=
    isCompact_Icc.image_of_continuousOn
      (Φ.continuousOn.comp continuous_axis.continuousOn fun v hv => hΦ.segment_subset v hv)
  have hsub : {p | (0 < P.height p ∧ φ p = 1) ∧ p ∈ stableIn P.height G.field (G.saddle z)} ⊆
      (fun v => Φ (point 0 v 0)) '' Icc b a := fun p ⟨⟨hp, hp1⟩, hps⟩ => by
    obtain ⟨v, hv, rfl⟩ := (hΦ.mem_stableIn_iff_axis hφ hs hθ hp hp1).1 hps
    exact ⟨v, Ioo_subset_Icc_self hv, rfl⟩
  obtain ⟨v, hv, rfl⟩ := closure_minimal hsub hK.isClosed hx
  refine (hΦ.ends v ?_).2.2
  by_contra! hne
  exact (hΦ.height_pos v ⟨hv.1.lt_of_ne hne.2.symm, hv.2.lt_of_ne hne.1⟩).ne' h0

/-- **The separatrices out of a saddle end where the sign is positive.** -/
theorem sign_pos_of_mem_closure (hφ : P.IsSheet φ) (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s)
    (z : Fin G.size) {x : N} (hx : x ∈ closure
      {p | (0 < P.height p ∧ φ p = 1) ∧ p ∈ unstableIn P.height G.field (G.saddle z)})
    (h0 : P.height x = 0) : 0 < s x := by
  have h := (G.reverse (hs.mdifferentiable (by simp))).sign_neg_of_mem_closure hφ hs.neg z
    (x := x) (by simpa [reverse, stableIn_neg] using hx) h0
  linarith

omit [T2Space N] in
include G in
/-- **The sign has finitely many zeros on the rim.** -/
theorem finite_rim_zeros (hφ : P.IsSheet φ) (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s) :
    {x | (P.height x = 0 ∧ φ x = 1) ∧ s x = 0}.Finite := by
  set Z := {x | (P.height x = 0 ∧ φ x = 1) ∧ s x = 0}
  have hc : IsCompact Z :=
    (((isClosed_eq P.isCompactSide.contMDiff.continuous continuous_const).inter
      (isClosed_eq hφ.contMDiff.continuous continuous_const)).inter
      (isClosed_eq hs.continuous continuous_const)).isCompact
  have hiso : ∀ q ∈ Z, ∀ᶠ y in 𝓝 q, y ∈ Z → y = q := by
    rintro q ⟨⟨hq, hq1⟩, hsq⟩
    have hre : IsOpen {y | 0 < (φ y).re} :=
      isOpen_lt continuous_const (Complex.continuous_re.comp hφ.contMDiff.continuous)
    obtain ⟨e, he, hqe, -, -, hev⟩ := exists_chart_two_functions hre (by simp [hq1])
      P.isCompactSide.contMDiff.contMDiffOn hφ.contMDiff_im.contMDiffOn (hφ.transverse q hq hq1)
    set v : E3 := mfderiv (𝓡 3) (𝓡 3) e q (G.field q)
    have hd : ∀ {u : N → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u →
        rateAlong G.field u q = fderiv ℝ (u ∘ e.symm) (e q) v := fun hu =>
      SheetFlow.mfderiv_eq_fderiv_comp_symm he hqe
        ((contDiffAt_comp_symm hu he hqe).differentiableAt (by simp)) _
    have hcoord : ∀ {u : N → ℝ} (l : Fin 3), ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u →
        (∀ y ∈ e.source, e y l = u y) → rateAlong G.field u q = v l := fun {u} l hu heq => by
      have h1 : u ∘ e.symm =ᶠ[𝓝 (e q)] EuclideanSpace.proj (𝕜 := ℝ) l := by
        filter_upwards [e.open_target.mem_nhds (e.map_source hqe)] with p hp
        show u (e.symm p) = p l
        rw [← heq _ (e.map_target hp), e.right_inv hp]
      rw [hd hu, h1.fderiv_eq, ContinuousLinearMap.fderiv]
      rfl
    obtain ⟨c, -, hr⟩ := G.rate_rim
    have hv0 : v 0 = 0 := by
      rw [← hcoord 0 P.isCompactSide.contMDiff fun y hy => (hev y hy).1, (hr q hq hq1).2, hsq,
        mul_zero, neg_zero]
    have hv1 : v 1 = 0 := by
      rw [← hcoord 1 hφ.contMDiff_im fun y hy => (hev y hy).2]
      exact G.tangent q hq.ge hq1
    have hrate := G.rate_sign q hq hq1 hsq
    rw [hd hs] at hrate
    have hv2 : v 2 ≠ 0 := fun h2 => hrate.ne' (by
      rw [show v = 0 from PiLp.ext fun l => by fin_cases l <;> assumption, map_zero])
    let g : ℝ → ℝ := fun u => (s ∘ e.symm) (e q + u • v)
    have hg : HasDerivAt g (fderiv ℝ (s ∘ e.symm) (e q) v) 0 :=
      ((contDiffAt_comp_symm hs he hqe).differentiableAt
        (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0
        (by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add (e q)) (by simp)
    have hne : ∀ᶠ u in 𝓝 (0 : ℝ), g u = 0 → u = 0 := by
      have := eventually_nhdsWithin_iff.1 (hg.eventually_ne hrate.ne' (c := 0))
      filter_upwards [this] with u hu hgu
      by_contra hu0
      exact hu hu0 hgu
    have ht : Tendsto (fun y => (e y 2 - e q 2) / v 2) (𝓝 q) (𝓝 0) := by
      have h1 : ContinuousAt (fun y => (e y 2 - e q 2) / v 2) q :=
        (((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).continuousAt.comp
          (e.continuousAt hqe)).sub continuousAt_const).div_const _
      simpa using h1.tendsto
    filter_upwards [e.open_source.mem_nhds hqe, ht.eventually hne] with y hy hu ⟨⟨hy0, hy1⟩, hsy⟩
    set u := (e y 2 - e q 2) / v 2
    have hline : e q + u • v = e y := by
      ext l
      fin_cases l
      · simp [hv0, (hev y hy).1, (hev q hqe).1, hy0, hq]
      · simp [hv1, (hev y hy).2, (hev q hqe).2, hy1, hq1]
      · simp [u, hv2]
    have hu0 : u = 0 := hu (by
      show s (e.symm (e q + u • v)) = 0
      rw [hline, e.left_inv hy, hsy])
    rw [hu0, zero_smul, add_zero] at hline
    exact e.injOn hy hqe hline.symm
  obtain ⟨t, -, ht⟩ := hc.elim_nhds_subcover (fun q => {y | y ∈ Z → y = q}) hiso
  refine t.finite_toSet.subset fun y hy => ?_
  obtain ⟨q, hq, hyq⟩ := mem_iUnion₂.1 (ht hy)
  exact Finset.mem_coe.2 ((hyq hy).symm ▸ hq)

end SheetFlow

namespace KnotEnd

open _root_.Canon.Sutured.SideFlow (mid)

variable {K : Knot} {E : Sutured.Piece SphereThree} {φ : SphereThree → ℂ}
  {τ : Circle × ℂ → EuclideanSpace ℝ (Fin 3)} (D : KnotEnd K E φ τ)

/-- The carried open sheet is the part of the carried sheet in the open side. -/
theorem mem_image_openSheet_iff (x : SphereThree) :
    x ∈ D.motion 1 '' {y | 0 < E.height y ∧ φ y = 1} ↔
      x ∈ D.motion 1 '' E.sheet φ ∧ 0 < E.height x := by
  have h1 := fun y => (D.motion_side 1 (right_mem_Icc.2 zero_le_one) y).1
  constructor
  · rintro ⟨y, ⟨hy, hy1⟩, rfl⟩
    exact ⟨⟨y, ⟨hy.le, hy1⟩, rfl⟩, (h1 y).2 hy⟩
  · rintro ⟨⟨y, ⟨-, hy1⟩, rfl⟩, hy⟩
    exact ⟨y, ⟨(h1 y).1 hy, hy1⟩, rfl⟩

/-- The carried sheet lies in the side. -/
theorem height_nonneg_of_mem_image_sheet {x : SphereThree} (hx : x ∈ D.motion 1 '' E.sheet φ) :
    0 ≤ E.height x := by
  obtain ⟨y, ⟨hy, -⟩, rfl⟩ := hx
  obtain ⟨h1, h2⟩ := D.motion_side 1 (right_mem_Icc.2 zero_le_one) y
  rcases hy.lt_or_eq with h | h
  exacts [(h1.2 h).le, (h2.2 h.symm).ge]

/-- The carried sheet is compact. -/
theorem isCompact_image_sheet (hφ : E.IsSheet φ) : IsCompact (D.motion 1 '' E.sheet φ) :=
  (((isClosed_le continuous_const E.isCompactSide.contMDiff.continuous).inter
    (isClosed_eq hφ.contMDiff.continuous continuous_const)).isCompact).image
    (D.motion 1).continuous

/-- **Finitely many sutures lie on the carried sheet.** -/
theorem finite_sutures (hφ : E.IsSheet φ) :
    {x | x ∈ D.motion 1 '' E.sheet φ ∧ E.height x = 0 ∧ D.sign x = 0}.Finite := by
  refine ((D.sheetFlow.finite_rim_zeros hφ D.contMDiff_endSign).image (D.motion 1)).subset ?_
  rintro _ ⟨⟨y, ⟨-, hy1⟩, rfl⟩, h0, hs⟩
  have hy0 := (D.motion_side 1 (right_mem_Icc.2 zero_le_one) y).2.1 h0
  exact ⟨y, ⟨⟨hy0, hy1⟩, (D.sign_motion y hy0).2.1 hs⟩, rfl⟩

variable {G : FilledFlow (M := { carrier := SphereThree, orientation := ManifoldOrientation.sphere 3
  })
    D.link D.exteriorFlow}
  {Dg : FloerAnalysis.PointedDiagram} {zb : Fin Dg.k → Dg.Surface} (R : G.Reading Dg zb)
  (hφ : E.IsSheet φ)

include hφ

/-- Over a lower circle lie the points of the sheet on a disc out of its zero. -/
theorem back_motion_mem_lower_iff {p : SphereThree} (hp : 0 < E.height p) (h1 : φ p = 1)
    (a : Fin Dg.d) : R.back (D.motion 1 p) ∈ range (Dg.lower a) ↔
      p ∈ unstableIn E.height D.flow.field (D.flow.low (R.lowIndex a)) := by
  rw [← (D.discs_exteriorFlow (R.lowIndex a) p).1]
  exact R.sheetFoot_mem_lower_iff D.isExteriorSide.contMDiff_height.continuous (D.isSection hφ)
    ⟨D.motion 1 p, p, ⟨hp, h1⟩, rfl⟩ a

/-- Over an upper circle lie the points of the sheet on a disc into its zero. -/
theorem back_motion_mem_upper_iff {p : SphereThree} (hp : 0 < E.height p) (h1 : φ p = 1)
    (b : Fin Dg.d) : R.back (D.motion 1 p) ∈ range (Dg.upper b) ↔
      p ∈ stableIn E.height D.flow.field (D.flow.high (R.highIndex b)) := by
  rw [← (D.discs_exteriorFlow (R.highIndex b) p).2.2.2]
  exact R.sheetFoot_mem_upper_iff D.isExteriorSide.contMDiff_height.continuous (D.isSection hφ)
    ⟨D.motion 1 p, p, ⟨hp, h1⟩, rfl⟩ b

/-- Over the middle lower circle of a saddle lie the separatrices out of it. -/
theorem back_motion_mem_lower_mid_iff {p : SphereThree} (hp : 0 < E.height p) (h1 : φ p = 1)
    (k : Fin D.sheetFlow.size) :
    R.back (D.motion 1 p) ∈ range (Dg.lower (R.lowIndex.symm (D.lo (mid k)))) ↔
      p ∈ unstableIn E.height D.sheetFlow.field (D.sheetFlow.saddle k) := by
  rw [D.back_motion_mem_lower_iff R hφ hp h1]
  erw [Equiv.apply_symm_apply]
  rw [D.reading.mem_unstableIn p hp h1]
  simp [mid]

/-- Over the middle upper circle of a saddle lie the separatrices into it. -/
theorem back_motion_mem_upper_mid_iff {p : SphereThree} (hp : 0 < E.height p) (h1 : φ p = 1)
    (k : Fin D.sheetFlow.size) :
    R.back (D.motion 1 p) ∈ range (Dg.upper (R.highIndex.symm (D.hi (mid k)))) ↔
      p ∈ stableIn E.height D.sheetFlow.field (D.sheetFlow.saddle k) := by
  rw [D.back_motion_mem_upper_iff R hφ hp h1]
  erw [Equiv.apply_symm_apply]
  rw [D.reading.mem_stableIn p hp h1]
  simp [mid]

/-- The foot of a saddle is a crossing of its two middle circles. -/
theorem back_saddle_mem (k : Fin D.sheetFlow.size) :
    (∃ p ∈ D.motion 1 '' {y | 0 < E.height y ∧ φ y = 1},
        R.back p = R.back (D.motion 1 (D.sheetFlow.saddle k))) ∧
      R.back (D.motion 1 (D.sheetFlow.saddle k)) ∈
        range (Dg.lower (R.lowIndex.symm (D.lo (mid k)))) ∧
      R.back (D.motion 1 (D.sheetFlow.saddle k)) ∈
        range (Dg.upper (R.highIndex.symm (D.hi (mid k)))) := by
  obtain ⟨hp, h1, -⟩ := D.sheetFlow.saddle_mem k
  exact ⟨⟨_, mem_image_of_mem _ ⟨hp, h1⟩, rfl⟩,
    (D.back_motion_mem_lower_mid_iff R hφ hp h1 k).2 (D.sheetFlow.saddle_mem_separatrices k).1,
    (D.back_motion_mem_upper_mid_iff R hφ hp h1 k).2 (D.sheetFlow.saddle_mem_separatrices k).2⟩

/-- Of the lower circles only the middle ones meet the open sheet. -/
theorem lowIndex_mem_range : ∀ p ∈ D.motion 1 '' {y | 0 < E.height y ∧ φ y = 1},
    ∀ a, R.back p ∈ range (Dg.lower a) →
      a ∈ range fun k => R.lowIndex.symm (D.lo (mid k)) := by
  rintro _ ⟨p, ⟨hp, h1⟩, rfl⟩ a ha
  obtain ⟨i, hi⟩ := D.lo.surjective (R.lowIndex a)
  rw [D.back_motion_mem_lower_iff R hφ hp h1, ← hi, D.reading.mem_unstableIn _ hp h1] at ha
  obtain ⟨k, rfl, -⟩ := ha
  exact ⟨k, R.lowIndex.symm_apply_eq.2 hi⟩

/-- Of the upper circles only the middle ones meet the open sheet. -/
theorem highIndex_mem_range : ∀ p ∈ D.motion 1 '' {y | 0 < E.height y ∧ φ y = 1},
    ∀ b, R.back p ∈ range (Dg.upper b) →
      b ∈ range fun k => R.highIndex.symm (D.hi (mid k)) := by
  rintro _ ⟨p, ⟨hp, h1⟩, rfl⟩ b hb
  obtain ⟨i, hi⟩ := D.hi.surjective (R.highIndex b)
  rw [D.back_motion_mem_upper_iff R hφ hp h1, ← hi, D.reading.mem_stableIn _ hp h1] at hb
  obtain ⟨k, rfl, -⟩ := hb
  exact ⟨k, R.highIndex.symm_apply_eq.2 hi⟩

/-- On the open sheet middle circles cross only at the feet of their saddles. -/
theorem eq_of_back_mem : ∀ p ∈ D.motion 1 '' {y | 0 < E.height y ∧ φ y = 1}, ∀ j k,
    R.back p ∈ range (Dg.lower (R.lowIndex.symm (D.lo (mid j)))) →
      R.back p ∈ range (Dg.upper (R.highIndex.symm (D.hi (mid k)))) →
        j = k ∧ R.back p = R.back (D.motion 1 (D.sheetFlow.saddle k)) := by
  rintro _ ⟨p, ⟨hp, h1⟩, rfl⟩ j k hj hk
  rw [D.back_motion_mem_lower_mid_iff R hφ hp h1] at hj
  rw [D.back_motion_mem_upper_mid_iff R hφ hp h1] at hk
  obtain ⟨rfl, rfl⟩ := D.sheetFlow.eq_of_mem_separatrices h1 hj hk
  exact ⟨rfl, rfl⟩

/-- **The middle lower circles leave the sheet where the sign is positive.** -/
theorem sign_pos_of_mem_closure_lower (k : Fin D.sheetFlow.size) :
    ∀ x ∈ closure {p | p ∈ D.motion 1 '' {y | 0 < E.height y ∧ φ y = 1} ∧
      R.back p ∈ range (Dg.lower (R.lowIndex.symm (D.lo (mid k))))},
      E.height x = 0 → 0 < D.sign x := by
  intro x hx h0
  have hsub : {p | p ∈ D.motion 1 '' {y | 0 < E.height y ∧ φ y = 1} ∧
      R.back p ∈ range (Dg.lower (R.lowIndex.symm (D.lo (mid k))))} ⊆
      (D.motion 1).toHomeomorph '' {p | (0 < E.height p ∧ φ p = 1) ∧
        p ∈ unstableIn E.height D.sheetFlow.field (D.sheetFlow.saddle k)} := by
    rintro _ ⟨⟨p, ⟨hp, h1⟩, rfl⟩, hm⟩
    rw [D.back_motion_mem_lower_mid_iff R hφ hp h1] at hm
    exact ⟨p, ⟨⟨hp, h1⟩, hm⟩, rfl⟩
  have hx' := closure_mono hsub hx
  rw [← (D.motion 1).toHomeomorph.image_closure] at hx'
  obtain ⟨p, hp, rfl⟩ := hx'
  have hp0 := (D.motion_side 1 (right_mem_Icc.2 zero_le_one) p).2.1 h0
  exact (D.sign_motion p hp0).1.2
    (D.sheetFlow.sign_pos_of_mem_closure hφ D.contMDiff_endSign k hp hp0)

/-- **The middle upper circles leave the sheet where the sign is negative.** -/
theorem sign_neg_of_mem_closure_upper (k : Fin D.sheetFlow.size) :
    ∀ x ∈ closure {p | p ∈ D.motion 1 '' {y | 0 < E.height y ∧ φ y = 1} ∧
      R.back p ∈ range (Dg.upper (R.highIndex.symm (D.hi (mid k))))},
      E.height x = 0 → D.sign x < 0 := by
  intro x hx h0
  have hsub : {p | p ∈ D.motion 1 '' {y | 0 < E.height y ∧ φ y = 1} ∧
      R.back p ∈ range (Dg.upper (R.highIndex.symm (D.hi (mid k))))} ⊆
      (D.motion 1).toHomeomorph '' {p | (0 < E.height p ∧ φ p = 1) ∧
        p ∈ stableIn E.height D.sheetFlow.field (D.sheetFlow.saddle k)} := by
    rintro _ ⟨⟨p, ⟨hp, h1⟩, rfl⟩, hm⟩
    rw [D.back_motion_mem_upper_mid_iff R hφ hp h1] at hm
    exact ⟨p, ⟨⟨hp, h1⟩, hm⟩, rfl⟩
  have hx' := closure_mono hsub hx
  rw [← (D.motion 1).toHomeomorph.image_closure] at hx'
  obtain ⟨p, hp, rfl⟩ := hx'
  have hp0 := (D.motion_side 1 (right_mem_Icc.2 zero_le_one) p).2.1 h0
  have hneg := D.sheetFlow.sign_neg_of_mem_closure hφ D.contMDiff_endSign k hp hp0
  obtain ⟨hpos, hzero⟩ := D.sign_motion p hp0
  exact lt_of_le_of_ne (not_lt.1 fun hs => (hpos.1 hs).not_gt hneg) fun hs => hneg.ne (hzero.1 hs)

/-- **The two middle circles over a saddle meet only at its foot.** -/
theorem lower_inter_upper (k : Fin D.sheetFlow.size) :
    range (Dg.lower (R.lowIndex.symm (D.lo (mid k)))) ∩
        range (Dg.upper (R.highIndex.symm (D.hi (mid k)))) =
      {R.back (D.motion 1 (D.sheetFlow.saddle k))} := by
  have hh := D.isExteriorSide.contMDiff_height.continuous
  obtain ⟨-, hl, hu⟩ := D.back_saddle_mem R hφ k
  set C := D.exteriorFlow.connection (D.lo (mid k)) (D.hi (mid k)) with hC
  have hsub := G.connection_subset_range hh (D.lo (mid k)) (D.hi (mid k))
  have hback : R.back '' C = range (Dg.lower (R.lowIndex.symm (D.lo (mid k)))) ∩
      range (Dg.upper (R.highIndex.symm (D.hi (mid k)))) := by
    refine Subset.antisymm ?_ fun y hy => ?_
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨hb, ht⟩ := (G.mem_connection_iff hh).1 hx
      exact ⟨(R.back_mem_lower_iff (hsub hx) _).2 (by erw [Equiv.apply_symm_apply]; exact hb),
        (R.back_mem_upper_iff (hsub hx) _).2 (by erw [Equiv.apply_symm_apply]; exact ht)⟩
    · refine ⟨G.middle.collar (R.foot y, 0), (G.mem_connection_iff hh).2 ⟨?_, ?_⟩,
        R.back_collar y 0⟩
      · have := (R.back_mem_lower_iff (mem_range_self _) _).1
          ((R.back_collar y 0).symm ▸ hy.1)
        erw [Equiv.apply_symm_apply] at this
        exact this
      · have := (R.back_mem_upper_iff (mem_range_self _) _).1
          ((R.back_collar y 0).symm ▸ hy.2)
        erw [Equiv.apply_symm_apply] at this
        exact this
  have hconn : IsPreconnected (R.back '' C) := by
    refine IsPreconnected.image ?_ _ fun x hx =>
      (R.continuousAt_back (hsub hx)).continuousWithinAt
    rw [hC, D.connection_exteriorFlow]
    exact ((D.middle_connected k).image _ (D.motion 1).continuous.continuousOn).isPreconnected
  have hfin : (R.back '' C).Finite :=
    (FloerAnalysis.finite_curves_inter Dg.isCurveFamily_lower Dg.isCurveFamily_upper
      Dg.crosses).subset (hback.le.trans (inter_subset_inter
        (subset_iUnion (fun a => range (Dg.lower a)) _)
        (subset_iUnion (fun b => range (Dg.upper b)) _)))
  refine Subset.antisymm (fun y hy => ?_) (singleton_subset_iff.2 ⟨hl, hu⟩)
  by_contra hne
  exact hfin.not_infinite (hconn.infinite_of_nontrivial
    ⟨_, hback.symm.subset hy, _, hback.symm.subset ⟨hl, hu⟩, hne⟩)

end KnotEnd

end FurtherProofs.RationalSurgery.Canon.Sutured

end
