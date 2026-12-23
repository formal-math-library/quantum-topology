/-
Admissible structures for which given coordinates of lines are holomorphic.
-/
import Canon.Lemmas.KnotContact.StandardCylindrical
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.CutoffLimits
import Canon.Lemmas.FurtherProofs.KnotContact.Steps.LineCoordinates
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Structures for which given coordinates of lines are holomorphic

Near a chord the coordinates given by lines are holomorphic for one cylindrical structure.  With a
cut-off function it is joined to any other structure, by conjugation with a sum of the two, as in
`KnotContact.between`.  This may be done near several chords, one after the other.

## Main definitions

* `KnotContact.LineFamily.split`: the structure that is changed near a chord.

## Main results

* `KnotContact.LineFamily.exists_isSplit`: there are admissible structures that are split for
  finitely many families of lines, and they converge when the families do.
-/

open Set Filter Topology Metric
open scoped ContDiff Manifold

noncomputable section

namespace KnotContact

open Compactness (TendstoSmoothlyOn punctured isOpen_punctured)

namespace LineFamily

/-- A smooth function with compact support on the lines near a chord of length `b`. -/
structure IsCutoff (r b : ℝ) (χ : (ℂ × ℂ) × ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ χ
  nonneg : ∀ q, 0 ≤ χ q
  hasCompactSupport : HasCompactSupport χ
  tsupport_subset : tsupport χ ⊆ ball 0 r ×ˢ Ioo (-r) (b + r)

variable {F : LineFamily} {r b : ℝ} {χ : (ℂ × ℂ) × ℝ → ℝ} {J : Phase → Phase →L[ℝ] Phase}
  {y : Phase}

variable (F) in
/-- The structure `J`, changed to the one of the coordinates where `χ` is one. -/
def split (χ : (ℂ × ℂ) × ℝ → ℝ) (r b : ℝ) (J : Phase → Phase →L[ℝ] Phase) :
    Phase → Phase →L[ℝ] Phase :=
  Function.extend (fun e : box r b => F.place e)
    (fun e => between (χ (e.1.1, e.1.2.1)) 1 (F.localStructure e) (J (F.place e))) J

/-- Away from the chord nothing changes. -/
theorem split_of_notMem (hy : y ∉ F.region r b) : F.split χ r b J y = J y := by
  refine Function.extend_apply' _ _ _ fun ⟨e, he⟩ => hy ?_
  rw [← place_image_box, ← he]
  exact mem_image_of_mem _ e.2

/-- The new structure, read in the coordinates. -/
theorem IsContact.split_place (h : F.IsContact r b) {e : Coordinates} (he : e ∈ box r b) :
    F.split χ r b J (F.place e) =
      between (χ (e.1, e.2.1)) 1 (F.localStructure e) (J (F.place e)) :=
  Function.Injective.extend_apply (f := fun e : box r b => F.place e)
    (fun e e' hee => Subtype.ext (h.injOn_place e.2 e'.2 hee)) _ _ ⟨e, he⟩

/-- Points near a chord are not on the zero section. -/
theorem IsContact.place_mem (h : F.IsContact r b) {e : Coordinates} (he : e ∈ box r b) :
    F.place e ∈ punctured :=
  norm_ne_zero_iff.1 (ne_of_gt (h.norm_place he ▸ he.2.2))

/-- The new structure is compatible with `dp ∧ dq`. -/
theorem IsContact.isCompatible_between (h : F.IsContact r b) (hJ : IsCylindrical J)
    {e : Coordinates} (he : e ∈ box r b) {c : ℝ} (hc : 0 ≤ c) :
    (c • F.localStructure e + (1 : ℝ) • J (F.place e)).IsInvertible ∧
      IsCompatible (between c 1 (F.localStructure e) (J (F.place e))) :=
  (h.isCompatible_localStructure he).conjugate (hJ.isCompatible (h.place_mem he)) hc zero_le_one
    (by linarith)

variable {G : ℕ → LineFamily} {J' : ℕ → Phase → Phase →L[ℝ] Phase}

/-- In the coordinates the structures converge. -/
theorem isSmoothLimit_split_place (hχ : IsCutoff r b χ) (hF : F.IsContact r b)
    (hG : ∀ n, (G n).IsContact r b) (h : IsSmoothLimit (ball 0 r)
      (fun n ζ => ((G n).base ζ, (G n).direction ζ)) fun ζ => (F.base ζ, F.direction ζ))
    (hJ : IsCylindrical J) (hJ' : ∀ n, IsCylindrical (J' n)) (hlim : IsSmoothLimit punctured J' J) :
    IsSmoothLimit (box r b) (fun n e => (G n).split χ r b (J' n) ((G n).place e))
      fun e => F.split χ r b J (F.place e) := by
  have h1 : ContDiffOn ℝ ∞ (fun e : Coordinates => χ (e.1, e.2.1)) (box r b) :=
    hχ.contDiff.comp_contDiffOn (by fun_prop)
  have h2 := hlim.comp (isSmoothLimit_place (b := b) h) (fun n e he => (hG n).place_mem he)
    fun e he => hF.place_mem he
  have h3 := ((IsSmoothLimit.const isOpen_box h1).prodMk
    ((isSmoothLimit_localStructure hG hF h).prodMk h2)).comp_left
      (g := fun y => y.1 • y.2.1 + (1 : ℝ) • y.2.2) (by fun_prop)
  exact (h3.clm_comp (h2.clm_comp (h3.inverse
    (fun n e he => ((hG n).isCompatible_between (hJ' n) he (hχ.nonneg _)).1)
      fun e he => (hF.isCompatible_between hJ he (hχ.nonneg _)).1))).congr
        (fun n e he => (hG n).split_place he) fun e he => hF.split_place he

/-- Off the support of the cut-off function nothing changes. -/
theorem eventually_split_eq (hχ : IsCutoff r b χ) (hG : ∀ n, (G n).IsContact r b)
    (hJ' : ∀ n, IsCylindrical (J' n)) (h : IsSmoothLimit (ball 0 r)
      (fun n ζ => ((G n).base ζ, (G n).direction ζ)) fun ζ => (F.base ζ, F.direction ζ))
    (hy : y ∈ punctured) (hy' : y ∉ F.region r b) :
    ∀ᶠ p in atTop ×ˢ 𝓝 y, (G p.1).split χ r b (J' p.1) =ᶠ[𝓝 p.2] J' p.1 := by
  have hK : ∀ q ∈ tsupport χ, (q.1, q.2, (1 : ℝ)) ∈ box r b := fun q hq =>
    ⟨(hχ.tsupport_subset hq).1, (hχ.tsupport_subset hq).2, mem_Ioi.2 one_pos⟩
  have h1 : ∀ᶠ w in (atTop ×ˢ 𝓝 y) ×ˢ 𝓝ˢ (tsupport χ),
      (G w.1.1).place (w.2.1, w.2.2, 1) ≠ (w.1.2.1, ‖w.1.2.2‖⁻¹ • w.1.2.2) := by
    refine IsCompact.mem_prod_nhdsSet_of_forall hχ.hasCompactSupport fun q hq => ?_
    have h2 : Tendsto (fun w : (ℕ × Phase) × (ℂ × ℂ) × ℝ => (w.1.1, w.2.1, w.2.2, (1 : ℝ)))
        ((atTop ×ˢ 𝓝 y) ×ˢ 𝓝 q) (atTop ×ˢ 𝓝 (q.1, q.2, (1 : ℝ))) :=
      (tendsto_fst.comp tendsto_fst).prodMk (((by fun_prop : Continuous fun q : (ℂ × ℂ) × ℝ =>
        (q.1, q.2, (1 : ℝ))).tendsto q).comp tendsto_snd)
    have h3 : ContinuousAt (fun y : Phase => (y.1, ‖y.2‖⁻¹ • y.2)) y := by
      have := norm_ne_zero_iff.2 hy
      fun_prop (disch := assumption)
    have h4 := (((isSmoothLimit_place h).tendsto_prod (hK q hq)).comp h2).sub
      (h3.tendsto.comp (tendsto_snd.comp tendsto_fst))
    refine (h4.eventually_ne (sub_ne_zero.2 fun h5 => ?_)).mono fun w hw => sub_ne_zero.1 hw
    obtain ⟨h6, h7⟩ := Prod.ext_iff.1 h5
    have h8 := congrArg (‖y.2‖ • ·) h7
    refine hy' ⟨q.1, (hK q hq).1, q.2, (hK q hq).2.1, ‖y.2‖, norm_pos_iff.2 hy, Prod.ext h6.symm ?_⟩
    simpa [place, point, smul_smul, norm_ne_zero_iff.2 hy] using h8.symm
  obtain ⟨P, hP, Q, hQ, h2⟩ := eventually_prod_iff.1 h1.curry
  filter_upwards [tendsto_fst.eventually hP,
    tendsto_snd.eventually (eventually_eventually_nhds.2 hQ)] with p hp hp'
  filter_upwards [hp'] with z hz
  by_cases hzG : z ∈ (G p.1).region r b
  · rw [← place_image_box] at hzG
    obtain ⟨e, he, rfl⟩ := hzG
    have ht : e.2.2 ≠ 0 := ne_of_gt he.2.2
    have h3 : χ (e.1, e.2.1) = 0 := image_eq_zero_of_notMem_tsupport fun h3 =>
      (h2 hp hz).self_of_nhdsSet _ h3 (by
        simp only [(hG p.1).norm_place he]
        simp [place, point, smul_smul, ht])
    rw [(hG p.1).split_place he, h3]
    exact between_zero ((hG p.1).isCompatible_between (hJ' p.1) he le_rfl).1
  · exact split_of_notMem hzG

/-- The new structure is smooth. -/
theorem contDiffOn_split (hχ : IsCutoff r b χ) (hF : F.IsContact r b) (hJ : IsCylindrical J) :
    ContDiffOn ℝ ∞ (F.split χ r b J) punctured := fun y hy => by
  have h1 := IsSmoothLimit.const isOpen_ball hF.contDiffOn
  refine ContDiffAt.contDiffWithinAt ?_
  by_cases hyF : y ∈ F.region r b
  · rw [← place_image_box] at hyF
    obtain ⟨e, he, rfl⟩ := hyF
    exact contDiffAt_of_comp (hF.contDiffOn_place.contDiffAt (isOpen_box.mem_nhds he))
      (hF.isInvertible_fderiv_place he) ((isSmoothLimit_split_place hχ hF (fun _ => hF) h1 hJ
        (fun _ => hJ) (.const isOpen_punctured hJ.contDiffOn)).contDiffOn_lim.contDiffAt
          (isOpen_box.mem_nhds he))
  · obtain ⟨n, hn⟩ := (eventually_split_eq hχ (fun _ => hF) (fun _ => hJ) h1 hy hyF).curry.exists
    exact (hJ.contDiffOn.contDiffAt (isOpen_punctured.mem_nhds hy)).congr_of_eventuallyEq
      hn.self_of_nhds

/-- **The new structures converge** if the lines and the old ones do. -/
theorem isSmoothLimit_split (hχ : IsCutoff r b χ) (hF : F.IsContact r b)
    (hG : ∀ n, (G n).IsContact r b) (h : IsSmoothLimit (ball 0 r)
      (fun n ζ => ((G n).base ζ, (G n).direction ζ)) fun ζ => (F.base ζ, F.direction ζ))
    (hJ : IsCylindrical J) (hJ' : ∀ n, IsCylindrical (J' n)) (hlim : IsSmoothLimit punctured J' J) :
    IsSmoothLimit punctured (fun n => (G n).split χ r b (J' n)) (F.split χ r b J) := by
  refine (isSmoothLimit_iff isOpen_punctured (fun n => contDiffOn_split hχ (hG n) (hJ' n))
    (contDiffOn_split hχ hF hJ)).2 fun y hy k => ?_
  by_cases hyF : y ∈ F.region r b
  · rw [← place_image_box] at hyF
    obtain ⟨e, he, rfl⟩ := hyF
    exact tendsto_iteratedFDeriv_of_comp (isSmoothLimit_place h)
      (fun n e he => (hG n).isInvertible_fderiv_place he)
        (fun e he => hF.isInvertible_fderiv_place he)
          (isSmoothLimit_split_place hχ hF hG h hJ hJ' hlim) he k
  · obtain ⟨n, hn⟩ := (eventually_split_eq hχ (fun _ => hF) (fun _ => hJ)
      (.const isOpen_ball hF.contDiffOn) hy hyF).curry.exists
    rw [(hn.self_of_nhds.iteratedFDeriv ℝ k).eq_of_nhds]
    refine ((isSmoothLimit_iff isOpen_punctured (fun n => (hJ' n).contDiffOn) hJ.contDiffOn).1
      hlim y hy k).congr' ?_
    filter_upwards [eventually_split_eq hχ hG hJ' h hy hyF] with p hp using
      (hp.iteratedFDeriv ℝ k).eq_of_nhds.symm

/-- Scalings of the covectors in the coordinates. -/
theorem place_scale (e : Coordinates) (c : ℝ) :
    ((F.place e).1, c • (F.place e).2) = F.place (e.1, e.2.1, c * e.2.2) := by
  simp [place, point, smul_smul]

/-- Scalings of the covectors keep the region. -/
theorem mem_region_scale {c : ℝ} (hc : 0 < c) :
    (y.1, c • y.2) ∈ F.region r b ↔ y ∈ F.region r b := by
  have h1 {y : Phase} {c : ℝ} (hc : 0 < c) (hy : y ∈ F.region r b) :
      (y.1, c • y.2) ∈ F.region r b := by
    rw [← place_image_box] at hy ⊢
    obtain ⟨e, he, rfl⟩ := hy
    exact ⟨(e.1, e.2.1, c * e.2.2), ⟨he.1, he.2.1, mul_pos hc he.2.2⟩, (place_scale e c).symm⟩
  refine ⟨fun h => ?_, h1 hc⟩
  simpa [smul_smul, hc.ne'] using h1 (inv_pos.2 hc) h

/-- The new structure is cylindrical. -/
theorem isCylindrical_split (hχ : IsCutoff r b χ) (hF : F.IsContact r b) (hJ : IsCylindrical J) :
    IsCylindrical (F.split χ r b J) := by
  refine isCylindrical_of_isCompatible (contDiffOn_split hχ hF hJ) (fun y hy => ?_) (fun y hy => ?_)
    fun y c hy hc v => ?_
  all_goals by_cases hyF : y ∈ F.region r b
  · rw [← place_image_box] at hyF
    obtain ⟨e, he, rfl⟩ := hyF
    exact hF.split_place he ▸ (hF.isCompatible_between hJ he (hχ.nonneg _)).2
  · exact split_of_notMem (J := J) hyF ▸ hJ.isCompatible hy
  · rw [← place_image_box] at hyF
    obtain ⟨e, he, rfl⟩ := hyF
    have h1 := hχ.nonneg (e.1, e.2.1)
    have h2 := hJ.apply_radial _ hy
    rw [hF.split_place he, between_apply_of_eq (hF.isCompatible_between hJ he h1).1 (by linarith)
      (hF.isCompatible_localStructure he).apply_apply (hJ.apply_apply _ hy)
        ((hF.localStructure_radial he).trans h2.symm), h2]
  · exact split_of_notMem (J := J) hyF ▸ hJ.apply_radial y hy
  · rw [← place_image_box] at hyF
    obtain ⟨e, he, rfl⟩ := hyF
    have hce : (e.1, e.2.1, c * e.2.2) ∈ box r b := ⟨he.1, he.2.1, mul_pos hc he.2.2⟩
    have h1 := hJ.apply_scale _ c hy hc
    rw [place_scale] at h1 ⊢
    rw [hF.split_place he, hF.split_place hce]
    exact map_between (D := (ContinuousLinearMap.id ℝ Space).prodMap
      (c • ContinuousLinearMap.id ℝ Space)) (hF.isCompatible_between hJ he (hχ.nonneg _)).1
        (hF.isCompatible_between hJ hce (hχ.nonneg _)).1 (hF.localStructure_scale he hc) h1 v
  · rw [split_of_notMem hyF, split_of_notMem fun h => hyF ((mem_region_scale hc).1 h)]
    exact hJ.apply_scale y c hy hc v

/-- The new structure is admissible. -/
theorem isAdmissible_split (hχ : IsCutoff r b χ) (hF : F.IsContact r b) (hJ : IsAdmissible J)
    {R : ℝ} (hR : ∀ y ∈ F.region r b, ‖y.1‖ < R) : IsAdmissible (F.split χ r b J) := by
  obtain ⟨R', hR'⟩ := hJ.2
  refine ⟨isCylindrical_split hχ hF hJ.1, max R R', fun y hy h => ?_⟩
  rw [split_of_notMem fun hyF => ((hR y hyF).trans_le ((le_max_left _ _).trans h)).false]
  exact hR' y hy ((le_max_right _ _).trans h)

/-- Where the cut-off function is one the coordinates are holomorphic. -/
theorem isSplit_split (hF : F.IsContact r b) (hJ : IsCylindrical J) {r' : ℝ} (hr : r' ≤ r)
    (h : ∀ q ∈ ball 0 r' ×ˢ Ioo (-r') (b + r'), χ q = 1) : F.IsSplit (F.split χ r b J) r' b := by
  intro ζ hζ z hz t ht v
  have he : (ζ, z, t) ∈ box r b :=
    ⟨ball_subset_ball hr hζ, ⟨by linarith [hz.1], by linarith [hz.2]⟩, ht⟩
  have h1 := hF.split_place (J := J) (χ := χ) he
  rw [h (ζ, z) ⟨hζ, hz⟩, between_self (hF.isCompatible_between hJ he zero_le_one).1
    (hF.isCompatible_localStructure he).apply_apply (hJ.apply_apply _ (hF.place_mem he))] at h1
  exact (congrArg (· (F.lift ζ z t v)) h1).trans (hF.localStructure_lift he v)

/-- Elsewhere other coordinates stay holomorphic. -/
theorem IsSplit.split {F' : LineFamily} {r' b' : ℝ} (h : F'.IsSplit J r' b') (hr : 0 < r')
    (hd : Disjoint (F'.region (2 * r') b') (F.region r b)) :
    F'.IsSplit (F.split χ r b J) r' b' := by
  intro ζ hζ z hz t ht v
  rw [split_of_notMem (disjoint_left.1 hd ⟨ζ, ball_subset_ball (by linarith) hζ, z,
    ⟨by linarith [hz.1], by linarith [hz.2]⟩, t, ht, rfl⟩)]
  exact h ζ hζ z hz t ht v

/-- Smooth limits of structures that do not change far away. -/
theorem structureTendsto_of_isSmoothLimit {R : ℝ} (h : IsSmoothLimit punctured J' J)
    (hR : ∀ n, ∀ x : Phase, x.2 ≠ 0 → R ≤ ‖x.1‖ → J' n x = J x) : StructureTendsto R J' J :=
  ⟨fun m C hC hCp => by
    have h1 := h.tendsto m
    simp only [inter_univ, iteratedFDerivWithin_univ] at h1
    have h2 := (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_punctured).1 h1 C hCp hC
    exact (h2.congr (.of_forall fun n x hx =>
      (iteratedFDerivWithin_of_isOpen m isOpen_punctured (hCp hx)).symm)).congr_right
        fun x hx => (iteratedFDerivWithin_of_isOpen m isOpen_punctured (hCp hx)).symm, hR⟩

/-- There are cut-off functions that are one nearer to the chord. -/
theorem exists_isCutoff (hr : 0 < r) (b : ℝ) : ∃ χ, IsCutoff (2 * r) b χ ∧
    ∀ q ∈ ball 0 r ×ˢ Ioo (-r) (b + r), χ q = 1 := by
  have h1 : IsCompact (closedBall (0 : ℂ × ℂ) r ×ˢ Icc (-r) (b + r)) :=
    (isCompact_closedBall _ _).prod isCompact_Icc
  have h2 : IsOpen (ball (0 : ℂ × ℂ) (2 * r) ×ˢ Ioo (-(2 * r)) (b + 2 * r)) :=
    isOpen_ball.prod isOpen_Ioo
  obtain ⟨C, hC, h3, h4⟩ := exists_compact_between h1 h2 (prod_mono
    (closedBall_subset_ball (by linarith)) (Icc_subset_Ioo (by linarith) (by linarith)))
  obtain ⟨f, hf1, hf0, hf⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (n := ⊤)
    𝓘(ℝ, (ℂ × ℂ) × ℝ) h1.isClosed h3
  have h5 : tsupport f ⊆ C := closure_minimal
    (fun q hq => by_contra fun h => hq (hf0 q h)) hC.isClosed
  exact ⟨f, ⟨f.contMDiff.contDiff, fun q => (hf q).1,
    hC.of_isClosed_subset (isClosed_tsupport f) h5, h5.trans h4⟩, fun q hq =>
      hf1.self_of_nhdsSet q (prod_mono ball_subset_closedBall Ioo_subset_Icc_self hq)⟩

/-- **Split structures.**  For families of lines whose regions are disjoint there is an admissible
structure that is split for all of them.  If other such families converge to these, so do admissible
structures that are split for them. -/
theorem exists_isSplit {ι : Type*} [Finite ι] {G₀ : ι → LineFamily} {r b : ι → ℝ} {R : ℝ}
    (hG₀ : ∀ i, (G₀ i).IsContact (2 * r i) (b i))
    (hdis : Pairwise fun i j => Disjoint ((G₀ i).region (2 * r i) (b i))
      ((G₀ j).region (2 * r j) (b j)))
    (hR : ∀ i, ∀ y ∈ (G₀ i).region (2 * r i) (b i), ‖y.1‖ < R) :
    ∃ J₀ : Phase → Phase →L[ℝ] Phase, IsAdmissible J₀ ∧ (∀ i, (G₀ i).IsSplit J₀ (r i) (b i)) ∧
      ∀ G : ι → ℕ → LineFamily, (∀ i n, (G i n).IsContact (2 * r i) (b i)) →
        (∀ n, Pairwise fun i j => Disjoint ((G i n).region (2 * r i) (b i))
          ((G j n).region (2 * r j) (b j))) →
        (∀ i n, ∀ y ∈ (G i n).region (2 * r i) (b i), ‖y.1‖ < R) →
        (∀ i, TendstoSmoothlyOn univ (ball 0 (2 * r i))
          (fun n ζ => ((G i n).base ζ, (G i n).direction ζ))
          fun ζ => ((G₀ i).base ζ, (G₀ i).direction ζ)) →
        ∃ J : ℕ → Phase → Phase →L[ℝ] Phase, (∀ n, IsAdmissible (J n)) ∧
          StructureTendsto R J J₀ ∧ ∀ i n, (G i n).IsSplit (J n) (r i) (b i) := by
  have hr (i : ι) : 0 < r i := by linarith [(hG₀ i).pos]
  choose χ hχ hχ1 using fun i => exists_isCutoff (hr i) (b i)
  cases nonempty_fintype ι
  suffices h : ∀ s : Finset ι, ∃ J₀ : Phase → Phase →L[ℝ] Phase, IsAdmissible J₀ ∧
      (∀ i ∈ s, (G₀ i).IsSplit J₀ (r i) (b i)) ∧
      ∀ G : ι → ℕ → LineFamily, (∀ i n, (G i n).IsContact (2 * r i) (b i)) →
        (∀ n, Pairwise fun i j => Disjoint ((G i n).region (2 * r i) (b i))
          ((G j n).region (2 * r j) (b j))) →
        (∀ i n, ∀ y ∈ (G i n).region (2 * r i) (b i), ‖y.1‖ < R) →
        (∀ i, TendstoSmoothlyOn univ (ball 0 (2 * r i))
          (fun n ζ => ((G i n).base ζ, (G i n).direction ζ))
          fun ζ => ((G₀ i).base ζ, (G₀ i).direction ζ)) →
        ∃ J : ℕ → Phase → Phase →L[ℝ] Phase, (∀ n, IsAdmissible (J n)) ∧
          StructureTendsto R J J₀ ∧ ∀ i ∈ s, ∀ n, (G i n).IsSplit (J n) (r i) (b i) by
    simpa using h Finset.univ
  classical
  intro s
  induction s using Finset.induction_on with
  | empty =>
    have h1 : IsAdmissible StructureModels.standard :=
      ⟨isCylindrical_standardModel, 0, fun x _ _ v => StructureModels.standard_apply x v⟩
    exact ⟨_, h1, by simp, fun G _ _ _ _ => ⟨fun _ => StructureModels.standard, fun _ => h1,
      structureTendsto_of_isSmoothLimit (.const isOpen_punctured h1.1.contDiffOn)
        fun _ _ _ _ => rfl, by simp⟩⟩
  | insert a s ha ih =>
    obtain ⟨J₀, h1, h2, h3⟩ := ih
    refine ⟨(G₀ a).split (χ a) (2 * r a) (b a) J₀, isAdmissible_split (hχ a) (hG₀ a) h1 (hR a),
      fun i hi => ?_, fun G hG hdis' hR' hlim => ?_⟩
    · rcases Finset.mem_insert.1 hi with rfl | hi
      · exact isSplit_split (hG₀ i) h1.1 (by linarith [hr i]) (hχ1 i)
      · exact (h2 i hi).split (hr i) (hdis (ne_of_mem_of_not_mem hi ha))
    obtain ⟨J, h4, h5, h6⟩ := h3 G hG hdis' hR' hlim
    refine ⟨fun n => (G a n).split (χ a) (2 * r a) (b a) (J n),
      fun n => isAdmissible_split (hχ a) (hG a n) (h4 n) (hR' a n),
      structureTendsto_of_isSmoothLimit (isSmoothLimit_split (hχ a) (hG₀ a) (hG a)
        ⟨isOpen_ball, fun n => (hG a n).contDiffOn, (hG₀ a).contDiffOn, hlim a⟩ h1.1
          (fun n => (h4 n).1) ⟨isOpen_punctured, fun n => (h4 n).1.contDiffOn, h1.1.contDiffOn,
            h5.tendstoSmoothlyOn⟩) fun n x hx hxR => ?_, fun i hi n => ?_⟩
    · rw [split_of_notMem fun h => ((hR' a n x h).trans_le hxR).false,
        split_of_notMem fun h => ((hR a x h).trans_le hxR).false]
      exact h5.far n x hx hxR
    · rcases Finset.mem_insert.1 hi with rfl | hi
      · exact isSplit_split (hG i n) (h4 n).1 (by linarith [hr i]) (hχ1 i)
      · exact (h6 i hi n).split (hr i) (hdis' n (ne_of_mem_of_not_mem hi ha))

end LineFamily

end KnotContact

end
