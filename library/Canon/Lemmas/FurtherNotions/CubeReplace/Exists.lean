/-
The contents of a cube of a ribbon diagram replaced by another diagram.
-/
import Canon.Lemmas.FurtherNotions.CubeReplace.Assembled
import Canon.Lemmas.FurtherNotions.RibbonGraph.CouponCube.View
import Canon.Lemmas.RibbonGraph.AnnulusShift
import Canon.Lemmas.RibbonGraph.Surface.DiscValue.BandFigure
import Canon.Lemmas.RibbonGraph.Surface.DiscValue.SpaceCube

/-!
# Replacing the contents of a cube

A ribbon diagram `T` consists, in an embedded cube, of a diagram `E` between two boundaries.  Then
there is a diagram that agrees with `T` outside the cube and consists in it of another given diagram
`F` between the same boundaries, provided that the coupons of `F` stand upright in the cube.  If `E`
and `F` have equal values, so have the two diagrams.

## Main results

* `FurtherNotions.CubeReplace.exists_replaced_of_germ`, `FurtherNotions.CubeReplace.exists_replaced`: the
  new diagram.
* `FurtherNotions.CubeReplace.exists_replaced_presentedVal_eq`: its value.
-/

open CategoryTheory MonoidalCategory Set Filter RibbonGraphB
open scoped Topology ContDiff

universe v u

noncomputable section

namespace FurtherNotions.CubeReplace

/-- A smooth map of space that is injective on the closed cube and preserves the orientation there
has a smooth inverse near the cube. -/
theorem exists_inverse {Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hΦ : ContDiff ℝ ∞ Φ) (hinj : InjOn Φ (Icc 0 1))
    (hmem : ∀ x ∈ Icc (0 : ℝ × ℝ × ℝ) 1, Φ x ∈ openCube)
    (hdet : ∀ x ∈ Icc (0 : ℝ × ℝ × ℝ) 1,
      0 < det3 (fderiv ℝ Φ x (1, 0, 0)) (fderiv ℝ Φ x (0, 1, 0)) (fderiv ℝ Φ x (0, 0, 1))) :
    ∃ Ψ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ, ContDiff ℝ ∞ Ψ ∧
      (∀ x ∈ Icc (0 : ℝ × ℝ × ℝ) 1, ∀ᶠ z in 𝓝 x, Ψ (Φ z) = z) ∧
        ∀ x ∈ Icc (0 : ℝ × ℝ × ℝ) 1, ∀ᶠ q in 𝓝 (Φ x), Φ (Ψ q) = q := by
  have hd : ∀ x w, spaceDeriv (M := ℝ × ℝ) (surfacePt ∘ Φ) x w = fderiv ℝ Φ x w := fun x w =>
    spaceDeriv_plane (hΦ.differentiable (by simp) x) w
  obtain ⟨Θ, hΘ⟩ := CouponCube.exists_isCubeInverse (M := ℝ × ℝ) (U := openSquareOpens)
    (ε := surfacePt ∘ Φ) ⟨contMDiff_iff_contDiff.2 (hΦ.fst.prodMk hΦ.snd.fst), hΦ.snd.snd,
      fun x hx y hy h => hinj hx hy (surfacePt_injective h),
      fun x hx => ⟨(hmem x hx).1, Ioo_subset_Icc_self (hmem x hx).2,
        by simpa only [hd] using hdet x hx⟩⟩
  refine ⟨Θ ∘ surfacePt, ?_, hΘ.left, fun x hx => ?_⟩
  · exact contMDiff_iff_contDiff.1 (hΘ.contMDiff.comp
      ((contMDiff_iff_contDiff.2 (contDiff_fst.prodMk contDiff_snd.fst)).prodMk
        (contMDiff_iff_contDiff.2 contDiff_snd.snd)))
  · have h1 : map Φ (𝓝 x) = 𝓝 (Φ x) :=
      (hΦ.contDiffAt.hasStrictFDerivAt (by simp)).map_nhds_eq_of_surj
        (LinearMap.range_eq_top.2 (LinearMap.injective_iff_surjective.1
          (injective_of_det3_pos _ (hdet x hx))))
    rw [← h1, eventually_map]
    filter_upwards [hΘ.left x hx] with z hz
    exact congrArg Φ hz

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B X Y : Boundary C}

/-- The base points of the annuli can be moved away from finitely many points. -/
theorem exists_annuli_notMem {S : Set (ℝ × ℝ × ℝ)} (hS : S.Finite) (T : Diagram A B) :
    ∃ T' : Diagram A B, T'.figure = T.figure ∧
      ∀ r, T'.graph.annular r = true → T'.strand r 0 ∉ S := by
  classical
  induction h : {r | T.graph.annular r = true ∧ T.strand r 0 ∈ S}.ncard using
    Nat.strong_induction_on generalizing T with
  | _ n ih =>
    by_cases hbad : ∃ r, T.graph.annular r = true ∧ T.strand r 0 ∈ S
    · obtain ⟨r, hr, hrS⟩ := hbad
      have hinj : InjOn (T.strand r) (Ico 0 1) := fun s hs s' hs' he => by
        refine (T.strand_injective r r s s' (Ico_subset_Icc_self hs) (Ico_subset_Icc_self hs')
          he).2.resolve_right fun h => ?_
        have h1 : |s - s'| < 1 := by
          rw [abs_lt]
          constructor <;> linarith [hs.1, hs.2, hs'.1, hs'.2]
        exact absurd h.2 h1.ne
      obtain ⟨σ, hσ, hσS⟩ : ∃ σ ∈ Ico (0 : ℝ) 1, T.strand r σ ∉ S := by
        by_contra hall
        push Not at hall
        exact (Ico_infinite (zero_lt_one (α := ℝ))) (Finite.of_finite_image
          (hS.subset (image_subset_iff.2 hall)) hinj)
      have hst : ∀ r' : Fin T.graph.ribbons, (T.shiftAnnulus r hr σ).strand r' 0 =
          T.strand r' (if r' = r then σ else 0) := fun r' => by
        show T.strand r' (if r' = r then 0 + σ else 0) = _
        rw [zero_add]
      have hlt : {r' : Fin T.graph.ribbons | T.graph.annular r' = true ∧
          (T.shiftAnnulus r hr σ).strand r' 0 ∈ S}.ncard < n := by
        rw [← h]
        refine ncard_lt_ncard (ssubset_iff_subset_not_subset.2
          ⟨fun r' hr' => ?_, fun hsub => ?_⟩) (toFinite _)
        · have h1 := hr'.2
          rw [hst] at h1
          by_cases h2 : r' = r
          · rw [if_pos h2, h2] at h1
            exact absurd h1 hσS
          · rw [if_neg h2] at h1
            exact ⟨hr'.1, h1⟩
        · have h1 := (hsub (show r ∈ _ from ⟨hr, hrS⟩)).2
          rw [hst, if_pos rfl] at h1
          exact hσS h1
      obtain ⟨T', h1, h2⟩ := ih _ hlt (T.shiftAnnulus r hr σ) rfl
      exact ⟨T', h1.trans (T.figure_shiftAnnulus r hr σ), h2⟩
    · push Not at hbad
      exact ⟨T, rfl, hbad⟩

/-- **The contents of a cube replaced.**  Near the points of two boundaries, on the surface of an
embedded cube, the diagram `T` looks like the diagram `F` between them, and it does not meet the
surface elsewhere.  If the coupons of `F` stand upright in the cube, there is a diagram that agrees
with `T` outside the cube and consists in it of `F`. -/
theorem exists_replaced_of_germ {Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hΦ : ContDiff ℝ ∞ Φ)
    (hinj : InjOn Φ (Icc 0 1)) (hmem : ∀ x ∈ Icc (0 : ℝ × ℝ × ℝ) 1, Φ x ∈ openCube)
    (hdet : ∀ x ∈ Icc (0 : ℝ × ℝ × ℝ) 1,
      0 < det3 (fderiv ℝ Φ x (1, 0, 0)) (fderiv ℝ Φ x (0, 1, 0)) (fderiv ℝ Φ x (0, 0, 1)))
    (T : Diagram A B) (F : Diagram X Y)
    (hgerm : ∀ top, ∀ a ∈ (if top then Y else X).pts, ∀ᶠ q in 𝓝 (Φ (a.1.1, a.1.2, level top)),
      ∀ z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C, z.1 = q →
        (z ∈ T.figure.1 ∧ q ∈ Φ '' Icc 0 1 ↔ z ∈ (F.figure.map Φ).1))
    (hstrand : ∀ z ∈ T.figure.1, z.1 ∈ Φ '' Icc 0 1 → z.1 ∈ Φ '' openCube ∨
      ∃ top, ∃ a ∈ (if top then Y else X).pts, z.1 = Φ (a.1.1, a.1.2, level top))
    (hplaque : ∀ w ∈ T.figure.2, (∀ q, w.1 q ∉ Φ '' Icc 0 1) ∨ ∀ q, w.1 q ∈ Φ '' openCube)
    (hup : ∀ c, ∀ q ∈ unitSquare, 0 < (fderiv ℝ (fun q => Φ (F.plaque c q)) q (0, 1)).2.2) :
    ∃ T' : Diagram A B, T'.figure =
      ({z | z ∈ T.figure.1 ∧ z.1 ∉ Φ '' Icc 0 1} ∪ (F.figure.map Φ).1,
        {w | w ∈ T.figure.2 ∧ Disjoint (range w.1) (Φ '' Icc 0 1)} ∪ (F.figure.map Φ).2) := by
  obtain ⟨Ψ, hΨ, hleft, hright⟩ := exists_inverse hΦ hinj hmem hdet
  obtain ⟨F', hF', hF's⟩ := F.exists_isStraight
  obtain ⟨T', hT', hT'b⟩ := exists_annuli_notMem (finite_iUnion fun top : Bool =>
    (Boundary.finite (if top then Y else X)).image fun a => Φ (a.1.1, a.1.2, level top)) T
  let D : Data T' F' :=
  { Φ := Φ
    Ψ := Ψ
    contDiff := hΦ
    contDiff_inverse := hΨ
    left := hleft
    right := hright
    det_pos := hdet
    mem_openCube := hmem
    straight := hF's
    upward := fun c q hq => by
      obtain ⟨c', hc'⟩ : (unitSquare.domRestrict (F'.plaque c), Arrow.mk (F'.colouring.coupon c)) ∈
          F.figure.2 := hF' ▸ ⟨c, rfl⟩
      have heq : EqOn (fun q => Φ (F'.plaque c q)) (fun q => Φ (F.plaque c' q)) unitSquare :=
        fun q hq => congrArg Φ (congrFun (congrArg Prod.fst hc') ⟨q, hq⟩).symm
      have hu : UniqueDiffWithinAt ℝ unitSquare q :=
        ((uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc zero_lt_one)) q hq
      have hd : ∀ (G : Diagram X Y) c, DifferentiableAt ℝ (fun q => Φ (G.plaque c q)) q :=
        fun G c => (hΦ.comp (G.plaque_contDiff c)).differentiable (by simp) q
      rw [← (hd F' c).fderivWithin hu, fderivWithin_congr heq (heq hq), (hd F c').fderivWithin hu]
      exact hup c' q hq
    germ := fun top a ha => by
      rw [hT', hF']
      exact hgerm top a ha
    strand_cases := fun r s hs h => hstrand (T'.strand r s,
      (1 * outward (T'.graph.dir r)) • deriv (T'.strand r) s,
      (1 : ℝ) • T'.framing r s + (0 : ℝ) • deriv (T'.strand r) s, T'.colouring.ribbon r)
      (hT' ▸ ⟨r, s, hs, 1, one_pos, 1, one_pos, 0, rfl⟩) h
    plaque_cases := fun c =>
      (hplaque (unitSquare.domRestrict (T'.plaque c), Arrow.mk (T'.colouring.coupon c))
        (hT' ▸ ⟨c, rfl⟩)).imp (fun h q hq => h ⟨q, hq⟩) fun h q hq => h ⟨q, hq⟩
    base := fun r hr top a ha h => hT'b r hr (mem_iUnion.2 ⟨top, a, ha, h.symm⟩) }
  refine ⟨D.assembly.diagram, ?_⟩
  rw [D.figure_assembly, hT', hF']
  rfl

/-- The contents of a cube replaced, when the diagram `T` consists in the embedded cube of a diagram
`E` between the same boundaries as `F`. -/
theorem exists_replaced {Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hΦ : ContDiff ℝ ∞ Φ)
    (hinj : InjOn Φ (Icc 0 1)) (hmem : ∀ x ∈ Icc (0 : ℝ × ℝ × ℝ) 1, Φ x ∈ openCube)
    (hdet : ∀ x ∈ Icc (0 : ℝ × ℝ × ℝ) 1,
      0 < det3 (fderiv ℝ Φ x (1, 0, 0)) (fderiv ℝ Φ x (0, 1, 0)) (fderiv ℝ Φ x (0, 0, 1)))
    (T : Diagram A B) (E F : Diagram X Y)
    (hin : {z | z ∈ T.figure.1 ∧ z.1 ∈ Φ '' Icc 0 1} = (E.figure.map Φ).1 ∧
      {w | w ∈ T.figure.2 ∧ (range w.1 ∩ Φ '' Icc 0 1).Nonempty} = (E.figure.map Φ).2)
    (hup : ∀ c, ∀ q ∈ unitSquare, 0 < (fderiv ℝ (fun q => Φ (F.plaque c q)) q (0, 1)).2.2) :
    ∃ T' : Diagram A B, T'.figure =
      ({z | z ∈ T.figure.1 ∧ z.1 ∉ Φ '' Icc 0 1} ∪ (F.figure.map Φ).1,
        {w | w ∈ T.figure.2 ∧ Disjoint (range w.1) (Φ '' Icc 0 1)} ∪ (F.figure.map Φ).2) := by
  obtain ⟨Ψ, hΨ, hleft, -⟩ := exists_inverse hΦ hinj hmem hdet
  refine exists_replaced_of_germ hΦ hinj hmem hdet T F (fun top a ha => ?_) (fun z hz h => ?_)
    (fun w hw => ?_) hup
  · obtain ⟨δ, hδ, -, hm⟩ := Diagram.exists_common_margin ![E, F]
    have hx := Data.mem_Icc_of_mem_pts ha
    have hnear : ∀ᶠ q in 𝓝 (Φ (a.1.1, a.1.2, level top)), |(Ψ q).2.2 - level top| ≤ 2 * δ := by
      have h1 : Tendsto (fun q => |(Ψ q).2.2 - level top|) (𝓝 (Φ (a.1.1, a.1.2, level top)))
          (𝓝 0) := by
        have h2 : Continuous fun q => |(Ψ q).2.2 - level top| := by
          have := hΨ.continuous
          fun_prop
        have h3 := h2.tendsto (Φ (a.1.1, a.1.2, level top))
        rwa [(hleft _ hx).self_of_nhds, sub_self, abs_zero] at h3
      exact (h1.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < 2 * δ))).mono fun _ h => h.le
    filter_upwards [hnear] with q hq z hz
    have key : ∀ i j, z ∈ (((![E, F] : Fin 2 → Diagram X Y) i).figure.map Φ).1 →
        z ∈ (((![E, F] : Fin 2 → Diagram X Y) j).figure.map Φ).1 := by
      rintro i j ⟨y, hy, rfl⟩
      have h1 : y.1 ∈ Icc (0 : ℝ × ℝ × ℝ) 1 := by
        obtain ⟨r, s, hs, -, -, -, -, -, rfl⟩ := hy
        exact Data.strand_mem_Icc _ r hs
      rw [← hz, show Ψ (Φ y.1) = y.1 from (hleft y.1 h1).self_of_nhds] at hq
      exact ⟨y, (hm j).2.2.1 top y ((hm i).2.1 top y hy hq) hq, rfl⟩
    rw [← hz]
    exact (Set.ext_iff.1 hin.1 z).trans ⟨key 0 1, key 1 0⟩
  · obtain ⟨_, ⟨r, s, hs, -, -, -, -, -, rfl⟩, rfl⟩ := hin.1.subset ⟨hz, h⟩
    by_cases h : ∀ e, E.graph.IsFree (r, e) → s ≠ level e
    · exact Or.inl ⟨_, E.strand_mem_openCube r s hs h, rfl⟩
    · push Not at h
      obtain ⟨e, he, rfl⟩ := h
      obtain ⟨top, a, ha, -, -, hv⟩ := E.free_end (r, e) he
      exact Or.inr ⟨top, a, ha, congrArg Φ hv.1⟩
  · by_cases hc : ∀ q, w.1 q ∉ Φ '' Icc 0 1
    · exact Or.inl hc
    · push Not at hc
      obtain ⟨q, hq⟩ := hc
      obtain ⟨_, ⟨c, rfl⟩, rfl⟩ := hin.2.subset ⟨hw, _, mem_range_self q, hq⟩
      exact Or.inr fun q => ⟨_, E.plaque_mem_openCube c q q.2, rfl⟩

/-- **The value does not change.**  If `E` and `F` have equal values, the diagram with `F` in the
place of `E` has the value of `T`. -/
theorem exists_replaced_presentedVal_eq {V : Type u} [Category.{v} V] [Preadditive V]
    [MonoidalCategory V] [MonoidalPreadditive V] [BraidedCategory V] [RightRigidCategory V]
    {θ : 𝟭 V ≅ 𝟭 V} (hθ : TensorCat.IsRibbon θ) {Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hΦ : ContDiff ℝ ∞ Φ)
    (hinj : InjOn Φ (Icc 0 1)) (hmem : ∀ x ∈ Icc (0 : ℝ × ℝ × ℝ) 1, Φ x ∈ openCube)
    (hdet : ∀ x ∈ Icc (0 : ℝ × ℝ × ℝ) 1,
      0 < det3 (fderiv ℝ Φ x (1, 0, 0)) (fderiv ℝ Φ x (0, 1, 0)) (fderiv ℝ Φ x (0, 0, 1)))
    {A B X Y : Boundary V} (hA : A.IsCentred) (hB : B.IsCentred) (hX : X.IsCentred)
    (hY : Y.IsCentred) (T : Diagram A B) (E F : Diagram X Y)
    (hin : {z | z ∈ T.figure.1 ∧ z.1 ∈ Φ '' Icc 0 1} = (E.figure.map Φ).1 ∧
      {w | w ∈ T.figure.2 ∧ (range w.1 ∩ Φ '' Icc 0 1).Nonempty} = (E.figure.map Φ).2)
    (hup : ∀ c, ∀ q ∈ unitSquare, 0 < (fderiv ℝ (fun q => Φ (F.plaque c q)) q (0, 1)).2.2)
    (hE : E.presentedVal hθ hX hY = F.presentedVal hθ hX hY) :
    ∃ T' : Diagram A B, T'.figure =
        ({z | z ∈ T.figure.1 ∧ z.1 ∉ Φ '' Icc 0 1} ∪ (F.figure.map Φ).1,
          {w | w ∈ T.figure.2 ∧ Disjoint (range w.1) (Φ '' Icc 0 1)} ∪ (F.figure.map Φ).2) ∧
      T'.presentedVal hθ hA hB = T.presentedVal hθ hA hB := by
  obtain ⟨T', hT'⟩ := exists_replaced hΦ hinj hmem hdet T E F hin hup
  have h1 : ∀ z ∈ (F.figure.map Φ).1, z.1 ∈ Φ '' Icc 0 1 := by
    rintro _ ⟨_, ⟨r, s, hs, -, -, -, -, -, rfl⟩, rfl⟩
    exact ⟨_, Data.strand_mem_Icc F r hs, rfl⟩
  have h2 : ∀ w ∈ (F.figure.map Φ).2, range w.1 ⊆ Φ '' Icc 0 1 := by
    rintro _ ⟨_, ⟨c, rfl⟩, rfl⟩ _ ⟨q, rfl⟩
    exact ⟨_, openCube_subset_Icc (F.plaque_mem_openCube c q q.2), rfl⟩
  have h3 : ∀ z, z.1 ∉ Φ '' Icc 0 1 → (z ∈ T'.figure.1 ↔ z ∈ T.figure.1) := fun z hz => by
    rw [hT']
    exact ⟨fun h => h.elim (fun h => h.1) fun h => absurd (h1 z h) hz, fun h => Or.inl ⟨h, hz⟩⟩
  have h4 : ∀ w, Disjoint (range w.1) (Φ '' Icc 0 1) → (w ∈ T'.figure.2 ↔ w ∈ T.figure.2) :=
    fun w hw => by
      rw [hT']
      refine ⟨fun h => h.elim (fun h => h.1) fun h => ?_, fun h => Or.inl ⟨h, hw⟩⟩
      have h5 := mem_range_self (f := w.1) ⟨0, ⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩
      exact absurd (h2 w h h5) (disjoint_left.1 hw h5)
  refine ⟨T', hT', (Diagram.presentedVal_eq_of_spaceCube hθ hΦ hinj
    (fun x hx => ⟨(hmem x hx).1, Ioo_subset_Icc_self (hmem x hx).2⟩) hdet hA hB hX hY ![T', T]
      ![F, E] (Fin.forall_fin_two.2 ⟨⟨Set.ext fun z => ?_, Set.ext fun w => ?_⟩, hin⟩)
      ?_ ?_ hE.symm)⟩
  · show z ∈ T'.figure.1 ∧ _ ↔ _
    rw [hT']
    exact ⟨fun h => h.1.resolve_left fun h' => h'.2 h.2, fun h => ⟨Or.inr h, h1 z h⟩⟩
  · show w ∈ T'.figure.2 ∧ _ ↔ _
    rw [hT']
    refine ⟨fun h => h.1.resolve_left fun h' => ?_, fun h => ⟨Or.inr h, ?_⟩⟩
    · exact h.2.ne_empty h'.2.inter_eq
    · rw [inter_eq_left.2 (h2 w h)]
      exact ⟨_, mem_range_self ⟨0, ⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩⟩
  · exact Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨fun z h _ => h, fun z h hz => (h3 z hz).1 h⟩,
      Fin.forall_fin_two.2 ⟨fun z h hz => (h3 z hz).2 h, fun z h _ => h⟩⟩
  · exact Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨fun w h _ => h, fun w h hw => (h4 w hw).1 h⟩,
      Fin.forall_fin_two.2 ⟨fun w h hw => (h4 w hw).2 h, fun w h _ => h⟩⟩

end FurtherNotions.CubeReplace

end
