/-
The value of vertical strands with a disk.
-/
import Canon.Lemmas.Kirby.DiskValue.PlainValue
import Canon.Lemmas.Kirby.DiskValue.RingedMotion
import Canon.Lemmas.Kirby.EmbeddedTangle.Rows

/-!
# The value of vertical strands through a disk

Isotopic Kirby tangles in the cube have the same values.  Vertical strands which pass through a flat
round disk have the value of the dotted unknot round them.

## Main results

* `Kirby.CubeTangle.IsIsotopic.hasArrow`: values of isotopic Kirby tangles.
* `Kirby.CubeTangle.IsRow.hasVal`: the value of vertical strands through a disk.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB TangleB Manifold
open Kirby.KirbyTangleCat FurtherNotions FurtherNotions.KirbyPlug FurtherNotions.KirbyPlug.Enlargement
open FurtherNotions.CubeReplace FurtherNotions.KirbyValue
open scoped ContDiff

universe w v u

noncomputable section

namespace Kirby.DiskValue

variable {V : Type u} {X : Finset ℝ}

/-- A row of upward strands in the middle of the square. -/
theorem exists_pts_eq (c : V) (hX : ∀ e ∈ X, e ∈ Ioo (0 : ℝ) 1) :
    ∃ A : Boundary V, A.pts = (fun e => ((1 / 2, e), (1, 0), c, true)) '' X :=
  ⟨{  pts := (fun e => ((1 / 2, e), (1, 0), c, true)) '' X
      finite := X.finite_toSet.image _
      mem_openSquare := by
        rintro _ ⟨e, he, rfl⟩
        exact ⟨by norm_num, hX e he⟩
      framing_ne_zero := by
        rintro _ ⟨e, he, rfl⟩
        simp
      position_injective := by
        rintro _ ⟨e, he, rfl⟩ _ ⟨e', he', rfl⟩ h
        rw [(Prod.mk.inj h).2] }, rfl⟩

/-- The half planes of vertical strands are those of vertical ribbons. -/
theorem image_cylinder_eq [Category.{v} V] {c : V} {A : Boundary V} {K : CubeTangle X X}
    (hK : K.undotted = {p | p.1 ∈ X ∧ p.2.1 = 0 ∧ p.2.2 ∈ Icc 0 1})
    (hA : A.pts = (fun e => ((1 / 2, e), (1, 0), c, true)) '' X) :
    (fun z => (z.1, z.2.2.1)) '' A.cylinder.1 =
      pushPair toCube '' halfPlanes K.toKirbyTangle.toFramedTangleB := by
  have hb {p : ℝ × ℝ × ℝ} (hp : p ∈ K.undotted) :=
    mem_halfPlanes_of_isBlackboard K.toKirbyTangle.isBlackboard hp
  have hv : ∀ p ∈ K.undotted, ∃ k : ℝ, k ≠ 0 ∧
      (p, ((0 : ℝ), (0 : ℝ), k)) ∈ K.toKirbyTangle.orientedCarrier := fun p hp => by
    have h1 : (p, ((0 : ℝ), (-1 : ℝ), (0 : ℝ))) ∈ K.toKirbyTangle.framing := by
      rw [FramedTangleB.framing_eq_of_isBlackboard _ K.toKirbyTangle.isBlackboard]
      exact mem_image_of_mem _ hp
    obtain ⟨⟨q, w⟩, hj, e, hj0, -⟩ := K.toKirbyTangle.exists_mem_jets_of_mem_framing h1
    obtain rfl : q = p := e
    obtain ⟨δ, hδ, h2⟩ := K.toKirbyTangle.isVerticalAt_of_lines (ζ' := q.2.2)
      (sub_one_lt _) (lt_add_one _) fun q hq _ _ => by
        have hq' := hK.subset hq
        exact ⟨hq'.2.1, fun z _ _ h0 h1 =>
          hK.superset ⟨hq'.1, rfl, h0.le, K.height_eq ▸ h1.le⟩⟩
    obtain ⟨-, h3, h4⟩ := h2 _ hj (by simpa using hδ)
    have h5 : w = (0, 0, w.2.2) := Prod.ext h3 (Prod.ext h4 rfl)
    exact ⟨w.2.2, fun h => hj0 (Prod.ext h3 (Prod.ext h4 h)),
      h5 ▸ K.toKirbyTangle.jets_subset_orientedCarrier hj⟩
  ext ⟨q, w⟩
  constructor
  · rintro ⟨_, ⟨a, ha, t, ht, x, hx, y, hy, w, rfl⟩, e⟩
    obtain ⟨e', he', rfl⟩ := hA.subset ha
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    have hp : (e', (0 : ℝ), t) ∈ K.undotted := hK.superset ⟨he', rfl, ht⟩
    obtain ⟨k, hk, hv⟩ := hv _ hp
    refine ⟨((e', 0, t), (0, -2 * y, w)), (mem_halfPlanes_iff (hb hp) hv).2
      ⟨2 * y, w / k, by positivity, ?_⟩, ?_⟩
    · simp [hk]
    · simp [pushPair, fderiv_toCube, toCube]
  · rintro ⟨⟨p, u⟩, hu, e⟩
    have hp : p ∈ K.undotted := by
      obtain ⟨ν, -, hν, -⟩ := hu
      exact FramedTangleB.fst_mem_carrier_of_mem_framing _ hν
    obtain ⟨k, hk, hv⟩ := hv _ hp
    obtain ⟨s, r, hs, rfl⟩ := (mem_halfPlanes_iff (hb hp) hv).1 hu
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    obtain ⟨h1, h2, h3⟩ := hK.subset hp
    refine ⟨_, ⟨_, hA.superset ⟨p.1, h1, rfl⟩, p.2.2, h3, 1, one_pos, s / 2, by positivity, r * k,
      rfl⟩, ?_⟩
    simp [fderiv_toCube, toCube, h2]

attribute [local instance] KirbyValue.rightRigidCategory strandPairing

variable {E : Enlargement.{w} kirbyRings} {P : Boundary E.Obj}

/-- The value of a row of strands. -/
theorem evalObj_eq_of_pts_eq (hP : P.pts = (fun e => ((1 / 2, e), (1, 0), ⟨strand⟩, true)) '' X) :
    P.evalObj = ⟨KirbyTangleCat.mk X.card⟩ := by
  classical
  have h1 : P.pointList.Nodup := P.pairwise_pointList.imp fun {a b} h =>
    show a ≠ b from fun e => Boundary.Before.irrefl a (e ▸ h)
  have h2 : P.pts = P.pointList.toFinset := by
    ext a
    rw [List.coe_toFinset, mem_ofPred_eq, Boundary.mem_pointList]
  have h3 : P.pointList.length = X.card := by
    rw [← List.toFinset_card_of_nodup h1, ← ncard_coe_finset, ← h2, hP, ncard_image_of_injective,
      ncard_coe_finset]
    exact fun e e' h => (Prod.mk.inj (Prod.mk.inj h).1).2
  have h4 : P.colWord = (P.pointList.map fun _ => true).map (Prod.mk (⟨strand⟩ : E.Obj)) := by
    rw [List.map_map, Boundary.colWord]
    refine List.map_congr_left fun a ha => ?_
    obtain ⟨e, -, rfl⟩ := hP.subset ((Boundary.mem_pointList _).1 ha)
    rfl
  rw [RelativeHandlebody.evalObj_eq h4, List.length_map, h3]

/-- Vertical strands with a ring in place of a disk in the middle level which they pass through. -/
theorem exists_isRinged_row (hP : P.pts = (fun e => ((1 / 2, e), (1, 0), ⟨strand⟩, true)) '' X)
    {x r : ℝ} (hr : 0 < r) (hx : 0 < x - r ∧ x + r < 1) (hX : ∀ e ∈ X, |e - x| < r)
    (hP' : P.IsCentred) :
    ∃ R : Diagram P P, IsRinged P.cylinderDiagram R {toCube '' CubeTangle.flatDisk x r (1 / 2)} ∧
      R.presentedVal (E.isRibbon_twistIso isRibbon_twist) hP' hP' = E.rings.ring P.evalObj := by
  obtain ⟨b, hrb, hb⟩ := exists_between (lt_min (sub_pos.1 hx.1) (lt_sub_iff_add_lt'.2 hx.2))
  obtain ⟨hb1, hb2⟩ := lt_min_iff.1 hb
  have hb0 : 0 < b := hr.trans hrb
  -- the row in the middle
  let g : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun p => p + (0, x - 1 / 2, 0)
  have hg : ContDiff ℝ ∞ g := contDiff_id.add contDiff_const
  have hg' : ∀ p, fderiv ℝ g p = ContinuousLinearMap.id ℝ _ := fun p =>
    ((hasFDerivAt_id p).add_const _).fderiv
  have hX' : ∀ e ∈ X, |e - (x - 1 / 2) - 1 / 2| < r := fun e he => by
    convert hX e he using 2
    ring
  obtain ⟨Q, hQ⟩ := exists_pts_eq (⟨strand⟩ : E.Obj) (X := X.image (· - (x - 1 / 2))) fun _ h => by
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 h
    obtain ⟨h1, h2⟩ := abs_lt.1 (hX' e he)
    constructor <;> linarith
  have hQP : Q.cylinder.map g = P.cylinder := by
    refine Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) (image_empty _)
    · rintro ⟨_, ⟨a, ha, t, ht, x, hx, y, hy, w, rfl⟩, rfl⟩
      obtain ⟨_, he', rfl⟩ := hQ.subset ha
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 he'
      refine ⟨_, hP.superset ⟨e, he, rfl⟩, t, ht, x, hx, y, hy, w, ?_⟩
      simp [g]
    · rintro ⟨a, ha, t, ht, x, hx, y, hy, w, rfl⟩
      obtain ⟨e, he, rfl⟩ := hP.subset ha
      refine ⟨_, ⟨_, hQ.superset ⟨_, Finset.mem_image_of_mem _ he, rfl⟩, t, ht, x, hx, y, hy, w,
        rfl⟩, ?_⟩
      simp [g]
  obtain ⟨Y, hY, -, hbox⟩ := exists_row_midBox (X := Q) (by
    rintro _ ha
    obtain ⟨e, -, rfl⟩ := hQ.subset ha
    exact ⟨rfl, rfl⟩) hb0 (by
    rintro _ ha
    obtain ⟨_, he', rfl⟩ := hQ.subset ha
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 he'
    exact (hX' e he).trans hrb)
  obtain ⟨hin, hrow⟩ := hbox (b / 2) (half_pos hb0) (1 / 4) (by norm_num)
  -- the window
  let Ω := g ∘ midBox (b / 2) b (1 / 4)
  have hβ := contDiff_midBox (b / 2) b (1 / 4)
  have hΩ : ContDiff ℝ ∞ Ω := hg.comp hβ
  have hΩ' : ∀ q v, fderiv ℝ Ω q v = (b * v.1, 2 * b * v.2.1, 1 / 2 * v.2.2) := fun q v => by
    rw [fderiv_comp q (hg.differentiable (by simp) _) (hβ.differentiable (by simp) q), hg',
      ContinuousLinearMap.id_comp, fderiv_midBox]
    ring_nf
  have hΩq : ∀ q, Ω q = (1 / 2 + b * (q.1 - 1 / 2), x + 2 * b * (q.2.1 - 1 / 2),
      1 / 2 + 1 / 2 * (q.2.2 - 1 / 2)) := fun q => by
    simp only [Ω, g, Function.comp_apply, midBox, Prod.mk_add_mk]
    ring_nf
  have hrow' : ∀ e ∈ X, ((1 / 2, e, 1 / 2) : ℝ × ℝ × ℝ) ∈ Ω '' openCube := fun e he => by
    obtain ⟨q, hq, h⟩ := hrow _ (hQ.superset ⟨_, Finset.mem_image_of_mem _ he, rfl⟩)
    exact ⟨q, hq, (congrArg g h).trans (by simp [g])⟩
  have hinj : Function.Injective Ω := fun p q h => by
    rw [hΩq, hΩq] at h
    simp only [Prod.mk.injEq, add_right_inj, mul_eq_mul_left_iff, sub_left_inj, hb0.ne', or_false,
      mul_eq_zero, OfNat.ofNat_ne_zero, one_div, inv_eq_zero] at h
    exact Prod.ext h.1 (Prod.ext h.2.1 h.2.2)
  have hmem : ∀ q ∈ Icc (0 : ℝ × ℝ × ℝ) 1, Ω q ∈ openCube := fun q hq => by
    obtain ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩ := hq
    simp only [Prod.fst_zero, Prod.snd_zero, Prod.fst_one, Prod.snd_one] at h1 h2 h3 h4 h5 h6
    rw [hΩq]
    refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩ <;> simp only <;> nlinarith
  have hdet : ∀ q, 0 < det3 (fderiv ℝ Ω q (1, 0, 0)) (fderiv ℝ Ω q (0, 1, 0))
      (fderiv ℝ Ω q (0, 0, 1)) := fun q => by
    simp only [hΩ', det3]
    nlinarith [mul_pos hb0 hb0]
  have hup : ∀ q, 0 < (fderiv ℝ Ω q (0, 0, 1)).2.2 := fun q => by
    rw [hΩ']
    norm_num
  have hin' : MeetsIn P.cylinder Ω Y.cylinder := hQP ▸ hin.map (hβ.differentiable (by simp))
    (hg.differentiable (by simp)) (add_left_injective _)
  rw [← Boundary.figure_cylinderDiagram] at hin'
  -- the ring
  obtain ⟨F, hF, hFup⟩ := exists_upright_coupon (E.isRibbon_twistIso isRibbon_twist) hY
    (E.rings.ring Y.evalObj)
  obtain ⟨R, hR, hRv⟩ := exists_ring_of_plane hP' hY hΩ hinj.injOn hmem (fun q _ => hdet q)
    (.of_forall fun q => by simp [hΩq, sub_eq_zero]) (hup _) (T := P.cylinderDiagram) (by
      rw [Boundary.figure_cylinderDiagram]
      rfl) ((isCentredEvaluation_presentedVal _).vertical hP'
      (Boundary.isVertical_cylinderDiagram _)) hin' (by
      rw [Boundary.figure_cylinderDiagram]
      rintro _ ⟨a, ha, t, ht, x, hx, y, hy, w, rfl⟩ h
      obtain rfl : t = 1 / 2 := h
      obtain ⟨e, he, rfl⟩ := hP.subset ha
      exact hrow' e he) hF (hFup Ω (hΩ.differentiable (by simp)) fun q _ => hup q)
  refine ⟨R, ⟨rfl, ?_, 1, fun _ => _, fun _ => Ω, fun _ => Y, fun _ => F,
    (range_const (ι := Fin 1)).symm, Subsingleton.pairwise, ?_, fun _ => ⟨?_, ⟨hΩ, hinj.injOn,
      hmem, fun q _ => hdet q, ⟨1 / 4, 1 / 2, by norm_num, fun q => ?_⟩, hY, hin', r / (2 * b),
      ⟨by positivity, ?_⟩, ?_, fun a ha => ?_⟩, hF⟩⟩, hRv⟩
  · rw [IsColoured, Boundary.figure_cylinderDiagram]
    rintro _ ⟨a, ha, t, ht, x, hx, y, hy, w, rfl⟩
    obtain ⟨e, -, rfl⟩ := hP.subset ha
    rfl
  · rw [iUnion_const, hR, outside_outside_sup]
  · rw [hR]
    exact meetsIn_outside_sup _ _ _
  · refine (congrArg (fun p => p.2.2) (hΩq q)).trans ?_
    ring
  · rw [div_lt_iff₀ (by positivity)]
    linarith
  · refine Subset.antisymm ?_ ?_
    · rintro _ ⟨p, ⟨h1, h2⟩, rfl⟩
      refine ⟨(1 / 2 - p.2.1 / (2 * b), 1 / 2 + (p.1 - x) / (2 * b), 1 / 2), ⟨?_, rfl⟩,
        (hΩq _).trans ?_⟩
      · simp only [sub_sub_cancel_left, add_sub_cancel_left, even_two, Even.neg_pow, div_pow,
          ← add_div]
        gcongr
        linarith
      · simp only [toCube, h2]
        field_simp
        ring_nf
    · rintro _ ⟨q, ⟨h1, h2⟩, rfl⟩
      refine ⟨(x + 2 * b * (q.2.1 - 1 / 2), -(2 * b * (q.1 - 1 / 2)), 1 / 2), ⟨?_, rfl⟩,
        Eq.trans ?_ (hΩq q).symm⟩
      · have h3 := mul_le_mul_of_nonneg_left h1 (sq_nonneg (2 * b))
        rw [← mul_pow, mul_div_cancel₀ _ (by positivity)] at h3
        simp only
        linarith
      · simp only [toCube, h2]
        ring_nf
  · obtain ⟨⟨a', ha', t, -, _, -, _, -, _, e⟩, -⟩ := hin.1.ge
      ⟨_, ⟨a, ha, 1 / 2, by norm_num, 1, one_pos, 1, one_pos, 0, rfl⟩, rfl⟩
    obtain ⟨_, he', rfl⟩ := hQ.subset ha'
    obtain ⟨e', he, rfl⟩ := Finset.mem_image.1 he'
    have h1 : 1 / 2 + 2 * b * (a.1.2 - 1 / 2) = e' - (x - 1 / 2) := congrArg (fun z => z.1.2.1) e
    have h2 := hX' e' he
    rw [← h1, add_sub_cancel_left, abs_mul, abs_of_pos (by positivity : 0 < 2 * b)] at h2
    rwa [lt_div_iff₀' (by positivity)]

end Kirby.DiskValue

namespace Kirby.CubeTangle

open DiskValue

attribute [local instance] KirbyValue.rightRigidCategory strandPairing

variable {E : Enlargement.{w} kirbyRings} {X Y : Finset ℝ} {K K' : CubeTangle X Y}

/-- An isotopy of the box does not change the value. -/
theorem _root_.Kirby.DiskValue.HasArrow.of_image {a c a' c' : ℕ} {T : FramedTangleB a c}
    {T' : FramedTangleB a' c'} {𝒟 : Set (Set (ℝ × ℝ × ℝ))} {H : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hH : IsSupportedFamily (openBox 1 1) H) (hp : pushPair (H 1) '' halfPlanes T = halfPlanes T')
    {f : Arrow E.Obj} (h : HasArrow E T' ((H 1 '' ·) '' 𝒟) f) : HasArrow E T 𝒟 f := by
  obtain ⟨Θ, A, B, hA, hB, D, R, hΘ, g, r, e⟩ := h
  refine ⟨fun t p => Θ t (H t p), A, B, hA, hB, D, R, hΘ.comp hH, ?_, ?_, e⟩
  · rw [g, ← hp, ← image_comp, ← pushPair_comp ((hH.contDiff 1).differentiable (by simp))
      ((contDiff_toCube.comp (hΘ.contDiff 1)).differentiable (by simp))]
    rfl
  · rw [image_image] at r
    simpa only [image_image, Function.comp_apply] using r

/-- **Isotopic Kirby tangles** have the same values. -/
theorem IsIsotopic.hasArrow (h : K.IsIsotopic K') {f : Arrow E.Obj}
    (h' : HasArrow E K'.toKirbyTangle.toFramedTangleB K'.disks f) :
    HasArrow E K.toKirbyTangle.toFramedTangleB K.disks f := by
  obtain ⟨H, hH, hp, hd⟩ := h
  exact .of_image hH hp (hd ▸ h')

/-- **The value of vertical strands through a flat round disk** is the dotted unknot round them. -/
theorem IsRow.hasVal {K : CubeTangle X X} {x r z : ℝ} (h : K.IsRow x r z)
    (hr : ∀ e ∈ X, |e - x| < r) (E : Enlargement.{w} kirbyRings) :
    HasVal E K.toKirbyTangle.toFramedTangleB K.disks (ringAt (.mk X.card)) := by
  obtain ⟨⟨h0, h01, h1⟩, -⟩ := h.isOval.interval h.1 (h.2 ▸ mem_singleton _)
  have hr0 : 0 < |r| := by linarith
  have hX : ∀ e ∈ X, |e - x| < |r| := fun e he => (hr e he).trans_le (le_abs_self r)
  -- the disk is moved to the middle level
  obtain ⟨K₀, hK₀⟩ := exists_isRow K.bottom.mem_Ioo (x := x) (r := |r|) (z := 1 / 2)
    ⟨hr0, by linarith⟩ ⟨h0, h1⟩ ⟨by norm_num, by norm_num⟩ fun e he => (hX e he).ne
  refine (isIsotopic_of_isOval h.1 (hK₀.1.trans h.1.symm) h.2 hK₀.2 h.isOval
    (by simpa using hK₀.isOval)).hasArrow ?_
  obtain ⟨P, hP⟩ := exists_pts_eq (⟨strand⟩ : E.Obj) K.bottom.mem_Ioo
  have hP' : P.IsCentred := fun a ha => by
    obtain ⟨e, -, rfl⟩ := hP.subset ha
    exact ⟨rfl, rfl⟩
  obtain ⟨R, hR, hv⟩ := exists_isRinged_row hP hr0 ⟨h0, h1⟩ hX hP'
  refine ⟨fun _ p => p, P, P, hP', hP', P.cylinderDiagram, R, .refl _, ?_, ?_, ?_⟩
  · rw [Boundary.figure_cylinderDiagram]
    exact image_cylinder_eq hK₀.1 hP
  · rw [hK₀.2, image_singleton]
    exact hR
  · rw [hv]
    exact congrArg (fun Z => Arrow.mk (E.rings.ring Z)) (evalObj_eq_of_pts_eq hP)

end Kirby.CubeTangle

end
