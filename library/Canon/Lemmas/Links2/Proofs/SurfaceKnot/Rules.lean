import Canon.Lemmas.Links2.Proofs.SurfaceKnot.Colouring

/-!
# The rules of a colouring of a surface diagram

`SurfaceKnot.Family.ObeysRules` lists the rules that the colours of the points of a projected
surface follow; `SurfaceKnot.Colouring` is the official notion of a colouring of a broken surface
diagram. At every time at which the projection is generic the functions that obey the rules are
the colours of the official colourings.
-/

noncomputable section

open Set Filter Topology Quandles
open scoped Manifold ContDiff RealInnerProductSpace

namespace Published2.Links.SurfaceKnot

open _root_.SurfaceKnot (Atlas Family E2 E3 E4 proj lift lastCoord eq_of_proj_lastCoord
  continuous_lift proj_lift lastCoord_lift lift_proj_lastCoord)

variable {M : Type*} [TopologicalSpace M] [CompactSpace M] [T2Space M] {A : Atlas M}
  {e : Family A} {t : ℝ}

/-- Forgetting the time near a member. -/
theorem tendsto_slice {Y : Type*} [TopologicalSpace Y] (t s : ℝ) (y : Y) :
    Tendsto (fun q : ℝ × Y => (t, q.2)) (𝓝 (s, y)) (𝓝 (t, y)) :=
  (continuous_const.prodMk continuous_snd).tendsto (s, y)

/-- The equations of a sheet at nearby times give equations of the sheet of the member at rest. -/
def sheetDataMember {d : M} (S : e.SheetData t d) :
    (knotFamily (member e t)).SheetData 0 (d : Surface A) where
  side q := S.side (t, q.2)
  sheetLevel q := S.sheetLevel (t, q.2)
  point q := S.point (t, q.2)
  side_self := S.side_self
  sheetLevel_self := S.sheetLevel_self
  side_deriv := by
    obtain ⟨D, c, hc, hD, hDη⟩ := S.side_deriv
    refine ⟨D.comp ((0 : ℝ × E3 →L[ℝ] ℝ).prod (ContinuousLinearMap.snd ℝ ℝ E3)), c, hc,
      hD.comp (f := fun q : ℝ × E3 => (t, q.2)) _
        ((hasStrictFDerivAt_const t _).prodMk hasStrictFDerivAt_snd), fun η => ?_⟩
    exact (hDη η).trans (congrArg (fun v => c * ⟪v, η⟫) (normal_knotFamily e t 0 d).symm)
  sheetLevel_continuous := by
    filter_upwards [(tendsto_slice t 0 (e.shadow t d)).eventually S.sheetLevel_continuous] with q hq
    exact hq.comp (f := fun q : ℝ × E3 => (t, q.2)) (tendsto_slice t q.1 q.2)
  side_continuous := by
    filter_upwards [(tendsto_slice t 0 (e.shadow t d)).eventually S.side_continuous] with q hq
    exact hq.comp (f := fun q : ℝ × E3 => (t, q.2)) (tendsto_slice t q.1 q.2)
  point_continuous := S.point_continuous.comp (f := fun q : ℝ × E3 => (t, q.2))
    (tendsto_slice t 0 (e.shadow t d))
  point_self := S.point_self
  eventually_point := (tendsto_slice t 0 d).eventually S.eventually_point
  eventually_shadow := (tendsto_slice t 0 (e.shadow t d)).eventually S.eventually_shadow

omit [CompactSpace M] [T2Space M] in
/-- Two systems of equations of one sheet vanish at the same points of three-space. -/
theorem eventually_side_eq_zero [CompactSpace M] [T2Space M] {d : M} (S S' : e.SheetData t d) :
    ∀ᶠ x in 𝓝 (e.shadow t d), S'.side (t, x) = 0 → S.side (t, x) = 0 := by
  have hin : Tendsto (fun x : E3 => (t, x)) (𝓝 (e.shadow t d)) (𝓝 (t, e.shadow t d)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have hpt : Tendsto (fun a : M => (t, a)) (𝓝 d) (𝓝 (t, d)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have hL : Tendsto (fun x : E3 => (t, lift x (S'.sheetLevel (t, x)))) (𝓝 (e.shadow t d))
      (𝓝 (t, e.toFun t d)) := by
    refine tendsto_const_nhds.prodMk_nhds ?_
    have h1 : ContinuousAt (fun x : E3 => lift x (S'.sheetLevel (t, x))) (e.shadow t d) :=
      continuous_lift.continuousAt.comp (f := fun x : E3 => (x, S'.sheetLevel (t, x)))
        (continuousAt_id.prodMk (S'.sheetLevel_continuous.self_of_nhds.comp
          (f := fun x : E3 => (t, x)) hin))
    have h2 := h1.tendsto
    rwa [S'.sheetLevel_self, Family.shadow, Family.level, lift_proj_lastCoord] at h2
  filter_upwards [hL.eventually (e.eventually_mem_of_toFun_eq (hpt.eventually S.eventually_point)),
    hin.eventually S'.eventually_shadow] with x hx hx' h0
  obtain ⟨h1, h2⟩ := hx' h0
  obtain ⟨-, h3, -⟩ := hx (S'.point (t, x))
    (eq_of_proj_lastCoord (h1.trans (proj_lift _ _).symm) (h2.trans (lastCoord_lift _ _).symm))
  rwa [h1] at h3

/-- Two systems of equations of one sheet have the same sides. -/
theorem eventually_sign_side_eq {d : M} (hd : e.IsImmersedAt t d) (S S' : e.SheetData t d) :
    ∀ᶠ x in 𝓝 (e.shadow t d), SignType.sign (S.side (t, x)) = SignType.sign (S'.side (t, x)) := by
  filter_upwards [eventually_side_eq_zero S S', eventually_side_eq_zero S' S,
    (S.eventually_positiveSide_iff hd).self_of_nhds,
    (S'.eventually_positiveSide_iff hd).self_of_nhds] with x h1 h2 h3 h4
  have hpos := h3.symm.trans h4
  rcases lt_trichotomy (S.side (t, x)) 0 with h | h | h
  · rw [sign_neg h, sign_neg]
    exact (lt_or_gt_of_ne fun h0 => h.ne (h1 h0)).resolve_right fun h0 => h.not_gt (hpos.2 h0)
  · rw [h, h2 h]
  · rw [sign_pos h, sign_pos (hpos.1 h)]

/-- The sides of a sheet of a family and of its member at rest agree. -/
theorem eventually_sign_sideAt {d : M} (hd : e.IsImmersedAt t d) :
    ∀ᶠ x in 𝓝 (e.shadow t d),
      SignType.sign ((knotFamily (member e t)).sideAt 0 (d : Surface A) x) =
        SignType.sign (e.sideAt t d x) := by
  have hd' : (knotFamily (member e t)).IsImmersedAt 0 (d : Surface A) :=
    ((knotFamily (member e t)).isImmersedAt_iff 0 (d : Surface A)).2 fun h =>
      (e.isImmersedAt_iff t d).1 hd ((normal_knotFamily e t 0 d).symm.trans h)
  refine (eventually_sign_side_eq hd' (sheetDataMember (e.sheetData t hd))
    ((knotFamily (member e t)).sheetData 0 hd')).mono fun x hx => ?_
  rw [Family.sideAt_eq hd', Family.sideAt_eq hd]
  exact hx.symm

variable {X : Type*} [Quandle X] (hgen : (member e t).HasGenericProjection)

include hgen

/-- Where the official surface-knot has a generic projection, the family is regular. -/
theorem isRegularAt : e.IsRegularAt t :=
  have h := isRegularAt_rest e hgen
  ⟨h.branch, h.branch_alone, h.double, h.triple, h.no_quadruple⟩

/-- Near a point the sides of the sheets above it in the family and in the member at rest agree. -/
theorem eventually_sign_sideAt_above (a : M) :
    ∀ᶠ p in 𝓝 a, ∀ d ∈ e.sheetsAbove t (e.toFun t a),
      SignType.sign ((knotFamily (member e t)).sideAt 0 (d : Surface A) (e.shadow t p)) =
        SignType.sign (e.sideAt t d (e.shadow t p)) := by
  have h := isRegularAt hgen
  refine (List.finite_toSet _).eventually_all.2 fun d hd => ?_
  have hsh : Tendsto (e.shadow t) (𝓝 a) (𝓝 (e.shadow t d)) := by
    rw [(h.mem_sheetsAbove.1 hd).1]
    exact (proj.continuous.comp (e.continuous_toFun t)).tendsto a
  exact hsh.eventually (eventually_sign_sideAt (h.isImmersedAt_of_mem hd))

/-- A function obeys the rules for the family exactly when it does so for the member at rest. -/
theorem obeysRules_knotFamily_iff (c : M → X) :
    (knotFamily (member e t)).ObeysRules 0 (c : Surface A → X) ↔ e.ObeysRules t c := by
  have hmem : ∀ a b : M, e.sheetsAbove t (e.toFun t a) = [b] →
      b ∈ e.sheetsAbove t (e.toFun t a) := fun a b h => h ▸ List.mem_singleton_self b
  constructor
  · intro hc
    refine ⟨hc.sheet, fun a ha N hN => ?_, fun a b hab N hN => ?_⟩
    · obtain ⟨p, hp, hneg, hcp⟩ := hc.negative a ha _
        (inter_mem hN (eventually_sign_sideAt_above hgen a))
      exact ⟨p, hp.1, fun d hd => sign_eq_neg_one_iff.1
        ((hp.2 d hd).symm.trans (sign_eq_neg_one_iff.2 (hneg d hd))), hcp⟩
    · obtain ⟨p, hp, hpos, hcp⟩ := hc.positive a b hab _
        (inter_mem hN (eventually_sign_sideAt_above hgen a))
      exact ⟨p, hp.1, sign_eq_one_iff.1
        ((hp.2 b (hmem a b hab)).symm.trans (sign_eq_one_iff.2 hpos)), hcp⟩
  · intro hc
    refine ⟨hc.sheet, fun a ha N hN => ?_, fun a b hab N hN => ?_⟩
    · obtain ⟨p, hp, hneg, hcp⟩ := hc.negative a ha _
        (inter_mem hN (eventually_sign_sideAt_above hgen a))
      exact ⟨p, hp.1, fun d hd => sign_eq_neg_one_iff.1
        ((hp.2 d hd).trans (sign_eq_neg_one_iff.2 (hneg d hd))), hcp⟩
    · obtain ⟨p, hp, hpos, hcp⟩ := hc.positive a b hab _
        (inter_mem hN (eventually_sign_sideAt_above hgen a))
      exact ⟨p, hp.1, sign_eq_one_iff.1
        ((hp.2 b (hmem a b hab)).trans (sign_eq_one_iff.2 hpos)), hcp⟩

/-- **The rules are those of an official colouring.** For every family of surfaces and every time
at which the projection is generic, a function on the surface obeys the rules exactly when it gives
the colours of an official colouring of the broken surface diagram. -/
theorem obeysRules_iff (c : M → X) :
    e.ObeysRules t c ↔ ∃ C : (member e t).Colouring X, C.colour = c := by
  rw [← obeysRules_knotFamily_iff hgen]
  have h := (member e t).isRegularAt_movingFamily
    (ψ := fun _ => Diffeomorph.refl (𝓡 4) E4 ∞) (s := 0) contDiff_snd hgen
  constructor
  · intro hc
    exact ⟨_root_.SurfaceKnot.Colouring.ofGerm (member e t) contDiff_snd h c
      (hc.isGermColouring h ((member e t).finite_branch contDiff_snd hgen)), rfl⟩
  · rintro ⟨C, rfl⟩
    exact (member e t).obeysRules_colour contDiff_snd h C

end Published2.Links.SurfaceKnot
