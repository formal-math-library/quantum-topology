/-
The ball left by the cuts of the closed diagram.
-/
import Canon.Lemmas.BorderedFloer.Gluing.Proofs.SeamModels
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Export.Proofs.Annulus
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Export.Proofs.Column
import Mathlib.Analysis.Convex.GaugeRescale

/-!
# The ball left by the cuts

Off the axes the layer is a cylinder over the open square, and the first body cut along its discs
is a cylinder over the open outside region.  The columns of the square are stretched over that
region, so that the union of the two cylinders is an open box.

## Main results

* `FloerTheory.BorderedUniqueness.IsExportSetting.nonempty_homeomorph_cut`: **the ball**.
-/

open scoped Manifold Topology Real unitInterval
open Set Metric Function Filter BorderedFloer BorderedFloer.Gluing BorderedFloer.AnalyticDiagramTest
  BorderedFloer.PointedMatchedCircle

noncomputable section

namespace FloerTheory.BorderedUniqueness

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) (⊤ : ℕ∞) M] {H : AnalyticBorderedDiagram torusCircle}
  {o : Manifold.Orientation (𝓡∂ 3) M} {φ : ℝ × ℝ → M} {ψ : torusCircle.Surface → M}
  {e : H.Surface → M} {Hα Hβ : Set M} {turn : ℝ → ℝ} {Κ : torusCircle.Surface × ℝ → M}
  {h : M → M} (hE : IsExportSetting H o φ ψ e Hα Hβ turn Κ h)

include hE

/-- The two regions of the surface meet in the marked circle. -/
theorem IsExportSetting.mem_markedCircle {z : torusCircle.Surface}
    (hc : z ∈ Surface.markedComplement torusCircle) (hd : z ∈ Surface.markedDisc torusCircle) :
    z ∈ range (Surface.markedCircle torusCircle) := by
  rcases hE.mem_both_iff.1 ⟨hE.boundary_mem_lower_iff.2 hc, hE.boundary_mem_upper_iff.2 hd⟩ with
    ⟨x, hx, he⟩ | hz
  · exact absurd he (hE.piece.ne_boundary hx z)
  · exact hE.injective.mem_set_image.1 hz

/-- An axis meets the outside region in the marked circle and its core. -/
theorem IsExportSetting.mem_markedCircle_or_core {z : torusCircle.Surface} {s : Fin 2}
    (hc : z ∈ Surface.markedComplement torusCircle) (hz : z ∈ axisSet φ ψ s) :
    z ∈ range (Surface.markedCircle torusCircle) ∨ z ∈ Surface.handleCore torusCircle s := by
  obtain ⟨t, ht⟩ := hz
  rw [hE.torus.axis_fract] at ht
  have h01 : Int.fract t ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
  by_cases hm : Int.fract t ∈ Icc (1 / 4 : ℝ) (3 / 4)
  · exact .inr (hE.injective.mem_set_image.1 ((hE.torus.mem_core_iff s _).2 ⟨_, hm, ht⟩))
  · rw [mem_Icc, not_and_or, not_le, not_le] at hm
    refine .inl (hE.mem_markedCircle hc (hE.injective.mem_set_image.1 ?_))
    rw [ht]
    exact (hE.torus.axis_mem_markedDisc_iff s h01).2 (hm.imp le_of_lt le_of_lt)

/-- A core lies on its axis in the outside region. -/
theorem IsExportSetting.core_subset {z : torusCircle.Surface} {s : Fin 2}
    (hz : z ∈ Surface.handleCore torusCircle s) :
    z ∈ axisSet φ ψ s ∧ z ∈ Surface.markedComplement torusCircle := by
  obtain ⟨t, -, ht⟩ := (hE.torus.mem_core_iff s _).1 (mem_image_of_mem ψ hz)
  obtain ⟨q, r, -, hr, rfl⟩ := hz
  exact ⟨⟨t, ht⟩, r, _, hr, rfl⟩

variable {κ : E2 → torusCircle.Surface} {ed : Fin (2 * 1) × Bool → ℝ → E2}
  (hκ : IsOutsideDisc torusCircle κ ed)

/-- The open box. -/
private def cutBox : Set (ℂ × ℝ) :=
  {q | q.1.re ∈ Ioo (0 : ℝ) 1 ∧ q.1.im ∈ Ioo (0 : ℝ) 1 ∧ q.2 ∈ Ioo (0 : ℝ) 1}

omit [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) (⊤ : ℕ∞) M] hE in
include hκ in
/-- Over a point of the open disc there is no other point. -/
private theorem eq_of_ball {u v : E2} (hu : u ∈ ball (0 : E2) 1) (hv : v ∈ closedBall (0 : E2) 1)
    (he : κ v = κ u) : v = u :=
  (hκ.isSeamDisc.eq_or_of_apply_eq hv (ball_subset_closedBall hu) he).resolve_right
    fun ⟨_, _, _, hw, _, h2⟩ => (mem_ball_zero_iff.1 hu).ne
      (mem_sphere_zero_iff_norm.1 (h2 ▸ hκ.isSeamDisc.mapsTo_edge _ hw))

omit [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) (⊤ : ℕ∞) M] hE in
include hκ in
/-- The open disc is just over the outside region off the marked circle and the cores. -/
private theorem ball_iff {u : E2} (hu : u ∈ closedBall (0 : E2) 1) :
    u ∈ ball (0 : E2) 1 ↔ κ u ∉ range (Surface.markedCircle torusCircle) ∧
      ∀ s, κ u ∉ Surface.handleCore torusCircle s := by
  constructor
  · intro hb
    refine ⟨fun hm => ?_, fun s hm => ?_⟩
    · obtain ⟨v, hv, he⟩ := hκ.freeRim_eq.ge hm
      exact (mem_ball_zero_iff.1 hb).ne (mem_sphere_zero_iff_norm.1
        (eq_of_ball hκ hb (sphere_subset_closedBall hv.1) he ▸ hv.1))
    · obtain ⟨_, ⟨w, hw, rfl⟩, he⟩ := (hκ.edge_eq s).ge hm
      have hws := hκ.isSeamDisc.mapsTo_edge (s, true) hw
      exact (mem_ball_zero_iff.1 hb).ne (mem_sphere_zero_iff_norm.1
        (eq_of_ball hκ hb (sphere_subset_closedBall hws) he ▸ hws))
  · rintro ⟨h1, h2⟩
    by_contra hb
    have hs : u ∈ sphere (0 : E2) 1 := mem_sphere_zero_iff_norm.2
      ((mem_closedBall_zero_iff.1 hu).antisymm (not_lt.1 fun hl => hb (mem_ball_zero_iff.2 hl)))
    by_cases hfr : u ∈ freeRim ed
    · exact h1 (hκ.freeRim_eq ▸ mem_image_of_mem κ hfr)
    obtain ⟨⟨s, b⟩, w, hw, rfl⟩ := mem_iUnion.1 (not_not.1 fun hn => hfr ⟨hs, hn⟩)
    refine h2 s (hκ.edge_eq s ▸ ⟨_, ⟨w, Ioo_subset_Icc_self hw, rfl⟩, ?_⟩)
    cases b
    exacts [hκ.isSeamDisc.apply_edge s w (Ioo_subset_Icc_self hw), rfl]

variable {G : E3 → M} {d : (Fin H.alphaCount ⊕ Fin (2 * 1)) × Bool → E2 → E3} {l : E2 → E3}
  (hG : IsBallCut Hα (e '' {H.puncture}ᶜ ∪ ψ '' Surface.markedComplement torusCircle)
    (alphaCurve H e ψ) G d)
  (hl : IsSeamLift (e '' {H.puncture}ᶜ ∪ ψ '' Surface.markedComplement torusCircle)
    (alphaCurve H e ψ) G (ψ ∘ κ) ed l)

omit hG hl in
include hκ in
/-- The open square off the marked disc is a copy of the open disc of the outside region. -/
private theorem exists_outsideCoordinates :
    ∃ (ζ : ℝ × ℝ → torusCircle.Surface) (θ : ℝ × ℝ → E2) (P : Set (ℝ × ℝ)),
      Continuous ζ ∧ (∀ x, ψ (ζ x) = φ x) ∧ IsOpen P ∧ Pᶜ.Nonempty ∧
      P ⊆ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 ∧
      (∀ x ∈ P, ζ x ∈ Surface.markedComplement torusCircle ∧
        ζ x ∉ Surface.markedDisc torusCircle) ∧
      ContinuousOn θ P ∧ (∀ x, θ x ∈ ball (0 : E2) 1) ∧ (∀ x ∈ P, κ (θ x) = ζ x) ∧
      ∀ u ∈ ball (0 : E2) 1, ∃ x ∈ P, ζ x = κ u ∧ θ x = u := by
  have hψ := hE.piece.bordered.isEmbedding_boundary.1
  have : CompactSpace torusCircle.Surface := Quot.compactSpace
  have hT := hE.torus
  have hmem : ∀ x, φ x ∈ range ψ := fun x => hE.range_eq ▸ mem_range_self x
  set ζ : ℝ × ℝ → torusCircle.Surface := fun x => hψ.toHomeomorph.symm ⟨φ x, hmem x⟩
  have hζ : ∀ x, ψ (ζ x) = φ x := fun x =>
    congrArg Subtype.val (hψ.toHomeomorph.apply_symm_apply ⟨φ x, hmem x⟩)
  set P : Set (ℝ × ℝ) := Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 ∩
    (φ ⁻¹' (ψ '' Surface.markedDisc torusCircle))ᶜ
  have hdiscC : IsClosed (ψ '' Surface.markedDisc torusCircle) := by
    rw [← hE.piece.snd_boundary]
    exact hE.piece.isCompact_snd.isClosed.inter (isCompact_range hψ.continuous).isClosed
  have hPz : ∀ x ∈ P, ζ x ∈ Surface.markedComplement torusCircle ∧
      ζ x ∉ Surface.markedDisc torusCircle := fun x hx => by
    have hnd : ζ x ∉ Surface.markedDisc torusCircle := fun hm =>
      hx.2 ⟨_, hm, hζ x⟩
    rw [← hE.boundary_mem_lower_iff]
    exact ⟨((show ψ (ζ x) ∈ Hα ∪ Hβ from hE.piece.union_eq.symm ▸ mem_univ _)).resolve_right
      fun hm => hnd (hE.boundary_mem_upper_iff.1 hm), hnd⟩
  have hθex : ∀ x, ∃ u ∈ ball (0 : E2) 1, x ∈ P → κ u = ζ x := fun x => by
    by_cases hx : x ∈ P
    · obtain ⟨hc, hnd⟩ := hPz x hx
      obtain ⟨u, hu, hue⟩ := hκ.image_eq.ge hc
      refine ⟨u, (ball_iff hκ hu).2 ⟨?_, fun s hm => ?_⟩, fun _ => hue⟩
      · rintro ⟨t, ht⟩
        exact hnd (hue ▸ ht ▸ (markedCircle_mem t).1)
      · obtain ⟨t, ht⟩ := (hE.core_subset (hue ▸ hm)).1
        exact (hT.open_square hx.1).2 s t ((hζ x).symm.trans ht)
    · exact ⟨0, mem_ball_self one_pos, fun h' => absurd h' hx⟩
  choose θ hθb hθ using hθex
  refine ⟨ζ, θ, P, hψ.toHomeomorph.symm.continuous.comp (hE.continuous.subtype_mk _), hζ,
    (isOpen_Ioo.prod isOpen_Ioo).inter (hdiscC.preimage hE.continuous).isOpen_compl,
    ⟨(0, 0), fun hm => lt_irrefl (0 : ℝ) hm.1.1.1⟩, inter_subset_left, hPz, fun x hx => ?_, hθb,
    hθ, fun u hu => ?_⟩
  · refine Canon.tendsto_of_unique_fibre (isCompact_closedBall (0 : E2) 1) (f := ψ ∘ κ)
      (eventually_nhdsWithin_of_forall fun y _ => ball_subset_closedBall (hθb y))
      (hψ.continuous.comp_continuousOn hκ.isSeamDisc.continuousOn_map) ?_
      fun v hv he => eq_of_ball hκ (hθb x) hv (hE.injective he)
    have hx' : ψ (κ (θ x)) = φ x := (congrArg ψ (hθ x hx)).trans (hζ x)
    exact (hE.continuous.continuousWithinAt.congr
      (fun y hy => (congrArg ψ (hθ y hy)).trans (hζ y)) hx').tendsto
  · obtain ⟨hnc, hnk⟩ := (ball_iff hκ (ball_subset_closedBall hu)).1 hu
    have hc : κ u ∈ Surface.markedComplement torusCircle :=
      hκ.image_eq ▸ mem_image_of_mem κ (ball_subset_closedBall hu)
    rcases hT.exists_axis_or_open (κ u) with ⟨s, t, -, ht⟩ | ⟨x, hx, hxe⟩
    · exact ((hE.mem_markedCircle_or_core hc ⟨t, ht⟩).elim hnc (hnk s)).elim
    have hs : ζ x = κ u := hE.injective ((hζ x).trans hxe.symm)
    have hxP : x ∈ P := ⟨hx, fun ⟨z, hz, hze⟩ => hnc (hE.mem_markedCircle hc
      (hE.injective (hze.trans hxe.symm) ▸ hz))⟩
    exact ⟨x, hxP, hs, eq_of_ball hκ hu (ball_subset_closedBall (hθb x)) ((hθ x hxP).trans hs)⟩

include hκ hG hl in
/-- The first body off the surface and the discs is a cylinder over the open disc. -/
private theorem exists_cutCylinder :
    ∃ W : E2 × ℝ → M, ContinuousOn W (closedBall (0 : E2) 1 ×ˢ Icc (0 : ℝ) 1) ∧
      (∀ u ∈ closedBall (0 : E2) 1, W (u, 0) = h (ψ (κ u))) ∧
      InjOn W (ball (0 : E2) 1 ×ˢ Ioo (0 : ℝ) 1) ∧
      (∀ p ∈ ball (0 : E2) 1 ×ˢ Ioo (0 : ℝ) 1, ∃ y ∈ Hα, W p = h y ∧
        y ∉ e '' {H.puncture}ᶜ ∪ ψ '' Surface.markedComplement torusCircle ∧
        ∀ i, y ∉ G '' (d (i, true) '' closedBall 0 1)) ∧
      ∀ y ∈ Hα, y ∉ Hβ → (∀ i, y ∉ G '' (d (i, true) '' closedBall 0 1)) →
        ∃ p ∈ ball (0 : E2) 1 ×ˢ Ico (0 : ℝ) 1, W p = h y := by
  classical
  obtain ⟨Φ, hΦ0, hΦn⟩ := exists_cylinderChart hl.continuousOn_lift hl.injOn_lift hl.mapsTo_lift
  set W : E2 × ℝ → M := fun p =>
    if hp : p ∈ closedBall (0 : E2) 1 ×ˢ Icc (0 : ℝ) 1 then
      h (G (Φ (⟨p.1, hp.1⟩, ⟨p.2, hp.2⟩))) else h (G 0) with hWdef
  have hW : ∀ {u : E2} {t : ℝ} (hu : u ∈ closedBall (0 : E2) 1) (ht : t ∈ Icc (0 : ℝ) 1),
      W (u, t) = h (G (Φ (⟨u, hu⟩, ⟨t, ht⟩))) := fun hu ht => dif_pos (mk_mem_prod hu ht)
  have hin : ∀ {u : E2} {t : ℝ} (hu : u ∈ closedBall (0 : E2) 1) (ht : t ∈ Icc (0 : ℝ) 1),
      u ∈ ball (0 : E2) 1 → t ∈ Ioo (0 : ℝ) 1 →
      (Φ (⟨u, hu⟩, ⟨t, ht⟩) : E3) ∉ sphere (0 : E3) 1 := fun {u t} hu ht hb ht' hs => by
    rcases (hΦn _).1 (mem_sphere_zero_iff_norm.1 hs) with h1 | h1 | h1
    · exact (mem_ball_zero_iff.1 hb).ne h1
    · exact ht'.1.ne' (congrArg Subtype.val h1)
    · exact ht'.2.ne (congrArg Subtype.val h1)
  have hone : ∀ {p : E3}, p ∈ closedBall (0 : E3) 1 → p ∉ sphere (0 : E3) 1 →
      ∀ q ∈ closedBall (0 : E3) 1, G q = G p → q = p := fun {p} hp hs q hq he =>
    (hG.eq_or_of_apply_eq hq hp he).resolve_right fun ⟨i, b, z, hz, _, h2⟩ =>
      hs (h2 ▸ hG.mapsTo_disc _ hz)
  refine ⟨W, ?_, fun u hu => ?_, ?_, ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    refine (hE.push.isEmbedding.continuous.comp (hG.continuousOn_map.comp_continuous
      (f := fun p : ↥(closedBall (0 : E2) 1 ×ˢ Icc (0 : ℝ) 1) =>
        (Φ (⟨p.1.1, p.2.1⟩, ⟨p.1.2, p.2.2⟩) : E3)) (by fun_prop) fun p => (Φ _).2)).congr
      fun p => (hW p.2.1 p.2.2).symm
  · rw [hW hu (left_mem_Icc.2 zero_le_one)]
    show h (G (Φ (⟨u, hu⟩, 0) : E3)) = _
    rw [hΦ0, hl.apply_lift u hu, comp_apply]
  · rintro ⟨u, t⟩ ⟨hu, ht⟩ ⟨u', t'⟩ ⟨hu', ht'⟩ he
    rw [hW (ball_subset_closedBall hu) (Ioo_subset_Icc_self ht),
      hW (ball_subset_closedBall hu') (Ioo_subset_Icc_self ht')] at he
    have hp := Φ.injective (Subtype.ext (hone (Φ _).2 (hin _ _ hu' ht') _ (Φ _).2
      (hE.push.isEmbedding.injective he)))
    exact congrArg (fun a => ((a.1 : E2), (a.2 : ℝ))) hp
  · rintro ⟨u, t⟩ ⟨hu, ht⟩
    rw [hW (ball_subset_closedBall hu) (Ioo_subset_Icc_self ht)]
    have hs := hin (ball_subset_closedBall hu) (Ioo_subset_Icc_self ht) hu ht
    refine ⟨_, hG.image_eq ▸ mem_image_of_mem G (Φ _).2, rfl,
      fun hm => hs ((hG.mem_iff (Φ _).2).1 hm).1, ?_⟩
    rintro i ⟨_, ⟨z, hz, rfl⟩, he⟩
    exact hs (hone (Φ _).2 hs _ (hG.disc_mem_closedBall _ hz) he ▸ hG.mapsTo_disc _ hz)
  · intro y hy hnU hnD
    obtain ⟨p, hp, rfl⟩ := hG.image_eq.ge hy
    have hoff : ∀ i z, z ∈ closedBall (0 : E2) 1 → ∀ b, p ≠ d (i, b) z := by
      intro i z hz b hpe
      refine hnD i ⟨_, ⟨z, hz, rfl⟩, ?_⟩
      rw [hpe]
      cases b
      exacts [hG.apply_disc i z hz, rfl]
    obtain ⟨⟨⟨u, hu⟩, ⟨t, ht⟩⟩, hpΦ⟩ := Φ.surjective ⟨p, hp⟩
    have hpe : (Φ (⟨u, hu⟩, ⟨t, ht⟩) : E3) = p := congrArg Subtype.val hpΦ
    refine ⟨(u, t), ?_, by rw [hW hu ht, hpe]⟩
    by_cases hs : p ∈ sphere (0 : E3) 1
    · have hF' := (hG.mem_iff hp).2 ⟨hs, fun i ⟨z, hz, hze⟩ =>
        hoff i.1 z (ball_subset_closedBall hz) i.2 hze.symm⟩
      rcases hF' with hs' | ⟨c, hc, hce⟩
      · exact absurd (hE.mem_both_iff.2 (.inl hs')).2 hnU
      obtain ⟨v, hv, hve⟩ := hκ.image_eq.ge hc
      have hGl : G (l v) = G p := by rw [hl.apply_lift v hv, comp_apply, hve, hce]
      have hlv : l v = p := (hG.eq_or_of_apply_eq
        (sphere_subset_closedBall (hl.mapsTo_lift hv)) hp hGl).resolve_right
        fun ⟨i, b, z, hz, _, h2⟩ => hoff i z hz _ h2
      have hvb : v ∈ ball (0 : E2) 1 := (ball_iff hκ hv).2 ⟨fun ⟨a, ha⟩ => hnU (hce ▸
        hE.boundary_mem_upper_iff.2 (hve ▸ ha ▸ (markedCircle_mem a).1)), fun s hm => by
          obtain ⟨b, z, hz, hze⟩ := hG.exists_eq_disc_of_mem_curve hp
            (i := .inr s) (.inr ⟨c, hve ▸ hm, hce⟩)
          exact hoff _ z (sphere_subset_closedBall hz) b hze⟩
      have heq : (⟨u, hu⟩, ⟨t, ht⟩) = ((⟨v, hv⟩ : Canon.planeDisc), (0 : I)) :=
        Φ.injective (Subtype.ext (hpe.trans ((hΦ0 ⟨v, hv⟩).trans hlv).symm))
      obtain ⟨rfl, rfl⟩ : u = v ∧ t = 0 :=
        ⟨congrArg (fun a => (a.1 : E2)) heq, congrArg (fun a => (a.2 : ℝ)) heq⟩
      exact ⟨hvb, le_rfl, one_pos⟩
    · rw [← hpe, mem_sphere_zero_iff_norm, hΦn] at hs
      simp only [not_or] at hs
      exact ⟨mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hu).lt_of_ne hs.1), ht.1,
        ht.2.lt_of_ne fun h1 => hs.2.2 (Subtype.ext h1)⟩

omit [IsManifold (𝓡∂ 3) (⊤ : ℕ∞) M] hG hl hE [T2Space M] in
/-- An injective image of the open box is a ball. -/
private theorem nonempty_homeomorph_box {Ψ : ℂ × ℝ → M} {S : Set M}
    (hc : ContinuousOn Ψ cutBox) (hi : InjOn Ψ cutBox) (hS : Ψ '' cutBox = S) :
    Nonempty (S ≃ₜ ball (0 : ℂ × ℝ) 1) := by
  have hBo : IsOpen cutBox :=
    (isOpen_Ioo.preimage (Complex.continuous_re.comp continuous_fst)).inter
      ((isOpen_Ioo.preimage (Complex.continuous_im.comp continuous_fst)).inter
        (isOpen_Ioo.preimage continuous_snd))
  have hemb : Topology.IsEmbedding (cutBox.domRestrict Ψ) := by
    refine Topology.IsOpenEmbedding.isEmbedding (.of_continuous_injective_isOpenMap
      hc.domRestrict hi.injective fun V hV => ?_)
    have hV' : IsOpen (Subtype.val '' V) := hBo.isOpenMap_subtype_val V hV
    rw [show cutBox.domRestrict Ψ '' V = Ψ '' (Subtype.val '' V) from
      (image_image Ψ Subtype.val V).symm]
    refine isOpen_image_manifold (n := 2) ?_ hV' (hc.mono ?_) (hi.mono ?_)
    · rw [Module.finrank_prod, Complex.finrank_real_complex, Module.finrank_self]
    all_goals exact Subtype.coe_image_subset cutBox V
  have hBc : Convex ℝ cutBox :=
    ((convex_Ioo (0 : ℝ) 1).linear_preimage (Complex.reLm.comp (LinearMap.fst ℝ ℂ ℝ))).inter
      (((convex_Ioo (0 : ℝ) 1).linear_preimage (Complex.imLm.comp (LinearMap.fst ℝ ℂ ℝ))).inter
        ((convex_Ioo (0 : ℝ) 1).linear_preimage (LinearMap.snd ℝ ℂ ℝ)))
  have hBb : Bornology.IsBounded cutBox := by
    refine (isBounded_closedBall (x := (0 : ℂ × ℝ)) (r := 2)).subset fun q hq => ?_
    rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff, Real.norm_eq_abs]
    refine ⟨(Complex.norm_le_abs_re_add_abs_im q.1).trans ?_, ?_⟩
    · rw [abs_of_pos hq.1.1, abs_of_pos hq.2.1.1]
      linarith [hq.1.2, hq.2.1.2]
    · rw [abs_of_pos hq.2.2.1]
      linarith [hq.2.2.2]
  have hBn : (interior cutBox).Nonempty := by
    rw [hBo.interior_eq]
    exact ⟨(⟨1 / 2, 1 / 2⟩, 1 / 2), by norm_num [cutBox]⟩
  obtain ⟨η, hη, -⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall hBc hBn hBb
  rw [hBo.interior_eq] at hη
  exact ⟨((hemb.toHomeomorph.trans (Homeomorph.setCongr
    ((range_domRestrict Ψ cutBox).trans hS))).symm).trans
    ((η.image cutBox).trans (Homeomorph.setCongr hη))⟩

include hκ hG hl

/-- **The first piece off the surface, the boundary, the discs and the annuli is a ball.** -/
theorem IsExportSetting.nonempty_homeomorph_cut :
    Nonempty (↥(pushedLower h Κ Hα \ (pushedUpper h Hβ ∪ range ψ ∪
        (⋃ i, h '' (G '' (d (.inl i, true) '' closedBall 0 1))) ∪
        ⋃ s, (h '' (G '' (d (.inr s, true) '' closedBall 0 1)) ∪
          Κ '' (axisSet φ ψ s ×ˢ Icc (0 : ℝ) 1)))) ≃ₜ
      ball (0 : ℂ × ℝ) 1) := by
  classical
  obtain ⟨ζ, θ, P, hζc, hζ, hP, hne, hPQ, hPz, hθc, hθb, hθ, hsquare⟩ :=
    exists_outsideCoordinates hE hκ
  obtain ⟨W, hWc, hW0, hWi, hWmem, hWsurj⟩ := exists_cutCylinder hE hκ hG hl
  have hT := hE.torus
  have hζaxis : ∀ x ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, ∀ s, ζ x ∉ axisSet φ ψ s :=
    fun x hx s ⟨t, ht⟩ => (hT.open_square hx).2 s t ((hζ x).symm.trans ht)
  set pr : ℂ × ℝ → ℝ × ℝ := fun q => (q.1.re, q.1.im)
  have hprc : Continuous pr := by fun_prop
  have hQ : ∀ q ∈ cutBox, pr q ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 := fun q hq => ⟨hq.1, hq.2.1⟩
  obtain ⟨ν, hνeq⟩ : ∃ ν : ℂ × ℝ → ℝ, ∀ q, ν q = stretch P (pr q) q.2 := ⟨_, fun _ => rfl⟩
  have hst := continuousOn_stretch (P := P)
  have hpair : Continuous fun q : ℂ × ℝ => (pr q, q.2) := hprc.prodMk continuous_snd
  have hνc : ContinuousOn ν cutBox :=
    (hst.comp hpair.continuousOn fun q hq => ⟨mem_univ _, hq.2.2.2⟩).congr fun q _ => hνeq q
  have hν : ∀ q ∈ cutBox, 0 < ν q ∧ ν q < 2 ∧ (1 ≤ ν q → pr q ∈ P) := fun q hq => by
    obtain ⟨h2, h1⟩ := stretch_lt hP hne (x := pr q) hq.2.2.2
    rw [hνeq]
    exact ⟨hq.2.2.1.trans_le (le_stretch _ _), h2,
      fun hle => by_contra fun hn => (h1 hn).not_ge hle⟩
  set Ψ : ℂ × ℝ → M := fun q =>
    if ν q ≤ 1 then Κ (ζ (pr q), ν q) else W (θ (pr q), ν q - 1) with hΨdef
  have hlow : ∀ q ∈ cutBox, ν q ≤ 1 → Ψ q = Κ (ζ (pr q), ν q) ∧ ν q ∈ Icc (0 : ℝ) 1 :=
    fun q hq hle => ⟨if_pos hle, (hν q hq).1.le, hle⟩
  have hhigh : ∀ q ∈ cutBox, ¬ν q ≤ 1 → Ψ q = W (θ (pr q), ν q - 1) ∧
      (θ (pr q), ν q - 1) ∈ ball (0 : E2) 1 ×ˢ Ioo (0 : ℝ) 1 := fun q hq hgt =>
    ⟨if_neg hgt, hθb _, by linarith [not_le.1 hgt], by linarith [(hν q hq).2.1]⟩
  have hΨc : ContinuousOn Ψ cutBox := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine continuous_if_le hνc.domRestrict continuous_const ?_ ?_ ?_
    · refine hE.push.continuousOn_layer.comp ((hζc.comp (hprc.comp continuous_subtype_val)).prodMk
        hνc.domRestrict).continuousOn fun q hq => ⟨mem_univ _, (hν q q.2).1.le, hq⟩
    · refine hWc.comp ((hθc.comp (hprc.comp continuous_subtype_val).continuousOn
        fun q hq => (hν q q.2).2.2 hq).prodMk
        (hνc.domRestrict.sub continuous_const).continuousOn) fun q hq => ?_
      exact ⟨ball_subset_closedBall (hθb _), sub_nonneg.2 hq, by linarith [(hν q q.2).2.1]⟩
    · intro q hq
      show Κ (ζ (pr q), ν q) = W (θ (pr q), ν q - 1)
      rw [show ν q = 1 from hq, sub_self, hW0 _ (ball_subset_closedBall (hθb _)),
        hθ _ ((hν q q.2).2.2 (show 1 ≤ ν q from hq.ge)), hE.push.apply_boundary]
  have hΨi : InjOn Ψ cutBox := by
    have key : ∀ q ∈ cutBox, ∀ q' ∈ cutBox, ν q ≤ 1 → ¬ν q' ≤ 1 → Ψ q ≠ Ψ q' := by
      intro q hq q' hq' hle hgt he
      obtain ⟨y, hy, hye, hyF, -⟩ := hWmem _ (hhigh q' hq' hgt).2
      rw [(hlow q hq hle).1, (hhigh q' hq' hgt).1, hye] at he
      obtain ⟨-, rfl⟩ := (hE.push.apply_eq_layer_iff (hlow q hq hle).2).1 he.symm
      exact hyF (.inr (mem_image_of_mem ψ (hE.boundary_mem_lower_iff.1 hy)))
    intro q hq q' hq' he
    suffices hx : pr q = pr q' ∧ ν q = ν q' by
      have h2 : q.2 = q'.2 := (strictMono_stretch (P := P) (pr q)).injective
        (by rw [← hνeq q, hx.2, hνeq, hx.1])
      exact Prod.ext (Complex.ext (congrArg Prod.fst hx.1 :) (congrArg Prod.snd hx.1 :)) h2
    by_cases h1 : ν q ≤ 1
    · have h1' : ν q' ≤ 1 := by_contra fun hn => key q hq q' hq' h1 hn he
      rw [(hlow q hq h1).1, (hlow q' hq' h1').1] at he
      have hp := hE.push.injOn_layer (mk_mem_prod (mem_univ _) (hlow q hq h1).2)
        (mk_mem_prod (mem_univ _) (hlow q' hq' h1').2) he
      exact ⟨(hT.open_square (hQ q hq)).1 _ (hQ q' hq')
        (by rw [← hζ, (Prod.mk.inj hp).1, hζ]), (Prod.mk.inj hp).2⟩
    · have h1' : ¬ν q' ≤ 1 := fun hn => key q' hq' q hq hn h1 he.symm
      rw [(hhigh q hq h1).1, (hhigh q' hq' h1').1] at he
      have hp := hWi (hhigh q hq h1).2 (hhigh q' hq' h1').2 he
      have hxP := (hν q hq).2.2 (not_le.1 h1).le
      have hxP' := (hν q' hq').2.2 (not_le.1 h1').le
      refine ⟨(hT.open_square (hQ q hq)).1 _ (hQ q' hq') ?_, ?_⟩
      · rw [← hζ (pr q), ← hθ _ hxP, (Prod.mk.inj hp).1, hθ _ hxP', hζ]
      · exact sub_left_inj.1 (Prod.mk.inj hp).2
  refine nonempty_homeomorph_box hΨc hΨi (Subset.antisymm ?_ ?_)
  · -- into the complement of the cuts
    rintro _ ⟨q, hq, rfl⟩
    by_cases hle : ν q ≤ 1
    · obtain ⟨hqe, hI⟩ := hlow q hq hle
      rw [hqe]
      have hdisc : ∀ i z, z ∈ closedBall (0 : E2) 1 →
          h (G (d (i, true) z)) = Κ (ζ (pr q), ν q) → ψ (ζ (pr q)) ∈ alphaCurve H e ψ i := by
        intro i z hz he
        obtain ⟨e1, e2⟩ := (hE.push.apply_eq_layer_iff hI).1 he
        rw [← e2]
        refine (hG.apply_rim_mem (i, true)
          (hG.mem_sphere_of_disc_mem (p := (i, true)) hz ?_)).2
        rw [e2]
        exact .inr (mem_image_of_mem ψ (hPz _ ((hν q hq).2.2 e1.ge)).1)
      refine ⟨layer_mem_lower hI, ?_⟩
      rintro (((hm | hm) | hm) | hm)
      · obtain ⟨e1, e2⟩ := (hE.layer_mem_upper_iff hI).1 hm
        exact (hPz _ ((hν q hq).2.2 e1.ge)).2 e2
      · exact (hν q hq).1.ne' ((hE.layer_mem_boundary_iff hI).1 hm)
      · obtain ⟨i, y, ⟨_, ⟨z, hz, rfl⟩, rfl⟩, he⟩ := mem_iUnion.1 hm
        obtain ⟨x, ⟨u, rfl⟩, hx⟩ := hdisc (.inl i) z hz he
        refine hE.piece.ne_boundary (fun hp => ?_) _ hx
        exact alpha_notMem H i u (hp.symm ▸ H.endChart_spec.1)
      · obtain ⟨s, hm | ⟨⟨z, t⟩, ⟨hz, ht⟩, he⟩⟩ := mem_iUnion.1 hm
        · obtain ⟨y, ⟨_, ⟨z, hz, rfl⟩, rfl⟩, he⟩ := hm
          rcases hdisc (.inr s) z hz he with ⟨x, hx, hxe⟩ | ⟨c, hc, hce⟩
          · exact hE.piece.ne_boundary hx.2 _ hxe
          · exact hζaxis _ (hQ q hq) s (hE.injective hce ▸ (hE.core_subset hc).1)
        · exact hζaxis _ (hQ q hq) s ((Prod.mk.inj (hE.push.injOn_layer
            (mk_mem_prod (mem_univ z) ht) (mk_mem_prod (mem_univ _) hI) he)).1 ▸ hz)
    · obtain ⟨y, hy, hye, hyF, hyD⟩ := hWmem _ (hhigh q hq hle).2
      rw [(hhigh q hq hle).1, hye]
      refine ⟨hE.apply_mem_lower_iff.2 (.inl hy), ?_⟩
      have hdd : ∀ i, h y ∉ h '' (G '' (d (i, true) '' closedBall 0 1)) := fun i hm =>
        hyD i (hE.push.isEmbedding.injective.mem_set_image.1 hm)
      rintro (((hm | hm) | hm) | hm)
      · rcases hE.mem_both_iff.1 ⟨hy, hE.apply_mem_upper_iff.1 hm⟩ with h' | ⟨_, ⟨t, rfl⟩, h'⟩
        · exact hyF (.inl h')
        · exact hyF (.inr (h' ▸ mem_image_of_mem ψ (markedCircle_mem t).2))
      · exact hE.apply_notMem_boundary _ hm
      · obtain ⟨i, hi⟩ := mem_iUnion.1 hm
        exact hdd _ hi
      · obtain ⟨s, hi | ⟨⟨z, t⟩, ⟨-, ht⟩, he⟩⟩ := mem_iUnion.1 hm
        · exact hdd _ hi
        · obtain ⟨-, rfl⟩ := (hE.push.apply_eq_layer_iff ht).1 he.symm
          exact hyF (.inr (mem_image_of_mem ψ (hE.boundary_mem_lower_iff.1 hy)))
  · -- onto it
    rintro w ⟨hC, hn⟩
    simp only [mem_union, mem_iUnion, not_or, not_exists] at hn
    obtain ⟨⟨⟨hU, hb⟩, hD⟩, hA⟩ := hn
    have reach : ∀ (x : ℝ × ℝ), x ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 → ∀ {v : ℝ}, 0 < v → v < 2 →
        (x ∉ P → v < 1) → ∃ q ∈ cutBox, pr q = x ∧ ν q = v := fun x hx v h0 h2 h1 => by
      obtain ⟨μ, hμ, e'⟩ := exists_stretch_eq hP hne h0 h2 h1
      exact ⟨(⟨x.1, x.2⟩, μ), ⟨hx.1, hx.2, hμ⟩, rfl, (hνeq _).trans e'⟩
    have hbody : ∀ y ∈ Hα, w = h y → w ∈ Ψ '' cutBox := by
      intro y hy he
      obtain ⟨⟨u, t⟩, ⟨hu, ht⟩, hWe⟩ := hWsurj y hy
        (fun hm => hU (he ▸ hE.apply_mem_upper_iff.2 hm)) fun i hm => by
          cases i with
          | inl i => exact hD i (he ▸ mem_image_of_mem h hm)
          | inr s => exact (hA s).1 (he ▸ mem_image_of_mem h hm)
      obtain ⟨x, hxP, hxu, hθu⟩ := hsquare u hu
      obtain ⟨q, hq, hq1, hq2⟩ := reach x (hPQ hxP) (v := 1 + t) (by linarith [ht.1])
        (by linarith [ht.2]) fun hn => absurd hxP hn
      refine ⟨q, hq, ?_⟩
      rcases ht.1.eq_or_lt with h0 | h0
      · subst h0
        rw [add_zero] at hq2
        rw [(hlow q hq hq2.le).1, hq2, hq1, he, ← hWe, hW0 u (ball_subset_closedBall hu), hxu,
          hE.push.apply_boundary]
      · rw [(hhigh q hq (by linarith)).1, hq2, hq1, hθu, add_sub_cancel_left, hWe, he]
    rcases hC with ⟨y, hy, rfl⟩ | ⟨⟨z, t⟩, ⟨-, ht⟩, rfl⟩
    · exact hbody y hy rfl
    rcases ht.2.lt_or_eq with h1 | h1
    · rcases hT.exists_axis_or_open z with ⟨s, a, -, ha⟩ | ⟨x, hx, hxe⟩
      · exact absurd ⟨(z, t), ⟨⟨a, ha⟩, ht⟩, rfl⟩ (hA s).2
      obtain ⟨q, hq, hq1, hq2⟩ := reach x hx
        (ht.1.lt_of_ne' fun h0 => hb ((hE.layer_mem_boundary_iff ht).2 h0)) (by linarith)
        fun _ => h1
      exact ⟨q, hq, by rw [(hlow q hq (by linarith)).1, hq2, hq1,
        hE.injective ((hζ x).trans hxe.symm)]⟩
    subst h1
    refine hbody (ψ z) (hE.boundary_mem_lower_iff.2 ?_) (hE.push.apply_boundary z).symm
    by_contra hz
    exact hU ((hE.layer_mem_upper_iff ht).2 ⟨rfl, hE.boundary_mem_upper_iff.1
      ((show ψ z ∈ Hα ∪ Hβ from hE.piece.union_eq.symm ▸ mem_univ _).resolve_left
        fun hm => hz (hE.boundary_mem_lower_iff.1 hm))⟩)

end FloerTheory.BorderedUniqueness

end
