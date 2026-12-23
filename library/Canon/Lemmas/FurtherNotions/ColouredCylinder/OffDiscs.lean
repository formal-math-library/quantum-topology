/-
Skeins of a thickened surface off the columns over discs.
-/
import Canon.Lemmas.Bordism.PlanarCollar
import Canon.Lemmas.Lasagna.SphereSquare.Position.Implant
import Canon.Lemmas.Manifold.RadialPush
import Canon.Lemmas.FurtherNotions.ColouredCylinder.PlaneSpread
import Canon.Lemmas.Skein.FillPunctures.Push
import Canon.Lemmas.Skein.FiniteGeneration.Reduction
import Canon.Lemmas.Skein.PunctureIsotopy
import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# Skeins off the columns over discs

Let `M` be a finite set of points of a closed surface `S`, with disjoint closed discs round them.
A framed link of the thickened surface is isotopic to one that misses the columns over the discs:
its core is moved off the lines over `M`, the bands are made thin, and then they are pushed off the
discs.  So the skeins of the thickened surface without the columns map onto all skeins.

## Main results

* `FurtherNotions.ColouredCylinder.PlaneSystem.exists_isotopicB`: the isotopic link.
* `FurtherNotions.ColouredCylinder.PlaneSystem.surjective_inclOpens`: the map of skein algebras is onto.
-/

open scoped Manifold ContDiff Topology
open BordismB Function Metric Set Skein TopologicalSpace

noncomputable section

namespace FurtherNotions.ColouredCylinder.PlaneSystem

variable {S : ClosedOrientedManifold 2} {M : Set S.carrier} (D : PlaneSystem S M)

/-- A push in one plane: the points at distance at least `ε` from the centre are moved beyond the
radius `r`, and all points beyond the radius `r + 1` are fixed. -/
theorem exists_planePush {ε r : ℝ} (hε : 0 < ε) (hr : 0 ≤ r) :
    ∃ T : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      Manifold.IsSupportedFamily (ball 0 (r + 1)) T ∧ ∀ v, ε ≤ ‖v‖ → r < ‖T 1 v‖ := by
  have hr1 : 0 < r + 1 := by linarith
  have hfr : frontier (closedBall (0 : EuclideanSpace ℝ (Fin 2)) (r + 1)) ⊆ {v | r < ‖v‖} := by
    rw [frontier_closedBall _ hr1.ne']
    intro v hv
    have h := mem_sphere_zero_iff_norm.1 hv
    show r < ‖v‖
    linarith
  obtain ⟨T, hT, hTP⟩ := Manifold.exists_supportedFamily_radialPush
    (Q := closedBall (0 : EuclideanSpace ℝ (Fin 2)) (r + 1)) (N := {v | r < ‖v‖})
    (P := {v | ε ≤ ‖v‖ ∧ ‖v‖ ≤ r + 1}) (b := 0) (c := ε / (r + 1)) (isCompact_closedBall _ _)
    (convex_closedBall _ _) (by rw [interior_closedBall _ hr1.ne']; exact mem_ball_self hr1)
    (isOpen_lt continuous_const continuous_norm) hfr (fun v hv => mem_closedBall_zero_iff.2 hv.2)
    le_rfl one_pos (div_pos hε hr1) fun v hv => by
      rw [gauge_closedBall hr1.le]
      exact div_le_div_of_nonneg_right hv.1 hr1.le
  refine ⟨T, hT.mono fun v hv => ?_, fun v hv => ?_⟩
  · rw [← interior_closedBall _ hr1.ne']
    exact hv.1
  · rcases le_or_gt ‖v‖ (r + 1) with h | h
    · exact (hTP ⟨v, ⟨hv, h⟩, rfl⟩).1
    · rw [hT.eq_of_notMem 1 fun hv' => (mem_ball_zero_iff.1 (by
        rw [← interior_closedBall _ hr1.ne']
        exact hv'.1)).not_gt h]
      linarith

variable {D} in
/-- **A push off the discs.**  A compact set that contains no marked point is moved off the closed
discs of radius `r` by an isotopy of the surface. -/
theorem exists_isFixingIsotopy (hM : M.Finite) {r : ℝ} (hr : 0 ≤ r) {C : Set S.carrier}
    (hC : IsCompact C) (hCM : Disjoint C M) :
    ∃ ψ : ℝ → S.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.carrier, Lasagna.IsFixingIsotopy ψ ∧
      ∀ x ∈ C, ψ 1 x ∉ D.discs r := by
  suffices ∀ s ⊆ M, s.Finite → ∃ ψ : ℝ → S.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.carrier,
      Lasagna.IsFixingIsotopy ψ ∧ (∀ p ∈ M \ s, ∀ t v, ψ t (D.disc p v) = D.disc p v) ∧
      ∀ x ∈ C, ∀ p ∈ s, ∀ v, ‖v‖ ≤ r → ψ 1 x ≠ D.disc p v by
    obtain ⟨ψ, hψ, -, h⟩ := this M subset_rfl hM
    refine ⟨ψ, hψ, fun x hx hxr => ?_⟩
    obtain ⟨p, hp, v, hv, e⟩ := D.exists_of_mem_discs hxr
    exact h x hx p hp v hv e.symm
  intro s hs hsf
  induction s, hsf using Set.Finite.induction_on with
  | empty => exact ⟨_, .refl, fun _ _ _ _ => rfl, fun _ _ _ hp => hp.elim⟩
  | @insert p s hps _ ih =>
    obtain ⟨ψ, hψ, hfix, hoff⟩ := ih ((subset_insert p s).trans hs)
    have hp : p ∈ M := hs (mem_insert p s)
    -- a small disc that misses the compact set
    have hcont := (D.isLocalDiffeomorph_disc p).contMDiff.continuous
    obtain ⟨ε, hε, hεC⟩ : ∃ ε > 0, ∀ v, ‖v‖ < ε → D.disc p v ∉ C := by
      obtain ⟨ε, hε, h⟩ := Metric.isOpen_iff.1 (hC.isClosed.preimage hcont).isOpen_compl 0
        (by
          rw [mem_compl_iff, mem_preimage, D.disc_zero hp]
          exact fun h => disjoint_left.1 hCM h hp)
      exact ⟨ε, hε, fun v hv => h (mem_ball_zero_iff.2 hv)⟩
    obtain ⟨T, hT, hTr⟩ := exists_planePush hε hr
    obtain ⟨χ, hχ, hχ0, hχT⟩ := hT.exists_isFixingIsotopy isOpen_ball
      (fun v _ => D.isLocalDiffeomorph_disc p v) (D.injective_disc p).injOn
      fun _ _ => BoundarylessManifold.isInteriorPoint
    have hχp : ∀ v, χ 1 (D.disc p v) = D.disc p (T 1 v) := fun v => by
      by_cases hv : v ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) (r + 1)
      · exact hχT 1 v hv
      · rw [hT.eq_of_notMem 1 hv]
        refine hχ0 1 _ ?_
        rintro ⟨w, hw, e⟩
        exact hv (D.injective_disc p e ▸ hw)
    have hχq : ∀ q ∈ M, q ≠ p → ∀ t v, χ t (D.disc q v) = D.disc q v := fun q hq hqp t v => by
      refine hχ0 t _ ?_
      rintro ⟨w, -, e⟩
      exact hqp (D.eq_of_disc_eq p hp q hq _ _ e).symm
    refine ⟨_, hψ.trans hχ, fun q hq t v => ?_, fun x hx q hq v hv e => ?_⟩
    · obtain ⟨hqM, hqs⟩ := hq
      rw [mem_insert_iff, not_or] at hqs
      show χ t (ψ t _) = _
      rw [hfix q ⟨hqM, hqs.2⟩, hχq q hqM hqs.1]
    · change χ 1 (ψ 1 x) = _ at e
      rcases mem_insert_iff.1 hq with rfl | hq
      · by_cases hw : ∃ w, D.disc q w = ψ 1 x
        · obtain ⟨w, hw⟩ := hw
          have hxw : x = D.disc q w := (ψ 1).injective (hw.symm.trans (hfix q ⟨hp, hps⟩ 1 w).symm)
          rw [← hw, hχp] at e
          refine (hTr w (le_of_not_gt fun h => hεC w h (hxw ▸ hx))).not_ge ?_
          rwa [D.injective_disc q e]
        · refine hw ⟨v, ?_⟩
          rw [← e]
          refine hχ0 1 _ ?_
          rintro ⟨w, -, hw'⟩
          exact hw ⟨w, hw'⟩
      · have hqp : q ≠ p := fun h => hps (h ▸ hq)
        exact hoff x hx q hq v hv ((χ 1).injective
          (e.trans (hχq q (hs (mem_insert_of_mem p hq)) hqp 1 v).symm))

/-- **Links off the columns over the discs.**  Every framed link of the thickened surface is
isotopic to one off the columns over the closed discs of radius `r`. -/
theorem exists_isotopicB (hM : M.Finite) {r : ℝ} (hr : 0 ≤ r)
    (L : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (S.carrier × ℝ)) :
    ∃ L' : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (S.carrier × ℝ), L.IsotopicB L' ∧
      ∀ x ∈ (L' : Set (S.carrier × ℝ)), x.1 ∉ D.discs r := by
  obtain ⟨n, b, hb, hL⟩ := L.exists_bands
  -- the cores are moved off the marked points
  let g : Fin n → ℝ → S.carrier := fun i s => (b i (s, 0)).1
  have hg : ∀ i, ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ (g i) := fun i =>
    contMDiff_fst.comp ((hb.1 i).comp (contDiff_id.prodMk contDiff_const).contMDiff)
  have hgc : ∀ i, IsClosed (range (g i)) := fun i => by
    have h : range (g i) = g i '' Icc 0 1 := by
      refine (image_subset_range _ _).antisymm' ?_
      rintro _ ⟨s, rfl⟩
      refine ⟨Int.fract s, ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩, ?_⟩
      have h := hb.apply_add_int i (Int.fract s) 0 ⌊s⌋
      rw [Int.fract_add_floor] at h
      exact congrArg Prod.fst h.symm
    rw [h]
    exact (isCompact_Icc.image (hg i).continuous).isClosed
  have hint : interior (⋃ i, range (g i)) = ∅ := by
    rw [interior_eq_empty_iff_dense_compl, compl_iUnion]
    exact dense_iInter_of_isOpen (fun i => (hgc i).isOpen_compl) fun i =>
      interior_eq_empty_iff_dense_compl.1
        (Manifold.interior_range_eq_empty_of_contMDiff (by simp) (hg i))
  obtain ⟨Φ, hΦ, hΦ0, hΦi, hΦo, hΦM⟩ := Surface.exists_family_forall_apply_notMem S.orientation
    (isClosed_iUnion_of_finite hgc) hint hM
  have hΦu : ∀ u, ContMDiff (𝓡 2) (𝓡 2) ∞ (Φ u) := fun u =>
    hΦ.comp (contMDiff_const.prodMk contMDiff_id)
  -- thin bands
  obtain ⟨ε, hε, hεM⟩ := exists_pos_forall_mem_of_core_mem (F := fun _ => b)
    (fun i => (hb.1 i).continuous.comp continuous_snd) (fun _ _ => hb.2.1)
    (U := {x | Φ 1 x.1 ∈ Mᶜ})
    (hM.isClosed.isOpen_compl.preimage ((hΦu 1).continuous.comp continuous_fst))
    fun _ _ i s => hΦM _ (mem_iUnion.2 ⟨i, s, rfl⟩)
  let w : ℝ := min (ε / 2) 1
  have hw : 0 < w := lt_min (half_pos hε) one_pos
  have hwε : w < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  let K : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (S.carrier × ℝ) :=
    ⟨bandSet (thinBand w b), n, _, hb.thinBand hw (min_le_right _ _), rfl⟩
  have hK : ∀ x ∈ (K : Set (S.carrier × ℝ)), Φ 1 x.1 ∉ M := by
    rintro _ ⟨i, s, t, ht, rfl⟩
    rw [thinBand_apply]
    refine hεM 0 ⟨le_rfl, zero_le_one⟩ i s (w * t) ?_
    rw [abs_mul, abs_of_pos hw]
    exact (mul_le_of_le_one_right hw.le ht).trans_lt hwε
  -- the bands are pushed off the discs
  obtain ⟨ψ, hψ, hψr⟩ := exists_isFixingIsotopy (D := D) hM hr
    (K.isCompact_coe.image ((hΦu 1).continuous.comp continuous_fst)) (by
      rw [disjoint_left]
      rintro _ ⟨x, hx, rfl⟩
      exact hK x hx)
  let Ξ : ℝ → S.carrier → S.carrier := fun u x => ψ u (Φ u x)
  have hΞ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ fun q : ℝ × S.carrier => Ξ q.1 q.2 :=
    hψ.contMDiff.comp (contMDiff_fst.prodMk hΦ)
  have hΞu : ∀ u, ContMDiff (𝓡 2) (𝓡 2) ∞ (Ξ u) := fun u =>
    hΞ.comp (contMDiff_const.prodMk contMDiff_id)
  have hΞi : ∀ u, Injective (Ξ u) := fun u => (ψ u).injective.comp (hΦi u)
  have hΞo : ∀ u, S.orientation.Preserves S.orientation (Ξ u) := fun u x =>
    (hψ.preserves S.orientation u _).comp (hΦo u x)
      ((ψ u).contMDiff.mdifferentiable (by simp) _) ((hΦu u).mdifferentiable (by simp) _)
  have hΞp : ∀ u, (thickenedOrientation S.orientation).Preserves
      (thickenedOrientation S.orientation) (Prod.map (Ξ u) id) := fun u =>
    preserves_prodMap_id_of_contMDiff (hΞu u) (hΞo u)
  have hLK : L.BandIsotopic K :=
    FramedLink.bandIsotopic_thinBand hb hw (min_le_right _ _) hL rfl
  have hK' := FramedLink.coe_map_prodMap_id (hΞu 1) (hΞi 1) (hΞo 1) K
  refine ⟨K.map (Prod.map (Ξ 1) id), hLK.isotopic.trans _ _ _ (FramedLink.BandIsotopic.isotopic
    (FramedLink.bandIsotopic_of_family (L := K) (fun u => Prod.map (Ξ u) id)
      ((hΞ.comp (contMDiff_fst.prodMk (contMDiff_fst.comp contMDiff_snd))).prodMk
        (contMDiff_snd.comp contMDiff_snd)) (fun u _ => ((hΞi u).prodMap injective_id).injOn)
      (fun u _ x _ => (Manifold.Orientation.PreservesAt.bijective_mfderiv (hΞp u x)).1)
      (fun _ _ _ _ => BoundarylessManifold.isInteriorPoint) ?_ hK')), ?_⟩
  · have h : Ξ 0 = id := funext fun x => (hψ.apply_zero _).trans (hΦ0 x)
    rw [h, Prod.map_id, image_id]
  · rw [hK']
    rintro _ ⟨x, hx, rfl⟩
    exact hψr _ ⟨x, hx, rfl⟩

/-- The surface without the closed discs of radius `r`. -/
def offDiscs (hM : M.Finite) (r : ℝ) : Opens S.carrier :=
  ⟨(D.discs r)ᶜ, (D.isClosed_discs hM r).isOpen_compl⟩

/-- **Skeins off the columns over the discs are enough.**  The skeins of the thickened surface
without closed discs map onto the skeins of the thickened surface. -/
theorem surjective_inclOpens (R : Type*) [CommRing R] (A : Rˣ) (hM : M.Finite) {r : ℝ}
    (hr : 0 ≤ r) : Surjective (SkeinAlgebra.inclOpens S.orientation R A (D.offDiscs hM r)) := by
  intro x
  rw [← AlgHom.mem_range]
  induction x using SkeinModule.induction_on with
  | hmk L =>
    obtain ⟨L', hL, h⟩ := D.exists_isotopicB hM hr L
    rw [SkeinModule.mk_eq_of_isotopic _ R A hL]
    exact SkeinAlgebra.mk_mem_range_inclOpens _ R A h
  | hadd x y hx hy => exact add_mem hx hy
  | hsmul a x hx => exact Subalgebra.smul_mem _ hx a

end FurtherNotions.ColouredCylinder.PlaneSystem
