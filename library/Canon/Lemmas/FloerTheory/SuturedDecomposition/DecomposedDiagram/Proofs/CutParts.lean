/-
The ends of the trajectories in the parts of the boundary of the cut.
-/
import Canon.Bridge.Proofs.Sutured.DecomposedDiagram.BandUniqueness.Pieces
import Canon.Lemmas.FloerTheory.SuturedDecomposition.DecomposedDiagram.Proofs.SegmentMap

/-!
# Exits and segments in the boundary of the cut

Carried into the cut, the first exit of an interior point in a direction is in the part of the
boundary of that sign off the annuli and band curves: an exit in the boundary is at the extreme
height, and is not on an edge of an annulus, as the trajectories that end there start at sutures.
A segment over an end of the decomposed surface goes to what is left of the annuli and to the band
curves, as it lies in the annuli or is a point of the surface at an extreme height.

## Main results

* `FarFloer.Sutured.extendAcross_exit_mem_part`
* `FarFloer.Sutured.CutData.segmentPoint_mem_bandCore`
-/

open Set Filter Function Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace FarFloer.Sutured

open _root_.Sutured _root_.Sutured.BalancedDiagram _root_.Sutured.SuturedManifold

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D : BalancedDiagram γ} {C : SurfaceCut D.Surface}
  {S : DecomposingSurface γ}

/-- A sign is one or minus one. -/
theorem cast_unit_eq_or (σ : ℤˣ) : ((σ : ℤ) : ℝ) = 1 ∨ ((σ : ℤ) : ℝ) = -1 := by
  rcases Int.units_eq_one_or σ with rfl | rfl <;> simp

/-- The height on `R₊` or `R₋`. -/
theorem height_of_mem_sideR (D : BalancedDiagram γ) {σ : ℤˣ} {y : M} (hy : y ∈ γ.sideR σ) :
    D.height y = ((σ : ℤ) : ℝ) := by
  obtain ⟨-, hm, hp, -⟩ := D.isGradientLike.2.2.2.2.2.2.1
  rcases Int.units_eq_one_or σ with rfl | rfl
  · rw [sideR_one] at hy
    simpa using hp y hy
  · rw [sideR_neg_one] at hy
    simpa using hm y hy

/-- In the boundary off `R₊` and `R₋` the height is not extreme. -/
theorem abs_height_lt_one_of_notMem (D : BalancedDiagram γ) {q : M}
    (hq : q ∈ (𝓡∂ 3).boundary M) (hR : q ∉ γ.rPlus ∪ γ.rMinus) : |D.height q| < 1 := by
  obtain ⟨c, t, -, -, rfl, hd⟩ := D.exists_annulus_direction hq hR
  have hb := D.isGradientLike.2.2.2.2.2.2.1.1
  by_contra h
  rcases (abs_eq zero_le_one).1 (le_antisymm (abs_le.2 (hb (c t))) (not_lt.1 h)) with he | he
  · have hmax : IsLocalMax (D.height ∘ c) t := Eventually.of_forall fun s => by
      show D.height (c s) ≤ D.height (c t)
      rw [he]
      exact (hb _).2
    exact hd.ne' hmax.deriv_eq_zero
  · have hmin : IsLocalMin (D.height ∘ c) t := Eventually.of_forall fun s => by
      show D.height (c t) ≤ D.height (c s)
      rw [he]
      exact (hb _).1
    exact hd.ne' hmin.deriv_eq_zero

/-- A boundary point at an extreme height is in `R₊` or `R₋`, after the sign. -/
theorem mem_sideR_of_height (D : BalancedDiagram γ) {σ : ℤˣ} {y : M}
    (hy : y ∈ (𝓡∂ 3).boundary M) (hh : D.height y = ((σ : ℤ) : ℝ)) : y ∈ γ.sideR σ := by
  have hor : ∃ τ, y ∈ γ.sideR τ := by
    by_contra hcon
    push Not at hcon
    have h1 := hcon 1
    have h2 := hcon (-1)
    rw [sideR_one] at h1
    rw [sideR_neg_one] at h2
    have h := abs_height_lt_one_of_notMem D hy fun h => h.elim h1 h2
    rcases cast_unit_eq_or σ with he | he <;> rw [hh, he] at h <;> norm_num at h
  obtain ⟨τ, hτ⟩ := hor
  obtain rfl : τ = σ := by
    have h := (height_of_mem_sideR D hτ).symm.trans hh
    exact Units.ext (by exact_mod_cast h)
  exact hτ

/-- A point at an extreme height is in the boundary. -/
theorem mem_boundary_of_height (D : BalancedDiagram γ) {σ : ℤˣ} {y : M}
    (hh : D.height y = ((σ : ℤ) : ℝ)) : y ∈ (𝓡∂ 3).boundary M :=
  ((𝓡∂ 3).isInteriorPoint_or_isBoundaryPoint y).resolve_left fun h => by
    have := D.abs_height_lt_one_of_interior h
    rcases cast_unit_eq_or σ with he | he <;> rw [hh, he] at this <;> norm_num at this

/-- **A point reached from the interior is not on an edge of an annulus.** -/
theorem notMem_annuli_of_reaches (D : BalancedDiagram γ) {x y : M} {t : ℝ} {σ : ℤˣ}
    (hx : x ∈ (𝓡∂ 3).interior M) (h : CurveReaches D.field x t y) (hy : y ∈ γ.sideR σ) :
    y ∉ γ.annuli := by
  intro hA
  obtain ⟨i, ⟨z, u⟩, hu, rfl⟩ := mem_iUnion.1 hA
  set s : ℝ := ((σ : ℤ) : ℝ) with hs_def
  have hs : s = 1 ∨ s = -1 := cast_unit_eq_or σ
  have hu1 : 1 ≤ s * u := (γ.collar_mem_sideR_iff σ i (z, u)).1 hy
  obtain rfl : u = s := by
    rcases hs with he | he <;> rw [he] at hu1 ⊢ <;> linarith [hu.1, hu.2]
  set p : ℝ → M := fun r => γ.collar i (z, s * r) with hp_def
  have hpc : Continuous p := (γ.collar i).contMDiff.continuous.comp
    (continuous_const.prodMk (continuous_const.mul continuous_id))
  have hp1 : p 1 = γ.collar i (z, s) := by simp [hp_def]
  have hys : D.height (γ.collar i (z, s)) = s := height_of_mem_sideR D hy
  have hkey : ∀ r, ∃ (q ye : M) (T te : ℝ), r ∈ Ioo (0 : ℝ) 1 →
      q ∈ (𝓡∂ 3).boundary M ∧ D.height q = 0 ∧ CurveReaches D.field q T (p r) ∧
        CurveReaches D.field q te ye ∧ D.height ye = s := fun r => by
    by_cases hr : r ∈ Ioo (0 : ℝ) 1
    swap
    · exact ⟨x, x, 0, 0, fun h => absurd h hr⟩
    have hb : p r ∈ (𝓡∂ 3).boundary M := γ.collar_subset i ⟨_, rfl⟩
    have hoff : p r ∉ γ.rPlus ∪ γ.rMinus := by
      rintro (h' | h')
      · have h2 := (γ.collar_mem_sideR_iff 1 i (z, s * r)).1 (by rwa [sideR_one])
        simp only [Units.val_one, Int.cast_one, one_mul] at h2
        rcases hs with he | he <;> rw [he] at h2 <;> linarith [hr.1, hr.2]
      · have h2 := (γ.collar_mem_sideR_iff (-1) i (z, s * r)).1 (by rwa [sideR_neg_one])
        simp only [Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg, one_mul, neg_mul] at h2
        rcases hs with he | he <;> rw [he] at h2 <;> linarith [hr.1, hr.2]
    have h1 := abs_height_lt_one_of_notMem D hb hoff
    obtain ⟨q, T, hq, hqr⟩ := exists_reaches_level_of_boundary D hb h1
    have hq1 : |D.height q| < 1 := by rw [hq]; norm_num
    have hqb : q ∈ (𝓡∂ 3).boundary M :=
      ((𝓡∂ 3).isInteriorPoint_or_isBoundaryPoint q).resolve_left fun hqi =>
        ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint _).1
          ((mem_interior_iff_of_reaches hqr hq1 h1).1 hqi) hb
    obtain ⟨te, ye, hte, hye⟩ := exists_extreme_of_boundary D hqb hq1 hs
    exact ⟨q, ye, T, te, fun _ => ⟨hqb, hq, hqr, hte, hye⟩⟩
  choose q ye T te hq using hkey
  obtain ⟨g, hg⟩ : ∃ g : Ultrafilter ℝ, (g : Filter ℝ) ≤ 𝓝[<] 1 :=
    ⟨Ultrafilter.of _, Ultrafilter.of_le _⟩
  have hev : ∀ᶠ r in (g : Filter ℝ), r ∈ Ioo (0 : ℝ) 1 :=
    hg (Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num))
  have hpl : Tendsto p g (𝓝 (γ.collar i (z, s))) :=
    hp1 ▸ (hpc.tendsto 1).mono_left (hg.trans nhdsWithin_le_nhds)
  obtain ⟨q₀, hq₀⟩ := exists_tendsto_ultrafilter g q
  have hq₀b : q₀ ∈ (𝓡∂ 3).boundary M :=
    ((𝓡∂ 3).isClosed_boundary (M := M) (n := ∞) (by simp)).mem_of_tendsto hq₀
      (hev.mono fun r hr => (hq r hr).1)
  have hq₀h : D.height q₀ = 0 := tendsto_nhds_unique
    ((D.isGradientLike.2.1.continuous.tendsto q₀).comp hq₀)
    (tendsto_const_nhds.congr' (hev.mono fun r hr => (hq r hr).2.1.symm))
  have hq₀1 : |D.height q₀| < 1 := by rw [hq₀h]; norm_num
  obtain ⟨te₀, ye₀, hte₀, hye₀⟩ := exists_extreme_of_boundary D hq₀b hq₀1 hs
  obtain ⟨htl, -⟩ := tendsto_extremeTime hs (field_ne_zero_of_height_eq_zero hq₀h)
    (hev.mono fun r hr => field_ne_zero_of_height_eq_zero (hq r hr).2.1)
    (hev.mono fun r hr => ⟨(hq r hr).2.2.2.1, (hq r hr).2.2.2.2⟩) hq₀ hte₀ hye₀
  have hpos : ∀ᶠ r in (g : Filter ℝ), 0 < s * D.height (p r) :=
    ((((D.isGradientLike.2.1.continuous.tendsto _).comp hpl).const_mul s).eventually
      (eventually_gt_nhds (show 0 < s * D.height (γ.collar i (z, s)) by
        rw [hys]; rcases hs with he | he <;> rw [he] <;> norm_num)))
  have hT : ∀ᶠ r in (g : Filter ℝ), T r ∈ Icc (-(|te₀| + 1)) (|te₀| + 1) := by
    filter_upwards [hev, hpos, htl.eventually (Metric.ball_mem_nhds te₀ one_pos)] with r hr hp0 ht
    obtain ⟨-, h0, hqr, hqe, hye'⟩ := hq r hr
    have hne := field_ne_zero_of_height_eq_zero h0
    have hb := D.isGradientLike.2.2.2.2.2.2.1.1 (p r)
    rw [Real.dist_eq, abs_lt] at ht
    have h1 := neg_abs_le te₀
    have h2 := le_abs_self te₀
    have hself : CurveReaches D.field (q r) 0 (q r) := by
      simpa using hqr.trans D.isGradientLike.1 hqr.symm
    have hmono : ∀ {a b : ℝ} {u v : M}, CurveReaches D.field (q r) a u →
        CurveReaches D.field (q r) b v → D.height u ≤ D.height v → a ≤ b := fun ha hb' hle => by
      by_contra hcon
      exact hle.not_gt (height_lt_of_reaches_of_lt hne (not_le.1 hcon) hb' ha)
    rcases hs with he | he <;> rw [he] at hp0 hye'
    · have h3 := hmono hself hqr (by rw [h0]; linarith)
      have h4 := hmono hqr hqe (by rw [hye']; exact hb.2)
      constructor <;> linarith
    · have h3 := hmono hqr hself (by rw [h0]; linarith)
      have h4 := hmono hqe hqr (by rw [hye']; exact hb.1)
      constructor <;> linarith
  obtain ⟨T₀, -, hT₀⟩ := (isCompact_Icc (a := -(|te₀| + 1)) (b := |te₀| + 1)).ultrafilter_le_nhds
    (g.map T) (le_principal_iff.2 hT)
  obtain ⟨y', hy', hyl⟩ := exists_curveReaches_of_tendsto D.isGradientLike.1
    (hev.mono fun r hr => (hq r hr).2.2.1) hq₀ hT₀
  rw [← tendsto_nhds_unique hpl hyl] at hy'
  exact ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint _).1
    ((mem_interior_iff_of_reaches (hy'.trans D.isGradientLike.1 h.symm) hq₀1
      (D.abs_height_lt_one_of_interior hx)).2 hx) hq₀b

/-- Along a fibre over the boundary `R₊` and `R₋` do not change. -/
theorem tube_mem_sideR_iff (S : DecomposingSurface γ) {x : S.Surface}
    (hx : x ∈ (𝓡∂ 2).boundary S.Surface) (σ τ : ℤˣ) :
    S.tube (x, ((τ : ℤ) : ℝ)) ∈ γ.sideR σ ↔ S.tube (x, 0) ∈ γ.sideR σ := by
  have h := S.isDecomposingTube.2.2.2.2.2.1 x hx ((τ : ℤ) : ℝ)
    (by rcases cast_unit_eq_or τ with he | he <;> rw [he] <;> norm_num)
  rcases Int.units_eq_one_or σ with rfl | rfl
  · rw [sideR_one]
    exact h.1
  · rw [sideR_neg_one]
    exact h.2.1

/-- **The exits are in the parts of the boundary of the cut.** -/
theorem extendAcross_exit_mem_part {G : M → M} (hG : IsCutStretch S G) {σ : ℤˣ} {x y : M} {t : ℝ}
    (h : IsExit D S ((σ : ℤ) : ℝ) x t y) :
    S.extendAcross G (-((σ : ℤ) : ℝ)) y ∈ S.part σ \ S.bandCore := by
  have hσ := cast_unit_eq_or σ
  have hx := h.start_mem.1
  have hbd : y ∈ (𝓡∂ 3).boundary M → y ∈ γ.sideR σ ∧ y ∉ γ.annuli := fun hb => by
    have hR : y ∈ γ.sideR σ := by
      refine mem_sideR_of_height D hb ?_
      have hy1 : ¬ |D.height y| < 1 := fun hlt =>
        ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint _).1
          ((mem_interior_iff_of_reaches h.reaches (D.abs_height_lt_one_of_interior hx) hlt).1 hx) hb
      have hlt := h.height_lt hσ
      have hxh := abs_lt.1 (D.abs_height_lt_one_of_interior hx)
      rcases (abs_eq zero_le_one).1 (le_antisymm
        (abs_le.2 (D.isGradientLike.2.2.2.2.2.2.1.1 y)) (not_lt.1 hy1)) with hy | hy <;>
        rcases hσ with he | he <;> rw [he] at hlt ⊢ <;> rw [hy] at hlt ⊢ <;> linarith
    exact ⟨hR, notMem_annuli_of_reaches D hx h.reaches hR⟩
  by_cases hS : y ∈ S.carrier
  · obtain ⟨⟨x', t'⟩, (rfl : t' = 0), rfl⟩ := id hS
    rw [S.extendAcross_tube]
    refine ⟨Or.inr (S.mem_side_iff.2 ⟨x', rfl⟩), fun hcore => ?_⟩
    have hb : S.tube (x', -((σ : ℤ) : ℝ)) ∈ (𝓡∂ 3).boundary M := by
      rcases hcore with hc | hc
      · exact annuli_subset_boundary hc.1
      · obtain ⟨τ, -, hR⟩ := S.mem_bandCurves_iff.1 hc
        exact γ.sideR_subset_boundary _ hR
    have hx' : x' ∈ (𝓡∂ 2).boundary S.Surface := (S.tube_mem_boundary_iff _).1 hb
    obtain ⟨hR, hA⟩ := hbd ((S.tube_mem_boundary_iff _).2 hx')
    rcases hcore with hc | hc
    · refine hA (((S.isDecomposingTube.2.2.2.2.2.1 x' hx' _ ?_).2.2).1 hc.1)
      rcases hσ with he | he <;> rw [he] <;> norm_num
    · obtain ⟨τ, hs, hR'⟩ := S.mem_bandCurves_iff.1 hc
      obtain rfl : τ = σ := by
        have he : -((σ : ℤ) : ℝ) = -((τ : ℤ) : ℝ) := S.tube_mem_side_iff.1 hs
        exact Units.ext (by exact_mod_cast (neg_inj.1 he).symm)
      have hR'' : S.tube (x', (((-τ : ℤˣ) : ℤ) : ℝ)) ∈ γ.sideR (-τ) := by simpa using hR'
      exact disjoint_left.1 (γ.disjoint_sideR τ) hR
        ((tube_mem_sideR_iff S hx' (-τ) (-τ)).1 hR'')
  · have hb := mem_boundary_of_height D (h.out.resolve_left hS)
    obtain ⟨hR, hA⟩ := hbd hb
    obtain ⟨hP, hM, hAn⟩ := hG.parts y ⟨hb, hS⟩
    obtain ⟨hc, hne⟩ := hG.apply_mem hS
    rw [S.extendAcross_of_notMem hS]
    refine ⟨Or.inl ⟨?_, hc⟩, ?_⟩
    · rcases Int.units_eq_one_or σ with rfl | rfl
      · rw [sideR_one] at hR ⊢
        exact hP.2 hR
      · rw [sideR_neg_one] at hR ⊢
        exact hM.2 hR
    · rintro (hc' | hc')
      · exact hA (hAn.1 hc'.1)
      · obtain ⟨τ, hs, -⟩ := S.mem_bandCurves_iff.1 hc'
        obtain ⟨x', hx'⟩ := S.mem_side_iff.1 hs
        refine hne x' (-((τ : ℤ) : ℝ)) ?_ hx'.symm
        rcases cast_unit_eq_or τ with he | he <;> rw [he] <;> simp

/-- A point of the surface at an extreme height goes to a band curve on the opposite side. -/
theorem extendAcross_mem_bandCurves (D : BalancedDiagram γ) {G : M → M} {σ : ℤˣ} {p : M}
    (hp : p ∈ S.carrier) (hh : D.height p = -((σ : ℤ) : ℝ)) :
    S.extendAcross G (-((σ : ℤ) : ℝ)) p ∈ S.bandCurves := by
  have hh' : D.height p = (((-σ : ℤˣ) : ℤ) : ℝ) := by simpa using hh
  have hb := mem_boundary_of_height D hh'
  have hR := mem_sideR_of_height D hb hh'
  obtain ⟨⟨x, t⟩, (rfl : t = 0), rfl⟩ := id hp
  rw [S.extendAcross_tube]
  refine S.mem_bandCurves_iff.2 ⟨σ, S.mem_side_iff.2 ⟨x, rfl⟩, ?_⟩
  simpa using (tube_mem_sideR_iff S ((S.tube_mem_boundary_iff _).1 hb) (-σ) (-σ)).2 hR

namespace CutData

variable (K : CutData D C S)

/-- An end whose segment is not a point is in the boundary. -/
theorem endPoint_mem_boundary_of_length_ne_zero {l : C.Decomposed} (hl : K.rho l = 1)
    (hne : K.segmentLength (l, 0) ≠ 0) : K.endPoint l ∈ (𝓡∂ 3).boundary M := by
  have hb : ((l, (0 : ℝ)) : C.Decomposed × ℝ) ∈ K.endParams := ⟨hl, le_rfl, by norm_num⟩
  obtain ⟨h0, h1, -⟩ := K.reaches_ends hb
  rw [K.base_of_zero] at h0 h1
  by_contra hB
  refine hne (sub_eq_zero.2 ?_)
  have hl2 : K.rho l < 2 := by rw [hl]; norm_num
  rcases K.isEndFunction.end_cases l hl2 with ⟨-, ⟨hev, hE⟩ | ⟨hev, hE⟩⟩ | ⟨hE, -⟩
  · obtain ⟨p, hp, he⟩ := hE.resolve_left hB
    obtain ⟨-, t, y, hy, hr, hh⟩ := (edge_crossing K.adapted).2 p hp
    have hs : K.side (l, 0) = -1 := by rw [side, if_neg (lt_irrefl _), if_pos hev]
    rcases K.side_spec hb with ⟨-, hu, hlo⟩ | ⟨hs', -⟩ | ⟨hs', -⟩
    · obtain ⟨rfl, rfl⟩ := K.adapted.crossing_unique hu hy h1 (he ▸ hr)
      rw [hh, hlo]
    all_goals rw [hs] at hs'; norm_num at hs'
  · obtain ⟨p, hp, he⟩ := hE.resolve_left hB
    obtain ⟨-, t, y, hy, hr, hh⟩ := (edge_crossing K.adapted).1 p hp
    have hs : K.side (l, 0) = 1 := by
      have hnf : ¬ ∀ᶠ r in 𝓝[>] 0, K.line l r ∈ D.firstSheet C := fun hf => by
        obtain ⟨r, ⟨x, hx, hxe⟩, ⟨x', hx', hxe'⟩⟩ := (hf.and hev).exists
        exact (C.liftA_eq_liftB_iff.1 (hxe.trans hxe'.symm)).2 (interior_subset hx)
      rw [side, if_neg (lt_irrefl _), if_neg hnf, if_pos hev]
    rcases K.side_spec hb with ⟨hs', -⟩ | ⟨-, hlo, hu⟩ | ⟨hs', -⟩
    · rw [hs] at hs'; norm_num at hs'
    · obtain ⟨rfl, rfl⟩ := K.adapted.crossing_unique hlo hy h0 (he ▸ hr)
      rw [hh, hu]
    · rw [hs] at hs'; norm_num at hs'
  · exact (hB hE.1).elim

/-- **The segments over the ends go to the band core.** -/
theorem segmentPoint_mem_bandCore {G : M → M} (hG : IsCutStretch S G) {l : C.Decomposed}
    (hl : K.rho l = 1) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) {p : M}
    (hp : K.IsSegmentPoint (l, 0) u p) :
    S.extendAcross G (K.side (l, 0)) p ∈ S.bandCore := by
  set b : C.Decomposed × ℝ := (l, 0) with hb_def
  have hb : b ∈ K.endParams := ⟨hl, le_rfl, by norm_num⟩
  obtain ⟨h0, h1, -⟩ := K.reaches_ends hb
  by_cases hlen : K.segmentLength b = 0
  · obtain ⟨ht, he⟩ := K.segmentLength_eq_zero hb hlen
    obtain ⟨s, hs, hr, -⟩ := hp
    obtain rfl : p = K.lowerEnd b := hr.eq D.isGradientLike.1 (by
      rw [show s = K.lowerTime b from le_antisymm (hs.2.trans ht.ge) hs.1]
      exact h0)
    refine Or.inr ?_
    rcases K.side_spec hb with ⟨hσ, hS, hh⟩ | ⟨hσ, hS, hh⟩ | ⟨-, hl', hu', -⟩
    · have := extendAcross_mem_bandCurves D (G := G) (σ := 1) (he ▸ hS) (by simpa using hh)
      simpa [hσ] using this
    · have := extendAcross_mem_bandCurves D (G := G) (σ := -1) hS (by simpa [he] using hh)
      simpa [hσ] using this
    · rw [he, hu'] at hl'
      norm_num at hl'
  have hE : K.endPoint l ∈ (𝓡∂ 3).boundary M :=
    K.endPoint_mem_boundary_of_length_ne_zero hl hlen
  obtain ⟨Q, hQc, hQ⟩ := K.exists_segmentMap hG
  have hopen : ∀ v ∈ Ioo (0 : ℝ) 1, Q (b, v) ∈ S.bandCore := fun v hv => by
    obtain ⟨q, ⟨s, hs, hr, hh⟩, hq⟩ := hQ b hb v (Ioo_subset_Icc_self hv)
    have hL : 0 < K.segmentLength b := lt_of_le_of_ne (K.segmentLength_nonneg hb) (Ne.symm hlen)
    simp only [segmentLength, segmentHeight] at hL hh
    have h2 : D.height (K.lowerEnd b) < D.height q ∧ D.height q < D.height (K.upperEnd b) := by
      rw [hh]
      constructor <;> nlinarith [hv.1, hv.2]
    have hs' : s ∈ Ioo (K.lowerTime b) (K.upperTime b) := by
      refine ⟨lt_of_le_of_ne hs.1 fun he => ?_, lt_of_le_of_ne hs.2 fun he => ?_⟩
      · have hr' : CurveReaches D.field (K.base b) s (K.lowerEnd b) := he ▸ h0
        exact h2.1.ne (congrArg D.height (hr'.eq D.isGradientLike.1 hr))
      · have hr' : CurveReaches D.field (K.base b) s (K.upperEnd b) := he ▸ h1
        exact h2.2.ne' (congrArg D.height (hr'.eq D.isGradientLike.1 hr))
    have hS : q ∉ S.carrier := K.notMem_carrier_of_mem_Ioo hb hs' hr
    have hbh := D.isGradientLike.2.2.2.2.2.2.1
    have hq1 : |D.height q| < 1 :=
      abs_lt.2 ⟨(hbh.1 _).1.trans_lt h2.1, h2.2.trans_le (hbh.1 _).2⟩
    have hqb : q ∈ (𝓡∂ 3).boundary M :=
      ((𝓡∂ 3).isInteriorPoint_or_isBoundaryPoint q).resolve_left fun hqi => by
        have hr' : CurveReaches D.field (K.endPoint l) s q := by rwa [K.base_of_zero] at hr
        exact ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint _).1
          ((mem_interior_iff_of_reaches hr' (by rw [K.endPoint_height hl]; norm_num) hq1).2 hqi) hE
    have hqA : q ∈ γ.annuli := by
      by_contra hA
      have hno : q ∉ γ.sideR 1 := fun h => by
        rw [height_of_mem_sideR D h] at hq1
        norm_num at hq1
      have h := mem_sideR_of_notMem D.tori_eq_empty hqb hA hno
      rw [height_of_mem_sideR D h] at hq1
      norm_num at hq1
    rw [hq, S.extendAcross_of_notMem hS]
    exact Or.inl ⟨(hG.parts q ⟨hqb, hS⟩).2.2.2 hqA, (hG.apply_mem hS).1⟩
  obtain ⟨q, hq, hQq⟩ := hQ b hb u hu
  rw [← IsSegmentPoint.unique hb hq hp, ← hQq]
  have hc : ContinuousOn (fun v => Q (b, v)) (closure (Ioo (0 : ℝ) 1)) := by
    rw [closure_Ioo zero_ne_one]
    exact hQc.comp (Continuous.prodMk_right b).continuousOn fun v hv => ⟨hb, hv⟩
  refine closure_minimal (image_subset_iff.2 hopen) S.isCompact_bandCore.isClosed
    (hc.image_closure ⟨u, ?_, rfl⟩)
  rwa [closure_Ioo zero_ne_one]

end CutData

end FarFloer.Sutured

end
