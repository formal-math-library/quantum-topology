/-
The finger and the meridian bound discs in the tube with tunnels, so their differential vanishes.
-/
import Canon.Lemmas.FloerAnalysis.HS.SlideTranslateCrossings
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.LevelEmbedding
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.Proofs.DiscPairs
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.Proofs.WindingKnot
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.ProductConnected
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.ProductFingerRegion
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.StepFamilies
import Canon.Lemmas.FurtherProofs.RationalSurgery.Manifold3.SmoothHeegaard

/-!
# The pair of the finger and the meridian

A finger push carries the second curve of the move to a curve homotopic to it, so to the meridian.
Hence the finger, the waves over the tunnels and the cores all bound discs in the tube with
tunnels, and as the two families meet twice for every index and in no other points, the hat
differential of their pair vanishes for generic paths: every generator is a cycle.

## Main results

* `FloerAnalysis.Surgery.boundsDiscIn_graph`: graphs over a circle that bounds a disc.
* `KnotFloer.SurgeryFormula.IsFingerPush.boundsDiscIn_pushed`: the finger.
* `KnotFloer.SurgeryFormula.IsFingerPush.isMovePair_pushed`: the pair.
* `KnotFloer.SurgeryFormula.IsFingerPush.holdsForGenericPath_eq_zero`: its differential.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Manifold3 Manifold3.TunnelFilling FloerAnalysis
  FurtherProofs.RationalSurgery.FloerAnalysis FloerAnalysis.Surgery
  FurtherProofs.RationalSurgery.FloerAnalysis.Surgery HeegaardFloer
open FloerAnalysis.Isotopy
  (IsBand IsBandFamily bandCurve waveGraph wave periodic_wave abs_wave_le contDiff_wave)

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Surgery

open FurtherProofs.RationalSurgery

/-- **The smooth splitting by the tube with tunnels**, the tube first. -/
theorem isSmoothHeegaardSplitting_tunnels {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    [ChartedSpace E3 Y] [IsManifold (𝓡 3) ∞ Y] {oY : Manifold.Orientation (𝓡 3) Y}
    {K : Knot.Link (𝓡 3) Y 1} {t : ℕ} {T : Knot.Tube K} {φ : Fin t → E3 → Y}
    (ho : T.PreservesOrientation oY) (hφ : IsTunnelCharts T.closedTube φ)
    (hH : IsSmoothHandlebody (t + 1) (tunnelExterior T φ)) :
    IsSmoothHeegaardSplitting (t + 1) (tunnelBody T φ) (tunnelExterior T φ) := by
  have h := (Filling.meridian ho).isSmoothHeegaardSplitting hφ hH
  rw [Filling.lowerBody_meridian, Filling.upperBody_meridian ho hφ] at h
  exact h.symm

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {Y : Type*} [TopologicalSpace Y]

/-- A family of graphs in a band is continuous in the parameter and the point of the circle. -/
theorem continuous_graphCircle_smul {G : ℝ × ℝ → S} (hG : IsBand G) {h : ℝ → ℝ} (hc : Continuous h)
    (hper : Periodic h (2 * π)) :
    Continuous fun p : ℝ × Circle => graphCircle G (fun s => p.1 * h s) p.2 := by
  refine ((IsOpenQuotientMap.id.prodMap ⟨Circle.exp_surjective, Circle.exp.continuous,
    isLocalHomeomorph_circleExp.isOpenMap⟩).isQuotientMap.continuous_iff).2 ?_
  have hGc : Continuous fun p : ℝ × ℝ => G (p.2, p.1 * h p.2) :=
    hG.contMDiff.continuous.comp
      (continuous_snd.prodMk (continuous_fst.mul (hc.comp continuous_snd)))
  exact hGc.congr fun p => (Manifold.circleDescent_exp
    (hG.periodic_graph (h := fun s => p.1 * h s) fun s => congrArg (p.1 * ·) (hper s)) p.2).symm

/-- **A graph over a circle that bounds a disc bounds a disc**, in a set that holds the surface. -/
theorem boundsDiscIn_graph {G : ℝ × ℝ → S} (hG : IsBand G) {h : ℝ → ℝ} (hc : Continuous h)
    (hper : Periodic h (2 * π)) {ι : S → Y} (hι : Continuous ι) {A : Set Y}
    (hA : ∀ x, ι x ∈ A) (h0 : MOV.BoundsDiscIn A (ι ∘ graphCircle G fun _ => 0)) :
    MOV.BoundsDiscIn A (ι ∘ graphCircle G h) := by
  have h1 := MOV.exists_disc_of_homotopy
    (G := fun p : ℝ × Circle => ι (graphCircle G (fun s => p.1 * h s) p.2))
    (hι.comp (continuous_graphCircle_smul hG hc hper)) (fun _ _ _ => hA _)
    (by simp only [zero_mul]; exact h0)
  simp only [one_mul] at h1
  exact h1

end FurtherProofs.RationalSurgery.FloerAnalysis.Surgery

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.IsFingerPush

open _root_.KnotFloer.SurgeryFormula
open FurtherProofs.RationalSurgery

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {t : ℕ} {F : WindingFrame S (t + 1)}
  {a₀ δ₀ κ ν : ℝ} {q : ℕ} {i : ℤ} {δ : Circle → S} {Z : Set S}
  {G : ℝ × ℝ → S} {e : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S}
  (P : IsFingerPush F a₀ δ₀ q i κ ν δ Z G e) (hq : 0 < q) (hδ : 0 < δ₀) (hδ1 : δ₀ ≤ 1)
  (hν : 0 < ν) (hν' : ν < 1 / 8)

include P hq hδ hδ1 hν hν'

/-- **The push moves the second curve by a homotopy**: along the band it slides the segment to
the finger. -/
theorem exists_pushed_homotopy :
    ∃ H : ℝ × Circle → S, Continuous H ∧
      (fun u => H (0, u)) = graphCircle (F.band F.μ) (lowHeight κ ν F.s₀) ∧
      (fun u => H (1, u)) = ⇑e ∘ graphCircle (F.band F.μ) (lowHeight κ ν F.s₀) := by
  classical
  have := F.isOfType.t2Space
  obtain ⟨h01, h12, h23, h34, -⟩ := fingerSpan_order (a₀ := a₀) (i := i) hq hδ hδ1 hν hν'
  obtain ⟨hout, -, -⟩ := fingerEdge_spec (a₀ := a₀) (i := i) hq hδ hδ1 hν hν'
  set A := windowParam a₀ δ₀ q i (-(1 / 8) - ν) with hA
  set g := fingerEdge a₀ δ₀ q i ν
  set low := graphCircle (F.band F.μ) (lowHeight κ ν F.s₀)
  obtain ⟨⟨-, -⟩, hlc, hlp⟩ := moveHeight_spec κ ν F.s₀
  have hlow : Continuous low := by
    refine ((continuous_graphCircle_smul (F.isBand F.μ) hlc.continuous hlp).comp
      ((continuous_const (y := (1 : ℝ))).prodMk continuous_id)).congr fun u => ?_
    simp [low]
  have hAs : A ∈ fingerSpan a₀ δ₀ q i ν := ⟨h01.le, by linarith⟩
  set I := Icc (-(7 / 8) : ℝ) (7 / 8)
  have hI : ∀ v ∈ I, |v| < 1 := fun v hv => (abs_le.2 hv).trans_lt (by norm_num)
  set j : I → S := fun v => G (A, v)
  have hj : Topology.IsClosedEmbedding j := by
    refine (P.isBand.contMDiff.continuous.comp
      (continuous_const.prodMk continuous_subtype_val)).isClosedEmbedding fun v v' he => ?_
    exact Subtype.ext (congrArg Prod.snd (P.eq_of_span hq hδ hδ1 hν hν' (p := (A, (v : ℝ)))
      (p' := (A, (v' : ℝ))) hAs (hI _ v.2) hAs (hI _ v'.2) he))
  have : Nonempty I := ⟨⟨0, by norm_num [I]⟩⟩
  set ψ : ℝ × S → S := fun p => if p.2 ∈ range j then
    G (A + p.1 * (g (invFun j p.2 : I) - A), (invFun j p.2 : I)) else p.2
  set U : Set S := G '' (Ioo (windowParam a₀ δ₀ q i (-(1 / 8) - ν / 2))
    (windowParam a₀ δ₀ q (i + 1) (-(1 / 24))) ×ˢ Ioo (-(7 / 8)) (7 / 8))
  have hU : IsOpen U := P.isBand.isOpen_image (isOpen_Ioo.prod isOpen_Ioo)
    fun p hp => hI _ (Ioo_subset_Icc_self hp.2)
  have hUj : U ∩ range low ⊆ range j := by
    rintro _ ⟨⟨p, hp, rfl⟩, hm⟩
    have h1 : |p.2| < 1 := hI _ (Ioo_subset_Icc_self hp.2)
    have h2 : p.1 = A := (P.low_iff p (Ioo_subset_Icc_self hp.1) h1).1 hm
    exact ⟨⟨p.2, Ioo_subset_Icc_self hp.2⟩, congrArg G (Prod.ext h2.symm rfl)⟩
  have hfix : ∀ x ∈ range low \ U, ∀ τ : ℝ, ψ (τ, x) = x := by
    rintro x ⟨-, hx⟩ τ
    simp only [ψ]
    split_ifs with h
    · obtain ⟨v, rfl⟩ := h
      rw [leftInverse_invFun hj.injective]
      have hv : (v : ℝ) ∉ Ioo (1 / 4 : ℝ) (3 / 4) := fun hv => hx ⟨(A, (v : ℝ)),
        ⟨⟨h01, by linarith⟩, by linarith [hv.1], by linarith [hv.2]⟩, rfl⟩
      rw [show g v = A from hout v (hI _ v.2) hv]
      simp [j]
    · rfl
  have hon : ContinuousOn ψ (univ ×ˢ range low) := by
    have hjr : IsClosed (range j) := hj.isClosed_range
    have hlr : IsClosed (range low) := (isCompact_range hlow).isClosed
    refine ((ContinuousOn.union_of_isClosed (f := ψ) ?_ ?_ ((isClosed_univ (X := ℝ)).prod hjr)
      ((isClosed_univ (X := ℝ)).prod (hlr.sdiff hU))).mono ?_ : _)
    · set E := hj.isEmbedding.toHomeomorph
      have hE : ∀ y : range j, invFun j (y : S) = E.symm y := fun y => by
        conv_lhs => rw [← E.apply_symm_apply y]
        exact leftInverse_invFun hj.injective _
      rw [continuousOn_iff_continuous_domRestrict]
      have hgc : Continuous g := continuous_const.add (continuous_const.mul
        (cosineHump_spec (1 / 4) (1 / 2)).1.continuous)
      have hval : Continuous fun p : (univ : Set ℝ) ×ˢ range j =>
          ((invFun j (p : ℝ × S).2 : I) : ℝ) :=
        (continuous_subtype_val.comp (E.symm.continuous.comp ((continuous_snd.comp
          continuous_subtype_val).subtype_mk fun p : (univ : Set ℝ) ×ˢ range j => p.2.2))).congr
            fun p => (congrArg Subtype.val (hE ⟨_, p.2.2⟩)).symm
      have hG' := P.isBand.contMDiff.continuous.comp
        (((continuous_const (y := A)).add ((continuous_fst.comp continuous_subtype_val).mul
          ((hgc.comp hval).sub (continuous_const (y := A))))).prodMk hval)
      exact hG'.congr fun p => (if_pos p.2.2).symm
    · exact continuousOn_snd.congr fun p hp => hfix _ hp.2 _
    · rintro ⟨τ, x⟩ ⟨-, hx⟩
      by_cases hxU : x ∈ U
      · exact Or.inl ⟨trivial, hUj ⟨hxU, hx⟩⟩
      · exact Or.inr ⟨trivial, hx, hxU⟩
  refine ⟨fun p => ψ (p.1, low p.2),
    hon.comp_continuous (continuous_fst.prodMk (hlow.comp continuous_snd))
      fun p => ⟨trivial, _, rfl⟩, funext fun u => ?_, funext fun u => ?_⟩
  · simp only [ψ]
    split_ifs with h
    · obtain ⟨v, hv⟩ := h
      rw [← hv, leftInverse_invFun hj.injective]
      simp [j]
    · rfl
  · simp only [ψ, comp_apply]
    split_ifs with h
    · obtain ⟨v, hv⟩ := h
      rw [← hv, leftInverse_invFun hj.injective, P.apply_edge _ (hI _ v.2)]
      simp [g]
    · refine (P.fixes _ fun ⟨p, hp, hpx⟩ => h ?_).symm
      obtain ⟨h1, h2⟩ := fingerBox_subset hp
      refine hUj ⟨⟨p, ⟨hp.1, ?_, ?_⟩, hpx⟩, u, rfl⟩ <;> linarith [hp.2.1, hp.2.2]

/-- **The finger bounds a disc** where the meridian does. -/
theorem boundsDiscIn_pushed {Y : Type*} [TopologicalSpace Y] {ι : S → Y} (hι : Continuous ι)
    {A : Set Y} (hA : ∀ x, ι x ∈ A) (h0 : MOV.BoundsDiscIn A (ι ∘ F.core F.μ)) :
    MOV.BoundsDiscIn A (ι ∘ (⇑e ∘ graphCircle (F.band F.μ) (lowHeight κ ν F.s₀))) := by
  obtain ⟨H, hH, hH0, hH1⟩ := P.exists_pushed_homotopy hq hδ hδ1 hν hν'
  obtain ⟨⟨-, -⟩, hlc, hlp⟩ := moveHeight_spec κ ν F.s₀
  have hlow := boundsDiscIn_graph (F.isBand F.μ) hlc.continuous hlp hι hA h0
  rw [← hH0] at hlow
  rw [← hH1]
  exact MOV.exists_disc_of_homotopy (hι.comp hH) (fun _ _ _ => hA _) hlow

variable [RiemannSurface S] {v : ℝ × ℝ} (hv : |v.1| + |v.2| ≤ 1 / 4) (hv0 : v ≠ 0)
  (hb : ∀ s, |lowHeight κ ν F.s₀ s| < 3 / 4) (hneg : ∀ s, lowHeight κ ν F.s₀ s ≠ 0)

include hv hv0 hb hneg

/-- **The finger and the meridian are a pair of families of waves.** -/
theorem isMovePair_pushed :
    IsMovePair F v 0 (⇑e ∘ graphCircle (F.band F.μ) (lowHeight κ ν F.s₀)) (F.core F.μ) where
  small := hv
  small' := by simp
  ne := hv0
  smooth := ((F.isBand F.μ).isSmoothEmbedding_graph (moveHeight_spec κ ν F.s₀).2.1
    (moveHeight_spec κ ν F.s₀).2.2 fun s => (hb s).trans (by norm_num)).diffeomorph_comp e
  smooth' := F.isSmoothEmbedding_core F.μ
  misses := P.missesTunnels_pushed fun s => (hb s).trans (by norm_num)
  misses' := missesTunnels_core F
  crosses := P.im_pushed_core_ne_zero hq hδ hδ1 hν hν' hneg fun s => (hb s).trans (by norm_num)
  preconnected := by
    rw [← P.comp_waveFamily (hv.trans (by norm_num))]
    have h := (isPreconnected_waveFamily_graph (F := F) (v := v) (hv.trans (by norm_num))
      (moveHeight_spec κ ν F.s₀).2.2 hb).image _ e.continuous.continuousOn
    rw [image_compl_eq (f := ⇑e) e.bijective, circleSet, image_iUnion] at h
    simpa only [circleSet, range_comp] using h
  preconnected' := by rw [waveFamily_core]; exact F.core_isPreconnected

omit [RiemannSurface S] in
/-- **Members of different index are disjoint and those of one index meet twice.** -/
theorem pushed_core_pairs :
    (∀ j k, j ≠ k → Disjoint
      (range (waveFamily F v (⇑e ∘ graphCircle (F.band F.μ) (lowHeight κ ν F.s₀)) j))
      (range (waveFamily F 0 (F.core F.μ) k))) ∧
    ∀ j, (range (waveFamily F v (⇑e ∘ graphCircle (F.band F.μ) (lowHeight κ ν F.s₀)) j) ∩
      range (waveFamily F 0 (F.core F.μ) j)).ncard = 2 := by
  have hb1 : ∀ s, |lowHeight κ ν F.s₀ s| < 1 := fun s => (hb s).trans (by norm_num)
  have hv2 : |v.1| + |v.2| ≤ 1 / 2 := hv.trans (by norm_num)
  refine ⟨fun j k hjk => disjoint_left.2 ?_, fun j => ?_⟩
  · rintro _ ⟨u, rfl⟩ ⟨u', hu'⟩
    exact hjk (waveFamily_cases hv2 (by norm_num) (P.missesTunnels_pushed hb1)
      (missesTunnels_core F) hu'.symm).1
  rcases eq_or_ne j F.μ with rfl | hj
  · rw [waveFamily_self, waveFamily_self]
    obtain ⟨h01, h12, h23, h34, -⟩ := fingerSpan_order (a₀ := a₀) (i := i) hq hδ hδ1 hν hν'
    obtain ⟨-, -, -, u₁, hu₁, he, -, -, he', -, honce⟩ :=
      fingerEdge_spec (a₀ := a₀) (i := i) hq hδ hδ1 hν hν'
    set B := windowParam a₀ δ₀ q (i + 1) 0
    have hB : B ∈ fingerSpan a₀ δ₀ q i ν := ⟨by linarith, by linarith⟩
    have hu : |u₁| < 1 := abs_lt.2 ⟨by linarith [hu₁.1], by linarith [hu₁.2]⟩
    have hu' : |1 - u₁| < 1 := abs_lt.2 ⟨by linarith [hu₁.2], by linarith [hu₁.1]⟩
    have hmem : ∀ u, |u| < 1 → fingerEdge a₀ δ₀ q i ν u = B → G (B, u) ∈
        range (⇑e ∘ graphCircle (F.band F.μ) (lowHeight κ ν F.s₀)) ∩ range (F.core F.μ) :=
      fun u hu he => ⟨(P.mem_range_pushed_iff hq hδ hδ1 hν hν' (p := (B, u)) hB hu).2 he.symm,
        (P.core_iff (B, u) hB hu).2 rfl⟩
    rw [show range (⇑e ∘ graphCircle (F.band F.μ) (lowHeight κ ν F.s₀)) ∩ range (F.core F.μ) =
      {G (B, u₁), G (B, 1 - u₁)} from ?_]
    · refine ncard_pair fun hG => ?_
      have := congrArg Prod.snd (P.eq_of_span hq hδ hδ1 hν hν' (p := (B, u₁)) (p' := (B, 1 - u₁))
        hB hu hB hu' hG)
      linarith [hu₁.2]
    refine subset_antisymm ?_
      (insert_subset (hmem _ hu he) (singleton_subset_iff.2 (hmem _ hu' he')))
    rintro x ⟨hx, hx'⟩
    obtain ⟨u, hu, heu, rfl⟩ := P.mem_core_pushed hq hδ hδ1 hν hν' hneg hb1 hx' hx
    rcases honce u hu heu with rfl | rfl
    exacts [Or.inl rfl, Or.inr rfl]
  · have hF : IsBandFamily (∅ : Set S) F.band :=
      ⟨F.isBand, F.band_disjoint, fun _ _ _ => notMem_empty _⟩
    have hr : ∀ w : ℝ × ℝ, ∀ γ, range (waveFamily F w γ j) = range (bandCurve F.band w j) :=
      fun w γ => by rw [waveFamily_of_ne w γ hj]; rfl
    rw [hr, hr]
    exact hF.ncard_bandCurve_inter (hv.trans_lt (by norm_num)) (by simp) hv0 j

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
  [ChartedSpace E3 Y] [IsManifold (𝓡 3) ∞ Y] {oY : Manifold.Orientation (𝓡 3) Y}
  {K : Knot.Link (𝓡 3) Y 1} {T : Knot.Tube K} {φ : Fin t → E3 → Y} {X : Type} [TopologicalSpace X]
  [T2Space X] [CompactSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X]
  {oX : Manifold.Orientation (𝓡 2) X} {C : X × ℝ → Y} {Φ : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ X}
  {σ : ℝ × ℝ → ℝ}

/-- **The differential of the pair vanishes** for generic paths. -/
theorem holdsForGenericPath_eq_zero [Nonempty S] (I : BP.MoveInputs)
    (W : IsTubeFrame T φ (Diag.level C ∘ Φ) F a₀ δ₀ σ) (h : SurfaceCollar oY T φ oX C)
    (ho : T.PreservesOrientation oY) (hφ : IsTunnelCharts T.closedTube φ)
    (hH : IsSmoothHandlebody (t + 1) (tunnelExterior T φ)) {p₀ : S}
    (hp₀ : p₀ ∉ circleSet (waveFamily F v (⇑e ∘ graphCircle (F.band F.μ) (lowHeight κ ν F.s₀))) ∪
      circleSet (waveFamily F 0 (F.core F.μ)))
    (hD : ((P.isMovePair_pushed hq hδ hδ1 hν hν' hv hv0 hb hneg).diagram hp₀).IsAdmissible)
    (A : AnalyticData ((P.isMovePair_pushed hq hδ hδ1 hν hν' hv hv0 hb hneg).diagram hp₀)) :
    A.HoldsForGenericPath fun J =>
      ((P.isMovePair_pushed hq hδ hδ1 hν hν' hv hv0 hb hneg).diagram hp₀).hatDifferential J =
        0 := by
  let M : Canon.ClosedOrientedManifold 3 := { carrier := Y, orientation := oY.toOther }
  have : ConnectedSpace M.carrier := inferInstanceAs (ConnectedSpace Y)
  set ι : S → Y := Diag.level C ∘ Φ
  have hd := W.isSmoothDiagram_core h ho hφ hH (p := F.wPoint) fun hm =>
    hm.elim (F.notMem_lower (by norm_num)) (F.notMem_core (by norm_num) (by norm_num))
  have hι : Manifold.IsSmoothEmbedding 𝓘(ℝ, ℂ) (𝓡 3) ∞ ι :=
    have := F.isOfType.compactSpace
    isSmoothEmbedding_level_comp hd.isLocalDiffeomorph hd.injective Φ
  have hrange : range ι = tunnelBody T φ ∩ tunnelExterior T φ := by
    rw [range_comp, show range ⇑Φ = univ from eq_univ_of_forall fun y =>
      ⟨Φ.symm y, Φ.apply_symm_apply y⟩, image_univ, hd.range_eq, inter_comm]
  have hA : ∀ x, ι x ∈ tunnelBody T φ := fun x => (hrange.le ⟨x, rfl⟩).1
  have hι' : Continuous ι := hι.contMDiff.continuous
  have hcore : ∀ j, MOV.BoundsDiscIn (tunnelBody T φ) (ι ∘ F.core j) := fun j => by
    obtain ⟨f, hf, hfr, -, hfu⟩ := hd.isPointed.upper_bounds j
    exact ⟨⟨f, hf.continuous⟩, hfr, hfu⟩
  have hwave : ∀ w : ℝ × ℝ, ∀ γ, MOV.BoundsDiscIn (tunnelBody T φ) (ι ∘ γ) → ∀ j,
      MOV.BoundsDiscIn (tunnelBody T φ) (ι ∘ waveFamily F w γ j) := fun w γ hγ j => by
    rcases eq_or_ne j F.μ with rfl | hj
    · rwa [waveFamily_self]
    · rw [waveFamily_of_ne w γ hj]
      exact boundsDiscIn_graph (F.isBand j) (contDiff_wave w).continuous (periodic_wave w) hι' hA
        (hcore j)
  exact Surgery.holdsForGenericPath_eq_zero_of_boundsDiscIn (M := M) I rfl hD
    (isSmoothHeegaardSplitting_tunnels ho hφ hH) hι hrange
    (P.pushed_core_pairs hq hδ hδ1 hν hν' hv hv0 hb hneg).1
    (P.pushed_core_pairs hq hδ hδ1 hν hν' hv hv0 hb hneg).2
    (hwave v _ (P.boundsDiscIn_pushed hq hδ hδ1 hν hν' hι' hA (hcore F.μ)))
    (hwave 0 _ (hcore F.μ)) A

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.IsFingerPush

end
