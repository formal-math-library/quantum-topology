/-
The ramification of twisted curves near a point of their limit.
-/
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Adjunction.Adjunction
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Compactness.LimitEdge
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Count.CurveClasses

/-!
# Counts near a special point of a limit of twisted curves

Near a point inside over which the limit is special the late tuples wind like those of the limit,
so as for the curves of the diagram the late twisted curves miss there exactly as many preimages as
the limit does, twice its defect of embeddedness and immersion added.

## Main results

* `BorderedFloer.Isotopy.IsLimitMap.eventually_forall_rel`: open relations with the limit.
* `BorderedFloer.Isotopy.IsLimitMap.eventually_hasWinding`: late windings are those of the limit.
* `BorderedFloer.Isotopy.IsLimitMap.exists_eventually_ramification_disc`: conservation inside.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric HeegaardFloer HeegaardFloer.ModelDisk SymmetricProductSpace AlgebraicTopology
  FloerAnalysis FloerAnalysis.IND FloerAnalysis.TransverseField BorderedFloer.IndexAdditivity
  BorderedFloer.Strips.Adjunction BorderedFloer.Isotopy.Adjunction BorderedRiemannSurface

noncomputable section

namespace BorderedFloer.Isotopy.IsLimitMap

open Strips

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : TwistedDiagram Z}
  {J : H.StructureFamily} {M : ℕ} {N : Set H.Surface} {V : H.Surface → ℂ}
  {w : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
  {W : ℝ × ℝ → SymmetricProductSpace H.Surface H.genus} {B : Set ℂ}

/-- **Open relations with the limit** hold for the late maps uniformly on compact sets. -/
theorem eventually_forall_rel (h : IsLimitMap H J M w W B) {K : Set (ℝ × ℝ)} (hK : IsCompact K)
    (hKs : K ⊆ closedStrip)
    {O : Set (SymmetricProductSpace H.Surface H.genus × SymmetricProductSpace H.Surface H.genus)}
    (hO : IsOpen O) (hW : ∀ p ∈ K, (W p, W p) ∈ O) :
    ∀ᶠ n in atTop, ∀ p ∈ K, (stripForm (w n) p, W p) ∈ O := by
  refine hK.induction_on (p := fun A => ∀ᶠ n in atTop, ∀ p ∈ A, (stripForm (w n) p, W p) ∈ O)
    (.of_forall fun n p hp => hp.elim) (fun A A' hA h' => h'.mono fun n hn p hp => hn p (hA hp))
    (fun A A' h1 h2 => (h1.and h2).mono fun n hn p hp => hp.elim (hn.1 p) (hn.2 p)) fun p hp => ?_
  have ht : Tendsto (fun a : ℕ × (ℝ × ℝ) => (stripForm (w a.1) a.2, W a.2))
      (atTop ×ˢ 𝓝[closedStrip] p) (𝓝 (W p, W p)) :=
    (h.tendsto p (hKs hp)).prodMk_nhds ((h.continuousOn p (hKs hp)).tendsto.comp tendsto_snd)
  obtain ⟨P, hP, Q, hQ, hPQ⟩ := eventually_prod_iff.1 (ht.eventually (hO.mem_nhds (hW p hp)))
  exact ⟨{q | Q q}, nhdsWithin_mono p hKs hQ, hP.mono fun n hn q hq => hPQ hn hq⟩

/-- **The windings of the late maps.**  A function of the tuples that has no zero along a circle
inside at the limit winds there at the late maps as at the limit. -/
theorem eventually_hasWinding (h : IsLimitMap H J M w W B)
    {wW : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
    (hW : ∀ p ∈ closedStrip, stripForm wW p = W p) {a : ℂ} {r : ℝ} (hr : 0 < r)
    (hsub : closedBall a r ⊆ ball 0 1) {U : Set (SymmetricProductSpace H.Surface H.genus)}
    (hU : IsOpen U) {G : SymmetricProductSpace H.Surface H.genus → ℂ} (hG : ContinuousOn G U)
    (hmem : ∀ z ∈ closedBall a r, diskExtension wW z ∈ U)
    (hne : ∀ z ∈ sphere a r, G (diskExtension wW z) ≠ 0) {m : ℤ}
    (hwind : HasWinding (fun z => G (diskExtension wW (a + r * z))) m) :
    ∀ᶠ n in atTop, (∀ z ∈ closedBall a r, diskExtension (w n) z ∈ U) ∧
      (∀ z ∈ sphere a r, G (diskExtension (w n) z) ≠ 0) ∧
      HasWinding (fun z => G (diskExtension (w n) (a + r * z))) m := by
  set κ : ℂ → ℝ × ℝ := fun z => ((stripInv z).re, (stripInv z).im)
  have hz1 : ∀ z ∈ closedBall a r, ‖z‖ < 1 := fun z hz => mem_ball_zero_iff.1 (hsub hz)
  have hκc : ContinuousOn κ (closedBall a r) := by
    have hs : ContinuousOn stripInv (closedBall a r) :=
      differentiableOn_stripInv.continuousOn.mono hsub
    exact (Complex.continuous_re.comp_continuousOn hs).prodMk
      (Complex.continuous_im.comp_continuousOn hs)
  have hκs : MapsTo κ (closedBall a r) closedStrip := fun z hz =>
    ⟨⟨(re_stripInv_pos (hz1 z hz)).le, (re_stripInv_lt_one (hz1 z hz)).le⟩, mem_univ _⟩
  have hval : ∀ (f : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)),
      ∀ z ∈ closedBall a r, stripForm f (κ z) = diskExtension f z := fun f z hz => by
    simp only [stripForm, κ, Complex.re_add_im, HeegaardFloer.stripMap_stripInv (hz1 z hz)]
  have hWval : ∀ z ∈ closedBall a r, W (κ z) = diskExtension wW z := fun z hz => by
    rw [← hW _ (hκs hz), hval wW z hz]
  have h1 := h.eventually_forall_rel ((isCompact_closedBall a r).image_of_continuousOn hκc)
    hκs.image_subset (hU.prod isOpen_univ) (by
      rintro _ ⟨z, hz, rfl⟩
      rw [hWval z hz]
      exact ⟨hmem z hz, mem_univ _⟩)
  have hGf : ContinuousOn (fun p : SymmetricProductSpace H.Surface H.genus × _ => G p.1) (U ×ˢ U) :=
    hG.comp continuous_fst.continuousOn fun p hp => hp.1
  have hGs : ContinuousOn (fun p : SymmetricProductSpace H.Surface H.genus × _ => G p.2) (U ×ˢ U) :=
    hG.comp continuous_snd.continuousOn fun p hp => hp.2
  have hO := (hGs.norm.sub (hGf.sub hGs).norm).isOpen_inter_preimage (hU.prod hU)
    (isOpen_Ioi (a := (0 : ℝ)))
  have h2 := h.eventually_forall_rel ((isCompact_sphere a r).image_of_continuousOn
      (hκc.mono sphere_subset_closedBall)) ((hκs.mono_left sphere_subset_closedBall).image_subset)
    hO (by
      rintro _ ⟨z, hz, rfl⟩
      rw [hWval z (sphere_subset_closedBall hz)]
      exact ⟨⟨hmem z (sphere_subset_closedBall hz), hmem z (sphere_subset_closedBall hz)⟩,
        by simp [norm_pos_iff, hne z hz]⟩)
  filter_upwards [h1, h2] with n hn1 hn2
  have hin : ∀ z ∈ closedBall a r, diskExtension (w n) z ∈ U := fun z hz => by
    rw [← hval (w n) z hz]
    exact (hn1 _ (mem_image_of_mem κ hz)).1
  have hclose : ∀ z ∈ sphere a r, ‖G (diskExtension (w n) z) - G (diskExtension wW z)‖ <
      ‖G (diskExtension wW z)‖ := fun z hz => by
    have hh := (hn2 _ (mem_image_of_mem κ hz)).2
    rw [mem_preimage, mem_Ioi, hval (w n) z (sphere_subset_closedBall hz),
      hWval z (sphere_subset_closedBall hz)] at hh
    simpa using hh
  have hpath : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ sphere a r, G (diskExtension wW z) +
      (s : ℂ) * (G (diskExtension (w n) z) - G (diskExtension wW z)) ≠ 0 := fun s hs z hz h0 => by
    have hh := congrArg norm (eq_neg_of_add_eq_zero_left h0)
    rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1] at hh
    nlinarith [hclose z hz, norm_nonneg (G (diskExtension (w n) z) - G (diskExtension wW z)),
      hs.2]
  refine ⟨hin, fun z hz => by simpa using hpath 1 (right_mem_Icc.2 zero_le_one) z hz, ?_⟩
  have hcircle : ∀ z : ℂ, ‖z‖ = 1 → a + r * z ∈ sphere a r := fun z hz => by
    simp [hz, abs_of_pos hr]
  have hcont : ∀ f : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus),
      (∀ z ∈ closedBall a r, diskExtension f z ∈ U) →
      ContinuousOn (fun z => G (diskExtension f (a + r * z))) (sphere 0 1) := fun f hf =>
    ((hG.comp ((MultiplicityUnique.continuousOn_diskExtension f).mono fun z hz =>
      ball_subset_closedBall (hsub hz)) hf).comp (f := fun z : ℂ => a + r * z) (by fun_prop)
        fun z hz => sphere_subset_closedBall (hcircle z (mem_sphere_zero_iff_norm.1 hz)))
  have hT := MultiplicityUnique.hasWinding_of_homotopy (F := fun s z =>
      G (diskExtension wW (a + r * z)) + (s : ℂ) *
        (G (diskExtension (w n) (a + r * z)) - G (diskExtension wW (a + r * z)))) ?_
    (fun s hs z hz => hpath s hs _ (hcircle z hz)) (hwind.congr fun z _ => by simp)
  · exact hT.congr fun z _ => by simp
  · have hc1 := (hcont wW hmem).comp (continuous_snd (X := ℝ)).continuousOn
      (s := Icc (0 : ℝ) 1 ×ˢ sphere (0 : ℂ) 1) fun p hp => hp.2
    have hc2 := (hcont (w n) hin).comp (continuous_snd (X := ℝ)).continuousOn
      (s := Icc (0 : ℝ) 1 ×ˢ sphere (0 : ℂ) 1) fun p hp => hp.2
    exact hc1.add ((Complex.continuous_ofReal.comp continuous_fst).continuousOn.mul (hc2.sub hc1))

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {x y : H.Generator} {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : Set X}
  {u : X → H.Surface} {v : X → ℂ}
  {wW : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)} {n m : H.Surface → ℤ}

/-- The index data of an embedded curve: nothing is missing off its points and it has no
defects. -/
theorem _root_.BorderedFloer.Isotopy.exists_localCounts_of_isCurve {Y : Type} [TopologicalSpace Y]
    [ChartedSpace (EuclideanHalfSpace 2) Y] {x' y' : H.Generator}
    {ρs' : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm' Pp' E' : Set Y}
    {u' : Y → H.Surface} {v' : Y → ℂ}
    {w' : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
    (hN : N ∈ 𝓝 H.puncture)
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver N)
    (hV : IsAngularField H V) (hc : H.IsCurve J x' y' ρs' Pm' Pp' E' u' v')
    (hw' : IsTautological H.1 Pm' Pp' u' v' w') {n' : H.Surface → ℤ}
    (hn' : H.IsDomain Pm' Pp' u' v' n') :
    ∃ C : Finset ℂ, HasLocalCounts H.1 V Pm' Pp' v' w' C fun _ => 0 := by
  classical
  have hd := (isSimpleCurve_of_isCurve hc).isChordDomain hN hJ hn'
  choose! m' hm' using fun p (hp : p ∈ H.alphaSet ∩ H.betaSet) =>
    exists_hasQuadrantSum hd.corners hp
  obtain ⟨C, δ, hL, -, hδ⟩ := exists_adjunction_localCounts (isSimpleCurve_of_isCurve hc) hw' hN
    hJ hV hn' hd fun a ha =>
      hm' a (ha.elim (fun ha => ⟨(x'.2.1 ha).1.1, (x'.2.1 ha).2⟩)
        fun ha => ⟨(y'.2.1 ha).1.1, (y'.2.1 ha).2⟩)
  have h0 := hδ.2 ⟨hc.embedded, fun c _ e he z hz ht _ =>
    ((hc.holomorphic e he).2.2 z ⟨hz, ht⟩).2⟩
  refine ⟨C, hL.inside, hL.fibre, hL.ne_zero, fun a r φ hr hsub hsrc hz hne => ?_⟩
  obtain ⟨P, hP, hS⟩ := hL.winding a r φ hr hsub hsrc hz hne
  refine ⟨P, hP, ?_⟩
  convert hS using 5 with c hc'
  rw [Finset.sum_eq_zero_iff.1 h0 c (Finset.mem_filter.1 hc').1]

/-- **Conservation inside.**  Over small discs about any point of the open strip the late curves
are exactly as ramified as the limit at the point, twice its defect there added. -/
theorem exists_eventually_ramification_disc (h : IsLimitMap H J M w W B) (hN : N ∈ 𝓝 H.puncture)
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver N)
    (hV : IsAngularField H V) (hs : IsSimpleCurve H J x y ρs Pm Pp E u v)
    (hwW : IsTautological H.1 Pm Pp u v wW) (hW : ∀ p ∈ closedStrip, stripForm wW p = W p)
    (hn : H.IsDomain Pm Pp u v n)
    (hm : ∀ a ∈ x.1 ∪ y.1, H.HasQuadrantSum n a (m a)) :
    ∃ (C : Finset ℂ) (δ : ℂ → ℕ), HasLocalCounts H.1 V Pm Pp v wW C δ ∧ (∀ c ∉ C, δ c = 0) ∧
      2 * maslovNumber H.1 V n x y + 8 * ∑ c ∈ C, (δ c : ℤ) =
        4 * (eulerCharacteristic X - H.genus) + (∑ᶠ a ∈ x.1, m a) + (∑ᶠ a ∈ y.1, m a) +
          2 * twiceIotaSequence ρs ∧
      (∑ c ∈ C, δ c = 0 ↔ InjOn (fun q => (u q, v q)) (Pm ∪ Pp ∪ E)ᶜ ∧
        ∀ c : ℂ, c.re ∈ Ioo (0 : ℝ) 1 → IsImmersedOver (fun q => H.twist (v q) (u q)) v c) ∧
      ∀ c : ℂ, c.re ∈ Ioo (0 : ℝ) 1 → ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ i in atTop,
        ∀ (T : Twist H.1) (cT : IsConnected (H.alphaSet ∪ T.support)ᶜ ∧
          IsConnected ({H.puncture} ∪ H.betaSet ∪ T.support)ᶜ)
        (fT : ∀ a ∈ H.alphaSet, a ∈ T.bot 0 '' H.betaSet → a ∉ T.support),
        (∀ a ∈ T.support, V a ≠ 0) →
        ∀ (Y : Type) [TopologicalSpace Y] [ChartedSpace (EuclideanHalfSpace 2) Y]
        (x' y' : H.Generator) (ρs' : List (Finset (Fin (4 * k) × Fin (4 * k))))
        (Pm' Pp' E' : Set Y) (u' : Y → H.Surface) (v' : Y → ℂ) (n' : H.Surface → ℤ),
        TwistedDiagram.IsCurve ⟨H.1, T, cT, fT⟩ J x' y' ρs' Pm' Pp' E' u' v' →
        H.IsDomain Pm' Pp' u' v' n' →
        IsTautological H.1 Pm' Pp' u' v' (w i) →
        ramification H.1 Pm' Pp' v'
            {c' | c'.re ∈ Ioo (0 : ℝ) 1 ∧ stripMap c' ∈ ball (stripMap c) r} =
          H.genus - {p | p ∉ Pm ∪ Pp ∧ v p = c}.ncard + 2 * δ c := by
  classical
  obtain ⟨C, δ, hL, hid, hδ⟩ := exists_adjunction_localCounts hs hwW hN hJ hV hn
    (hs.isChordDomain hN hJ hn) hm
  have hδC : ∀ c ∈ C, (if c ∈ C then δ c else 0) = δ c := fun c hc => if_pos hc
  refine ⟨C, fun c => if c ∈ C then δ c else 0, ⟨hL.inside, hL.fibre, hL.ne_zero,
    fun a r φ hr hsub hsrc hz hne => ?_⟩, fun c hc => if_neg hc, ?_, ?_, fun c hc => ?_⟩
  · obtain ⟨P, hP, hS⟩ := hL.winding a r φ hr hsub hsrc hz hne
    refine ⟨P, hP, ?_⟩
    convert hS using 5 with c' hc'
    rw [hδC c' (Finset.mem_filter.1 hc').1]
  · rw [Finset.sum_congr rfl fun c hc => congrArg (fun d : ℕ => (d : ℤ)) (hδC c hc)]
    exact hid
  · rwa [Finset.sum_congr rfl hδC]
  set Zs := {b : H.Surface | V b = 0 ∧ b ≠ H.puncture}
  have hZs : Zs.Finite := hV.finite_zeros.subset fun b hb => hb.1
  obtain ⟨φ, hφ, hφs⟩ := IsManifold.exists_mem_maximalAtlas_subset_source (𝕜 := ℂ)
    (E := ℂ) (n := ω) (M := H.Surface)
    (F := Zs ∪ {p | p ∈ points (diskExtension wW (stripMap c))})
    (hZs.union (points (diskExtension wW (stripMap c))).finite_toSet)
  set U := {A : SymmetricProductSpace H.Surface H.genus | ∀ p ∈ points A, p ∈ φ.source}
  have hUo : IsOpen U := isOpen_setOf_forall_mem φ.open_source
  have hin : stripMap c ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 (norm_stripMap_lt hc.1 hc.2)
  have e1 : ∀ᶠ r in 𝓝 (0 : ℝ),
      closedBall (stripMap c) r ⊆ ball 0 1 ∩ {z | diskExtension wW z ∈ U} :=
    eventually_closedBall_subset (inter_mem (isOpen_ball.mem_nhds hin)
      (((MultiplicityUnique.continuousOn_diskExtension wW).continuousAt
        (closedBall_mem_nhds_of_mem hin)).preimage_mem_nhds
        (hUo.mem_nhds fun p hp => hφs (Or.inr hp))))
  have e2 : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ c' ∈ C, c' ≠ c → r < dist (stripMap c') (stripMap c) := by
    refine (Finset.eventually_all C).2 fun c' hc' => ?_
    by_cases he : c' = c
    · exact Eventually.of_forall fun r hr => absurd he hr
    · have : 0 < dist (stripMap c') (stripMap c) := dist_pos.2 fun e => he (by
        rw [← stripInv_stripMap (Ioo_subset_Icc_self (hL.inside c' hc')), e,
          stripInv_stripMap (Ioo_subset_Icc_self hc)])
      exact (eventually_lt_nhds this).mono fun r hr _ => hr
  filter_upwards [(e1.and e2).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
    with r ⟨hball, hsep⟩ (hr : 0 < r)
  have hsub : closedBall (stripMap c) r ⊆ ball 0 1 := fun z hz => (hball hz).1
  have hne : ∀ z ∈ sphere (stripMap c) r,
      selfIncidence V φ (diskExtension wW z) ≠ 0 ∧ ∀ b, V b = 0 → b ≠ H.puncture →
        resultant φ (diskExtension wW z) (SymmetricProductSpace.mk fun _ : Fin 1 => b) ≠ 0 := by
    intro z hz
    have hzb := sphere_subset_closedBall hz
    have hzC : z ∉ C.image stripMap := fun hzC => by
      obtain ⟨c', hc', rfl⟩ := Finset.mem_image.1 hzC
      have hd : dist (stripMap c') (stripMap c) = r := hz
      by_cases he : c' = c
      · rw [he, dist_self] at hd
        linarith
      · linarith [hsep c' hc' he]
    obtain ⟨h1, h2⟩ := hL.ne_zero z ⟨φ, hφ⟩ (mem_ball_zero_iff.1 (hsub hzb)) hzC (hball hzb).2
    exact ⟨h1, fun b hb hb' => h2 b hb hb' (hφs (Or.inl ⟨hb, hb'⟩))⟩
  -- the windings of the limit
  obtain ⟨P, hP, hS⟩ := hL.winding (stripMap c) r ⟨φ, hφ⟩ hr hsub
    (fun z hz => (hball hz).2) (fun b hb hb' => hφs (Or.inl ⟨hb, hb'⟩)) hne
  have hres : ∀ b ∈ φ.source, ContinuousOn
      (fun A => resultant φ A (SymmetricProductSpace.mk fun _ : Fin 1 => b)) U := by
    intro b hb
    have hd : ContinuousOn (fun p : H.Surface × H.Surface => φ p.2 - φ p.1)
        (φ.source ×ˢ φ.source) :=
      (φ.continuousOn.comp continuous_snd.continuousOn fun _ hp => hp.2).sub
        (φ.continuousOn.comp continuous_fst.continuousOn fun _ hp => hp.1)
    refine (continuousOn_pairProd φ.open_source φ.open_source hd).comp
      (f := fun A => (A, SymmetricProductSpace.mk fun _ : Fin 1 => b)) (by fun_prop)
      fun A hA => ⟨hA, fun p hp => ?_⟩
    obtain ⟨i, rfl⟩ := mem_points_mk.1 hp
    exact hb
  have h1 := h.eventually_hasWinding hW hr hsub hUo
    (continuousOn_selfIncidence hV.continuous ⟨φ, hφ⟩) (fun z hz => (hball hz).2)
    (fun z hz => (hne z hz).1) hS
  have h2 := hZs.eventually_all.2 fun b hb => h.eventually_hasWinding hW hr hsub hUo
    (hres b (hφs (Or.inl hb))) (fun z hz => (hball hz).2)
    (fun z hz => (hne z hz).2 b hb.1 hb.2) (hP b hb.1 hb.2)
  filter_upwards [h1, h2]
    with i ⟨hin', hne', hw1⟩ hb T cT fT hT Y _ _ x' y' ρs' Pm' Pp' E' u' v' n' hcur
    hn' hw'
  obtain ⟨C', hL'⟩ := exists_localCounts_of_isCurve (H := ⟨H.1, T, cT, fT⟩) hN hJ
    ⟨hV.toIsAngularField, hT⟩ hcur hw' hn'
  obtain ⟨P', hP', hS'⟩ := hL'.winding (stripMap c) r ⟨φ, hφ⟩ hr hsub hin'
    (fun b hb hb' => hφs (Or.inl ⟨hb, hb'⟩))
    fun z hz => ⟨hne' z hz, fun b hb1 hb2 => (hb b ⟨hb1, hb2⟩).2.1 z hz⟩
  have e := hw1.unique hS'
  have e2 : (∑ᶠ b ∈ Zs, fieldDegree V b * P b) = ∑ᶠ b ∈ Zs, fieldDegree V b * P' b :=
    finsum_mem_congr rfl fun b hb' =>
      congrArg (fieldDegree V b * ·) ((hb b hb').2.2.unique (hP' b hb'.1 hb'.2))
  simp only [Zs, mem_ofPred_eq] at e e2
  rw [e2] at e
  have e' := add_right_cancel e
  simp only [mul_zero, add_zero, ← Nat.cast_sum, Nat.cast_inj] at e'
  rw [hL'.ramification_eq fun c' hc' => hc'.1]
  refine Eq.trans (Finset.sum_congr (Finset.filter_congr fun c' hc' => ?_) fun _ _ => rfl)
    (e'.symm.trans ?_)
  · exact ⟨fun h => h.2, fun h => ⟨hL'.inside c' hc', h⟩⟩
  · have h0 : ∀ c' ∈ C, c' ≠ c → (if stripMap c' ∈ ball (stripMap c) r then
        H.genus - {p | p ∉ Pm ∪ Pp ∧ v p = c'}.ncard + 2 * δ c' else 0) = 0 :=
      fun c' hc' hne2 => if_neg fun h' => lt_irrefl r ((hsep c' hc' hne2).trans h')
    by_cases hcC : c ∈ C
    · rw [Finset.sum_filter, Finset.sum_eq_single c h0 fun h' => absurd hcC h',
        if_pos (mem_ball_self hr), if_pos hcC]
    · rw [Finset.sum_filter, Finset.sum_eq_zero fun c' hc' => h0 c' hc' fun e => hcC (e ▸ hc'),
        hL.fibre c hc hcC, if_neg hcC]
      simp

end BorderedFloer.Isotopy.IsLimitMap
