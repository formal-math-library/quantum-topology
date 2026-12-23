/-
The discs off the basepoint keep their signs on the split path of a short neck.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.PlainNeck.PlainModel
import Canon.Lemmas.FurtherTheory.FloerNaturality.PlainNeck.PlainPath
import Canon.Lemmas.FloerAnalysis.Stab.ModelEquivalence
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.Proofs.NeckSystems

/-!
# Signs on the split path of a short neck

The discs of index one off the basepoint of the split path of a neck in the region of the basepoint
are the old ones with the crossing of the two new circles added.  For short necks the systems of
orientations of the product framings give them the old signs.

## Main results

* `FurtherProofs.ContactClass.exists_gluedPlainModel`: short necks satisfy the estimates.
* `FurtherProofs.ContactClass.exists_levelOrbits_diskSign`: the discs, their signs and their
  domains.
-/

open Set Metric Topology Filter SymmetricProductSpace HeegaardFloer FloerAnalysis
open FloerAnalysis.Stab FloerAnalysis.FlavourLevels FurtherTheory.FloerNaturality
open HeegaardFloer.NeckSigns
open Supplements.ContactIndependence (OrientsImages)
open FarFloer.Signs (diskSign_eq_one_or_of_isRegularDisc isTamedPath_of_isPath)
open scoped Manifold ContDiff NNReal ENNReal

noncomputable section

namespace FurtherProofs.ContactClass

variable {D : PointedDiagram} {A : AnalyticData D} {J : MinusContinuation.DiagramPath D}

/-- The orbits off the basepoint are those that the hat differential counts. -/
theorem levelOrbits_zero_eq (hk : D.k = 1) (m : Fin D.k) (x y : D.Generator) :
    levelOrbits D m J x y 0 =
      {O | ∃ φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1,
        IsCounted (range ∘ D.lower) (range ∘ D.upper) D.w φ ∧
          O ∈ unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
            (torus (range ∘ D.upper)) x.1 y.1 φ} := by
  have : Subsingleton (Fin D.k) := by rw [hk]; infer_instance
  ext O
  refine exists_congr fun φ => ?_
  rw [← and_assoc]
  refine and_congr_left fun _ => ⟨fun ⟨h1, h0⟩ => ⟨h1,
    fun μ hμ => (TR.existsUnique_isMaslovIndex φ).unique hμ h1, fun i n => ⟨fun h =>
      (Degeneration.existsUnique_mult φ (D.w_notMem i)).unique h (Subsingleton.elim m i ▸ h0), ?_⟩⟩,
    fun h => ⟨h.1, (h.2.2 m 0).2 rfl⟩⟩
  rintro rfl
  exact Subsingleton.elim m i ▸ h0

variable (S : StabSetup D A J) {χ : AngleTorus → ℝ} (hχ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ χ)
  (hχI : ∀ e, χ e ∈ Icc (0 : ℝ) 1)
  (hχ0 : ∀ e ∈ (torusCoordinates.coord 0).symm '' ball 0 (7 / 2), χ e = 0)
  (hχ1 : ∀ e ∈ crossNbhd (3 / 2), χ e = 1)

include hχ hχI hχ0 hχ1 in
/-- **The split path makes a diagram and its model a split pair.** -/
theorem isSplitPair_plainPath {c : BoundaryCoordinates D.Surface 1}
    {hc : (c.coord 0).target = ball 0 4}
    {hdis : Disjoint (c.coord 0).source
      (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∪ range D.w)}
    (hsub : (c.coord 0).source ⊆ (S.coord.coord 0).source) :
    IsSplitPair (oldPiece c) (torusBand c) (range (newMap c ∘ torusLower))
      (range (newMap c ∘ torusUpper)) (newMap c (AngleTorus.mk 1 1)) (range ∘ D.lower)
      (range ∘ D.upper) D.w J (range ∘ (modelDiagram D c hc hdis).lower)
      (range ∘ (modelDiagram D c hc hdis).upper) (modelDiagram D c hc hdis).w
      (neckBasePath c χ J) := by
  have := D.isOfType.compactSpace
  obtain ⟨hχ', hχ0'⟩ := contMDiff_torusFunction hc hχ hχ0
  obtain ⟨J₀, ⟨-, -, hVo, hVd, hVB, -, hg⟩, -⟩ := A.exists_isNearlySymmetric
  have hone := mk_one_mem_crossNbhd (η := 3 / 2) (by norm_num)
  refine isSplitPair_model (V := A.nearDiagonal) ⟨S.index, ?_⟩ (isCompact_oldCore c hc)
    (oldCore_subset_source c) (isCompact_torusCore c hc) (torusCore_subset_band c hc) hVd hVo
    (fun x ⟨a, ha, hac⟩ => ?_) (fun m x hm => ?_) hg S.good.1 hχ' (fun e => ?_) hχ0' ?_
  · have := S.source_subset (hsub (c.point_mem 0))
    rwa [offCurves_eq] at this
  · obtain ⟨v, hv, hve⟩ := not_not.1 hac
    exact S.mem_nearDiagonal x ⟨a, ha, hsub (hve ▸ (c.coord 0).map_target
      (hc ▸ ball_subset_ball (by norm_num) hv))⟩
  · obtain ⟨q, rfl⟩ := mk_surjective x
    obtain ⟨k, hk⟩ := mem_points_mk.1 hm
    exact hVB ⟨q, ⟨k, by rw [hk]; exact A.w_mem m⟩, rfl⟩
  · rw [torusFunction]
    split_ifs
    exacts [hχI _, ⟨le_rfl, zero_le_one⟩]
  · have hs := (mem_newMap_source_crossNbhd hc (mk_one_mem_crossNbhd one_pos)).1
    rw [torusFunction, if_pos ((newMap c).map_source hs), (newMap c).left_inv hs]
    exact hχ1 _ hone

include hχ hχI hχ0 hχ1 in
/-- **The split path of a short neck** is the path of a model whose map glues the outer tuples. -/
theorem exists_gluedPlainModel :
    ∃ (B : ℝ) (K : ℝ≥0), ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ (c : BoundaryCoordinates D.Surface 1)
      (hc : (c.coord 0).target = ball 0 4)
      (hdis : Disjoint (c.coord 0).source
        (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∪ range D.w)),
      IsShrunkCoordinate c S.coord (t ^ 20) → c.point 0 = S.coord.point 0 →
      ∃ (β : ℂ → ℝ) (A' : AnalyticData (modelDiagram D c hc hdis))
        (Θ : OpenPartialHomeomorph (SymmetricProductSpace (D.Surface ⊕ AngleTorus) (D.d + 1))
          (SymmetricProductSpace (ModelSurface c) (D.d + 1))),
        IsNeckModel S B K χ ∅ t c hc hdis β A' (plainPath c hc hdis χ J) Θ ∧
          IsGluedNeckMap S t c Θ := by
  obtain ⟨B, K, hev⟩ := exists_isNeckModel_plainPath S hχ hχI hχ0 hχ1 0
  have hJ1 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x, Scaling.scaleToI 1 (Scaling.modelMap (J s x)) = J s x :=
    fun s hs x => scaleToI_one_of_isPath S.good.1 hs x
  refine ⟨B, K, ?_⟩
  by_cases hB : 0 ≤ B
  swap
  · filter_upwards [hev] with t h c hc hdis hs hp
    obtain ⟨_, _, _, hM, -⟩ := h c hc hdis hs hp
    exact absurd hM.cutoff.nonneg hB
  have hd := D.d_pos
  filter_upwards [hev, eventually_exists_isGluedNeckMap S hB isOpen_empty (m := D.d - 1)
    (fun _ h => h.elim) (by omega)] with t h₁ h₂ c hc hdis hs hp
  obtain ⟨β, A', Θ, hM, -⟩ := h₁ c hc hdis hs hp
  have ht := hM.pos
  have ht2 := hM.lt_half
  have h15 : t ^ 15 ≤ 1 / 4 := by
    calc t ^ 15 ≤ t ^ 2 := pow_le_pow_of_le_one ht.le (ht2.le.trans (by norm_num)) (by norm_num)
      _ ≤ 1 / 4 := by nlinarith
  have h5 : t ^ 5 ≤ 1 := pow_le_one₀ ht.le (ht2.le.trans (by norm_num))
  have h20 : t ^ 20 = t ^ 5 * t ^ 15 := by rw [← pow_add]
  obtain ⟨Θ', hΘ, hG⟩ := h₂ c hc hdis β (plainPath c hc hdis χ J) hs hM.cutoff
    (isThetaPath_neckBasePath hs (fun e he => hχ1 e (crossNbhd_mono (by norm_num) he))
      (by nlinarith [pow_pos ht 5]) (by nlinarith [pow_pos ht 5]) hJ1 fun s hs' x hx =>
        S.good.1.2.1 s hs' x (S.mem_nearDiagonal x hx))
  exact ⟨β, A', Θ', { hM with toIsNeckMap := hΘ }, hG⟩

variable {S}

/-- The discs off the basepoint avoid a disc in its region. -/
theorem mem_outerTuples_of_isCounted {t : ℝ} (ht : 2 * t ^ 5 < 4)
    {x y : D.Generator}
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1}
    (hφ : IsCounted (range ∘ D.lower) (range ∘ D.upper) D.w φ)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      x.1 y.1 φ) (z : closedBall (0 : ℂ) 1) :
    u z ∈ outerTuples (d := D.d) S.coord (t ^ 5) := by
  obtain ⟨J₀, ⟨-, -, hVo, -⟩, -⟩ := A.exists_isNearlySymmetric
  obtain ⟨-, hu, rfl, hol⟩ := hu
  refine forall_mem_of_multiplicity_zero
    (U := ((S.coord.coord 0).symm '' closedBall 0 (2 * t ^ 5))ᶜ)
    (fun i => (D.isClosed_circles i).1) (fun i => (D.isClosed_circles i).2) (w := D.w)
    (fun p hp => ?_) hu hol (fun i => (hφ.2.2 i 0).2 rfl) z
  obtain ⟨v, hv, rfl⟩ := not_not.1 hp
  have hs := (S.coord.coord 0).map_target (S.target ▸ closedBall_subset_ball ht hv)
  refine ⟨⟨S.index, ?_⟩, A.nearDiagonal, hVo, fun s hs' => S.mem_nearDiagonal s ⟨_, hs', hs⟩,
    fun s hs x hx v => S.good.1.2.1 s hs x hx v⟩
  have := S.source_subset hs
  rwa [offCurves_eq] at this

include hχ hχI hχ0 hχ1 in
/-- **The discs off the basepoint keep their signs** on the split path of a short neck. -/
theorem exists_levelOrbits_diskSign (hk : D.k = 1) (m : Fin D.k) {B : ℝ} {K : ℝ≥0} {t : ℝ}
    {c : BoundaryCoordinates D.Surface 1} {hc : (c.coord 0).target = ball 0 4}
    {hdis : Disjoint (c.coord 0).source
      (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∪ range D.w)}
    {β : ℂ → ℝ} {A' : AnalyticData (modelDiagram D c hc hdis)}
    {Θ : OpenPartialHomeomorph (SymmetricProductSpace (D.Surface ⊕ AngleTorus) (D.d + 1))
      (SymmetricProductSpace (ModelSurface c) (D.d + 1))}
    (hM : IsNeckModel S B K χ ∅ t c hc hdis β A' (plainPath c hc hdis χ J) Θ)
    (hG : IsGluedNeckMap S t c Θ) :
    ∃ (o : TamedOrientations D) (o' : TamedOrientations (modelDiagram D c hc hdis)),
      OrientsImages (addCrossing hc hdis) (complexStructurePath _) (complexStructurePath _) o o' ∧
        ∀ x y : D.Generator,
        ∃ e : levelOrbits D m J x y 0 ≃ levelOrbits (modelDiagram D c hc hdis) m
            (plainPath c hc hdis χ J) (modelGenerator hc hdis x) (modelGenerator hc hdis y) 0,
          ∀ (O : levelOrbits D m J x y 0)
            (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1)
            (ψ : WhitneyClass (torus (range ∘ (modelDiagram D c hc hdis).lower))
              (torus (range ∘ (modelDiagram D c hc hdis).upper))
              (modelGenerator hc hdis x).1 (modelGenerator hc hdis y).1),
            O.1 ∈ unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
              (torus (range ∘ D.upper)) x.1 y.1 φ →
            (e O).1 ∈ unparametrizedModuli 𝓘(ℝ, Fin (modelDiagram D c hc hdis).d → ℂ)
              (plainPath c hc hdis χ J) (torus (range ∘ (modelDiagram D c hc hdis).lower))
              (torus (range ∘ (modelDiagram D c hc hdis).upper))
              (modelGenerator hc hdis x).1 (modelGenerator hc hdis y).1 ψ →
            o'.diskSign (x := modelGenerator hc hdis x) (y := modelGenerator hc hdis y)
                (plainPath c hc hdis χ J) ψ (e O).1 = o.diskSign (x := x) (y := y) J φ O.1 ∧
              ∀ (f : D.Surface → ℤ) (g : ModelSurface c → ℤ),
                FloerAnalysis.IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f →
                FloerAnalysis.IsDomain (range ∘ (modelDiagram D c hc hdis).lower)
                  (range ∘ (modelDiagram D c hc hdis).upper) ψ g →
                ∀ p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), p ∈ (oldMap c).source →
                  g (oldMap c p) = f p := by
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  obtain ⟨o, o', hcar, hsign⟩ := exists_systems_neck hM hG
  have hsub : (c.coord 0).source ⊆ (S.coord.coord 0).source := fun x hx =>
    ((hM.shrunk.mem_source x).1 hx).1
  have h := isSplitPair_plainPath S hχ hχI hχ0 hχ1 (hc := hc) (hdis := hdis) hsub
  have hS := h.isSplitAlong
  have hnew : newMap c (AngleTorus.mk 1 1) ∈ range (newMap c ∘ torusLower) ∧
      newMap c (AngleTorus.mk 1 1) ∈ range (newMap c ∘ torusUpper) := ⟨⟨1, rfl⟩, ⟨1, rfl⟩⟩
  obtain ⟨hls, hus, -⟩ := mem_oldPiece_source_of_circles (hc := hc) (hdis := hdis)
  have ht : 2 * t ^ 5 < 4 := by
    have := pow_le_one₀ (n := 5) hM.pos.le (by linarith [hM.lt_half])
    linarith
  refine ⟨o, o', hcar, fun x y => ?_⟩
  have hbij := hS.bijOn_image_glueDisk hnew (x := x.1) (y := y.1) (fun u hu hu' hs μ =>
    hasClassMaslovIndex_glueDisk_iff h.contMDiffOn h.contMDiffOn_symm h.isOpen h.disjoint
      D.isCurveFamily_lower D.isCurveFamily_upper D.crosses
      (modelDiagram D c hc hdis).isCurveFamily_lower (modelDiagram D c hc hdis).isCurveFamily_upper
      (modelDiagram D c hc hdis).crosses (finRotate (D.d + 1)) h.lower_new hnew.1
      hnew.2 (range_modelCircles D.lower torusLower) (range_modelCircles D.upper torusUpper)
      hls hus hs hu hu' μ) x.2.1 y.2.1
  refine ⟨(Equiv.setCongr (levelOrbits_zero_eq hk m x y)).trans (hbij.equiv.trans
    (Equiv.setCongr (levelOrbits_zero_eq (D := modelDiagram D c hc hdis) hk m
      (modelGenerator hc hdis x) (modelGenerator hc hdis y))).symm), fun Q φ ψ hφO hψO => ?_⟩
  obtain ⟨O₁, hO₁⟩ := Q
  replace hφO : O₁ ∈ unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
    (torus (range ∘ D.upper)) x.1 y.1 φ := hφO
  change glueDisk (oldPiece c) (newMap c (AngleTorus.mk 1 1)) '' O₁ ∈ _ at hψO
  show o'.diskSign (x := modelGenerator hc hdis x) (y := modelGenerator hc hdis y)
    (plainPath c hc hdis χ J) ψ (glueDisk (oldPiece c) (newMap c (AngleTorus.mk 1 1)) '' O₁) = _ ∧ _
  obtain ⟨φ₀, hφc, hφ₀⟩ := (levelOrbits_zero_eq hk m x y).le hO₁
  obtain rfl := Stab.eq_of_mem_unparametrizedModuli hφO hφ₀
  obtain ⟨u, hu, rfl⟩ := id hφO
  -- the disc is glued by the map of the neck
  have hout := mem_outerTuples_of_isCounted (S := S) ht hφc hu
  have hsrc := hS.forall_mem_source hφc hu
  have hone := mk_one_mem_crossNbhd one_pos
  have hus : ∀ z, sumTuple (u z) (AngleTorus.mk 1 1) ∈ Θ.source := fun z =>
    (hG.eq_glue _ (hout z) _ hone).1
  have himg : neckImage Θ u = glueDisk (oldPiece c) (newMap c (AngleTorus.mk 1 1)) u :=
    ContinuousMap.ext fun z => by
      rw [neckImage_apply hus, (hG.eq_glue _ (hout z) _ hone).2, glueDisk_apply hsrc]
      rfl
  have hw : neckImage Θ u ∈ moduliSpace 𝓘(ℝ, Fin (modelDiagram D c hc hdis).d → ℂ)
      (plainPath c hc hdis χ J) (torus (range ∘ (modelDiagram D c hc hdis).lower))
      (torus (range ∘ (modelDiagram D c hc hdis).upper)) (modelGenerator hc hdis x).1
      (modelGenerator hc hdis y).1 ψ := by
    obtain ⟨-, hW, -, hol⟩ := id hu
    obtain ⟨L, hL, hLc⟩ := hS.exists_split
    have hw : glueDisk (oldPiece c) (newMap c (AngleTorus.mk 1 1)) u ∈ moduliSpace
        𝓘(ℝ, Fin (modelDiagram D c hc hdis).d → ℂ) (plainPath c hc hdis χ J)
        (torus (range ∘ (modelDiagram D c hc hdis).lower))
        (torus (range ∘ (modelDiagram D c hc hdis).upper)) (modelGenerator hc hdis x).1
        (modelGenerator hc hdis y).1 (Quot.mk _ ⟨_, hS.isWhitneyDisk hnew hsrc hW⟩) :=
      ⟨hS.isAlmostComplexPath', _, rfl, isHolomorphicDisk_glueDisk h.contMDiffOn h.contMDiffOn_symm
        hL (h.lower_new hnew.1) (hLc _ rfl) hsrc hol⟩
    rw [himg, Stab.eq_of_mem_unparametrizedModuli hψO ⟨_, hw, IsSplitAlong.image_orbit hsrc⟩]
    exact hw
  have horb : glueDisk (oldPiece c) (newMap c (AngleTorus.mk 1 1)) '' {f | IsTranslate u f} =
      {g | IsTranslate (neckImage Θ u) g} := by
    rw [himg]
    exact IsSplitAlong.image_orbit hsrc
  refine ⟨(congrArg (o'.diskSign (x := modelGenerator hc hdis x) (y := modelGenerator hc hdis y)
    (plainPath c hc hdis χ J) ψ) horb).trans ?_, fun f g hf hg p hp hpo => ?_⟩
  · have hreg : ∀ v ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) x.1 y.1 φ,
        TR.IsRegularDisc 3 J (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 v :=
      fun v hv => S.good.2 x y φ v hv (by
        obtain ⟨z, z', hz⟩ := GLUA.exists_ne_of_isMaslovIndex D.isCurveFamily_lower
          D.isCurveFamily_upper D.crosses x.2 hφc.1 one_ne_zero hv.2.choose hv.2.choose_spec.1
        by_contra! h
        exact hz ((h z).trans (h z').symm))
    have hunit := diskSign_eq_one_or_of_isRegularDisc A hp ENNReal.ofNat_ne_top
      (fun _ hK => isTamedPath_of_isPath hK) o S.good.1 hφc.1 hreg hφO
    have hsg : ∀ ε : ℤ, o.diskSign (x := x) (y := y) J φ {f | IsTranslate u f} = ε →
        (ε = 1 ∨ ε = -1) → o.HasDiskSign (x := x) (y := y) J φ {f | IsTranslate u f} ε := by
      rintro ε hd (rfl | rfl) <;> unfold CoherentOrientation.diskSign at hd <;>
        split_ifs at hd <;> first | assumption | norm_num at hd
    have hgen : ∀ x : D.Generator, sumTuple x.1 (AngleTorus.mk 1 1) ∈ Θ.source := fun x =>
      (hG.eq_glue _ (mem_outerTuples_of_mem_torus hM (fun i s hq => disjoint_left.1 S.disjoint hq
        (Or.inl (Or.inl (mem_iUnion.2 ⟨i, s, rfl⟩)))) x.2.1) _ hone).1
    exact Orientation.diskSign_eq o' (hsign x y φ ψ u _ hu (hreg u hu) hus (hgen x) (hgen y) hw
      (hsg _ rfl hunit))
  · obtain ⟨-, hW, rfl, -⟩ := hu
    obtain ⟨-, hW', rfl, -⟩ := hw
    exact domain_neckImage_eq hM hus hW hf hg hp hpo

end FurtherProofs.ContactClass

end
