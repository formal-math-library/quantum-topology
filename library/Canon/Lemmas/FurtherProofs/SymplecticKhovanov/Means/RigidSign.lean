/-
The sign of a rigid disc as the sign of a condition that grows when the disc is translated.
-/
import Canon.Lemmas.FloerApplications.Signs.DiskSignChart
import Canon.Lemmas.FurtherProofs.SeidelSmith.Signs.Velocity
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Means.RunningEnds

/-!
# The sign of a rigid disc

A rigid disc is cut out up to translation by no condition, and the sign of its orbit is that of any
condition that grows when the disc is translated.  So it may be the disc that moves off at an end of
a set of discs.

## Main definition and results

* `SeidelSmith.MeanCondition.none`: no condition.
* `SeidelSmith.hasFreeSign_diskSign`: the sign of a rigid disc.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric MeasureTheory HeegaardFloer FloerAnalysis SingularInstanton
open FloerAnalysis.Orientation (IsTamedPath FramedTori)
open FloerAnalysis.TR (StripSections IsDiscChart IsSectionOf linearisation)
open FloerAnalysis.GLUB (stripCurve IsSplicedAt)

noncomputable section

namespace SeidelSmith

variable {d k : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

/-- No condition. -/
def MeanCondition.none (d : ℕ) (X : Type*) [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] :
    MeanCondition d X 0 where
  card := 0
  support := ∅
  weight := 0
  source := univ
  toFun := 0
  coeff := 0
  isCompact_support := isCompact_empty
  support_subset := empty_subset _
  weight_univ_lt_top := by simp
  weight_compl_support := by simp
  isOpen_source := isOpen_univ
  contMDiffOn_toFun := contMDiffOn_const
  surjective_mfderiv _ _ _ := ⟨0, Subsingleton.elim (α := Fin 0 → ℝ) _ _⟩
  continuous_coeff := continuous_const

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {x y : ↥(Tα ∩ Tβ)}
  {φ : WhitneyClass Tα Tβ (x : X) y} {v : C(closedBall (0 : ℂ) 1, X)}

/-- **The mean along the translates** of a disc moves by its derivative on the velocity in a
frame. -/
theorem MeanCondition.hasDerivAt_stripVelocity [T2Space X] (hT : IsStraightPair (d := d) Tα Tβ)
    (hJ : IsTamedPath Tα Tβ J) (hv : v ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) y φ)
    {r : StripRep d X} (hr : r.IsOver φ)
    (hmap : ∀ q ∈ HeegaardFloer.strip, r.map q = stripForm v q) (hl : r.IsLinearization J)
    {h : MeanCondition d X k} (hh : h.IsDefinedAt (stripForm v)) :
    HasDerivAt (fun t => h.value (stripForm (translate t v)))
      (h.slope (stripForm v) fun q => r.frame q (stripVelocity r q)) 0 := by
  have : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  obtain ⟨Φ, Ψ, V, W, ρ, R, hc, ξ, hξ⟩ := hT.exists_sectionChart hJ 3 x.2 y.2 hv.2.1 hv.2.2.2
  have hin := fun q hq => hξ.eq_inverse hc (q := q) hq
  have hsm := TR.contMDiffOn_stripForm_of_smooth
    (hT.smooth_disc hJ x.2 y.2 hv.2.1 hv.2.2.2).1
  have hvel := isTranslationVelocity_stripVelocity hr hv.1 hv.2.2.2 (fun q hq => by
    rw [hmap q hq, Transverse.diskExtension_stripPoint]) hl
  refine ((h.hasDerivAt_value_translate hc (StripDisc.contMDiffOn_stripForm hv.2.2.2.1)
    (fun q hq => (hin q (h.support_subset_strip hq)).1) hh).congr_deriv
      (h.slope_congr (fun _ _ => rfl) fun q hq => ?_)).congr_of_eventuallyEq
        (.of_forall fun t => h.value_congr fun q hq => ?_)
  · have hqs := h.support_subset_strip hq
    have h1 := FarFloer.Signs.frame_chartVelocity (K := fun _ => J) hc hξ.2 hin hsm
      (h.support_subset hq)
    rw [(hin q hqs).2, ← Continuation.frame_memberRep (K := fun _ => J), h1,
      hvel.1 q (h.support_subset hq)]
    have hev : (Continuation.memberRep Φ (fun _ => J) (CR.rep ξ)).map =ᶠ[𝓝 q] r.map :=
      mem_of_superset ((isOpen_Ioo.prod isOpen_univ).mem_nhds (h.support_subset hq))
        fun q' hq' => by
        have hq's : q' ∈ HeegaardFloer.strip := ⟨Ioo_subset_Icc_self hq'.1, mem_univ _⟩
        exact (hξ.2 q' hq's).symm.trans (hmap q' hq's).symm
    rw [hev.eq_of_nhds]
    exact DFunLike.congr_fun (hev.fun_comp (extChartAt 𝓘(ℝ, Fin d → ℂ) (r.map q))).fderiv_eq (0, 1)
  · exact NICE.stripForm_translate t v (h.support_subset_strip hq)

variable {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)} {o : CoherentOrientation 𝒥 Tα Tβ}

/-- **A condition on a rigid disc that grows** under translations has the sign of the orbit. -/
theorem HasFieldSign.hasDiskSign {O : Set C(closedBall (0 : ℂ) 1, X)}
    (hO : O ∈ unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) y φ) (hvO : v ∈ O)
    (hv : v ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) y φ)
    {Λ : (ℝ × ℝ → Fin d → ℂ) → Fin 1 → ℝ} {ε : ℤ} (h : HasFieldSign o J φ v Λ ε)
    (hpos : ∀ r : StripRep d X, r.IsOver φ → (∀ q ∈ HeegaardFloer.strip, r.map q = stripForm v q) →
      r.IsLinearization J → 0 < Λ (fun q => r.frame q (stripVelocity r q)) 0) :
    o.HasDiskSign J φ O ε := by
  obtain ⟨hm, r, Q, A, hr, hmap, hlin, hb, hA, rfl⟩ := h
  have hv' := stripVelocity_mem_stripSections hr.1
  have hmap' : ∀ q ∈ HeegaardFloer.strip, r.map q = diskExtension v (stripPoint q) := fun q hq => by
    rw [hmap q hq, Transverse.diskExtension_stripPoint]
  have hvel := isTranslationVelocity_stripVelocity hr.1 hv.1 hv.2.2.2 hmap' hlin
  have h1 := hpos r hr.1 hmap hlin
  rw [hA _ hv' hvel.2] at h1
  have h2 : A.mulVec (Q (stripVelocity r)) 0 = A 0 0 * Q (stripVelocity r) 0 := by
    simp [Matrix.mulVec, dotProduct]
  rw [h2] at h1
  have ha : A 0 0 ≠ 0 := left_ne_zero_of_mul h1.ne'
  obtain ⟨hb1, hb2, hb3, hb4, hb5⟩ := (Border.isFraming_mk_iff _ _ _).1 hb
  have hb' : Border.IsFraming (⟨0, 1, Fin.elim0, fun ξ => A 0 0 • Q ξ, 0⟩ : StripBorder d)
      (r.operator J) (stripSections d) (stripTargets d) (stripForms d) := by
    refine (Border.isFraming_mk_iff _ _ _).2 ⟨hb1, fun i => ?_, fun ξ hξ η hη => ?_,
      fun c ξ hξ => ?_, fun f hf w => ?_⟩
    · obtain ⟨q, ℓ, hq, hℓ⟩ := hb2 i
      exact ⟨q, A 0 0 • ℓ, hq, funext fun ξ => congrArg (A 0 0 * ·) (congrFun hℓ ξ)⟩
    · rw [hb3 ξ hξ η hη, smul_add]
    · rw [hb4 c ξ hξ, smul_comm]
    · refine (existsUnique_congr fun z => and_congr_right fun _ => ?_).1
        (hb5 f hf ((A 0 0)⁻¹ • w))
      simp only [Border.extend, Prod.ext_iff, Matrix.zero_mulVec, add_zero, eq_inv_smul_iff₀ ha]
  have hs : SignType.sign (Q (stripVelocity r) 0) = SignType.sign (A 0 0) := by
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos h1 with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · rw [sign_pos h3, sign_pos h4]
    · rw [sign_neg h3, sign_neg h4]
  have key := FarFloer.Signs.sign_mul_sign_det o hm hr.1 hb hb' (k := fun _ => stripVelocity r)
    (fun _ => hv') fun _ => hvel.2
  refine ⟨hm, hO, v, hvO, r, _, hr, hmap', hlin, rfl, rfl, hb', ⟨_, hv', hvel, fun i => ?_⟩, ?_⟩
  · change 0 < A 0 0 * Q (stripVelocity r) i
    rwa [Subsingleton.elim i 0]
  · have h3 : FarFloer.Signs.valueMatrix (fun ξ => A 0 0 • Q ξ) (fun _ => stripVelocity r) 0 0 =
      A 0 0 * Q (stripVelocity r) 0 := rfl
    have h4 : FarFloer.Signs.valueMatrix Q (fun _ => stripVelocity r) 0 0 =
      Q (stripVelocity r) 0 := rfl
    rw [Matrix.det_fin_one, Matrix.det_fin_one, h3, h4, sign_pos h1, SignType.coe_one, mul_one,
      hs] at key
    rw [Matrix.det_fin_one]
    exact key

variable [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {F : FramedTori (d := d) Tα Tβ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {E : Type*} [MetricSpace E] {e : X → E}

/-- **The sign of a rigid disc** that is not constant is its sign with no conditions. -/
theorem hasFreeSign_diskSign (he : Topology.IsEmbedding e) (hp : 2 < p) (hp' : p ≠ ⊤)
    (hα : IsClosed Tα) (hβ : IsClosed Tβ) (hT : IsStraightPair (d := d) Tα Tβ)
    (hJ : IsTamedPath Tα Tβ J) (hF : F.ExtendsLocally) (h𝒥 : ∀ K, IsTamedPath Tα Tβ K → K ∈ 𝒥)
    {O : Set C(closedBall (0 : ℂ) 1, X)}
    (hO : O ∈ unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) y φ) (hvO : v ∈ O)
    (hv : v ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) y φ)
    (hreg : IsRegularOfIndex p Tα Tβ J (x : X) y v 1) (hne : ∃ z z', v z ≠ v z')
    {h : MeanCondition d X 0} (hh : h.IsDefinedAt (stripForm v)) :
    (o.diskSign J φ O = 1 ∨ o.diskSign J φ O = -1) ∧
      HasFreeSign o J φ v h (o.diskSign J φ O) := by
  have : T2Space X := he.t2Space
  have hS := hT.isOrbitSetting hJ hα hβ hF hp hp' x.2 y.2 φ
  obtain ⟨g, -, -, hg, -, c, hc0, hgc⟩ := MeanCondition.exists_isClock he
    (.of_isHolomorphicDisk hJ.1 hv.2.1 hv.2.2.2) (IsOpenStripSolution.exists_ne_of_nonconstant (by
      by_contra! h0
      obtain ⟨z, z', hz⟩ := hne
      exact hz ((h0 z).trans (h0 z').symm))) isCompact_empty one_pos fun hd => by omega
  obtain ⟨Φ, Ψ, V, W, ρ, R, hD, ξ, η, hξ, hη, hve⟩ := MeanCondition.exists_velocity hp hp' hT hJ
    ((mem_moduliSpace_iff hJ.1 x.2 y.2).1 hv).1
  have hgη := (hasDerivAt_pi.1 (hve hg) 0).unique hgc
  obtain ⟨A, hA, hev⟩ := h.exists_continuousAt_slopes g hp hp' hD hξ hh hg
  obtain ⟨hsurj, hfin, hker⟩ := hreg Φ Ψ V W ρ R hD ξ hξ
  have hAη : A ξ η 0 = c := by
    rw [hev.self_of_nhds v hξ η]
    exact (Fin.append_right _ _ 0).trans hgη
  have hη0 : η ≠ 0 := fun h0 => hc0.ne' (by rw [← hAη, h0, map_zero, Pi.zero_apply])
  have : Module.Free ℝ (linearisation Φ J ξ).ker := Module.Free.of_divisionRing ℝ _
  have hb := FarFloer.Signs.bijective_prod_of_ne_zero (linearisation Φ J ξ).toLinearMap
    ((LinearMap.proj 0).comp (A ξ).toLinearMap) hsurj hη (fun ζ hζ =>
      ((finrank_eq_one_iff_of_nonzero' ⟨η, hη⟩ fun h0 => hη0 (congrArg Subtype.val h0)).1 hker
        ⟨ζ, hζ⟩).imp fun _ h => congrArg Subtype.val h) (hAη.trans_ne hc0.ne')
  have hb' : Function.Bijective fun ζ : StripSections d p => (linearisation Φ J ξ ζ, A ξ ζ) := by
    convert (Function.bijective_id.prodMap (Equiv.funUnique (Fin 1) ℝ).symm.bijective).comp hb
      using 2 with ζ
    exact congrArg (Prod.mk _) ((Equiv.funUnique (Fin 1) ℝ).symm_apply_apply (A ξ ζ)).symm
  obtain ⟨ε, hε, hsign⟩ := exists_eventually_hasFieldSign (o := o) h𝒥 hJ hS hD hv hξ hA (by
    rwa [hT.fderiv_equation hJ hp hp' hD hξ])
  have hs := hsign.self_of_nhds v hv hξ (fun w => Fin.append (h.slope (stripForm v) w)
    (g.slope (stripForm v) w)) fun ζ => (hev.self_of_nhds v hξ ζ).symm
  have hdisk := FloerAnalysis.Orientation.diskSign_eq o (HasFieldSign.hasDiskSign hO hvO hv hs
    fun r hr hmap hl => by
      have h1 := (hasDerivAt_pi.1 (MeanCondition.hasDerivAt_stripVelocity hT hJ hv hr hmap hl hg)
        0).unique hgc
      exact hc0.trans_eq ((Fin.append_right _ _ 0).trans h1).symm)
  rw [hdisk]
  exact ⟨hε, hh, (hasDerivAt_const (0 : ℝ) (0 : Fin 0 → ℝ)).congr_of_eventuallyEq
    (.of_forall fun _ => Subsingleton.elim _ _), g, hg, ⟨c, hc0, hgc⟩, hs⟩

section Ends

variable {a a' a'' : ↥(Tα ∩ Tβ)} {χ : WhitneyClass Tα Tβ (a : X) a''}
  {u : C(closedBall (0 : ℂ) 1, X)} (he : Topology.IsEmbedding e) (hp : 2 < p) (hp' : p ≠ ⊤)
  (hα : IsClosed Tα) (hβ : IsClosed Tβ) (hT : IsStraightPair (d := d) Tα Tβ)
  (hJ : IsTamedPath Tα Tβ J) (hF : F.ExtendsLocally) (h𝒥 : ∀ K, IsTamedPath Tα Tβ K → K ∈ 𝒥)
  {G : C(closedBall (0 : ℂ) 1, X) → Fin k → ℝ} {S : Set C(closedBall (0 : ℂ) 1, X)}
  (hG : IsCutOut J χ G S) (hreg : ∀ w ∈ S, IsRegularOfIndex p Tα Tβ J (a : X) a'' w (k + 1))
  (hu : IsDiscBetween Tα Tβ J a a' u) (hv : IsDiscBetween Tα Tβ J a' a'' v)
  (hχ : χ = juxtapose (Quot.mk _ ⟨u, hu.isWhitneyDisk⟩) (Quot.mk _ ⟨v, hv.isWhitneyDisk⟩))
  (hneu : ∃ z z', u z ≠ u z') (hnev : ∃ z z', v z ≠ v z')
include he hp hp' hα hβ hT hJ hF h𝒥 hG hreg hu hv hχ hneu hnev

/-- **The end where a rigid disc moves off to late times**, after a disc cut out by all
conditions. -/
theorem exists_isSignedEnd_laterDiscs_of_rigid (hru : IsRegularOfIndex p Tα Tβ J (a : X) a' u k)
    (hrv : IsRegularOfIndex p Tα Tβ J (a' : X) a'' v 1) {O : Set C(closedBall (0 : ℂ) 1, X)}
    (hO : O ∈ unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a' : X) a''
      (Quot.mk _ ⟨v, hv.isWhitneyDisk⟩)) (hvO : v ∈ O)
    {h : MeanCondition d X k} (hh : h.IsDefinedAt (stripForm u)) {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (hs : HasFieldSign o J (Quot.mk _ ⟨u, hu.isWhitneyDisk⟩) u (h.slope (stripForm u)) ε)
    (hnear : ∃ ε > 0, ∃ T : ℝ, ∀ b > T, ∀ w ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) a'' χ,
      IsSplicedAt (stripCurve e u) (stripCurve e v) ε 0 b (stripCurve e w) →
        G w = h.value (stripForm w) ∧ (w ∈ S ↔ G w = h.value (stripForm u))) :
    ∃ L, IsSignedEnd (positiveCoordinates o J χ G S) (laterDiscs e S u v) L
      (-(ε * o.diskSign J (Quot.mk _ ⟨v, hv.isWhitneyDisk⟩) O)) := by
  obtain ⟨hε', hs'⟩ := hasFreeSign_diskSign (o := o) (h := .none d X) he hp hp' hα hβ hT hJ hF h𝒥 hO
    hvO ((mem_moduliSpace_iff hJ.1 a'.2 a''.2).2 ⟨hv, rfl⟩) hrv hnev fun _ h => h.elim
  have happ (x : Fin k → ℝ) (y : Fin 0 → ℝ) : Fin.append x y = x := funext (Fin.append_left x y)
  exact exists_isSignedEnd_laterDiscs he hp hp' hα hβ hT hJ hF h𝒥 hG hreg hu hv hχ hneu hnev hε hε'
    hru hrv hh hs hs' (by simpa only [happ] using hnear)

/-- **The end where a rigid disc moves off to early times**, before a disc cut out by all
conditions. -/
theorem exists_isSignedEnd_earlierDiscs_of_rigid (hru : IsRegularOfIndex p Tα Tβ J (a : X) a' u 1)
    (hrv : IsRegularOfIndex p Tα Tβ J (a' : X) a'' v k) {O : Set C(closedBall (0 : ℂ) 1, X)}
    (hO : O ∈ unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) a'
      (Quot.mk _ ⟨u, hu.isWhitneyDisk⟩)) (huO : u ∈ O)
    {h : MeanCondition d X k} (hh : h.IsDefinedAt (stripForm v)) {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (hs : HasFieldSign o J (Quot.mk _ ⟨v, hv.isWhitneyDisk⟩) v (h.slope (stripForm v)) ε)
    (hnear : ∃ ε > 0, ∃ T : ℝ, ∀ b > T, ∀ w ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) a'' χ,
      IsSplicedAt (stripCurve e u) (stripCurve e v) ε (-b) 0 (stripCurve e w) →
        G w = h.value (stripForm w) ∧ (w ∈ S ↔ G w = h.value (stripForm v))) :
    ∃ L, IsSignedEnd (positiveCoordinates o J χ G S) (earlierDiscs e S u v) L
      ((-1) ^ k * (o.diskSign J (Quot.mk _ ⟨u, hu.isWhitneyDisk⟩) O * ε)) := by
  obtain ⟨hε', hs'⟩ := hasFreeSign_diskSign (o := o) (h := .none d X) he hp hp' hα hβ hT hJ hF h𝒥 hO
    huO ((mem_moduliSpace_iff hJ.1 a.2 a'.2).2 ⟨hu, rfl⟩) hru hneu fun _ h => h.elim
  have happ (x : Fin k → ℝ) (y : Fin 0 → ℝ) : Fin.append x y = x := funext (Fin.append_left x y)
  have key := exists_isSignedEnd_earlierDiscs he hp hp' hα hβ hT hJ hF h𝒥 hG hreg hu hv hχ hneu hnev
    hε' hε hru hrv hs' hh hs (by simpa only [happ] using hnear)
  rwa [zero_add, mul_one] at key

end Ends

end SeidelSmith
