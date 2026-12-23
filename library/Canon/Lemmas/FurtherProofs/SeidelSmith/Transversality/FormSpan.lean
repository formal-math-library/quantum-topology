/-
Compatible paths have spanning directions at all non-constant discs.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Transversality.ChartField
import Canon.Lemmas.FurtherProofs.SeidelSmith.Transversality.Spanning

/-!
# Spanning directions for compatible paths

At an injective point of a non-constant disc the commutators of a compatible path with cut off
antisymmetric endomorphisms take every value at the velocity of the disc.  By unique continuation
finitely many of them complete the range of the linearised equation.

## Main results

* `SeidelSmith.IsStraightPair.hasSpanningDirections`: velocities that take every value complete the
  range.
* `SeidelSmith.IsSmoothForm.exists_velocity_eq`: the values of the commutators.
* `SeidelSmith.IsSmoothForm.hasSpanningDirections`: compatible paths have spanning directions.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric MeasureTheory HeegaardFloer HeegaardFloer.PathCoefficients FloerAnalysis
open FloerAnalysis.Orientation (IsTamedPath)
open FloerAnalysis.GLUB (flatPath flatDeriv fibreDeriv)
open FloerAnalysis.TR (chartLead chartZero stripDomain)
open FloerAnalysis.PathSpace (chartDomain)

noncomputable section

namespace SeidelSmith

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [T2Space X] {Tα Tβ : Set X}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {x y : X} {u : C(closedBall (0 : ℂ) 1, X)}
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Velocities that take every value at the injective points of an open set complete the range of
the linearised equation. -/
theorem IsStraightPair.hasSpanningDirections (hT : IsStraightPair (d := d) Tα Tβ)
    (hJ : IsTamedPath Tα Tβ J) (hfred : HasFredholmDiscs p Tα Tβ J) (hp : 2 < p) (hp' : p ≠ ⊤)
    (hu : IsDiscBetween Tα Tβ J x y u) {Y : Type*}
    {vel : Y → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hUne : U.Nonempty) (hUs : U ⊆ openStrip)
    (hinj : ∀ z ∈ U, stripForm u z ≠ x ∧ stripForm u z ≠ y ∧
      ∀ t, stripForm u (z.1, t) = stripForm u z → t = z.2)
    (hvel : ∀ z ∈ U, ∀ w : Fin d → ℂ, ∃ Z₀ : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X,
      (∀ᶠ q in 𝓝 (z.1, extChartAt 𝓘(ℝ, Fin d → ℂ) (stripForm u z) (stripForm u z)),
        ContinuousAt (coefficients Z₀ (stripForm u z)) q) ∧
      flatPath Z₀ z.1 (stripForm u z) (flatDeriv (stripForm u) z (0, 1)) = w ∧ ∃ r > 0,
      ∀ f : ContDiffBump (z.1, extChartAt 𝓘(ℝ, Fin d → ℂ) (stripForm u z) (stripForm u z)),
        f.rOut ≤ r → ∃ y, IsCutOffOf (stripForm u z) f Z₀ (vel y J)) :
    HasSpanningDirections p Tα Tβ vel J x y u := by
  obtain ⟨Φ, Ψ, V, W, ρ, R, hΦ, ξ, hsec⟩ :=
    hT.exists_sectionChart hJ p hu.left_mem hu.right_mem hu.isWhitneyDisk hu.isHolomorphicDisk
  have hs : IsOpenStripSolution J (stripForm u) x y :=
    IsOpenStripSolution.of_isHolomorphicDisk hJ.1 hu.isWhitneyDisk hu.isHolomorphicDisk
  have hξ : ContDiffOn ℝ ∞ (CR.rep ξ) openStrip := TR.contDiffOn_rep hΦ hsec hs.smooth
  obtain ⟨r, hr, hb⟩ := hsec.1
  have hρ : ∀ q ∈ openStrip, CR.rep ξ q ∈ ball (0 : Fin d → ℂ) ρ := fun q _ =>
    mem_ball_zero_iff.2 ((hb q).trans_lt hr)
  have hV : ∀ q ∈ openStrip, (q, CR.rep ξ q) ∈ V := fun q hq =>
    hΦ.rep_mem_source hsec (TR.openStrip_subset_strip hq)
  have huq : ∀ q ∈ openStrip, Φ (q, CR.rep ξ q) = stripForm u q := fun q hq =>
    (hsec.2 q (TR.openStrip_subset_strip hq)).symm
  have hfr := hfred x y u hu Φ Ψ V W ρ R hΦ ξ hsec
  set P₀ := EuclideanSpace ℝ (Fin 0)
  have hab := hT.isStripCoeff_const hJ hΦ P₀
  have hdom : ((0 : P₀), ξ) ∈ stripDomain (d := d) (p := p) (univ : Set P₀) ρ :=
    ⟨mem_univ _, r, hr, hb⟩
  obtain ⟨B, hB, hker⟩ := TR.exists_testOperator hp' hab (mem_univ _) hξ hρ
    fun w => TR.fderiv_stripMap_ae hp hp' hab hdom w
  have hlead : ContDiffOn ℝ 1
      (fun q => chartLead Φ (fun _ : P₀ => J) q (0, CR.rep ξ q)) openStrip :=
    (hab.contDiffOn_lead.comp (contDiffOn_id.prodMk (contDiffOn_const.prodMk hξ))
      fun q hq => ⟨TR.openStrip_subset_strip hq, mem_univ _, hρ q hq⟩).of_le (by simp)
  obtain ⟨n, Y, hm, hspan⟩ := exists_spanning_velocities hs
    (fun q hq => hΦ.contMDiffOn.contMDiffAt (hΦ.isOpen_source.mem_nhds (hV q hq)))
    (fun q hq => hΦ.isInvertible _ (hV q hq)) huq hξ.continuousOn hUs hinj (fun y => vel y J)
    (P := fun _ => univ) (fun z hz v _ => by
      obtain ⟨Z₀, hc, hw, hcut⟩ := hvel z hz (fibreDeriv Φ (z, CR.rep ξ z) v)
      refine ⟨Z₀, hc, ?_, fun q _ => mem_univ _, hcut⟩
      rw [velocityTerm, hw]
      exact (hΦ.isInvertible _ (hV z (hUs hz))).inverse_apply_self v)
    hfr.isClosed_range hfr.finite_coker fun l hl hpert =>
      eq_zero_of_cokernel hp.le hp' hlead
        (fun q hq v => hab.sq_lead q (TR.openStrip_subset_strip hq) ((0 : P₀), CR.rep ξ q)
          ⟨mem_univ _, hρ q hq⟩ v) hB
        (fun f hf hc hts hm => hl _ (hker f hf hc hts hm))
        ⟨U, hU, hUne, hUs, fun z hz v => (hpert z hz v (mem_univ v)).imp fun w hw =>
          ⟨hw.1, hw.2.1, fun W hW => (hw.2.2.2 W hW).imp fun ρ h => ⟨h.1, h.2.1, h.2.2.2.2.2.1,
            h.2.2.2.1.smul_right, (tsupport_smul_subset_left _ _).trans h.2.2.2.2.1,
            h.2.2.2.2.2.2⟩⟩⟩
  refine ⟨Φ, Ψ, V, W, ρ, R, hΦ, ξ, hsec, n, Y, hm, fun η => ?_⟩
  obtain ⟨g, ⟨ξ', hξ'⟩, c, hc⟩ := hspan η
  exact ⟨ξ', c, by rw [← hc, ← hξ']; rfl⟩

variable {Ω : X → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) →L[ℝ] ℝ} {U : Set X}
  {J₀ : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}

/-- Invertible endomorphisms are injective. -/
theorem injective_unit (g : ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ))ˣ) : Function.Injective g.1 :=
  Function.LeftInverse.injective (g := g⁻¹.1) fun v => DFunLike.congr_fun g.inv_mul v

omit [T2Space X] in
/-- The coefficients of a commutator. -/
theorem coefficients_commutatorPath (Y J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (x₀ : X)
    {q : ℝ × (Fin d → ℂ)} (hq : q.2 ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target) :
    coefficients (commutatorPath Y J) x₀ q = (coefficients Y x₀ q).comp (coefficients J x₀ q) -
      (coefficients J x₀ q).comp (coefficients Y x₀ q) := by
  obtain ⟨w, -, hw⟩ := exists_unit_coefficients x₀ hq
  have hinv : ∀ v, w⁻¹.1 (w.1 v) = v := fun v => DFunLike.congr_fun w.inv_mul v
  refine ContinuousLinearMap.ext fun v => ?_
  simp only [hw, mul_apply_eq_comp, sub_apply, ContinuousLinearMap.comp_apply, hinv, ← map_sub]
  rfl

omit [T2Space X] in
/-- The commutator with a cut off field is the cut off commutator. -/
theorem isCutOffOf_commutatorPath (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (x₀ : X)
    (f : ℝ × (Fin d → ℂ) → ℝ) (A : ℝ × (Fin d → ℂ) → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) :
    IsCutOffOf x₀ f (commutatorPath (chartField x₀ A) J)
      (commutatorPath (chartField x₀ fun p => f p • A p) J) := by
  refine fun s _ q => ⟨fun hq => ContinuousLinearMap.ext fun v => ?_, fun hq => ?_⟩
  · obtain ⟨g, -, hg⟩ := exists_unit_of_mem_source (x₀ := x₀) (fun _ : X => 0) hq
    have ht : (s, extChartAt 𝓘(ℝ, Fin d → ℂ) x₀ q).2 ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target :=
      (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).map_source (by rwa [extChartAt_source])
    refine injective_unit g ?_
    rw [smul_apply, map_smul, hg, hg, coefficients_commutatorPath _ _ x₀ ht,
      coefficients_commutatorPath _ _ x₀ ht, coefficients_chartField_self ht,
      coefficients_chartField_self ht]
    simp only [sub_apply, ContinuousLinearMap.comp_apply, smul_apply, map_smul, smul_sub]
  · have h0 : flatPath (chartField x₀ fun p => f p • A p) s q = 0 :=
      flatPath_chartField_eq_zero fun h => absurd h hq
    show (flatPath (chartField x₀ fun p => f p • A p) s q).comp (flatPath J s q) -
      (flatPath J s q).comp (flatPath (chartField x₀ fun p => f p • A p) s q) = 0
    rw [h0, ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero, sub_zero]

/-- **Values of the commutators.**  At an interior time the commutators of a compatible path with
cut off antisymmetric endomorphisms send a non-zero vector to every vector. -/
theorem IsSmoothForm.exists_velocity_eq (hΩ : IsSmoothForm Ω) (hU : IsOpen U)
    (hJ : J ∈ compatiblePaths Ω U J₀) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) {x₀ : X} (hx₀ : x₀ ∈ U)
    {e : Fin d → ℂ} (he : e ≠ 0) (w : Fin d → ℂ) :
    ∃ Z₀ : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X,
      (∀ᶠ q in 𝓝 (s, extChartAt 𝓘(ℝ, Fin d → ℂ) x₀ x₀), ContinuousAt (coefficients Z₀ x₀) q) ∧
      flatPath Z₀ s x₀ e = w ∧ ∃ r > 0,
      ∀ f : ContDiffBump (s, extChartAt 𝓘(ℝ, Fin d → ℂ) x₀ x₀), f.rOut ≤ r →
        ∃ Y : {Y // IsFormDirection Ω U Y}, IsCutOffOf x₀ f Z₀ (commutatorPath Y.1 J) := by
  set c := extChartAt 𝓘(ℝ, Fin d → ℂ) x₀ with hc
  obtain ⟨g, hg, hgY⟩ := exists_unit_of_mem_source Ω (mem_chart_source (Fin d → ℂ) x₀)
  have hcomp : IsCompatible (Ω x₀) (flatPath J s x₀) := (hJ.2 s (Ioo_subset_Icc_self hs) x₀).1
  have hpos : 0 < formInChart Ω x₀ (c x₀) (g.1 e) (coefficients J x₀ (s, c x₀) (g.1 e)) := by
    rw [← hgY, ← hg]
    exact hcomp.pos (hΩ.skew x₀) (hΩ.nondegenerate x₀) he
  obtain ⟨a, b, hab⟩ := exists_commutator_eq (β := formInChart Ω x₀ (c x₀))
    (fun v v' => hΩ.skew _ _ _) hpos (g.1 w)
  have hO : IsOpen (Ioo (0 : ℝ) 1 ×ˢ c.target) := isOpen_Ioo.prod (isOpen_extChartAt_target x₀)
  have hmem : (s, c x₀) ∈ Ioo (0 : ℝ) 1 ×ˢ c.target := ⟨hs, mem_extChartAt_target x₀⟩
  refine ⟨commutatorPath (chartField x₀ (symmetricField Ω x₀ a b)) J, ?_, injective_unit g ?_, ?_⟩
  · filter_upwards [hO.mem_nhds hmem] with q hq
    have h1 : ContinuousAt (symmetricField Ω x₀ a b) q :=
      (hΩ.contDiffOn_symmetricField a b).continuousOn.continuousAt
        ((isOpen_univ.prod (isOpen_extChartAt_target x₀)).mem_nhds ⟨mem_univ _, hq.2⟩)
    have h2 : ContinuousAt (coefficients J x₀) q :=
      ((hJ.1 x₀).continuousOn.mono (prod_mono Ioo_subset_Icc_self Subset.rfl)).continuousAt
        (hO.mem_nhds hq)
    refine ((h1.clm_comp h2).sub (h2.clm_comp h1)).congr ?_
    filter_upwards [hO.mem_nhds hq] with q' hq'
    rw [coefficients_commutatorPath _ _ x₀ hq'.2, coefficients_chartField_self hq'.2]
    rfl
  · rw [hgY, coefficients_commutatorPath _ _ x₀ hmem.2, coefficients_chartField_self hmem.2]
    exact hab
  · have hn : univ ×ˢ (c.target ∩ c.symm ⁻¹' U) ∈ 𝓝 (s, c x₀) := by
      refine prod_mem_nhds univ_mem (inter_mem (extChartAt_target_mem_nhds x₀)
        ((continuousAt_extChartAt_symm x₀).preimage_mem_nhds ?_))
      rw [extChartAt_to_inv]
      exact hU.mem_nhds hx₀
    obtain ⟨r, hr, hsub⟩ := nhds_basis_closedBall.mem_iff.1 hn
    exact ⟨r, hr, fun f hf => ⟨⟨_, hΩ.isFormDirection f
      ((closedBall_subset_closedBall hf).trans hsub) a b⟩, isCutOffOf_commutatorPath J x₀ f _⟩⟩

/-- **Spanning directions.**  When `U` contains the common points of the two subsets, the directions
of a compatible path complete the range of the linearised equation at every non-constant disc. -/
theorem IsSmoothForm.hasSpanningDirections (hΩ : IsSmoothForm Ω)
    (hT : IsStraightPair (d := d) Tα Tβ) (hU : IsOpen U) (hTU : Tα ∩ Tβ ⊆ U)
    (hJ : J ∈ compatiblePaths Ω U J₀) (hJt : IsTamedPath Tα Tβ J)
    (hfred : HasFredholmDiscs p Tα Tβ J) (hp : 2 < p) (hp' : p ≠ ⊤)
    (hu : IsDiscBetween Tα Tβ J x y u) (hne : ∃ z z', u z ≠ u z') :
    HasSpanningDirections p Tα Tβ (fun Y : {Y // IsFormDirection Ω U Y} => commutatorPath Y.1) J x y
      u := by
  have hs : IsOpenStripSolution J (stripForm u) x y :=
    IsOpenStripSolution.of_isHolomorphicDisk hJt.1 hu.isWhitneyDisk hu.isHolomorphicDisk
  have hnc : ∃ q ∈ openStrip, stripForm u q ≠ x := by
    refine IsOpenStripSolution.exists_ne_of_nonconstant ?_
    obtain ⟨z, z', h⟩ := hne
    by_cases hz : u z = x
    · exact ⟨z', fun h' => h (hz.trans h'.symm)⟩
    · exact ⟨z, hz⟩
  have hopen : IsOpen (openStrip ∩ stripForm u ⁻¹' U) :=
    hs.smooth.continuousOn.isOpen_inter_preimage isOpen_openStrip hU
  have hoff : (openStrip ∩ stripForm u ⁻¹' U).Nonempty := by
    obtain ⟨T, hT⟩ := hs.bot U (hU.mem_nhds (hTU hu.left_mem))
    exact ⟨(1 / 2, -T), ⟨⟨by norm_num, by norm_num⟩, mem_univ _⟩,
      hT _ ⟨⟨by norm_num, by norm_num⟩, mem_univ _⟩ (by simp)⟩
  obtain ⟨U', hU'W, hU'o, hU'ne, hinj⟩ :=
    hs.exists_isOpen_injective hnc hopen inter_subset_left hoff
  exact hT.hasSpanningDirections hJt hfred hp hp' hu hU'o hU'ne (hU'W.trans inter_subset_left)
    (fun z hz => (hinj z hz).2) fun z hz w =>
      hΩ.exists_velocity_eq hU hJ (hU'W hz).1.1 (hU'W hz).2 (hinj z hz).1 w

end SeidelSmith
