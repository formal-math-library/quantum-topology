/-
Strips in a surface for fields that agree with the orientation.
-/
import Canon.Lemmas.FloerTheory.SuturedShellSigns.PulledBackPath
import Canon.Lemmas.FloerAnalysis.CLS.Domain
import Canon.Lemmas.FloerAnalysis.EN.DiscBound
import Canon.Lemmas.FloerAnalysis.EN.Domain
import Canon.Lemmas.FloerAnalysis.MINUS.Bubble.RegularPoint

/-!
# Strips in a surface

Let a Whitney disc in the first symmetric product of a surface solve `du(i v) = F z (du v)` for
complex structures `F z` of the tangent lines that agree with the orientation.  It is a map into the
surface whose derivative keeps the orientation or vanishes.  So the multiplicities of its class are
the numbers of preimages of regular values, no multiplicity is negative, and where all of them
vanish the disc is constant.

## Main results

* `FurtherNotions.SignedEdges.exists_hasMultiplicity`: the multiplicity at a regular value.
* `FurtherNotions.SignedEdges.isDomain_nonneg_surface`: the domain is non-negative.
* `FurtherNotions.SignedEdges.eq_const_surface`: with domain zero the disc is constant.
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter MeasureTheory HeegaardFloer FloerAnalysis SymmetricProductSpace
open FloerTheory.SuturedShellSigns.PointPath

noncomputable section

namespace FurtherNotions.SignedEdges

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S 1)} {z : ℂ}

/-- The map into the surface of a disc in its first symmetric product. -/
def surfaceMap (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S 1)) (z : ℂ) : S :=
  entry (diskExtension u z)

/-- The disc takes the points of its map. -/
theorem mem_points_iff {w : S} : w ∈ points (diskExtension u z) ↔ surfaceMap u z = w := by
  rw [← single_entry (diskExtension u z), single, mem_points_mk]
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨0, h⟩⟩

variable (hsm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin 1 → ℂ) ∞ (diskExtension u) (ball 0 1))

include hsm in
/-- The map is smooth. -/
theorem contMDiffOn_surfaceMap : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (surfaceMap u) (ball 0 1) :=
  (singleDiffeo (S := S)).symm.contMDiff.comp_contMDiffOn hsm

include hsm in
/-- The map has a derivative. -/
theorem mdifferentiableAt_surfaceMap (hz : z ∈ ball (0 : ℂ) 1) :
    MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (surfaceMap u) z :=
  ((contMDiffOn_surfaceMap hsm z hz).contMDiffAt (isOpen_ball.mem_nhds hz)).mdifferentiableAt
    (by simp)

include hsm in
/-- The derivative of the disc is that of its map. -/
theorem planeDeriv_eq (hz : z ∈ ball (0 : ℂ) 1) (v : ℂ) :
    planeDeriv (diskExtension u) z v =
      singleDeriv (surfaceMap u z) (derivAt (surfaceMap u) z v) := by
  have h1 := ((singleDiffeo (S := S)).mdifferentiable (by simp)
    (surfaceMap u z)).hasMFDerivAt.comp z (mdifferentiableAt_surfaceMap hsm hz).hasMFDerivAt
  have h2 : (singleDiffeo (S := S)) ∘ surfaceMap u = diskExtension u :=
    funext fun w => single_entry _
  rw [h2] at h1
  exact DFunLike.congr_fun h1.mfderiv v

include hsm in
/-- The map lifts the disc. -/
theorem isLocalLift_surfaceMap :
    IsLocalLift (diskExtension u) (ball 0 1) fun z _ => surfaceMap u z :=
  ⟨isOpen_ball, fun _ hz => ⟨single_entry _, fun _ _ _ => Subsingleton.elim _ _,
    fun _ => mdifferentiableAt_surfaceMap hsm hz, fun v =>
      (mfderiv_mk_apply _ _).trans (planeDeriv_eq hsm hz v).symm⟩⟩

/-- The derivative of the tuple of one point is multiplication by a number that is not zero. -/
theorem singleDeriv_apply (p : S) (a : ℂ) :
    singleDeriv p a 0 = a * singleDeriv p 1 0 ∧ singleDeriv p 1 0 ≠ 0 := by
  have h : ∀ a, singleDeriv p a 0 = a * singleDeriv p 1 0 := fun a => by
    have e : a = a.re • (1 : ℂ) + a.im • (Complex.I * 1) := by
      rw [mul_one, Complex.real_smul, Complex.real_smul, mul_one, Complex.re_add_im]
    conv_lhs => rw [e]
    rw [map_add, map_smul, map_smul, singleDeriv_mul_I]
    simp only [Pi.add_apply, Pi.smul_apply, Complex.real_smul, smul_eq_mul]
    conv_rhs => rw [← Complex.re_add_im a]
    ring
  refine ⟨h a, fun h0 => ?_⟩
  have hb := ((singleDiffeo (S := S)).mfderivToContinuousLinearEquiv (by simp) p).injective
  have : (1 : ℂ) = 0 := hb (funext fun k => by
    rw [Subsingleton.elim k 0]
    exact h0.trans (congrFun (map_zero (singleDeriv p)).symm 0))
  exact one_ne_zero this

variable {F : ℂ → ∀ p : SymmetricProductSpace S 1,
    TangentSpace 𝓘(ℝ, Fin 1 → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin 1 → ℂ) p}
  (hF : ∀ z ∈ ball (0 : ℂ) 1, ∀ p, ∀ v : Fin 1 → ℂ, v ≠ 0 →
    0 < ((show Fin 1 → ℂ from F z p v) 0 / v 0).im)
  (heq : ∀ z ∈ ball (0 : ℂ) 1,
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin 1 → ℂ) (diskExtension u) z Complex.I =
      F z (diskExtension u z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin 1 → ℂ) (diskExtension u) z (1 : ℂ)))

include hsm hF heq in
/-- **The derivative of the map vanishes or keeps the orientation.** -/
theorem det_pos_or_eq_zero (hz : z ∈ ball (0 : ℂ) 1) :
    0 < (derivAt (surfaceMap u) z).det ∨ derivAt (surfaceMap u) z = 0 := by
  set L := derivAt (surfaceMap u) z
  set p := surfaceMap u z
  have e1 : planeDeriv (diskExtension u) z 1 = singleDeriv p (L 1) := planeDeriv_eq hsm hz 1
  have e2 : planeDeriv (diskExtension u) z Complex.I = singleDeriv p (L Complex.I) :=
    planeDeriv_eq hsm hz Complex.I
  have e3 : singleDeriv p (L Complex.I) =
      (show Fin 1 → ℂ from F z (diskExtension u z) (singleDeriv p (L 1))) := by
    rw [← e2, ← e1]
    exact heq z hz
  have hc := (singleDeriv_apply p 1).2
  by_cases h1 : L 1 = 0
  · right
    have h2 : L Complex.I = 0 := by
      have h3 : singleDeriv p (L Complex.I) 0 = 0 := by
        rw [e3, h1, map_zero]
        exact congrFun (map_zero (F z (diskExtension u z))) 0
      rw [(singleDeriv_apply p _).1] at h3
      exact (mul_eq_zero.1 h3).resolve_right hc
    refine ContinuousLinearMap.ext fun v => ?_
    have e : v = v.re • (1 : ℂ) + v.im • Complex.I := by simp
    rw [e, map_add, map_smul, map_smul, h1, h2]
    simp
  · left
    have hne : singleDeriv p (L 1) ≠ 0 := fun h => by
      have := congrFun h 0
      rw [(singleDeriv_apply p _).1] at this
      exact h1 ((mul_eq_zero.1 this).resolve_right hc)
    have h := hF z hz (diskExtension u z) _ hne
    rw [← e3, (singleDeriv_apply p _).1, (singleDeriv_apply p (L 1)).1,
      mul_div_mul_right _ _ hc] at h
    have h3 : L Complex.I = (L Complex.I / L 1) * L 1 := (div_mul_cancel₀ _ h1).symm
    rw [det_eq_im_conj_mul, h3]
    have h4 : (starRingEnd ℂ) (L 1) * (L Complex.I / L 1 * L 1) =
        (Complex.normSq (L 1) : ℂ) * (L Complex.I / L 1) := by
      rw [Complex.normSq_eq_conj_mul_self]
      ring
    rw [h4, Complex.im_ofReal_mul]
    exact mul_pos (Complex.normSq_pos.2 h1) h

variable {a b : Fin 1 → Set S} {x y : SymmetricProductSpace S 1}
  (hu : IsWhitneyDisk (torus a) (torus b) x y u)

include hsm hF heq hu in
/-- **The multiplicity at a regular value** is the number of its preimages. -/
theorem exists_hasMultiplicity {w : S} (hw : w ∉ ⋃ k, a k ∪ b k)
    (hreg : ∀ z ∈ ball (0 : ℂ) 1, surfaceMap u z = w → (derivAt (surfaceMap u) z).det ≠ 0) :
    ∃ n : ℕ, HasMultiplicity SymmetricProductSpace.mk w u n ∧
      (n = 0 → ∀ z ∈ ball (0 : ℂ) 1, surfaceMap u z ≠ w) := by
  have hcpt := isCompact_setOf_mem_points hu hw
  have hfin : {z ∈ ball (0 : ℂ) 1 | w ∈ points (diskExtension u z)}.Finite := by
    refine hcpt.finite (isDiscrete_iff_nhdsNE.2 fun z hz => inf_principal_eq_bot.2 ?_)
    have h := eventually_forall_ne (P := fun z (_ : Fin 1) => surfaceMap u z) (k := 0) (w := w)
      (fun _ => mdifferentiableAt_surfaceMap hsm hz.1) (fun _ _ _ => Subsingleton.elim _ _)
      (mem_points_iff.1 hz.2) (hreg z hz.1 (mem_points_iff.1 hz.2))
    filter_upwards [h] with y hy hy'
    exact hy 0 (mem_points_iff.1 hy'.2)
  refine ⟨hfin.toFinset.card, ?_, fun h z hz hzw => ?_⟩
  · have h := hasMultiplicity_sum_sign hu hw (F := hfin.toFinset) (ε := fun _ => 1)
      (fun z => by simp) fun z hz => ⟨Or.inl rfl, ball 0 1, fun z _ => surfaceMap u z, 0, ?_,
        isLocalLift_surfaceMap hsm, ?_, ?_⟩
    · simpa using h
    · exact (hfin.mem_toFinset.1 hz).1
    · exact mem_points_iff.1 (hfin.mem_toFinset.1 hz).2
    · have hz' := hfin.mem_toFinset.1 hz
      have h0 := hreg z hz'.1 (mem_points_iff.1 hz'.2)
      have h1 := (det_pos_or_eq_zero hsm hF heq hz'.1).resolve_right fun h => h0 (by
        rw [h]
        simp [ContinuousLinearMap.det])
      simpa using h1
  · have : z ∈ hfin.toFinset := hfin.mem_toFinset.2 ⟨hz, mem_points_iff.2 hzw⟩
    rw [Finset.card_eq_zero.1 h] at this
    exact absurd this (Finset.notMem_empty z)

include hsm in
/-- Almost every point of the surface is a regular value off the curves. -/
theorem exists_regular_value (hN : IsChartNull (⋃ k, a k ∪ b k)) {U : Set S} (hU : IsOpen U)
    (hne : U.Nonempty) : ∃ w ∈ U, w ∉ ⋃ k, a k ∪ b k ∧
      ∀ z ∈ ball (0 : ℂ) 1, surfaceMap u z = w → (derivAt (surfaceMap u) z).det ≠ 0 := by
  obtain ⟨p, hp⟩ := hne
  set s : Set ℂ := {z ∈ ball (0 : ℂ) 1 | (derivAt (surfaceMap u) z).det = 0}
  have hC : IsChartNull (surfaceMap u '' s) := Bubble.isChartNull_image_of_det_eq_zero
    (fun z hz => mdifferentiableAt_surfaceMap hsm hz.1) fun z hz => hz.2
  have h0 := (hN.union hC) p
  set χ := chartAt ℂ p
  have hO : IsOpen (χ '' (U ∩ χ.source)) :=
    χ.isOpen_image_of_subset_source (hU.inter χ.open_source) inter_subset_right
  have hpos : volume (χ '' (U ∩ χ.source)) ≠ 0 :=
    (hO.measure_pos volume ⟨_, mem_image_of_mem _ ⟨hp, mem_chart_source ℂ p⟩⟩).ne'
  obtain ⟨_, ⟨w, hw, rfl⟩, hw'⟩ := nonempty_of_measure_ne_zero (by rwa [measure_sdiff_null h0])
  have hw0 : w ∉ (⋃ k, a k ∪ b k) ∪ surfaceMap u '' s := fun h =>
    hw' (mem_image_of_mem _ ⟨h, hw.2⟩)
  exact ⟨w, hw.1, fun h => hw0 (Or.inl h), fun z hz hzw h =>
    hw0 (Or.inr ⟨z, ⟨hz, h⟩, hzw⟩)⟩

include hsm in
/-- Near a regular point the map is onto. -/
theorem image_mem_nhds_surfaceMap (hz : z ∈ ball (0 : ℂ) 1)
    (hdet : (derivAt (surfaceMap u) z).det ≠ 0) :
    surfaceMap u '' ball 0 1 ∈ 𝓝 (surfaceMap u z) := by
  set P := surfaceMap u
  set χ := chartAt ℂ (P z)
  set e := (derivAt P z).toContinuousLinearEquivOfDetNeZero hdet
  have hP : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ P z :=
    (contMDiffOn_surfaceMap hsm z hz).contMDiffAt (isOpen_ball.mem_nhds hz)
  have hg : ContDiffAt ℝ ∞ (fun w => χ (P w)) z :=
    contMDiffAt_iff_contDiffAt.1 ((contMDiffAt_extChartAt (n := ∞) (x := P z)).comp z hP)
  have hg' : HasStrictFDerivAt (fun w => χ (P w)) (e : ℂ →L[ℝ] ℂ) z :=
    hg.hasStrictFDerivAt' (StandardDisk.hasFDerivAt_chartAt_comp
      (mdifferentiableAt_surfaceMap hsm hz) rfl) (by simp)
  have hsrc := hP.continuousAt.preimage_mem_nhds (χ.open_source.mem_nhds (mem_chart_source ℂ (P z)))
  have h1 : (fun w => χ (P w)) '' (ball 0 1 ∩ P ⁻¹' χ.source) ∈ 𝓝 (χ (P z)) := by
    rw [← hg'.map_nhds_eq_of_equiv]
    exact image_mem_map (inter_mem (isOpen_ball.mem_nhds hz) hsrc)
  filter_upwards [χ.open_source.mem_nhds (mem_chart_source ℂ (P z)),
    (χ.continuousAt (mem_chart_source ℂ (P z))).preimage_mem_nhds h1] with q hq hq'
  obtain ⟨w, hw, hwq⟩ := hq'
  exact ⟨w, hw.1, χ.injOn hw.2 hq hwq⟩

variable {φ : WhitneyClass (torus a) (torus b) x y} (hφ : Quot.mk _ ⟨u, hu⟩ = φ)
  (hN : IsChartNull (⋃ k, a k ∪ b k)) {f : S → ℤ} (hf : IsDomain a b φ f)

include hsm hF heq hφ hN hf in
/-- **No multiplicity is negative.** -/
theorem isDomain_nonneg_surface (ha : ∀ k, IsClosed (a k)) (hb : ∀ k, IsClosed (b k)) :
    ∀ p ∈ offCurves a b, 0 ≤ f p := by
  intro p hp
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace ℂ S
  have hp' : p ∉ ⋃ k, a k ∪ b k := by rwa [offCurves_eq] at hp
  have hO : IsOpen (⋃ k, a k ∪ b k)ᶜ :=
    (isClosed_iUnion_of_finite fun k => (ha k).union (hb k)).isOpen_compl
  obtain ⟨w, hw, hwN, hreg⟩ := exists_regular_value hsm hN (hO.connectedComponentIn (x := p))
    ⟨p, mem_connectedComponentIn hp'⟩
  obtain ⟨n, hn, -⟩ := exists_hasMultiplicity hsm hF heq hu hwN hreg
  have hwo : w ∈ offCurves a b := by rwa [offCurves_eq]
  have h1 : (n : ℤ) = f w := (hf w hwo _).1 ⟨u, hu, hφ, hn⟩
  have h2 : f p = f w := (hf w hwo _).1 (CLS.hasClassMultiplicity_of_mem_connectedComponentIn ha hb
    hp' hw ((hf p hp _).2 rfl))
  rw [h2, ← h1]
  exact Int.natCast_nonneg n

include hsm hF heq hφ hN hf in
/-- **Where all multiplicities vanish the disc is constant.** -/
theorem eq_const_surface
    (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p)
    (hf0 : ∀ p ∈ offCurves a b, f p = 0) (z : closedBall (0 : ℂ) 1) :
    u z = x := by
  have hzero : ∀ z ∈ ball (0 : ℂ) 1, derivAt (surfaceMap u) z = 0 := by
    intro z₀ hz₀
    by_contra h0
    have hdet := (det_pos_or_eq_zero hsm hF heq hz₀).resolve_right h0
    have himg := image_mem_nhds_surfaceMap hsm hz₀ hdet.ne'
    obtain ⟨w, hw, hwN, hreg⟩ := exists_regular_value hsm hN isOpen_interior
      ⟨_, mem_interior_iff_mem_nhds.2 himg⟩
    obtain ⟨n, hn, hn0⟩ := exists_hasMultiplicity hsm hF heq hu hwN hreg
    have hwo : w ∈ offCurves a b := by rwa [offCurves_eq]
    have h1 : (n : ℤ) = f w := (hf w hwo _).1 ⟨u, hu, hφ, hn⟩
    rw [hf0 w hwo, Nat.cast_eq_zero] at h1
    obtain ⟨z, hz, rfl⟩ := interior_subset hw
    exact hn0 h1 z hz rfl
  have hconst : ∀ w ∈ closedBall (0 : ℂ) 1, diskExtension u w = diskExtension u 0 := by
    refine (show EqOn (diskExtension u) (fun _ => diskExtension u 0) (ball 0 1) from fun w hw => ?_)
      |>.of_subset_closure (MultiplicityUnique.continuousOn_diskExtension u) continuousOn_const
      ball_subset_closedBall (closure_ball (0 : ℂ) one_ne_zero).ge
    have h := eq_of_energy_eq_zero (G := g) isOpen_ball (convex_ball 0 1).isPreconnected
      ((contMDiffOn_surfaceMap hsm).of_le (by simp)) ?_ hw (mem_ball_self one_pos)
    · rw [← single_entry (diskExtension u w), ← single_entry (diskExtension u 0)]
      exact congrArg single h
    · have h0 : ∫⁻ z in ball (0 : ℂ) 1, ENNReal.ofReal
          (g.inner (surfaceMap u z) (derivAt (surfaceMap u) z 1) (derivAt (surfaceMap u) z 1) +
            g.inner (surfaceMap u z) (derivAt (surfaceMap u) z Complex.I)
              (derivAt (surfaceMap u) z Complex.I)) = 0 := by
        refine (setLIntegral_congr_fun (g := fun _ => 0) measurableSet_ball fun z hz => ?_).trans
          lintegral_zero
        simp only [hzero z hz]
        have h1 : g.inner (surfaceMap u z) (0 : ℂ) (0 : ℂ) = 0 := map_zero _
        exact (congrArg ENNReal.ofReal (congrArg₂ (· + ·) h1 h1)).trans (by simp)
      exact (congrArg (2⁻¹ * ·) h0).trans (mul_zero _)
  have hval : ∀ w : closedBall (0 : ℂ) 1, u w = diskExtension u 0 := fun w => by
    rw [← hconst w w.2, diskExtension, dif_pos w.2]
  rw [hval z, ← hval ⟨-Complex.I, by simp⟩, hu.1 _ rfl]

end FurtherNotions.SignedEdges

end
