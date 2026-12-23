/-
The relator of the paths of a marked uniformisation, in the fundamental group of the punctured
surface.
-/
import Canon.Lemmas.FurtherProofs.LaszloTransport.PositiveDisc
import Canon.Lemmas.FurtherProofs.LaszloTransport.RelatorWinding
import Canon.Lemmas.FurtherProofs.LaszloTransport.WindingTransport

/-!
# The relator polygon on the punctured surface

The generators of the group of a marked compact surface give closed paths on the surface, which
avoid a general point.  Their relator goes round that point once, with the orientation of the
surface.

## Main results

* `LaszloTransport.lift_surfaceWord_eq`.
-/

open Complex Set Topology FlatConnection QuantumRep.SUn LaszloRoute
open LowDimensionalTopology.TwistedHodge FurtherTheory.Faithful
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped Manifold ContDiff MatrixGroups unitInterval

noncomputable section

namespace LaszloTransport

/-- A closed disc is a retract of the plane, by a retraction that moves only points to its
boundary. -/
theorem exists_retraction_closedBall (c : ℂ) {R : ℝ} (hR : 0 < R) :
    ∃ ρ : ℂ → ℂ, Continuous ρ ∧ (∀ z, ρ z ∈ Metric.closedBall c R) ∧
      (∀ z ∈ Metric.closedBall c R, ρ z = z) ∧ ∀ z, ρ z ∈ Metric.ball c R → ρ z = z := by
  have hm : ∀ z : ℂ, 0 < max R ‖z - c‖ := fun z => lt_max_of_lt_left hR
  have hd : ∀ z : ℂ, dist (c + (R / max R ‖z - c‖) • (z - c)) c =
      R / max R ‖z - c‖ * ‖z - c‖ := fun z => by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity)]
  have hle : ∀ z ∈ Metric.closedBall c R, c + (R / max R ‖z - c‖) • (z - c) = z := fun z hz => by
    rw [max_eq_left (by rwa [← dist_eq_norm]), div_self hR.ne', one_smul, add_sub_cancel]
  refine ⟨fun z => c + (R / max R ‖z - c‖) • (z - c), ?_, fun z => ?_, hle, fun z hz => ?_⟩
  · exact continuous_const.add ((continuous_const.div (by fun_prop) fun z => (hm z).ne').smul
      (by fun_prop))
  · rw [Metric.mem_closedBall, hd, div_mul_eq_mul_div, div_le_iff₀ (hm z)]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) hR.le
  · refine hle z (Metric.mem_closedBall.2 (not_lt.1 fun h => ?_))
    rw [dist_eq_norm] at h
    rw [Metric.mem_ball, hd, max_eq_right h.le, div_mul_cancel₀ _ (hR.trans h).ne'] at hz
    exact lt_irrefl _ hz

/-- A compact part of the half-plane lies in a disc that can be widened within the half-plane. -/
theorem exists_subset_closedBall {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ upperHalfPlaneSet) :
    ∃ (c : ℂ) (R R' : ℝ), 0 < R ∧ R < R' ∧ K ⊆ Metric.closedBall c R ∧
      Metric.closedBall c R' ⊆ upperHalfPlaneSet := by
  have hc : IsCompact ((↑) ⁻¹' K : Set UpperHalfPlane) :=
    UpperHalfPlane.isOpenEmbedding_coe.isInducing.isCompact_preimage' hK
      (by rwa [UpperHalfPlane.range_coe])
  obtain ⟨r, hr, h⟩ := hc.isBounded.subset_closedBall_lt 0 UpperHalfPlane.I
  have h' := image_mono (f := ((↑) : UpperHalfPlane → ℂ)) h
  rw [image_preimage_eq_of_subset (by rwa [UpperHalfPlane.range_coe]),
    UpperHalfPlane.image_coe_closedBall, UpperHalfPlane.I_im, one_mul] at h'
  have hlt := Real.sinh_lt_cosh r
  refine ⟨_, _, (Real.sinh r + Real.cosh r) / 2, Real.sinh_pos_iff.2 hr, by linarith, h',
    fun z hz => ?_⟩
  have h1 := (abs_le.1 ((abs_im_le_norm _).trans (mem_closedBall_iff_norm.1 hz))).1
  rw [sub_im, UpperHalfPlane.coe_im, UpperHalfPlane.center_im, UpperHalfPlane.I_im, one_mul] at h1
  change 0 < z.im
  linarith

variable {S : BordismB.ClosedOrientedManifold 2} {P : ℂ → S.carrier} {g : ℕ}
  {h : SurfaceGroupExtension g →* SL(2, ℝ)} {j : RelatorGroup g →* SL(2, ℝ)}

/-- Two points have the same image if and only if they are in one orbit. -/
theorem apply_eq_iff (hP : IsSmoothUniformisation S j.range P) {z w : ℂ}
    (hz : z ∈ upperHalfPlaneSet) (hw : w ∈ upperHalfPlaneSet) :
    P z = P w ↔ ∃ γ, moebius (j γ) w = z := by
  refine (hP.isQuotientCoveringMap.apply_eq_iff_mem_orbit (e₁ := ⟨z, hz⟩) (e₂ := ⟨w, hw⟩)).trans
    ⟨?_, ?_⟩
  · rintro ⟨⟨_, γ, rfl⟩, h⟩
    exact ⟨γ, (moebius_coe _ ⟨w, hw⟩).trans (congrArg ((↑) : UpperHalfPlane → ℂ) h)⟩
  · rintro ⟨γ, h⟩
    exact ⟨⟨_, γ, rfl⟩, UpperHalfPlane.ext ((moebius_coe _ ⟨w, hw⟩).symm.trans h)⟩

/-- **The relator polygon goes once round the puncture.** On a uniformised surface less a point
`P ζ` let a path transport take the central value `z` on the positive circles round that point. Then
the relator of the values on the paths of the generators is `z`. -/
theorem lift_surfaceWord_eq (hg : 2 ≤ g) (hh : IsTeichmullerPoint h)
    (hj : ∀ x, j (PresentedGroup.of x) = markedGenerator h x) (hp : IsProperCocompact j)
    (hP : IsSmoothUniformisation S j.range P) {ζ : ℂ} {r : ℝ} (hr : 0 < r)
    (hball : Metric.closedBall ζ r ⊆ upperHalfPlaneSet)
    (hfar : ∀ γ x, ∀ t ∈ Icc (0 : ℝ) 1,
      r < dist (moebius (j γ) (basePath (moebius (markedGenerator h x) Complex.I) t)) ζ)
    {G : Type*} [Group G] (τ : PathTransport ({P ζ}ᶜ : Set S.carrier) G) {z : G}
    (hz : z ∈ Subgroup.center G)
    (hτ : ∀ D : EuclideanSpace ℝ (Fin 2) → S.carrier, IsOpenEmbedding D → D 0 = P ζ →
      (Manifold.Orientation.euclidean 2).PreservesAt S.orientation D 0 →
      ∀ (x : ({P ζ}ᶜ : Set S.carrier)) (γ : Path x x),
        (∀ t : I, (γ t : S.carrier) = D (Surface.circlePlane (Circle.exp (2 * Real.pi * t)))) →
          τ.toFun γ = z)
    {q : ({P ζ}ᶜ : Set S.carrier)} (b : Fin g × Fin 2 → Path q q)
    (hb : ∀ x (t : I), (b x t : S.carrier) =
      P (basePath (moebius (markedGenerator h x) Complex.I) t)) :
    FreeGroup.lift (fun x => τ.toFun (b x)) (FreeGroup.mk (surfaceWord g)) = z := by
  have hI : Complex.I ∈ upperHalfPlaneSet := by simp [upperHalfPlaneSet]
  have hζ : ζ ∈ upperHalfPlaneSet := hball (Metric.mem_closedBall_self hr.le)
  have hfree : ∀ γ : RelatorGroup g, ∀ w ∈ upperHalfPlaneSet, moebius (j γ) w = w → γ = 1 :=
    fun γ w hw => eq_one_of_moebius_eq_self hp (fun _ => isOfFinOrder_relatorGroup hg) hw
  have he := fun l => isEdge_relatorEdge h j l
  -- a disc that contains the polygon
  obtain ⟨c, R₁, R₂, hR₁, hR, hK, hU⟩ := exists_subset_closedBall
    (isCompact_iUnion fun l => (he l).isCompact_coneSet (b := Complex.I))
    (iUnion_subset fun l => (he l).coneSet_subset hI)
  obtain ⟨T, hT⟩ := hp.exists_finset (isCompact_closedBall c R₂) hU (isCompact_closedBall ζ r) hball
  set Z : Finset ℂ := T.image fun γ => moebius (j γ)⁻¹ ζ with hZ
  have hmem : ∀ w ∈ Metric.closedBall c R₂, ∀ γ, moebius (j γ) w = ζ → γ ∈ T ∧ w ∈ Z :=
    fun w hw γ e => by
      have hγ : γ ∈ T := hT w hw γ (e ▸ Metric.mem_closedBall_self hr.le)
      exact ⟨hγ, Finset.mem_image.2 ⟨γ, hγ, by rw [← e, moebius_inv_moebius _ (hU hw)]⟩⟩
  obtain ⟨R, hRm, hRZ⟩ := (Ioo_infinite hR).exists_notMem_finset (Z.image fun w => dist w c)
  obtain ⟨ρ, hρ, hρR, hρe, hρi⟩ := exists_retraction_closedBall c (hR₁.trans hRm.1)
  have hRsub : Metric.closedBall c R ⊆ Metric.closedBall c R₂ :=
    Metric.closedBall_subset_closedBall hRm.2.le
  have hρU : ∀ w, ρ w ∈ upperHalfPlaneSet := fun w => hU (hRsub (hρR w))
  set F : Finset ℂ := Z.filter fun w => dist w c < R with hF
  have hoff : ∀ (w : ↥((F : Set ℂ)ᶜ)) (γ), moebius (j γ) (ρ w) ≠ ζ := fun w γ e => by
    have h1 := (hmem _ (hRsub (hρR w)) γ e).2
    have h2 : ρ w ∈ Metric.ball c R := lt_of_le_of_ne (hρR w) fun h2 =>
      hRZ (Finset.mem_image.2 ⟨_, h1, h2⟩)
    exact w.2 (Finset.mem_filter.2 ⟨hρi _ h2 ▸ h1, hρi _ h2 ▸ h2⟩)
  -- the transport and the function on the plane less the orbit points in the disc
  have hPc : ContinuousOn P upperHalfPlaneSet := fun w hw =>
    (hP.isLocalDiffeomorphAt ⟨w, hw⟩).contMDiffAt.continuousAt.continuousWithinAt
  let m : C(↥((F : Set ℂ)ᶜ), ({P ζ}ᶜ : Set S.carrier)) :=
    ⟨fun w => ⟨P (ρ w), fun e => by
      obtain ⟨γ, hγ⟩ := (apply_eq_iff hP hζ (hρU w)).1 (Eq.symm e)
      exact hoff w γ hγ⟩, (hPc.comp_continuous (hρ.comp continuous_subtype_val)
        fun w => hρU _).subtype_mk _⟩
  let f : ↥((F : Set ℂ)ᶜ) → ℂ := fun w => ∏ γ ∈ T, (moebius (j γ) (ρ w) - ζ)
  have hfc : ∀ γ, Continuous fun w : ↥((F : Set ℂ)ᶜ) => moebius (j γ) (ρ w) - ζ := fun γ =>
    ((differentiableOn_halfPlane_moebius (j γ)).continuousOn.comp_continuous
      (hρ.comp continuous_subtype_val) fun w => hρU _).sub continuous_const
  have hf : Continuous f := continuous_finsetProd _ fun γ _ => hfc γ
  have hf0 : ∀ w, f w ≠ 0 := fun w => Finset.prod_ne_zero_iff.2 fun γ _ => sub_ne_zero.2 (hoff w γ)
  have hlog : ∀ {x y : ↥((F : Set ℂ)ᶜ)} (γ : Path x y),
      pathLogChange f γ = ∑ a ∈ T, logChange fun t : I => moebius (j a) (ρ (γ t)) - ζ := fun γ =>
    logChange_prod T (fun a (t : I) => moebius (j a) (ρ (γ t)) - ζ)
      (fun a _ => (hfc a).comp γ.continuous) fun a _ t => sub_ne_zero.2 (hoff (γ t) a)
  have hcirc : ∀ c₀ ∈ F, ∃ s > 0, (∀ d ∈ F, d ≠ c₀ → s < dist d c₀) ∧
      ∀ (x : ↥((F : Set ℂ)ᶜ)) (γ : Path x x),
        (∀ t : I, (γ t : ℂ) = c₀ + s * exp (2 * Real.pi * (t : ℝ) * Complex.I)) →
          (τ.comap m).toFun γ = z ∧ pathLogChange f γ = 2 * Real.pi * Complex.I := by
    intro c₀ hc₀
    obtain ⟨hc₀Z, hc₀R⟩ := Finset.mem_filter.1 hc₀
    obtain ⟨γ₀, hγ₀, hcγ⟩ := Finset.mem_image.1 hc₀Z
    have hc₀U : c₀ ∈ upperHalfPlaneSet := hU (hRsub (Metric.ball_subset_closedBall hc₀R))
    have hγ₀c : moebius (j γ₀) c₀ = ζ := by rw [← hcγ, moebius_moebius_inv _ hζ]
    obtain ⟨ε, hε, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1
      (Filter.inter_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball.2 hc₀R))
        ((Z.erase c₀).finite_toSet.isClosed.isOpen_compl.mem_nhds fun h =>
          Finset.notMem_erase c₀ Z h))
    have hεZ : ∀ d ∈ Z, d ≠ c₀ → ε < dist d c₀ := fun d hd hne => not_le.1 fun h =>
      (hsub h).2 (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hne, hd⟩))
    obtain ⟨s, hs, hsε, -, -, D, hD, hD0, hDo, hDc⟩ := exists_disc hP hc₀U hε
    have hs' : 0 < s * (√2)⁻¹ := by positivity
    have hsε' : s * (√2)⁻¹ < ε := (mul_le_of_le_one_right hs.le
      (inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 one_le_two))).trans_lt hsε
    have hsU : Metric.closedBall c₀ (s * (√2)⁻¹) ⊆ Metric.ball c R := fun w hw =>
      (hsub (Metric.closedBall_subset_closedBall hsε'.le hw)).1
    refine ⟨_, hs', fun d hd hne => hsε'.trans (hεZ d (Finset.mem_filter.1 hd).1 hne),
      fun x γ hγ => ?_⟩
    have hργ : ∀ t, ρ (γ t) =
        c₀ + (s * (√2)⁻¹ : ℝ) * exp (2 * Real.pi * (t : ℝ) * Complex.I) := fun t => by
      rw [hρe _ (Metric.ball_subset_closedBall (hsU ?_)), hγ]
      rw [hγ]
      exact circle_mem_closedBall c₀ hs'.le t
    refine ⟨hτ D hD (hD0.trans ((apply_eq_iff hP hζ hc₀U).2 ⟨γ₀, hγ₀c⟩).symm) hDo _
      (γ.map m.continuous) fun t => ?_, ?_⟩
    · rw [hDc, Circle.coe_exp]
      refine congrArg P ((hργ t).trans ?_)
      push_cast
      rfl
    · rw [hlog, Finset.sum_eq_single γ₀ (fun a _ ha => ?_) fun h => (h hγ₀).elim]
      · simp only [hργ]
        rw [logChange_moebius_circle (j γ₀) hs' (fun w hw => hU (hRsub
          (Metric.ball_subset_closedBall (hsU hw)))) fun w hw e => ?_, if_pos hγ₀c]
        exact injOn_moebius (j γ₀) (hU (hRsub (Metric.ball_subset_closedBall (hsU hw)))) hc₀U
          (e.trans hγ₀c.symm)
      · simp only [hργ]
        rw [logChange_moebius_circle (j a) hs' (fun w hw => hU (hRsub
          (Metric.ball_subset_closedBall (hsU hw)))) fun w hw e => ?_, if_neg fun e => ha ?_]
        · refine (inv_mul_eq_one.1 (hfree (γ₀⁻¹ * a) c₀ hc₀U ?_)).symm
          rw [map_mul, moebius_mul _ _ hc₀U, e, map_inv, hcγ]
        · by_contra hne
          exact ((hεZ w (hmem w (hRsub (Metric.ball_subset_closedBall (hsU hw))) a e).2
            hne).trans_le hw).not_gt hsε'
  -- the polygon
  have hrel : ∀ l t, relatorEdge h j l t = moebius (j (letterShift g l))
      (basePath (moebius (markedGenerator h ((surfaceWord g).get l).1) Complex.I)
        (cond ((surfaceWord g).get l).2 t (1 - t))) := fun l t => by
    unfold relatorEdge forwardEdge movedPath
    cases ((surfaceWord g).get l).2 <;> rfl
  have hfar' : ∀ γ l, ∀ t ∈ Icc (0 : ℝ) 1, r < dist (moebius (j γ) (relatorEdge h j l t)) ζ :=
    fun γ l t ht => by
      rw [hrel, ← moebius_mul _ _ ((isEdge_basePath _).mem _), ← map_mul]
      refine hfar _ _ _ ?_
      cases ((surfaceWord g).get l).2
      · exact ⟨sub_nonneg.2 ht.2, sub_le_self _ ht.1⟩
      · exact ht
  have hnot : ∀ w, (∀ γ, moebius (j γ) w ≠ ζ) → w ∈ (F : Set ℂ)ᶜ := fun w hw hwF => by
    obtain ⟨γ, -, hγ⟩ := Finset.mem_image.1 (Finset.mem_filter.1 hwF).1
    exact hw γ (by rw [← hγ, moebius_moebius_inv _ hζ])
  have hedge : ∀ l (t : I), relatorEdge h j l t ∈ Metric.closedBall c R := fun l t =>
    Metric.closedBall_subset_closedBall hRm.1.le (hK (mem_iUnion.2
      ⟨l, ((t : ℝ), 1), ⟨t.2, right_mem_Icc.2 zero_le_one⟩, by simp [Function.uncurry, conePoint]⟩))
  let V : ℕ → ↥((F : Set ℂ)ᶜ) := fun l => ⟨relatorCorner j l, hnot _ fun γ e => by
    have := hfar (γ * relatorPrefix g l) (⟨0, by omega⟩, 0) 0 (left_mem_Icc.2 zero_le_one)
    rw [basePath_zero, map_mul, moebius_mul _ _ hI] at this
    exact (dist_pos.1 (hr.trans this)) e⟩
  let E : ∀ l : Fin (surfaceWord g).length, Path (V l) (V (l + 1)) := fun l =>
    { toFun := fun t => ⟨relatorEdge h j l t, hnot _ fun γ =>
        dist_pos.1 (hr.trans (hfar' γ l t t.2))⟩
      continuous_toFun := ((continuous_iff_continuousAt.2 fun t =>
        ((he l).hasDerivAt t).continuousAt).comp continuous_subtype_val).subtype_mk _
      source' := Subtype.ext (relatorEdge_ends hj l).1
      target' := Subtype.ext (relatorEdge_ends hj l).2 }
  have hmE : ∀ l (t : I), (m (E l t) : S.carrier) =
      P (basePath (moebius (markedGenerator h ((surfaceWord g).get l).1) Complex.I)
        (cond ((surfaceWord g).get l).2 (t : ℝ) (1 - t))) := fun l t =>
    (congrArg P ((hρe _ (hedge l t)).trans (hrel l t))).trans ((apply_eq_iff hP
      (moebius_mem _ ((isEdge_basePath _).mem _)) ((isEdge_basePath _).mem _)).2 ⟨_, rfl⟩)
  have hE : ∀ l, (τ.comap m).toFun (E l) = cond ((surfaceWord g).get l).2
      (τ.toFun (b ((surfaceWord g).get l).1))
      (τ.toFun (b ((surfaceWord g).get l).1))⁻¹ := fun l => by
    have h1 := hmE l
    revert h1
    cases ((surfaceWord g).get l).2 <;> intro h1
    · rw [cond_false, ← PathTransport.toFun_symm]
      exact τ.toFun_congr ((E l).map m.continuous) _ fun t =>
        Subtype.ext ((h1 t).trans (hb _ (unitInterval.symm t)).symm)
    · exact τ.toFun_congr ((E l).map m.continuous) _ fun t =>
        Subtype.ext ((h1 t).trans (hb _ t).symm)
  obtain ⟨k, hk, hk'⟩ := exists_zpow_of_circles (τ.comap m) hz hf hf0 hcirc (V := V)
    (n := (surfaceWord g).length)
    (Subtype.ext (by simp [V, relatorCorner, relatorPrefix_zero, relatorPrefix_length])) E
    (A := fun l => FreeGroup.lift (fun x => τ.toFun (b x)) (FreeGroup.mk ((surfaceWord g).take l)))
    (map_one _) fun l => by
      rw [hE, List.take_succ_eq_append_getElem l.2, ← FreeGroup.mul_mk, map_mul]
      congr 1
      simp
  have h1 := sum_logChange_relatorEdge hg hh hj hp hr hball hfar' (S := T) fun l w hw =>
    hT w (Metric.closedBall_subset_closedBall hR.le (hK (mem_iUnion.2 ⟨l, hw⟩)))
  have h2 : ∑ l, pathLogChange f (E l) = 2 * Real.pi * Complex.I := by
    rw [← h1]
    refine Finset.sum_congr rfl fun l _ => (hlog _).trans (Finset.sum_congr rfl fun γ _ => ?_)
    exact congrArg logChange (funext fun t => by rw [← hρe _ (hedge l t)]; rfl)
  rw [h2] at hk'
  have hk1 : k = 1 := by
    have := mul_right_cancel₀ two_pi_I_ne_zero ((one_mul _).trans hk')
    exact_mod_cast this.symm
  rw [hk1, zpow_one, List.take_length] at hk
  exact hk

end LaszloTransport
