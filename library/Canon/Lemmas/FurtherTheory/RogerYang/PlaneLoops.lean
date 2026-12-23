/-
Trivial loops and loops around punctures, read on the surface.
-/
import Canon.Lemmas.FurtherTheory.RogerYang.PlaneCurves
import Canon.Lemmas.Skein.DiagramLoop
import Canon.Lemmas.Skein.RogerYang.ClassicalLimit

/-!
# Trivial loops and loops around punctures

A loop of a surface that bounds a disc without punctures is `-2` in the classical limit, and a loop
that bounds a disc with one puncture is `2`.  These are the last two relations of the algebra of
curves of Roger and Yang, for loops that lie on the surface.  The loop shrinks in its disc, around
the puncture if there is one, to a small round loop, and the ring over this one can be laid flat.

## Main definitions and results

* `FurtherTheory.RogerYang.Multicurve.BoundsDisc o γ P`: the multicurve `γ` is one loop and bounds a
  disc whose punctures are the points of `P`.
* `FurtherTheory.RogerYang.ForgetsHeights.mk_trivialLoop`: a trivial loop is `-2`.
* `FurtherTheory.RogerYang.ForgetsHeights.mk_punctureLoop`: a loop around a puncture is `2`.
-/

open scoped Manifold ContDiff
open Set Metric Skein Skein.KRel Skein.RogerYang

noncomputable section

namespace FurtherTheory.RogerYang

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] {V : Set Sbar} {o : Manifold.Orientation (𝓡 2) Sbar}
  {ψ : EuclideanSpace ℝ (Fin 2) → Sbar} {w : EuclideanSpace ℝ (Fin 2)} {ρ : ℝ}

/-! ### Round loops -/

/-- The unit circle, with period `1`. -/
def circlePoint (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t)]

theorem contDiff_circlePoint : ContDiff ℝ ∞ circlePoint := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i <;> simp only [circlePoint] <;> simp <;> fun_prop

theorem norm_circlePoint (t : ℝ) : ‖circlePoint t‖ = 1 := by
  simp [circlePoint, EuclideanSpace.norm_eq, Fin.sum_univ_two]

theorem exists_int_of_circlePoint_eq {t t' : ℝ} (h : circlePoint t = circlePoint t') :
    ∃ z : ℤ, t' = t + z := by
  have h0 := congrArg (· 0) h
  have h1 := congrArg (· 1) h
  simp only [circlePoint] at h0 h1
  exact (tiltedBand_eq_imp (a := 0) (t := 0) (t' := 0) (by simp) (by simp) (by
    simp_all [tiltedBand])).2

theorem range_circlePoint : range circlePoint = sphere 0 1 := by
  refine Subset.antisymm ?_ fun x hx => ?_
  · rintro _ ⟨t, rfl⟩
    exact mem_sphere_zero_iff_norm.2 (norm_circlePoint t)
  · have hx' : x 0 ^ 2 + x 1 ^ 2 = 1 := by
      have := congrArg (· ^ 2) (mem_sphere_zero_iff_norm.1 hx)
      simpa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] using this
    obtain ⟨i, t, s, -, e⟩ := bandSet_tiltedBand_pi_div_two.superset
      (show (!₂[3 / 2 * x 0, 3 / 2 * x 1, 0] : EuclideanSpace ℝ (Fin 3)) ∈ _ from
        ⟨by simp; linarith, by simp⟩)
    replace e := (tiltedBand_pi_div_two (t, s)).symm.trans e
    have h0 := congrArg (· 0) e
    have h1 := congrArg (· 1) e
    refine ⟨t, ?_⟩
    ext k
    fin_cases k
    · simpa [circlePoint] using h0
    · simpa [circlePoint] using h1

theorem deriv_circle_ne_zero (hρ : ρ ≠ 0) (t : ℝ) :
    deriv (fun t => w + ρ • circlePoint t) t ≠ 0 := by
  intro h
  have hd : HasDerivAt (fun t => w + ρ • circlePoint t) 0 t := by
    rw [← h]
    exact ((contDiff_const.add (contDiff_circlePoint.const_smul ρ)).differentiable
      (by simp) t).hasDerivAt
  have hi : ∀ i : Fin 2, HasDerivAt (fun t => (w + ρ • circlePoint t) i) 0 t := fun i => by
    exact ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t hd).congr_deriv
      (map_zero _)
  have h0 := (((((hasDerivAt_id' t).const_mul (2 * Real.pi)).cos).const_mul ρ).const_add
    (w 0)).unique (by simpa [circlePoint] using hi 0)
  have h1 := (((((hasDerivAt_id' t).const_mul (2 * Real.pi)).sin).const_mul ρ).const_add
    (w 1)).unique (by simpa [circlePoint] using hi 1)
  have hπ := Real.pi_ne_zero
  simp [hρ, hπ] at h0 h1
  simpa [h0, h1] using Real.cos_sq_add_sin_sq (2 * Real.pi * t)

theorem closedBall_subset_standardDisc :
    closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ⊆ standardDisc :=
  fun x hx k => abs_le.1 (((PiLp.norm_apply_le x k).trans (mem_closedBall_zero_iff.1 hx)).trans
    (by norm_num))

theorem norm_circle_le (hρ : 0 ≤ ρ) (h : ‖w‖ + ρ ≤ 1) (t : ℝ) :
    w + ρ • circlePoint t ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  rw [mem_closedBall_zero_iff]
  refine (norm_add_le _ _).trans ?_
  rwa [norm_smul, norm_circlePoint, mul_one, Real.norm_of_nonneg hρ]

/-- A round loop around the point `w` of the disc `ψ`. -/
def discLoop (ψ : EuclideanSpace ℝ (Fin 2) → Sbar) (w : EuclideanSpace ℝ (Fin 2)) (ρ : ℝ)
    (_ : Fin 1 ⊕ Fin 0) (t : ℝ) : Sbar :=
  ψ (w + ρ • circlePoint t)

theorem isShadow_discLoop (hψ : IsOrientedDisc o ψ) (hρ : ρ ≠ 0)
    (hV : ∀ t, ψ (w + ρ • circlePoint t) ∉ V) : IsShadow V (discLoop ψ w ρ) := by
  have hc : ContDiff ℝ ∞ fun t => w + ρ • circlePoint t :=
    contDiff_const.add (contDiff_circlePoint.const_smul ρ)
  refine ⟨fun _ => hψ.1.comp hc.contMDiff, fun _ t => ?_, fun _ t h => ?_, fun _ => hV,
    ⟨fun j => j.elim0, fun j => j.elim0, fun j => j.elim0⟩⟩
  · simp [discLoop, circlePoint, mul_add]
  · have h1 := mfderiv_comp t (hψ.1.mdifferentiable (by simp) (w + ρ • circlePoint t))
      (hc.contMDiff.mdifferentiable (by simp) t)
    have h2 := (DFunLike.congr_fun h1 (1 : ℝ)).symm.trans (DFunLike.congr_fun h (1 : ℝ))
    refine deriv_circle_ne_zero (w := w) hρ t
      (Manifold.Orientation.Preserves.injective_mfderiv hψ.2.1 (w + ρ • circlePoint t) ?_)
    rw [← fderiv_apply_one_eq_deriv, ← mfderiv_eq_fderiv]
    exact h2.trans (map_zero _).symm

theorem multiplePoints_discLoop (hψ : IsOrientedDisc o ψ) (hρ : 0 < ρ) (h : ‖w‖ + ρ ≤ 1) :
    multiplePoints (discLoop ψ w ρ) = ∅ := by
  refine eq_empty_of_forall_notMem ?_
  rintro x ⟨κ, κ', t, -, t', -, e, e', hs⟩
  have h1 := hψ.2.2 (closedBall_subset_standardDisc (norm_circle_le hρ.le h t))
    (closedBall_subset_standardDisc (norm_circle_le hρ.le h t')) (e.trans e'.symm)
  rcases κ with i | j
  · rcases κ' with i' | j'
    · exact hs ⟨congrArg _ (Subsingleton.elim i i'), .inr ⟨rfl, exists_int_of_circlePoint_eq
        (smul_right_injective _ hρ.ne' (add_left_cancel h1))⟩⟩
    · exact j'.elim0
  · exact j.elim0

/-! ### Rings -/

omit [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] in
/-- Curves without multiple points carry a link of constant height. -/
theorem isLift_zero {n m : ℕ} {K : Fin n ⊕ Fin m → ℝ → Sbar} (hK : multiplePoints K = ∅) :
    IsLift K 0 1 :=
  ⟨one_pos, fun _ => contDiff_const, fun _ _ => rfl, fun _ => contDiffOn_const,
    fun κ κ' t ht t' ht' e hs => (hK.subset ⟨κ, κ', t, ht, t', ht', rfl, e.symm, hs⟩).elim⟩

variable [T2Space Sbar] {R : Type*} [CommRing R] {u : V → Rˣ}

/-- The class of a multicurve without multiple points depends on its points alone. -/
theorem ForgetsHeights.mk_link_eq_of_image (hw : ForgetsHeights o R u) {γ γ' : Multicurve V}
    (h : multiplePoints γ.curve = ∅) (h' : multiplePoints γ'.curve = ∅)
    (e : ⋃ κ, γ.curve κ '' coreDom κ = ⋃ κ, γ'.curve κ '' coreDom κ) :
    ClassicalLimit.mk o R u γ.link = ClassicalLimit.mk o R u γ'.link := by
  rw [← hw.mk_link γ (isLift_zero h), ← hw.mk_link γ' (isLift_zero h')]
  refine congrArg _ (Subtype.ext (Set.ext fun p => ?_))
  have key : ∀ {γ : Multicurve V} (h : IsLift γ.curve 0 1), p ∈ (h.link γ.isShadow).1 ↔
      p.1 ∈ ⋃ κ, γ.curve κ '' coreDom κ ∧ p.2 ∈ Icc (-1 : ℝ) 1 := fun {γ} h => by
    rw [h.mem_link γ.isShadow, mem_iUnion]
    constructor
    · rintro ⟨κ, t, ht, y, hy, rfl⟩
      exact ⟨⟨κ, t, ht, rfl⟩, by simpa using hy⟩
    · rintro ⟨⟨κ, t, ht, e⟩, hp⟩
      exact ⟨κ, t, ht, p.2, hp, Prod.ext e.symm (by simp)⟩
  rw [key, key, e]

/-- **A ring in a ball may be laid flat.** -/
theorem exists_flatRing {φ : EuclideanSpace ℝ (Fin 3) → Sbar × ℝ}
    (hφ : IsOrientedBall (thickenedOrientation o) φ)
    (hA : ∀ p ∈ standardBall, (φ p).1 ∈ V → p 0 = 0 ∧ p 1 = 0) :
    ∃ L L' : Link V, LinkClass.mk L = LinkClass.mk L' ∧ L'.1 = φ '' standardAnnulus ∧
      IsLinkParam V (fun _ : Fin 1 => φ ∘ tiltedBand (Real.pi / 2)) (Fin.elim0 : Fin 0 → _) ∧
      L.1 = bandSystemSet (fun _ : Fin 1 => φ ∘ tiltedBand (Real.pi / 2))
        (Fin.elim0 : Fin 0 → ℝ × ℝ → Sbar × ℝ) := by
  have hring : ∀ θ, IsLinkParam V (fun _ : Fin 1 => φ ∘ tiltedBand θ)
      (Fin.elim0 : Fin 0 → ℝ × ℝ → Sbar × ℝ) := fun θ => by
    refine ⟨SkeinModule.isBandFamily_comp_tiltedBand hφ θ, ?_, fun j => j.elim0, fun j => j.elim0,
      fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, by simp [arcBandSet]⟩
    rintro _ ⟨i, s, t, ht, rfl⟩ hV
    obtain ⟨h0, h1⟩ := hA _ (tiltedBand_mem_standardBall θ ht) hV
    have hr := one_le_tiltedBand_radius (a := θ) ht
    have e0 : (3 / 2 + t / 2 * Real.cos θ) * Real.cos (2 * Real.pi * s) = 0 := h0
    have e1 : (3 / 2 + t / 2 * Real.cos θ) * Real.sin (2 * Real.pi * s) = 0 := h1
    rcases mul_eq_zero.1 e0 with e0 | e0
    · linarith
    rcases mul_eq_zero.1 e1 with e1 | e1
    · linarith
    simpa [e0, e1] using Real.cos_sq_add_sin_sq (2 * Real.pi * s)
  refine ⟨⟨_, 1, 0, _, _, hring (Real.pi / 2), rfl⟩, ⟨_, 1, 0, _, _, hring 0, rfl⟩,
    Quot.sound ⟨1, 0, fun u _ => φ ∘ tiltedBand ((1 - u) * (Real.pi / 2)), fun _ => Fin.elim0,
      ⟨fun _ => ?_, fun j => j.elim0⟩, fun u _ => hring _, by simp, by simp⟩, ?_,
    hring (Real.pi / 2), rfl⟩
  · have h0 : ContDiff ℝ ∞ (fun q : ℝ × ℝ × ℝ => ((1 - q.1) * (Real.pi / 2), q.2)) := by
      fun_prop
    exact hφ.1.comp (contDiff_tiltedBand.comp h0).contMDiff
  · exact (bandSystemSet_fin_zero_right ..).trans
      ((bandSet_comp φ fun _ : Fin 1 => tiltedBand 0).trans (by rw [bandSet_tiltedBand_zero]))

omit [T2Space Sbar] in
/-- A smaller disc in a disc. -/
theorem isOrientedDisc_add_smul (hψ : IsOrientedDisc o ψ) {l : ℝ} (h0 : 0 < l)
    (hl : ∀ x ∈ standardDisc, w + l • x ∈ standardDisc) :
    IsOrientedDisc o fun x => ψ (w + l • x) := by
  have hc : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 2) => w + l • x :=
    contDiff_const.add (contDiff_id.const_smul _)
  refine ⟨hψ.1.comp hc.contMDiff,
    hψ.2.1.comp (fun z => Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_)
      (hψ.1.mdifferentiable (by simp)) (hc.contMDiff.mdifferentiable (by simp)),
    fun x hx y hy e => smul_right_injective _ h0.ne'
      (add_left_cancel (hψ.2.2 (hl x hx) (hl y hy) e))⟩
  have hf : fderiv ℝ (fun x : EuclideanSpace ℝ (Fin 2) => w + l • x) z =
      l • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) :=
    (((hasFDerivAt_id z).const_smul l).const_add w).fderiv
  rw [hf, ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_smul, LinearMap.det_smul,
    ContinuousLinearMap.coe_id, LinearMap.det_id, finrank_euclideanSpace_fin]
  positivity

/-- **A loop that bounds a disc is a small flat ring** around any point of the disc, if no other
point of the disc is a puncture. -/
theorem ForgetsHeights.exists_flatRing (hw : ForgetsHeights o R u) {γ : Multicurve V}
    (hm : multiplePoints γ.curve = ∅) (hψ : IsOrientedDisc o ψ)
    (hγ : ⋃ κ, γ.curve κ '' coreDom κ = ψ '' sphere 0 1) (hw1 : ‖w‖ < 1)
    (hV : ∀ x ∈ closedBall 0 1, ψ x ∈ V → x = w) :
    ∃ (L : Link V) (l : ℝ), 0 < l ∧ (∀ x ∈ standardDisc, w + l • x ∈ closedBall 0 1) ∧
      ClassicalLimit.mk o R u γ.link = ClassicalLimit.mk o R u L ∧
      IsOrientedBall (thickenedOrientation o) (diagramChart (fun x => ψ (w + l • x)) id) ∧
      L.1 = diagramChart (fun x => ψ (w + l • x)) id '' standardAnnulus := by
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = (1 - ‖w‖) / 3 := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  have hl0 : 0 < 2 / 3 * δ := by positivity
  have hl : ∀ x ∈ standardDisc,
      w + (2 / 3 * δ) • x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    intro x hx
    have h1 : ‖x‖ ≤ 9 / 2 := by
      refine abs_le_of_sq_le_sq' ?_ (by norm_num) |>.2
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
        sq_abs]
      nlinarith [(hx 0).1, (hx 0).2, (hx 1).1, (hx 1).2]
    rw [mem_closedBall_zero_iff]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg hl0.le]
    nlinarith
  -- the loop shrinks around `w`
  let K : ℝ → Fin 1 ⊕ Fin 0 → ℝ → Sbar := fun u => discLoop ψ (u • w) (1 - u + u * δ)
  have hρ : ∀ u ∈ Icc (0 : ℝ) 1, 0 < 1 - u + u * δ ∧ ‖u • w‖ + (1 - u + u * δ) ≤ 1 ∧
      (1 - u) * ‖w‖ < 1 - u + u * δ := by
    intro u hu
    rw [norm_smul, Real.norm_of_nonneg hu.1]
    have h1 := mul_nonneg hu.1 hδ0.le
    have h2 := norm_nonneg w
    have h3 : (1 - u) * ‖w‖ < 1 - u + u * δ := by
      rcases hu.1.eq_or_lt with rfl | h0
      · simpa using hw1
      · nlinarith [mul_pos h0 hδ0, mul_nonneg (sub_nonneg.2 hu.2) (sub_nonneg.2 hw1.le)]
    exact ⟨(mul_nonneg (sub_nonneg.2 hu.2) h2).trans_lt h3, by nlinarith [hu.1], h3⟩
  have hK : IsCurveFamily V K := by
    refine ⟨fun κ => ?_, fun u hu => isShadow_discLoop hψ (hρ u hu).1.ne' fun t ht => ?_,
      fun u hu => (multiplePoints_discLoop hψ (hρ u hu).1 (hρ u hu).2.1) ▸ finite_empty⟩
    · exact (hψ.1.comp (ContDiff.contMDiff (((contDiff_fst.smul contDiff_const).add
        (((contDiff_const.sub contDiff_fst).add (contDiff_fst.mul contDiff_const)).smul
          (contDiff_circlePoint.comp contDiff_snd)))))).contMDiffOn
    · have h1 := hV _ (norm_circle_le (hρ u hu).1.le (hρ u hu).2.1 t) ht
      have h2 : (1 - u + u * δ) • circlePoint t = (1 - u) • w := by
        rw [sub_smul, one_smul, eq_sub_iff_add_eq, add_comm, h1]
      have h3 := congrArg norm h2
      rw [norm_smul, norm_smul, norm_circlePoint, Real.norm_of_nonneg (hρ u hu).1.le,
        Real.norm_of_nonneg (sub_nonneg.2 hu.2), mul_one] at h3
      exact (hρ u hu).2.2.ne h3.symm
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  -- the ring over the small loop
  have hφ : IsOrientedBall (thickenedOrientation o)
      (diagramChart (fun x => ψ (w + (2 / 3 * δ) • x)) id) :=
    (isOrientedDisc_add_smul hψ hl0 fun x hx =>
      closedBall_subset_standardDisc (hl x hx)).isOrientedBall_diagramChart
        ⟨contDiff_id, fun z => by simp⟩
  obtain ⟨L, L', hLL', hL', hP, hL⟩ := RogerYang.exists_flatRing (V := V) hφ fun p hp hpV => by
    have h2 := hV _ (hl !₂[p 0, p 1] fun k => by
      fin_cases k
      exacts [abs_le.1 (hp 0), abs_le.1 (hp 1)]) hpV
    have h3 := (smul_eq_zero.1 (add_eq_left.1 h2)).resolve_left hl0.ne'
    exact ⟨by simpa using congrArg (· 0) h3, by simpa using congrArg (· 1) h3⟩
  refine ⟨L', 2 / 3 * δ, hl0, hl, ?_, hφ, hL'⟩
  calc ClassicalLimit.mk o R u γ.link
      = ClassicalLimit.mk o R u (hK.multicurve ⟨0, h0⟩).link := by
        refine hw.mk_link_eq_of_image hm
          (multiplePoints_discLoop hψ (hρ 0 h0).1 (hρ 0 h0).2.1) (hγ.trans ?_)
        ext x
        simp only [← range_circlePoint, mem_iUnion, mem_image, mem_range, exists_exists_eq_and]
        constructor
        · rintro ⟨t, rfl⟩
          exact ⟨.inl (0 : Fin 1), t, trivial, by simp [IsCurveFamily.multicurve, K, discLoop]⟩
        · rintro ⟨i, t, -, rfl⟩
          exact ⟨t, by simp [IsCurveFamily.multicurve, K, discLoop]⟩
    _ = ClassicalLimit.mk o R u (hK.multicurve ⟨1, h1⟩).link := hw.mk_link_eq_of_family hK _ _
    _ = ClassicalLimit.mk o R u L := by
        refine (hw.mk_eq (hK.multicurve ⟨1, h1⟩) hP hL (fun i s t _ => ?_) fun j => j.elim0).symm
        show ψ (w + (2 / 3 * δ) • !₂[tiltedBand (Real.pi / 2) (s, t) 0,
          tiltedBand (Real.pi / 2) (s, t) 1]) = ψ ((1 : ℝ) • w + (1 - 1 + 1 * δ) • circlePoint s)
        refine congrArg ψ ?_
        rw [tiltedBand_pi_div_two]
        ext k
        fin_cases k <;> simp [circlePoint] <;> ring
    _ = ClassicalLimit.mk o R u L' := by rw [ClassicalLimit.mk, hLL', ClassicalLimit.mk]

/-! ### The two relations -/

/-- The multicurve `γ` is one loop without double points and bounds a disc of the surface: it runs
along the boundary of the image of the closed unit disc of the plane under a chart `ψ`.  The
punctures in this disc are the points of `P`. -/
def Multicurve.BoundsDisc (o : Manifold.Orientation (𝓡 2) Sbar) (γ : Multicurve V) (P : Set Sbar) :
    Prop :=
  γ.n = 1 ∧ γ.m = 0 ∧ multiplePoints γ.curve = ∅ ∧
    ∃ ψ : EuclideanSpace ℝ (Fin 2) → Sbar, IsOrientedDisc o ψ ∧
      ⋃ κ, γ.curve κ '' coreDom κ = ψ '' sphere 0 1 ∧ ψ '' closedBall 0 1 ∩ V = P

/-- **A trivial loop is `-2`.** -/
theorem ForgetsHeights.mk_trivialLoop (hw : ForgetsHeights o R u) {γ : Multicurve V}
    (h : γ.BoundsDisc o ∅) : ClassicalLimit.mk o R u γ.link = -2 := by
  obtain ⟨-, -, hm, ψ, hψ, hγ, hV⟩ := h
  have hV' : ∀ x ∈ closedBall 0 1, ψ x ∉ V := fun x hx hx' =>
    (hV.subset ⟨mem_image_of_mem ψ hx, hx'⟩).elim
  obtain ⟨L, l, -, hl, e, hφ, hL⟩ := hw.exists_flatRing hm hψ hγ (w := 0) (by simp)
    fun x hx hx' => absurd hx' (hV' x hx)
  have hT : IsTrivialLoopUnion o (Link.empty V) L := ⟨_, hφ, fun p hp => hV' _ (hl _ fun k => by
    fin_cases k
    exacts [abs_le.1 (hp 0), abs_le.1 (hp 1)]), disjoint_empty _, hL.trans (empty_union _).symm⟩
  obtain ⟨f, hf⟩ := ClassicalLimit.exists_linearEquiv_skeinModule o R u
  have h0 := (Submodule.Quotient.mk_eq_zero (Submodule.span R (relators o R (1 : Rˣ) u))).2
    (Submodule.subset_span (.inl (.inr ⟨_, L, hT, rfl⟩)))
  rw [Submodule.Quotient.mk_add, Submodule.Quotient.mk_smul, add_eq_zero_iff_eq_neg, inv_one,
    one_pow, Units.val_one, one_add_one_eq_two, ← neg_smul] at h0
  have h1 : ClassicalLimit.mk o R u L = (-2 : R) • ClassicalLimit.mk o R u (Link.empty V) :=
    f.injective (by rw [map_smul, hf, hf]; exact h0)
  rw [e, h1, ClassicalLimit.mk_empty, neg_smul, Algebra.smul_def, mul_one, map_ofNat]

/-- **A loop around a puncture is `2`.** -/
theorem ForgetsHeights.mk_punctureLoop (hw : ForgetsHeights o R u) {γ : Multicurve V} {v : V}
    (h : γ.BoundsDisc o {v.1}) : ClassicalLimit.mk o R u γ.link = 2 := by
  obtain ⟨-, hγm, hm, ψ, hψ, hγ, hV⟩ := h
  obtain ⟨⟨w, hw1, hwv⟩, -⟩ := hV.superset rfl
  have hinj : ∀ x ∈ closedBall 0 1, ψ x ∈ V → x = w := fun x hx hx' =>
    hψ.2.2 (closedBall_subset_standardDisc hx) (closedBall_subset_standardDisc hw1)
      (Eq.trans (hV.subset ⟨mem_image_of_mem ψ hx, hx'⟩) hwv.symm)
  have hw2 : ‖w‖ < 1 := by
    refine (mem_closedBall_zero_iff.1 hw1).lt_of_ne fun hw2 => ?_
    obtain ⟨κ, t, ht, e⟩ := mem_iUnion.1 (hγ.superset ⟨w, mem_sphere_zero_iff_norm.2 hw2, rfl⟩)
    rcases κ with i | j
    · exact γ.isShadow.notMem i t (e ▸ hwv ▸ v.2)
    · exact (hγm ▸ j).elim0
  obtain ⟨L, l, hl0, hl, e, hφ, hL⟩ := hw.exists_flatRing hm hψ hγ hw2 hinj
  have hdisc : ∀ p ∈ standardBall, (!₂[p 0, p 1] : EuclideanSpace ℝ (Fin 2)) ∈ standardDisc :=
    fun p hp k => by
      fin_cases k
      exacts [abs_le.1 (hp 0), abs_le.1 (hp 1)]
  have hT : IsPunctureLoopUnion o v.1 (Link.empty V) L := by
    refine ⟨_, ⟨hφ, fun q => ψ (w + l • !₂[q.1, q.2]), id, strictMono_id, ?_, fun p => rfl,
      fun p hp => ⟨fun hp' => ?_, fun hp' => ?_⟩⟩, disjoint_empty _, hL.trans (empty_union _).symm⟩
    · rw [← hwv]
      refine congrArg ψ ?_
      ext k
      fin_cases k <;> simp
    · have h2 := (smul_eq_zero.1 (add_eq_left.1 (hinj _ (hl _ (hdisc p hp)) hp'))).resolve_left
        hl0.ne'
      exact ⟨by simpa using congrArg (· 0) h2, by simpa using congrArg (· 1) h2⟩
    · have h2 : (!₂[p 0, p 1] : EuclideanSpace ℝ (Fin 2)) = 0 := by
        ext k
        fin_cases k <;> simp [hp'.1, hp'.2]
      show ψ (w + l • !₂[p 0, p 1]) ∈ V
      rw [h2, smul_zero, add_zero, hwv]
      exact v.2
  obtain ⟨f, hf⟩ := ClassicalLimit.exists_linearEquiv_skeinModule o R u
  have h0 := (Submodule.Quotient.mk_eq_zero (Submodule.span R (relators o R (1 : Rˣ) u))).2
    (Submodule.subset_span (.inr ⟨v, _, L, hT, rfl⟩))
  rw [Submodule.Quotient.mk_sub, Submodule.Quotient.mk_smul, sub_eq_zero, inv_one, one_pow,
    Units.val_one, one_add_one_eq_two] at h0
  have h1 : ClassicalLimit.mk o R u L = (2 : R) • ClassicalLimit.mk o R u (Link.empty V) :=
    f.injective (by rw [map_smul, hf, hf]; exact h0)
  rw [e, h1, ClassicalLimit.mk_empty, Algebra.smul_def, mul_one, map_ofNat]

end FurtherTheory.RogerYang
