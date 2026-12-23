/-
The coordinate of the strip on the bigon, as a function on the suspension.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.Coordinates
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.LeavingDiscs
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Dots.Sign
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Means.AtCentre
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.PoleCutOut

/-!
# The place of a pole over the bigon

The coordinate of the strip on the bigon is holomorphic near the bigon without its corners.  Along a
disc of the suspension over the bigon of the second plane it is the coordinate of the strip, moved
by a real time.  So the discs with one pole over the bigon are cut out by three conditions.

## Main definitions

* `SeidelSmith.bigonDomain`: the points of the plane where the coordinate is holomorphic.

## Main results

* `SeidelSmith.bigonCoordinate_planeBigon`: the coordinate along the bigon.
* `SeidelSmith.IsSheared.isPoleFunction`, `SeidelSmith.IsSheared.isPlaceFunction`: pole functions
  and the place on the suspension.
* `SeidelSmith.IsSuspension.bigonPlace_eq`: the place of a disc over the bigon of the second plane.
* `SeidelSmith.IsSuspension.exists_isGermOff_level`: the conditions near a disc with one pole.
* `SeidelSmith.IsSuspension.isCutOut_poleSections`: the discs with one pole are cut out.
-/

open Set Metric Filter HeegaardFloer FloerAnalysis FarFloer.Sutured
open scoped Manifold ContDiff Topology

noncomputable section

namespace SeidelSmith

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined

/-- The points of the plane where the coordinate of the strip is holomorphic. -/
def bigonDomain : Set puncturedPlane :=
  {ζ | ζ.1 0 ≠ -1 ∧ (1 - ζ.1 0) / (1 + ζ.1 0) ∈ Complex.slitPlane}

theorem hasDerivAt_bigonCoordinate {z : ℂ} (h : z ≠ -1)
    (hz : (1 - z) / (1 + z) ∈ Complex.slitPlane) : ∃ c ≠ 0, HasDerivAt (fun z : ℂ =>
      1 - 2 * Complex.I / Real.pi * Complex.log ((1 - z) / (1 + z))) c z := by
  have h1 : 1 + z ≠ 0 := fun h0 => h (by linear_combination h0)
  have h2 := (((hasDerivAt_id z).const_sub 1).div ((hasDerivAt_id z).const_add 1) h1)
  have h3 := ((h2.clog hz).const_mul (2 * Complex.I / Real.pi)).const_sub 1
  have h4 : 1 - z ≠ 0 := fun h0 => Complex.slitPlane_ne_zero hz (by rw [h0, zero_div])
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  refine ⟨4 * Complex.I / (Real.pi * ((1 + z) * (1 - z))), ?_, h3.congr_deriv ?_⟩
  · simp [h1, h4, hπ]
  · simp only [id, Pi.div_apply]
    field_simp
    ring

theorem isOpen_bigonDomain : IsOpen bigonDomain := by
  have h1 : IsOpen {z : ℂ | z ≠ -1} := isOpen_compl_singleton
  have h2 : ContinuousOn (fun z : ℂ => (1 - z) / (1 + z)) {z : ℂ | z ≠ -1} :=
    (by fun_prop : Continuous fun z : ℂ => 1 - z).continuousOn.div
      (by fun_prop : Continuous fun z : ℂ => 1 + z).continuousOn
        fun z hz h0 => hz (by linear_combination h0)
  exact (h2.isOpen_inter_preimage h1 Complex.isOpen_slitPlane).preimage continuous_coordinate

/-- The coordinate of the strip is smooth near the bigon without its corners. -/
theorem contMDiffOn_bigonCoordinate :
    ContMDiffOn 𝓘(ℝ, Fin 1 → ℂ) 𝓘(ℝ, ℂ) ∞ bigonCoordinate bigonDomain := fun ζ hζ => by
  have h1 : 1 + ζ.1 0 ≠ 0 := fun h0 => hζ.1 (by linear_combination h0)
  have h2 : ContDiffAt ℂ ∞ (fun z : ℂ => (1 - z) / (1 + z)) (ζ.1 0) :=
    (contDiffAt_const.sub contDiffAt_id).div (contDiffAt_const.add contDiffAt_id) h1
  have h3 := contDiffAt_const (c := (1 : ℂ)).sub (contDiffAt_const (c :=
    2 * Complex.I / Real.pi).mul ((Complex.contDiffAt_log hζ.2).comp (ζ.1 0) h2))
  exact ((h3.restrict_scalars ℝ).contMDiffAt.comp ζ
    contMDiff_coordinate.contMDiffAt).contMDiffWithinAt

/-- The derivative of the coordinate of the strip is a complex number. -/
theorem exists_derivAt_bigonCoordinate {ζ : puncturedPlane} (hζ : ζ ∈ bigonDomain) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ v : Fin 1 → ℂ, derivAt bigonCoordinate ζ v = c * v 0 := by
  obtain ⟨c, hc, h⟩ := hasDerivAt_bigonCoordinate hζ.1 hζ.2
  have h1 := (h.hasFDerivAt.restrictScalars ℝ).comp (ζ : Fin 1 → ℂ)
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℂ) 0).hasFDerivAt
  have h2 := mfderiv_comp_opens_val (E := Fin 1 → ℂ) puncturedPlane (fun w : Fin 1 → ℂ =>
    1 - 2 * Complex.I / Real.pi * Complex.log ((1 - w 0) / (1 + w 0))) ζ
  refine ⟨c, hc, fun v => (DFunLike.congr_fun (h2.trans (mfderiv_eq_fderiv.trans h1.fderiv))
    v).trans (mul_comm (v 0) c)⟩

/-- Along the bigon the coordinate is that of the strip. -/
theorem bigonCoordinate_planeBigon {q : ℝ × ℝ} (hq : q ∈ HeegaardFloer.strip) :
    stripForm planeBigon q ∈ bigonDomain ∧
      bigonCoordinate (stripForm planeBigon q) = q.1 + q.2 * Complex.I := by
  set E := Orientation.halfExp (Orientation.endCoord q) with hE
  have hE1 : 1 + E ≠ 0 := Orientation.one_add_halfExp_ne_zero hq
  have h1 : (stripForm planeBigon q).1 0 = (1 - E) / (1 + E) := by
    have h2 := congrFun (Orientation.bigonMap_stripPoint hq) 0
    rw [show stripForm planeBigon q = _ from
      (congrArg (diskExtension planeBigon) (Orientation.stripPoint_eq_stripMap q).symm)]
    exact (congrFun (MaslovTransport.diskExtension_comp (⟨Subtype.val, continuous_subtype_val⟩ :
      C(puncturedPlane, Fin 1 → ℂ)) planeBigon _) 0).symm.trans h2
  have h2 : (1 - (stripForm planeBigon q).1 0) / (1 + (stripForm planeBigon q).1 0) = E := by
    rw [h1, show 1 + (1 - E) / (1 + E) = 2 / (1 + E) by field_simp; ring]
    field_simp
    ring
  have him : (-(Real.pi / 2) * Orientation.endCoord q).im = -(Real.pi / 2 * (1 - q.1)) := by
    simp [Orientation.endCoord]
  have hq1 := hq.1
  have hlog : Complex.log E = -(Real.pi / 2) * Orientation.endCoord q :=
    Complex.log_exp (by rw [him]; nlinarith [Real.pi_pos, hq1.1, hq1.2])
      (by rw [him]; nlinarith [Real.pi_pos, hq1.1, hq1.2])
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  refine ⟨⟨fun h0 => ?_, ?_⟩, ?_⟩
  · rw [h1, div_eq_iff hE1] at h0
    have : (2 : ℂ) = 0 := by linear_combination h0
    norm_num at this
  · rw [h2, Complex.mem_slitPlane_iff_arg, ← Complex.log_im, hlog, him]
    refine ⟨?_, Complex.exp_ne_zero _⟩
    nlinarith [Real.pi_pos, hq1.1, hq1.2]
  · rw [bigonCoordinate, h2, hlog, Orientation.endCoord]
    field_simp
    linear_combination (1 - (q.1 : ℂ)) * Complex.I_sq

/-- A translate of the bigon is the bigon, moved by a time. -/
theorem exists_stripForm_eq_planeBigon {v : C(closedBall (0 : ℂ) 1, puncturedPlane)}
    (hv : IsTranslate planeBigon v) : ∃ c : ℝ, ∀ q ∈ HeegaardFloer.strip,
      stripForm v q = stripForm planeBigon (q.1, q.2 + c) := by
  obtain ⟨c, hc⟩ := Orientation.exists_time_of_isTranslate hv
  refine ⟨c, fun q hq => ?_⟩
  have h := hc q hq
  rwa [Orientation.stripPoint_eq_stripMap, Orientation.stripPoint_eq_stripMap] at h

/-! ### The suspension -/

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {J : PlanePair → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {O : Set X} {O' : Set (X × PlanePair)} {f : X → ℂ}
  {A : EndomorphismPath 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) (X × PlanePair)}

/-- A pole function of all structures of the fibres is one of the structure of the suspension, if
that is their product where the function is defined. -/
theorem IsSheared.isPoleFunction (hA : IsSheared J O' A) (hf : ∀ ζ, IsPoleFunction (J ζ) O f)
    (hO : Disjoint (Prod.fst ⁻¹' O) O') : IsPoleFunction A (Prod.fst ⁻¹' O) (f ∘ Prod.fst) := by
  have h0 := hf (corners (true, true))
  have hfx : ∀ {x}, x ∈ O → MDifferentiableAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) f x := fun hx =>
    (h0.contMDiffOn.contMDiffAt (h0.isOpen.mem_nhds hx)).mdifferentiableAt (by simp)
  refine ⟨⟨h0.isOpen.preimage continuous_fst, h0.contMDiffOn.comp
    (contMDiff_fst.comp contMDiff_ofJoined).contMDiffOn subset_rfl, fun s hs p hp v => ?_⟩,
      h0.isClosed.preimage continuous_fst, fun p hp z => ?_⟩
  · obtain ⟨⟨a, t⟩, rfl⟩ := (joinEquiv d (1 + 1)).surjective v
    rw [hA.eq_product s hs p (disjoint_left.1 hO hp)]
    refine (congrArg (derivAt (f ∘ Prod.fst) p) (shearedMap_joinEquiv _ _ a t)).trans ?_
    refine (derivAt_comp_fst _ _ (hfx hp)).trans ?_
    rw [zero_apply, add_zero]
    exact ((hf p.2).holomorphic s hs p.1 hp a).trans
      (congrArg (Complex.I * ·) (derivAt_comp_fst a t (hfx hp)).symm)
  · obtain ⟨v, hv⟩ := h0.surjective p.1 hp z
    exact ⟨joinEquiv d (1 + 1) (v, 0), (derivAt_comp_fst v 0 (hfx hp)).trans hv⟩

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
theorem contMDiff_secondPlane : ContMDiff 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) 𝓘(ℝ, Fin 1 → ℂ) ∞
    fun p : X × PlanePair => p.2.2 :=
  (contMDiff_snd.comp (contMDiff_ofJoined (M := puncturedPlane) (B := puncturedPlane))).comp
    (contMDiff_snd.comp (contMDiff_ofJoined (M := X) (B := PlanePair)))

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- The derivative of the place. -/
theorem exists_derivAt_bigonPlace {p : X × PlanePair} (hp : p.2.2 ∈ bigonDomain) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ (a : Fin d → ℂ) (t t' : Fin 1 → ℂ),
      derivAt bigonPlace p (joinEquiv d (1 + 1) (a, joinEquiv 1 1 (t, t'))) = c * t' 0 := by
  obtain ⟨c, hc, h⟩ := exists_derivAt_bigonCoordinate hp
  have h1 : MDifferentiableAt 𝓘(ℝ, Fin 1 → ℂ) 𝓘(ℝ, ℂ) bigonCoordinate p.2.2 :=
    (contMDiffOn_bigonCoordinate.contMDiffAt (isOpen_bigonDomain.mem_nhds hp)).mdifferentiableAt
      (by simp)
  have h2 : MDifferentiableAt 𝓘(ℝ, Fin (1 + 1) → ℂ) 𝓘(ℝ, ℂ)
      (fun ζ : PlanePair => bigonCoordinate ζ.2) p.2 :=
    h1.comp p.2 (hasMFDerivAt_joinSnd (d := 1) p.2).mdifferentiableAt
  exact ⟨c, hc, fun a t t' => ((derivAt_comp_snd a _ h2).trans (derivAt_comp_snd t t' h1)).trans
    (h t')⟩

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
theorem contMDiffOn_bigonPlace : ContMDiffOn 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) 𝓘(ℝ, ℂ) ∞
    (bigonPlace (X := X)) {p | p.2.2 ∈ bigonDomain} :=
  contMDiffOn_bigonCoordinate.comp contMDiff_secondPlane.contMDiffOn fun _ hp => hp

/-- The coordinate of the strip on the bigon measures the place of a pole. -/
theorem IsSheared.isPlaceFunction (hA : IsSheared J O' A) (hf : ∀ ζ, IsPoleFunction (J ζ) O f) :
    IsPlaceFunction A (f ∘ Prod.fst) (Prod.fst ⁻¹' O ∩ {p | p.2.2 ∈ bigonDomain}) bigonPlace := by
  have h0 := hf (corners (true, true))
  have hsnd : Continuous fun p : X × PlanePair => p.2.2 := continuous_snd.comp continuous_snd
  refine ⟨⟨(h0.isOpen.preimage continuous_fst).inter (isOpen_bigonDomain.preimage hsnd),
    contMDiffOn_bigonPlace.mono inter_subset_right, fun s hs p hp v => ?_⟩, fun p hp z => ?_⟩
  · obtain ⟨⟨a, t⟩, rfl⟩ := (joinEquiv d (1 + 1)).surjective v
    obtain ⟨⟨t₁, t₂⟩, rfl⟩ := (joinEquiv 1 1).surjective t
    obtain ⟨c, -, h⟩ := exists_derivAt_bigonPlace (d := d) hp.2
    obtain ⟨b, hb⟩ := hA.exists_shear s hs p
    rw [hb]
    refine (congrArg (derivAt bigonPlace p) (shearedMap_joinEquiv _ b a _)).trans ?_
    rw [← joinEquiv_smul]
    refine (h _ (Complex.I • t₁) (Complex.I • t₂)).trans ?_
    refine Eq.trans ?_ (congrArg (Complex.I * ·) (h a t₁ t₂)).symm
    exact mul_left_comm _ _ _
  · obtain ⟨c, hc, h⟩ := exists_derivAt_bigonPlace (d := d) hp.2
    obtain ⟨v, hv⟩ := h0.surjective p.1 hp.1 z.1
    have h1 : MDifferentiableAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) f p.1 :=
      (h0.contMDiffOn.contMDiffAt (h0.isOpen.mem_nhds hp.1)).mdifferentiableAt (by simp)
    exact ⟨joinEquiv d (1 + 1) (v, joinEquiv 1 1 (0, fun _ => c⁻¹ * z.2)),
      Prod.ext ((derivAt_comp_fst v _ h1).trans hv)
        ((h v 0 _).trans (mul_inv_cancel_left₀ hc z.2))⟩

/-! ### Discs over the bigon of the second plane -/

variable {K : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {F : ℝ → X → X} {L₀ L₁ : Set X} {x y : X}
  {u : C(closedBall (0 : ℂ) 1, X × PlanePair)}

/-- Over the bigon of the second plane a disc is constant in the first plane and a translate of the
bigon in the second. -/
theorem IsSuspension.exists_prodMk_bigon (hA : IsSuspension K O' A)
    (hu : IsDiscBetween (restingSet L₀) (movingSet F L₁) A (x, corners (true, false))
      (y, corners (true, true)) u) : ∃ (w : C(closedBall (0 : ℂ) 1, X))
        (v : C(closedBall (0 : ℂ) 1, puncturedPlane)),
      u = w.prodMk ((ContinuousMap.const _ rightCorner).prodMk v) ∧
        IsWhitneyDisk realLine unitCircle leftCorner rightCorner v ∧
          ∀ q ∈ HeegaardFloer.strip,
            stripForm v q = stripForm planeBigon (q.1, q.2 + bigonTime u) := by
  obtain ⟨w, v₀, v, rfl, h₀, h₁⟩ := hA.exists_prodMk hu
  obtain ⟨-, rfl⟩ | ⟨h, -⟩ := disc_corner (b := true) (b' := true) h₀
  swap
  · exact absurd h (by simp)
  obtain ⟨h, -⟩ | ⟨-, -, hv⟩ := disc_corner (b := false) (b' := true) h₁
  · exact absurd h (by simp)
  obtain ⟨c, hc⟩ := exists_stripForm_eq_planeBigon hv
  have htime : bigonTime (w.prodMk ((ContinuousMap.const _ (corner true)).prodMk v)) = c := by
    have h : (stripForm (w.prodMk ((ContinuousMap.const _ (corner true)).prodMk v))
        PointCondition.centre).2.2 = stripForm v PointCondition.centre := by
      unfold stripForm diskExtension
      split <;> rfl
    rw [bigonTime, bigonPlace, h, hc _ PointCondition.centre_mem_strip, (bigonCoordinate_planeBigon
      (q := (_, _ + c)) ⟨PointCondition.centre_mem_strip.1, trivial⟩).2]
    simp [PointCondition.centre]
  exact ⟨w, v, rfl, h₁.isWhitneyDisk, fun q hq => htime ▸ hc q hq⟩

/-- Along a disc over the bigon of the second plane the place is the coordinate of the strip, moved
by the time. -/
theorem IsSuspension.bigonPlace_eq (hA : IsSuspension K O' A)
    (hu : IsDiscBetween (restingSet L₀) (movingSet F L₁) A (x, corners (true, false))
      (y, corners (true, true)) u) {q : ℝ × ℝ} (hq : q ∈ HeegaardFloer.strip) :
    (stripForm u q).2.2 ∈ bigonDomain ∧
      bigonPlace (stripForm u q) = q.1 + (q.2 + bigonTime u) * Complex.I := by
  obtain ⟨w, v, h, -, hv⟩ := hA.exists_prodMk_bigon hu
  have h1 : (stripForm u q).2.2 = stripForm planeBigon (q.1, q.2 + bigonTime u) := by
    rw [← hv q hq, h]
    unfold stripForm diskExtension
    split <;> rfl
  have h2 := bigonCoordinate_planeBigon (q := (q.1, q.2 + bigonTime u)) ⟨hq.1, trivial⟩
  rw [bigonPlace, h1, h2.2]
  exact ⟨h2.1, by push_cast; rfl⟩

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- The time of a disc over the bigon of the second plane is a condition at the centre of the
strip. -/
theorem exists_value_eq_bigonTime (hu : (stripForm u PointCondition.centre).2.2 ∈ bigonDomain) :
    ∃ e : MeanCondition (d + (1 + 1)) (X × PlanePair) 1, e.card = 2 ∧
      e.support ⊆ {PointCondition.centre} ∧ e.IsDefinedAt (stripForm u) ∧
        ∀ v : C(closedBall (0 : ℂ) 1, X × PlanePair), e.value (stripForm v) = ![bigonTime v] := by
  have hs : ∀ p ∈ {p : X × PlanePair | p.2.2 ∈ bigonDomain}, Function.Surjective
      (derivAt (E := Fin (d + (1 + 1)) → ℂ) bigonPlace p) := fun p hp z => by
    obtain ⟨c, hc, h⟩ := exists_derivAt_bigonPlace (d := d) hp
    exact ⟨joinEquiv d (1 + 1) (0, joinEquiv 1 1 (0, fun _ => c⁻¹ * z)),
      (h 0 0 _).trans (mul_inv_cancel_left₀ hc z)⟩
  obtain ⟨e, he, hes, hed, hev⟩ := MeanCondition.exists_atCentre
    (isOpen_bigonDomain.preimage (continuous_snd.comp continuous_snd)) contMDiffOn_bigonPlace hs
      (ContinuousLinearMap.pi fun _ : Fin 1 => Complex.imCLM)
  refine ⟨e, he, hes.subset, (hed _).2 hu, fun v => (hev _).trans (funext fun i => ?_)⟩
  fin_cases i
  rfl

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- So it is a mean for all discs that are near the disc on bounded parts of the strip. -/
theorem exists_isGermOff_bigonTime (hu : (stripForm u PointCondition.centre).2.2 ∈ bigonDomain)
    (D : Set (X × PlanePair)) : ∃ e : MeanCondition (d + (1 + 1)) (X × PlanePair) 1, e.card = 2 ∧
      e.support ⊆ {PointCondition.centre} ∧ e.IsGermOff A D (fun u => ![bigonTime u]) u := by
  obtain ⟨e, he, hes, hed, hev⟩ := exists_value_eq_bigonTime (d := d) hu
  exact ⟨e, he, hes, hed, fun l _ => .of_forall fun v _ => (hev v).symm⟩

/-- **The conditions on a disc over the bigon with one pole** are a mean for all discs that are near
it on bounded parts of the strip and have no pole elsewhere, and the discs of this kind are a level
of them. -/
theorem IsSuspension.exists_isGermOff_level (hA : IsSuspension K O' A)
    (hf : ∀ r, IsPoleFunction (K r) O f) (hO : Disjoint (Prod.fst ⁻¹' O) O') {τ : ℝ}
    {P : Set (ℝ × ℝ)} (hP : IsOpen P) (hu : IsHolomorphicDisk 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) A u)
    (huP : u ∈ poleSections O f τ P)
    (hub : ∀ q ∈ HeegaardFloer.strip, (stripForm u q).2.2 ∈ bigonDomain) :
    ∃ h : MeanCondition (d + (1 + 1)) (X × PlanePair) (2 + 1),
      h.IsGermOff A {p | p ∈ Prod.fst ⁻¹' O ∧ (f ∘ Prod.fst) p = 0} (sectionConditions O f τ) u ∧
        ∀ l, IsNearOff {p | p ∈ Prod.fst ⁻¹' O ∧ (f ∘ Prod.fst) p = 0} u l →
          ∀ᶠ w in l, IsHolomorphicDisk 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) A w →
            (w ∈ poleSections O f τ P ↔ sectionConditions O f τ w = sectionConditions O f τ u) := by
  have h0 : poleSections O f τ P = poleDiscs (Prod.fst ⁻¹' O) (f ∘ Prod.fst) bigonPlace τ P ∩
      {w | ![bigonTime w] = ![bigonTime u]} := by
    ext w
    simp [poleSections, show bigonTime u = 0 from huP.2]
  rw [h0]
  exact (IsSheared.isPlaceFunction hA fun ζ => hf (bend ζ)).exists_isGermOff_level
    (IsSheared.isPoleFunction hA (fun ζ => hf (bend ζ)) hO) hA.isAlmostComplexPath hP hu huP.1
      (fun z r h => ⟨((h.eq_zero_iff z (Ioo_subset_Icc_self h.re_mem)).2 rfl).1,
        hub _ ⟨Ioo_subset_Icc_self h.re_mem, trivial⟩⟩)
          (exists_isGermOff_bigonTime (hub _ PointCondition.centre_mem_strip) _)

variable {x : ↥(L₀ ∩ F 1 '' L₁)} {y : ↥(L₀ ∩ F 0 '' L₁)}
  {φ : WhitneyClass (restingSet L₀) (movingSet F L₁) (cornersEquiv F L₀ L₁ (.inr (.inl x))).1
    (cornersEquiv F L₀ L₁ (.inr (.inr y))).1}

/-- The discs of a class over the bigon of the second plane. -/
theorem IsSuspension.mem_bigonDomain (hA : IsSuspension K O' A)
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) A (restingSet L₀) (movingSet F L₁) _ _ φ)
    {q : ℝ × ℝ} (hq : q ∈ HeegaardFloer.strip) : (stripForm u q).2.2 ∈ bigonDomain :=
  (IsSuspension.bigonPlace_eq hA ((mem_moduliSpace_iff hA.isAlmostComplexPath (Subtype.mem _)
    (Subtype.mem _)).1 hu).1 hq).1

/-- **The discs of the map `poleMap` are cut out** by three conditions. -/
theorem IsSuspension.isCutOut_poleSections (hA : IsSuspension K O' A)
    (hf : ∀ r, IsPoleFunction (K r) O f) (hO : Disjoint (Prod.fst ⁻¹' O) O')
    (hx : ¬(x.1 ∈ O ∧ f x = 0)) (hy : ¬(y.1 ∈ O ∧ f y = 0)) (τ : ℝ) {P : Set (ℝ × ℝ)}
    (hP : IsOpen P) : IsCutOut A φ (sectionConditions O f τ) (poleSections O f τ P ∩
      moduliSpace 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) A (restingSet L₀) (movingSet F L₁) _ _ φ) := by
  have hg := IsSheared.isPlaceFunction hA fun ζ => hf (bend ζ)
  refine hg.isCutOut (IsSheared.isPoleFunction hA (fun ζ => hf (bend ζ)) hO)
    hA.isAlmostComplexPath hx hy hP (C := fun u => ![bigonTime u]) (c := 0) ?_
      (fun u hu z r h => ⟨((h.eq_zero_iff z (Ioo_subset_Icc_self h.re_mem)).2 rfl).1,
        hA.mem_bigonDomain hu.2 ⟨Ioo_subset_Icc_self h.re_mem, trivial⟩⟩)
      fun w hw => exists_isGermOff_bigonTime (hA.mem_bigonDomain hw.2
        PointCondition.centre_mem_strip) _
  ext u
  simp [poleSections]

end SeidelSmith
