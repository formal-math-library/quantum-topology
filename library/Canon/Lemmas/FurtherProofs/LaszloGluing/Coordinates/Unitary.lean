/-
Modifications of flat bundles in `U(N)` by a family of words.
-/
import Canon.Lemmas.FurtherProofs.LaszloGluing.Coordinates.Equation
import Canon.Lemmas.FurtherProofs.LaszloGluing.Coordinates.Loops
import Canon.Lemmas.FurtherProofs.LaszloGluing.Coordinates.Tangent
import Canon.Lemmas.FurtherProofs.LaszloRoute.Modifications

/-!
# Modifications of flat bundles in `U(N)`

A word makes the flat bundle of an irreducible representation in `SU(N)` from another flat bundle.
When the coefficients of the word and the marking of the surface move, the words make the flat
bundles of representations in `U(N)` that depend smoothly on the parameter.

## Main definition

* `LaszloRoute.IsUnitaryGluing`: the matrices of a modification.

## Main result

* `LaszloRoute.exists_unitary_gluing`
-/

noncomputable section

open Complex Filter Set Topology Metric FlatConnection QuantumRep.SUn
open FurtherTheory.Faithful LowDimensionalTopology.TwistedHodge FurtherProofs.LaszloSection
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped ComplexConjugate ContDiff MatrixGroups Matrix.Norms.L2Operator

namespace LaszloRoute

variable {g N : ℕ}

/-- The word `w` makes the flat bundle with the multipliers `V` in `U(N)` from the one with the
multipliers `U`, by the matrices `A` on the half-plane and `B` on the disc of radius `r`. -/
structure IsUnitaryGluing (ι : RelatorGroup g →* SL(2, ℝ))
    (U V : Fin g × Fin 2 → Matrix (Fin N) (Fin N) ℂ) (w : List (RootFactor N)) (r : ℝ)
    (A B : ℂ → Matrix (Fin N) (Fin N) ℂ) : Prop where
  differentiableAt : ∀ z ∈ offMarked ι, DifferentiableAt ℂ A z
  apply_moebius : ∀ x, ∀ z ∈ offMarked ι,
    A (moebius (ι (PresentedGroup.of x)) z) * U x = V x * A z
  differentiableOn : DifferentiableOn ℂ B (ball 0 r)
  eq_mul : ∀ s ∈ ball (0 : ℂ) r, s ≠ 0 → B s = A (I + s) * loopMatrix w s

section Data

variable {h : SurfaceGroupExtension g →* SL(2, ℝ)} {U V : Fin g × Fin 2 → Matrix (Fin N) (Fin N) ℂ}
  {w : List (RootFactor N)} {r : ℝ} {A B : ℂ → Matrix (Fin N) (Fin N) ℂ}

/-- The matrices of a modification in `SU(N)`. -/
theorem IsModificationData.isUnitaryGluing (hg : 2 ≤ g) (hh : IsTeichmullerPoint h)
    (hAB : IsModificationData (mirrorMarking h) U V w r A B) :
    IsUnitaryGluing (mirrorHom h) U V w r A B where
  differentiableAt z hz := by
    have hO := isOpen_offMarked (isProperCocompact_mirrorHom hg hh)
    have hz' := hz
    rw [offMarked_mirrorHom hg hh] at hO hz'
    exact LaszloHitchin.differentiableAt_of_entries fun i j =>
      (hAB.isHolomorphicOffOrbit i j).differentiableAt (hO.mem_nhds hz')
  apply_moebius x z hz := by
    have h1 := hAB.map_generator x ⟨z, hz.1⟩ (by rw [offMarked_mirrorHom hg hh] at hz; exact hz.2)
    rw [mirrorHom_of hg hh]
    exact (congrArg (A · * U x) (moebius_coe _ ⟨z, hz.1⟩)).trans h1
  differentiableOn s hs := (LaszloHitchin.differentiableAt_of_entries fun i j =>
    (hAB.differentiableOn_disc i j).differentiableAt
      (isOpen_ball.mem_nhds hs)).differentiableWithinAt
  eq_mul := hAB.eq_mul

/-- The matrices of a modification in `U(N)` with determinant one. -/
theorem IsUnitaryGluing.isModificationData (hg : 2 ≤ g) (hh : IsTeichmullerPoint h)
    (hAB : IsUnitaryGluing (mirrorHom h) U V w r A B)
    (hA : ∀ z ∈ offMarked (mirrorHom h), (A z).det = 1)
    (hB : ∀ s ∈ ball (0 : ℂ) r, (B s).det = 1) :
    IsModificationData (mirrorMarking h) U V w r A B := by
  have hO := offMarked_mirrorHom hg hh
  refine ⟨fun i j z hz => ?_, fun z hz => hA z (hO ▸ ⟨z.im_pos, hz⟩), fun x z hz => ?_,
    fun i j s hs => ?_, hB, hAB.eq_mul⟩
  · exact (differentiableAt_pi.1 (differentiableAt_pi.1 (hAB.differentiableAt z (hO ▸ hz)) i)
      j).differentiableWithinAt
  · have h1 := hAB.apply_moebius x z (hO ▸ ⟨z.im_pos, hz⟩)
    rw [mirrorHom_of hg hh] at h1
    exact (congrArg (A · * U x) (moebius_coe _ z)).symm.trans h1
  · exact (differentiableAt_pi.1 (differentiableAt_pi.1 (hAB.differentiableOn.differentiableAt
      (isOpen_ball.mem_nhds hs)) i) j).differentiableWithinAt

end Data

/-- A one-sided inverse up to a number is two-sided. -/
theorem mul_eq_smul_one_comm {X Y : Matrix (Fin N) (Fin N) ℂ} {a : ℂ} (ha : a ≠ 0)
    (h : X * Y = a • 1) : Y * X = a • 1 := by
  have h1 : X * (a⁻¹ • Y) = 1 := by rw [mul_smul_comm, h, inv_smul_smul₀ ha]
  have h2 := mul_eq_one_comm.1 h1
  rwa [smul_mul_assoc, inv_smul_eq_iff₀ ha] at h2

/-- Linear combinations of homomorphisms with poles. -/
theorem IsPolarHom.add_sum {ι : RelatorGroup g →* SL(2, ℝ)}
    {U V : Fin g × Fin 2 → Matrix (Fin N) (Fin N) ℂ} {r : ℝ} {n D : ℕ}
    {f₀ g₀ : ℂ → Matrix (Fin N) (Fin N) ℂ} {f g : Fin D → ℂ → Matrix (Fin N) (Fin N) ℂ}
    (h₀ : IsPolarHom ι U V r n f₀ g₀) (h : ∀ k, IsPolarHom ι U V r n (f k) (g k))
    (v : Fin D → ℝ) : IsPolarHom ι U V r n (fun z => f₀ z + ∑ k, v k • f k z)
      fun s => g₀ s + ∑ k, v k • g k s where
  differentiableAt z hz := (h₀.differentiableAt z hz).add
    (DifferentiableAt.fun_sum fun k _ => ((h k).differentiableAt z hz).const_smul (v k))
  apply_moebius x z hz := by
    simp only [add_mul, mul_add, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
      h₀.apply_moebius x z hz, (h _).apply_moebius x z hz]
  differentiableOn := h₀.differentiableOn.add
    (DifferentiableOn.fun_sum fun k _ => (h k).differentiableOn.const_smul (v k))
  eq_smul s hs h0 := by
    simp only [h₀.eq_smul s hs h0, (h _).eq_smul s hs h0, smul_add, Finset.smul_sum]
    exact congrArg _ (Finset.sum_congr rfl fun k _ => smul_comm _ _ _)

/-- The functions on the disc of a family of homomorphisms with poles. -/
theorem IsPolarHomFamily.isHolomorphicFamily {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x₀ : E} {ι : E → RelatorGroup g →* SL(2, ℝ)} {U : Fin g × Fin 2 → Matrix (Fin N) (Fin N) ℂ}
    {V : E → Fin g × Fin 2 → Matrix (Fin N) (Fin N) ℂ} {r : ℝ} {n : ℕ}
    {F G : E → ℂ → Matrix (Fin N) (Fin N) ℂ} (h : IsPolarHomFamily x₀ ι U V r n F G) :
    IsHolomorphicFamily x₀ r G :=
  ⟨h.contDiffAt_disc, h.eventually.mono fun _ hx => hx.differentiableOn⟩

variable [NeZero N] {d : ZMod N} {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]
  [CompleteSpace T] {h : T → SurfaceGroupExtension g →* SL(2, ℝ)} {t₀ : T} {a : Tuple g N}
  {c : ModuliChart g N d} {u₀ : EuclideanSpace ℝ (Fin (moduliDim g N))}
  {L : List ({p : Fin N × Fin N // p.1 ≠ p.2} × ℤ × (T → ℂ))} {r₁ : ℝ}
  {A₀ B₀ : ℂ → Matrix (Fin N) (Fin N) ℂ}

/-- **Modifications by flat bundles in `U(N)`.**  A family of words that makes an irreducible flat
bundle from another one at one parameter makes the bundles of a smooth family of representations in
`U(N)` nearby. -/
theorem exists_unitary_gluing (hg : 2 ≤ g) (hh : ∀ t, IsTeichmullerPoint (h t))
    (hs : ∀ x i j, ContDiffAt ℝ ∞ (fun t => (markedGenerator (h t) x).1 i j) t₀)
    (ha : FreeGroup.lift a (FreeGroup.mk (surfaceWord g)) = (specialUnitaryCentre N d).1)
    (hu : u₀ ∈ c.target) (hL : ∀ f ∈ L, ContDiffAt ℝ ∞ f.2.2 t₀) (hr₁ : 0 < r₁)
    (hAB : IsUnitaryGluing (mirrorHom (h t₀)) (values a) (chartValue c (u₀, 0)) (wordAt L t₀) r₁
      A₀ B₀) (hdet : ∀ s ∈ ball (0 : ℂ) r₁, (B₀ s).det = 1) :
    ∃ (y : T → ChartParam g N) (r : ℝ) (A B : T → ℂ → Matrix (Fin N) (Fin N) ℂ), 0 < r ∧
      y t₀ = (u₀, 0) ∧ ContDiffAt ℝ ∞ y t₀ ∧
      (∀ᶠ t in 𝓝 t₀, IsUnitaryGluing (mirrorHom (h t)) (values a) (chartValue c (y t)) (wordAt L t)
        r (A t) (B t)) ∧
      (∀ z ∈ offMarked (mirrorHom (h t₀)), ContDiffAt ℝ ∞ (fun q : T × ℂ => A q.1 q.2) (t₀, z)) ∧
      ContDiffAt ℝ ∞ (fun q : T × ℂ => B q.1 q.2) (t₀, 0) ∧ (B t₀ 0).det = 1 := by
  obtain ⟨m, Q, P, hQPc, hQPd, hQP⟩ := exists_regular_loop L hL
  obtain ⟨n₀, r₀, hr₀, hext⟩ := exists_isPolarHomFamily ha (c := c) hg hh hs hu
  obtain ⟨r, hrD, hr⟩ := ((eventually_isMarkedDisc_mirrorHom hg (hh t₀)).and
    (Ioo_mem_nhdsGT (lt_min hr₀ hr₁))).exists
  have hr0 := hr.1
  have hrb : ball (0 : ℂ) r ⊆ ball 0 r₁ := ball_subset_ball (hr.2.le.trans (min_le_right _ _))
  set x₀ : T × ChartParam g N := (t₀, u₀, 0) with hx₀
  -- the loops without poles
  let P' : T → ℂ → Matrix (Fin N) (Fin N) ℂ := fun t s => s ^ n₀ • P t s
  have hP'd : ∀ t, Differentiable ℂ (P' t) := fun t => (differentiable_id.pow n₀).smul (hQPd t).2
  have hP' : ∀ t, ∀ s ≠ 0, loopMatrix (wordAt L t) s * P' t s = s ^ (n₀ + m) • 1 ∧
      P' t s * loopMatrix (wordAt L t) s = s ^ (n₀ + m) • 1 := fun t s h0 => by
    have h1 : loopMatrix (wordAt L t) s * P' t s = s ^ (n₀ + m) • 1 := by
      rw [mul_smul_comm, (hQP t s h0).2, smul_smul, pow_add]
    exact ⟨h1, mul_eq_smul_one_comm (pow_ne_zero _ h0) h1⟩
  have hB₀ : DifferentiableOn ℂ B₀ (ball 0 r) := hAB.differentiableOn.mono hrb
  -- the homomorphism at the base point
  have hf₀ : IsPolarHom (mirrorHom (h t₀)) (values a) (chartValue c (u₀, 0)) r (n₀ + m) A₀
      fun s => B₀ s * P' t₀ s :=
    ⟨hAB.differentiableAt, hAB.apply_moebius, hB₀.mul (hP'd t₀).differentiableOn, fun s hs h0 => by
      rw [hAB.eq_mul s (hrb hs) h0, mul_assoc, (hP' t₀ s h0).1, mul_smul_comm, mul_one]⟩
  obtain ⟨F₀, G₀, hF₀, hF₀A⟩ := hext (n₀ + m) (Nat.le_add_right _ _) r hr0
    (hr.2.le.trans (min_le_left _ _)) _ _ hf₀
  -- the directions
  let V := Fin (n₀ + m + m) → Matrix (Fin N) (Fin N) ℂ
  let b := Module.finBasis ℝ V
  have hIs : ∀ s ∈ ball (0 : ℂ) r, s ≠ 0 → I + s ∈ offMarked (mirrorHom (h t₀)) := fun s hs h0 =>
    hrD.sdiff_subset ⟨by simpa using hs, by simpa using h0⟩
  have hB₀u : ∀ s ∈ ball (0 : ℂ) r, IsUnit (B₀ s) := fun s hs =>
    (Matrix.isUnit_iff_isUnit_det _).2 (by rw [hdet s (hrb hs)]; exact isUnit_one)
  have hB₀F : ∀ s ∈ ball (0 : ℂ) r, s ≠ 0 →
      B₀ s = F₀ x₀ (I + s) * loopMatrix (wordAt L t₀) s := fun s hs h0 => by
    rw [hF₀A _ (hIs s hs h0), hAB.eq_mul s (hrb hs) h0]
  have ht := fun q => exists_tangent_section hg (hh t₀) hrD hu hF₀ hB₀ hB₀u hB₀F
    (fun s h0 => differentiableAt_loopMatrix _ h0) (hP'd t₀).differentiableOn
    (fun s _ h0 => (hP' t₀ s h0).1) (e := fun s => ∑ k : Fin (n₀ + m + m), s ^ (k : ℕ) • b q k)
    (DifferentiableOn.fun_sum fun k _ =>
      ((differentiable_id.pow _).smul_const _).differentiableOn)
  choose y S gS β hS hβ hyS using ht
  choose F G hF hFS using fun q => hext (n₀ + m) (Nat.le_add_right _ _) r hr0
    (hr.2.le.trans (min_le_left _ _)) _ _ (hS q)
  -- the equation
  have hG₀ : ∀ s ∈ ball (0 : ℂ) r, G₀ x₀ s = B₀ s * P' t₀ s :=
    eqOn_ball_of_ne hF₀.eventually.self_of_nhds.differentiableOn hf₀.differentiableOn
      fun s hs h0 => by
        rw [hF₀.eventually.self_of_nhds.eq_smul s hs h0, hf₀.eq_smul s hs h0, hF₀A _ (hIs s hs h0)]
  have hG : ∀ q, ∀ s ∈ ball (0 : ℂ) r, G q x₀ s = gS q s := fun q =>
    eqOn_ball_of_ne (hF q).eventually.self_of_nhds.differentiableOn (hS q).differentiableOn
      fun s hs h0 => by
        rw [(hF q).eventually.self_of_nhds.eq_smul s hs h0, (hS q).eq_smul s hs h0,
          hFS q _ (hIs s hs h0)]
  obtain ⟨v, R, hv0, hv, hR, hR0, hvR⟩ := exists_combination_eq hr0 hF₀.isHolomorphicFamily
    (fun q => (hF q).isHolomorphicFamily) hB₀ hβ (P := P') ⟨fun s _ => (contDiffAt_snd.pow n₀).smul
      (hQPc s).2, Eventually.of_forall fun t => (hP'd t).differentiableOn⟩ hG₀ b fun q s hs => by
        rw [hG q s hs]
        exact hyS q s hs
  have hyc : ContDiffAt ℝ ∞ (fun t => ((u₀, 0) : ChartParam g N) + ∑ q, v t q • y q) t₀ :=
    contDiffAt_const.add (ContDiffAt.sum fun q _ => (contDiffAt_pi.1 hv q).smul contDiffAt_const)
  have hp : Tendsto (fun t => (t, ((u₀, 0) : ChartParam g N) + ∑ q, v t q • y q)) (𝓝 t₀)
      (𝓝 x₀) := by
    have h1 := (continuousAt_id (x := t₀)).prodMk hyc.continuousAt
    simpa [ContinuousAt, hv0] using h1
  refine ⟨fun t => (u₀, 0) + ∑ q, v t q • y q, r, fun t z => combination (u₀, 0) y (fun x => F₀ x z)
    (fun q x => F q x z) (t, v t), fun t s => B₀ s + ∑ q, v t q • β q s + R t s * Q t s, hr0,
      by simp [hv0], hyc, ?_, fun z hz => ?_, ?_, ?_⟩
  · filter_upwards [hp.eventually hF₀.eventually,
      hp.eventually (eventually_all.2 fun q => (hF q).eventually), hvR] with t h1 h2 h3
    have h4 := h1.add_sum h2 (v t)
    refine ⟨h4.differentiableAt, h4.apply_moebius,
      (hB₀.add (DifferentiableOn.fun_sum fun q _ => (hβ q).const_smul (v t q))).add
        (h3.1.mul (hQPd t).1.differentiableOn), fun s hs h0 => ?_⟩
    refine smul_right_injective _ (pow_ne_zero (n₀ + m) h0) ?_
    have h5 := (h4.eq_smul s hs h0).symm.trans (h3.2 s)
    beta_reduce
    rw [← smul_mul_assoc]
    refine Eq.trans ?_ (congrArg (· * loopMatrix (wordAt L t) s) h5.symm)
    rw [add_mul, mul_assoc, (hP' t s h0).2, mul_smul_comm, mul_one,
      smul_add, add_comm, (hQP t s h0).1, mul_smul_comm, smul_smul, ← pow_add, smul_mul_assoc]
  · have h2 := contDiffAt_combination (y := y) (hF₀.contDiffAt z hz) fun q => (hF q).contDiffAt z hz
    rw [← hv0] at h2
    exact ContDiffAt.comp (t₀, z) (f := fun q : T × ℂ => ((q.1, v q.1), q.2)) h2
      ((contDiffAt_fst.prodMk (hv.comp (t₀, z) contDiffAt_fst)).prodMk contDiffAt_snd)
  · have h1 : ∀ {f : ℂ → Matrix (Fin N) (Fin N) ℂ}, DifferentiableOn ℂ f (ball 0 r) →
        ContDiffAt ℝ ∞ (fun q : T × ℂ => f q.2) (t₀, 0) := fun hf =>
      (isHolomorphicFamily_const hf t₀).contDiffAt 0 (mem_ball_self hr0)
    have h2 : ∀ q, ContDiffAt ℝ ∞ (fun p : T × ℂ => v p.1 q) (t₀, 0) := fun q =>
      (contDiffAt_pi.1 hv q).comp (t₀, (0 : ℂ)) contDiffAt_fst
    exact ((h1 hB₀).add (ContDiffAt.sum fun q _ => (h2 q).smul (h1 (hβ q)))).add
      (hR.mul (hQPc 0).1)
  · simp [hv0, hR0, hdet 0 (mem_ball_self hr₁)]

end LaszloRoute

end
