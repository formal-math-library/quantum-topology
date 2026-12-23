/-
Lemmas only: the surface of a twisted closure as a map to the circle off the closed tangle.
-/
import Canon.Lemmas.FloerLinks.GrigsbyNi.Pair.Proofs.SheetTransfer
import Canon.Lemmas.FloerLinks.GrigsbyNi.Pair.Proofs.TwistedSides
import Canon.Lemmas.FloerLinks.GrigsbyNi.Pair.Proofs.Windings
import Canon.Lemmas.Manifold3.OrientedSurgeryTwist

/-!
# Sheets of twisted closures off the closed tangle

A twist of the solid torus carries the sheet of a twisted closure to the exterior of the untwisted
closure with its axis.  There it is linear about the strands, and about the axis it has degree
`ε a n + 1` in the height and `ε n` in the argument, where `ε` is the direction of the axis.

## Main results

* `FloerLinks.GrigsbyNi.exists_coverSheet`
-/

noncomputable section

open Set Metric Function Filter Topology Canon Knot Canon.Sutured Manifold3.DoubleSum
  Braid.ClosedBraid
open scoped Manifold ContDiff Real

namespace FloerLinks.GrigsbyNi

/-- A twist of a tube keeps the parts of the tube of given radii. -/
theorem iUnion_circleTube_twist {m : ℕ} {L : Link (𝓡 3) SphereThree m} (T : Tube L)
    (k : Fin m → ℤ) (S : Set ℝ) :
    (⋃ i, (T.twist k).circleTube i '' (univ ×ˢ {w : ℂ | ‖w‖ ∈ S})) =
      ⋃ i, T.circleTube i '' (univ ×ˢ {w : ℂ | ‖w‖ ∈ S}) := by
  refine iUnion_congr fun i => ?_
  ext x
  constructor
  · rintro ⟨⟨z, w⟩, ⟨-, hw⟩, rfl⟩
    exact ⟨(z, ((z ^ k i : Circle) : ℂ) * w),
      ⟨trivial, show ‖((z ^ k i : Circle) : ℂ) * w‖ ∈ S by rwa [norm_mul, Circle.norm_coe, one_mul]⟩,
      (Detection.circleTube_twist T k i z w).symm⟩
  · rintro ⟨⟨z, w⟩, ⟨-, hw⟩, rfl⟩
    refine ⟨(z, ((z ^ k i : Circle)⁻¹ : Circle) * w),
      ⟨trivial, show ‖(((z ^ k i : Circle)⁻¹ : Circle) : ℂ) * w‖ ∈ S by
        rwa [norm_mul, Circle.norm_coe, one_mul]⟩, ?_⟩
    rw [Detection.circleTube_twist, ← mul_assoc, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one,
      one_mul]

/-- The parts of radii below one are the open unit tubes. -/
theorem setOf_norm_mem_Iio : {w : ℂ | ‖w‖ ∈ Iio (1 : ℝ)} = ball 0 1 := by
  ext w
  simp

/-- The parts of radius zero are the cores. -/
theorem iUnion_range_eq {m : ℕ} {L : Link (𝓡 3) SphereThree m} (T : Tube L) :
    (⋃ i, T.circleTube i '' (univ ×ˢ {w : ℂ | ‖w‖ ∈ ({0} : Set ℝ)})) =
      (L.complement : Set SphereThree)ᶜ := by
  ext x
  rw [mem_iUnion_circleTube_image_iff, mem_compl_iff, SetLike.mem_coe, L.mem_complement]
  simp only [mem_singleton_iff, mem_ofPred_eq, norm_eq_zero, exists_eq_left, T.core, not_forall,
    not_not]

variable {n : ℕ} {E : StrandFamily n} {ρ : ℝ} {τ : Fin (numCycles E.next) → ℝ × ℂ → ℂ × ℝ}

/-- **The sheet of a twisted closure off the untwisted one.** -/
theorem exists_coverSheet (hτ : IsLiftedTube E ρ τ) {A s : ℝ} (hA : 0 < A) (hs : 0 ≤ s)
    (hρ : A * ρ ≤ √s) {L₀ : Link (𝓡 3) SphereThree (numCycles E.next + 1)}
    (hL₀ : IsTwistedClosure E 0 false L₀) (T₀ : Tube L₀)
    (hT₀ : ∀ θ w, T₀ 0 (θ, w) = axisTube A s hA hs 0 (θ, w))
    (hT₀s : ∀ j p, T₀ j.succ p = torusProj 0 (τ j p)) (a : ℤ) (rev : Bool) {m : ℕ}
    (hsurf : ∀ L : Link (𝓡 3) SphereThree (numCycles E.next + 1), IsTwistedClosure E a rev L →
      ∃ (T : Tube L) (P : Piece SphereThree) (φ : SphereThree → ℂ),
        T.PreservesOrientation (Manifold.sphereOrientation 3) ∧
          Detection.IsLinkExterior L T.circleTube P φ ∧ EulerBound (sheet P.height φ) m) :
    ∃ (φ : SphereThree → ℂ) (c : Fin (numCycles E.next) → ℤ),
      ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ) ∞ φ (L₀.complement : Set SphereThree) ∧
      (∀ x ∈ (L₀.complement : Set SphereThree), ‖φ x‖ = 1) ∧
      (∀ j θ, ∀ w : ℂ, w ≠ 0 → ‖w‖ < 2 → φ (torusProj 0 (τ j (θ, w))) =
        (Circle.exp (c j * θ) : ℂ) * (w / (‖w‖ : ℂ)) ^ (bif rev then (-1 : ℤ) else 1)) ∧
      (∀ (z : ℂ) (t : ℝ), √(1 + 4 * s) < 2 * A * ‖z‖ → φ (torusProj 0 (z, t)) =
        (Circle.exp (2 * π * (((bif rev then (-1 : ℤ) else 1) * a * n + 1 : ℤ) * t)) : ℂ) *
          (z / (‖z‖ : ℂ)) ^ ((bif rev then (-1 : ℤ) else 1) * n)) ∧
      (∀ x ∈ (⋃ i, T₀.circleTube i '' (univ ×ˢ ball 0 1))ᶜ, φ x = 1 →
        mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (φ y).im) x ≠ 0) ∧
      EulerBound {x | x ∈ (⋃ i, T₀.circleTube i '' (univ ×ˢ ball 0 1))ᶜ ∧ φ x = 1} m := by
  classical
  obtain ⟨L, T, hL, hTo, hT0, hTs⟩ := exists_twistedTube hτ A s hA hs hρ a rev
  obtain ⟨k, χ, hk0, hχ, hmer, hpar⟩ := exists_winding hA hs hL T hTo hT0
  obtain ⟨T', P, φ', hT', hX, hm⟩ := hsurf L hL
  have hext : ∀ {K : Link (𝓡 3) SphereThree (numCycles E.next + 1)} (U : Tube K),
      (⋃ i, U.circleTube i '' (univ ×ˢ ball 0 1))ᶜ ⊆ (K.complement : Set SphereThree) :=
    fun {K} U x hx => (K.mem_complement x).2 fun i θ h => hx ((mem_iUnion_circleTube_image_iff U).2
      ⟨i, θ, 0, mem_ball_self one_pos, (U.core i θ).trans h⟩)
  obtain ⟨φ, hφs, hφn, hφang, hφreg, hφm⟩ := exists_angleSheet (T.twist k)
    (fun i => Tube.twist_preserves k (hTo i)) (hχ.mono (hext (T.twist k))) hmer hpar hT' hX hm
  have hX_eq : (⋃ i, (T.twist k).circleTube i '' (univ ×ˢ ball 0 1))ᶜ =
      (⋃ i, T.circleTube i '' (univ ×ˢ ball 0 1))ᶜ := by
    rw [← setOf_norm_mem_Iio, iUnion_circleTube_twist]
  rw [hX_eq] at hφreg hφm
  -- the twist carries one closure to the other
  have hmove : ∀ (S : Set ℝ), ∀ x ∈ offAxis,
      (twistMap a x ∈ (⋃ i, T.circleTube i '' (univ ×ˢ {w : ℂ | ‖w‖ ∈ S})) ↔
        x ∈ ⋃ i, T₀.circleTube i '' (univ ×ˢ {w : ℂ | ‖w‖ ∈ S})) := by
    intro S x hx
    obtain ⟨p, rfl⟩ := (range_torusProj 0).ge hx
    rw [twistMap_torusProj, add_zero, torusProj_mem_tubes_iff hA hs hL T hT0 hTs,
      torusProj_mem_tubes_iff hA hs hL₀ T₀ hT₀ hT₀s]
  have hoff : ∀ {b : ℤ} {r : Bool} {K : Link (𝓡 3) SphereThree (numCycles E.next + 1)},
      IsTwistedClosure E b r K → (K.complement : Set SphereThree) ⊆ offAxis := fun hK x hx => by
    refine by_contra fun h => ?_
    obtain ⟨θ, hθ⟩ := hK.range_axis.ge h
    exact (Link.mem_complement _ x).1 hx 0 θ hθ
  have hto : ∀ x ∈ (L₀.complement : Set SphereThree), twistMap a x ∈ (L.complement : Set SphereThree) :=
    fun x hx => by
    have h := hmove {0} x (hoff hL₀ hx)
    rw [iUnion_range_eq, iUnion_range_eq, mem_compl_iff, mem_compl_iff, not_iff_not] at h
    exact h.2 hx
  set g : ℂ →L[ℝ] ℂ := bif rev then (Complex.conjCLE : ℂ →L[ℝ] ℂ) else ContinuousLinearMap.id ℝ ℂ
    with hg
  have hgn : ∀ z, ‖g z‖ = ‖z‖ := fun z => by cases rev <;> simp [g]
  have hg1 : ∀ z, g z = 1 ↔ z = 1 := fun z => by
    cases rev <;> simp [g, Complex.ext_iff]
  have hgu : ∀ u : Circle, g (u : ℂ) = (u : ℂ) ^ (bif rev then (-1 : ℤ) else 1) := fun u => by
    cases rev
    · simp [g]
    · simp [g, ← Circle.coe_inv_eq_conj]
  have hgmul : ∀ y z, g (y * z) = g y * g z := fun y z => by cases rev <;> simp [g]
  have hdir : ∀ w : ℂ, w ≠ 0 → ∃ u : Circle, (u : ℂ) = w / (‖w‖ : ℂ) := fun w hw =>
    ⟨⟨w / (‖w‖ : ℂ), mem_sphere_zero_iff_norm.2 (by simp [hw])⟩, rfl⟩
  refine ⟨fun x => g (φ (twistMap a x)), fun j => (bif rev then (-1 : ℤ) else 1) * -k j.succ,
    ?_, fun x hx => (hgn _).trans (hφn _ (hto x hx)), ?_, ?_, ?_, ?_⟩
  · intro x hx
    exact (g.contDiff.contMDiff.contMDiffAt.comp x
      ((hφs.contMDiffAt ((L.complement).isOpen.mem_nhds (hto x hx))).comp x
        (contMDiffAt_twistMap a (hoff hL₀ hx)))).contMDiffWithinAt
  · intro j θ w hw hw2
    obtain ⟨u, hu⟩ := hdir w hw
    set e : Circle := Circle.exp (-(k j.succ * θ))
    have hT : T.twist k j.succ (θ, (e : ℂ) * w) = T j.succ (θ, w) := by
      rw [Tube.twist_apply, ← mul_assoc, show Complex.exp (k j.succ * θ * Complex.I) * (e : ℂ) = 1 by
        rw [Circle.coe_exp, ← Complex.exp_add]
        push_cast
        rw [← add_mul, add_neg_cancel, zero_mul, Complex.exp_zero], one_mul]
    show g (φ (twistMap a (torusProj 0 (τ j (θ, w))))) = _
    rw [twistMap_torusProj, add_zero, ← hTs, ← hT,
      hφang _ _ _ (mul_ne_zero (Circle.coe_ne_zero _) hw)
        (by rwa [norm_mul, Circle.norm_coe, one_mul]),
      norm_mul, Circle.norm_coe, one_mul, mul_div_assoc, hgmul, ← hu, hgu, hgu,
      ← Circle.coe_zpow, ← Circle.exp_intCast_mul]
    congr 3
    push_cast
    ring
  · intro z t hz
    have hz0 : 0 < ‖z‖ := by nlinarith [Real.sqrt_nonneg (1 + 4 * s)]
    have hp : √s < A * ‖z‖ := by
      have h1 : 2 * √s = √(4 * s) := by
        rw [Real.sqrt_mul zero_le_four, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
      have h2 : √(4 * s) ≤ √(1 + 4 * s) := Real.sqrt_le_sqrt (by linarith)
      linarith
    obtain ⟨θ, w, hwn, hw, hax, hwd, he⟩ := exists_axisTube_eq A s hA hs a (p := (z, t)) hp
    simp only at hwn hwd he hax
    obtain ⟨v, hv⟩ := hdir z (norm_pos_iff.1 hz0)
    have hw2 : ‖w‖ < 2 := by
      have h4 : 1 + 4 * s < 4 * (A ^ 2 * ‖z‖ ^ 2) := by
        nlinarith [Real.sq_sqrt (show 0 ≤ 1 + 4 * s by linarith), Real.sqrt_nonneg (1 + 4 * s)]
      rw [hwn, inv_lt_iff_one_lt_mul₀ (Real.sqrt_pos.2 (by linarith))]
      nlinarith [Real.sq_sqrt (show 0 ≤ A ^ 2 * ‖z‖ ^ 2 - s by linarith),
        Real.sqrt_nonneg (A ^ 2 * ‖z‖ ^ 2 - s)]
    have hφw : g (φ (torusProj a (z, t))) =
        (Circle.exp θ : ℂ) ^ ((bif rev then (-1 : ℤ) else 1) * n) * (w / (‖w‖ : ℂ)) := by
      cases rev
      · have hk : k 0 = -(n : ℤ) := hk0
        have hT : T.twist k 0 (θ, (Circle.exp (n * θ) : ℂ) * w) = torusProj a (z, t) := by
          rw [Tube.twist_apply, ← mul_assoc, hk, Circle.coe_exp, ← Complex.exp_add]
          push_cast
          rw [← add_mul, neg_mul, neg_add_cancel, zero_mul, Complex.exp_zero, one_mul, hT0]
          exact hax
        rw [← hT, hφang _ _ _ (mul_ne_zero (Circle.coe_ne_zero _) hw)
          (by rwa [norm_mul, Circle.norm_coe, one_mul]), norm_mul, Circle.norm_coe, one_mul,
          mul_div_assoc, ← Circle.coe_zpow, ← Circle.exp_intCast_mul]
        simp [g]
      · have hk : k 0 = (n : ℤ) := hk0
        have hT : T.twist k 0 (-θ, (Circle.exp (n * θ) : ℂ) * (starRingEnd ℂ) w) =
            torusProj a (z, t) := by
          rw [Tube.twist_apply, ← mul_assoc, hk, Circle.coe_exp, ← Complex.exp_add]
          push_cast
          rw [← add_mul, mul_neg, neg_add_cancel, zero_mul, Complex.exp_zero, one_mul, hT0]
          simpa [Tube.halfTurn_apply] using hax
        rw [← hT, hφang _ _ _ (mul_ne_zero (Circle.coe_ne_zero _) ((map_ne_zero _).2 hw))
          (by rwa [norm_mul, Circle.norm_coe, one_mul, Complex.norm_conj]), norm_mul,
          Circle.norm_coe, one_mul, Complex.norm_conj, mul_div_assoc, hgmul, hgu,
          show ((bif true then (-1 : ℤ) else 1) * n) = -(n : ℤ) by simp, ← Circle.coe_zpow,
          ← Circle.coe_zpow, ← Circle.exp_intCast_mul, ← Circle.exp_intCast_mul]
        simp [g, map_div₀, Complex.conj_ofReal]
    show g (φ (twistMap a (torusProj 0 (z, t)))) = _
    rw [twistMap_torusProj, add_zero, hφw, he, hwd, ← hv, ← Circle.coe_mul, ← Circle.coe_zpow,
      ← Circle.coe_zpow, mul_zpow, ← Circle.exp_intCast_mul, ← Circle.coe_mul, ← Circle.coe_mul,
      mul_right_comm, ← Circle.exp_add]
    congr 4
    push_cast
    ring
  · intro x hx h1 h0
    have hxo := hoff hL₀ (hext T₀ hx)
    have hy : twistMap a x ∈ (⋃ i, T.circleTube i '' (univ ×ˢ ball 0 1))ᶜ := fun h => hx <| by
      rw [← setOf_norm_mem_Iio] at h ⊢
      exact (hmove _ x hxo).1 h
    refine hφreg _ hy ((hg1 _).1 h1) ?_
    set y := twistMap a x with hydef
    have hyo : y ∈ offAxis := mapsTo_twistMap a hxo
    have hyc : φ y = 1 := (hg1 _).1 h1
    have hnn : ∀ᶠ q in 𝓝 y, ‖φ q‖ = 1 :=
      eventually_of_mem ((L.complement).isOpen.mem_nhds (hto x (hext T₀ hx))) hφn
    have hat : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ φ y :=
      hφs.contMDiffAt ((L.complement).isOpen.mem_nhds (hto x (hext T₀ hx)))
    have hre : ∀ᶠ q in 𝓝 y, 3 / 4 < (φ q).re :=
      (Complex.continuous_re.continuousAt.comp hat.continuousAt).eventually
        (lt_mem_nhds (show 3 / 4 < (φ y).re by rw [hyc]; norm_num))
    refine ContinuousLinearMap.ext fun (v : EuclideanSpace ℝ (Fin 3)) => ?_
    have e := mfderiv_im_of_angle (f := φ) (θ := fun q => nearTurn (φ q)) (n := 0)
      ((contDiff_nearTurn.contDiffAt.contMDiffAt.comp y hat).mdifferentiableAt (by simp))
      ((hnn.and hre).mono fun q hq => by
        rw [nearTurn_eq (by linarith [hq.2]), exp_signedTurn hq.1 (by linarith [hq.2])])
      (by simp [hyc, (eq_one_iff_nearTurn (z := 1) (by simp) (by norm_num)).1 rfl]) v
    refine (mul_eq_zero.1 (e.symm.trans ?_)).resolve_left (by simp [Real.pi_ne_zero])
    -- the imaginary part below is that above, turned back
    set q : SphereThree → ℝ := fun x' => (g (φ (twistMap a x'))).im
    set κ : ℝ := bif rev then -1 else 1
    have hsq : κ * κ = 1 := by cases rev <;> simp [κ]
    have hback : (fun y' => (φ y').im) =ᶠ[𝓝 y] fun y' => κ * q (twistMap (-a) y') := by
      filter_upwards [isOpen_offAxis.mem_nhds hyo] with y' hy'
      have hi : ∀ z, (g z).im = κ * z.im := fun z => by cases rev <;> simp [g, κ]
      simp only [q, twistMap_twistMap a (-a) hy', add_neg_cancel, twistMap_zero hy', hi]
      rw [← mul_assoc, hsq, one_mul]
    have hbx : twistMap (-a) y = x := by
      rw [hydef, twistMap_twistMap _ _ hxo, neg_add_cancel, twistMap_zero hxo]
    have hq : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ) q (twistMap (-a) y)
        (0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) := by
      rw [hbx]
      have hd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) q x :=
        (((Complex.imCLM.comp g).contDiff.contMDiff.contMDiffAt).comp x
          (hat.comp x (contMDiffAt_twistMap a hxo))).mdifferentiableAt (by simp)
      have := hd.hasMFDerivAt
      rwa [h0] at this
    have h := (((hq.comp y ((contMDiffAt_twistMap (-a) hyo).mdifferentiableAt
      (by simp)).hasMFDerivAt).const_smul κ).congr_of_eventuallyEq
      (hback.trans (Eventually.of_forall fun y' => (smul_eq_mul κ _).symm))).mfderiv
    rw [h]
    exact smul_zero κ
  · set Y := {y | y ∈ (⋃ i, T.circleTube i '' (univ ×ˢ ball 0 1))ᶜ ∧ φ y = 1}
    set Z := {x | x ∈ (⋃ i, T₀.circleTube i '' (univ ×ˢ ball 0 1))ᶜ ∧ g (φ (twistMap a x)) = 1}
    have hXc : IsClosed (⋃ i, T.circleTube i '' (univ ×ˢ ball 0 1))ᶜ :=
      (isOpen_iUnion fun i => (T.isOpenEmbedding_circleTube i).isOpenMap _
        (isOpen_univ.prod isOpen_ball)).isClosed_compl
    have hYc : IsCompact Y := ((hφs.continuousOn.mono (hext T)).preimage_isClosed_of_isClosed hXc
      (isClosed_singleton (x := (1 : ℂ)))).isCompact
    have hYo : ∀ y ∈ Y, y ∈ offAxis := fun y hy => hoff hL (hext T hy.1)
    have hZo : ∀ x ∈ Z, x ∈ offAxis := fun x hx => hoff hL₀ (hext T₀ hx.1)
    have hYZ : ∀ y ∈ Y, twistMap (-a) y ∈ Z := fun y hy => by
      have hb : twistMap a (twistMap (-a) y) = y := by
        rw [twistMap_twistMap _ _ (hYo y hy), add_neg_cancel, twistMap_zero (hYo y hy)]
      refine ⟨fun h => hy.1 ?_, (hg1 _).2 (by rw [hb]; exact hy.2)⟩
      rw [← setOf_norm_mem_Iio] at h ⊢
      rw [← hb]
      exact (hmove _ _ (mapsTo_twistMap _ (hYo y hy))).2 h
    have hZY : ∀ x ∈ Z, twistMap a x ∈ Y := fun x hx => by
      refine ⟨fun h => hx.1 ?_, (hg1 _).1 hx.2⟩
      rw [← setOf_norm_mem_Iio] at h ⊢
      exact (hmove _ x (hZo x hx)).1 h
    exact hφm.of_homeomorph hYc
      { toFun := fun y => ⟨twistMap (-a) y, hYZ y y.2⟩
        invFun := fun x => ⟨twistMap a x, hZY x x.2⟩
        left_inv := fun y => Subtype.ext (by
          show twistMap a (twistMap (-a) (y : SphereThree)) = y
          rw [twistMap_twistMap _ _ (hYo y y.2), add_neg_cancel, twistMap_zero (hYo y y.2)])
        right_inv := fun x => Subtype.ext (by
          show twistMap (-a) (twistMap a (x : SphereThree)) = x
          rw [twistMap_twistMap _ _ (hZo x x.2), neg_add_cancel, twistMap_zero (hZo x x.2)])
        continuous_toFun := (continuous_iff_continuousAt.2 fun (y : Y) =>
          (contMDiffAt_twistMap (-a) (hYo y y.2)).continuousAt.comp
            continuous_subtype_val.continuousAt).subtype_mk _
        continuous_invFun := (continuous_iff_continuousAt.2 fun (x : Z) =>
          (contMDiffAt_twistMap a (hZo x x.2)).continuousAt.comp
            continuous_subtype_val.continuousAt).subtype_mk _ }

end FloerLinks.GrigsbyNi

end
