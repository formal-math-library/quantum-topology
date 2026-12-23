/-
Lemmas only: the exterior of a closed tangle in a round solid torus of the sphere.
-/
import Canon.Lemmas.FloerLinks.Detection.Hierarchy.Proofs.FirstPieceExists
import Canon.Lemmas.FloerLinks.GrigsbyNi.Levels.Proofs.Setting
import Canon.Lemmas.FloerLinks.GrigsbyNi.Pair.Proofs.CoverSheet
import Canon.Lemmas.Manifold.Orientation.Opens

/-!
# The exterior of a closed tangle in a solid torus of the sphere

The complement of the untwisted closure with its axis contains the exterior of its tubes.  The
cover reads it as the cylinder over the disc of radius `√(1 + s) / A` without the tubes of the
strands.

## Main results

* `FloerLinks.GrigsbyNi.exists_liftedExterior`
-/

noncomputable section

open Set Metric Function Filter Topology Canon Knot Canon.Sutured Manifold3.DoubleSum
  Braid.ClosedBraid
open scoped Manifold ContDiff Real

namespace FloerLinks.GrigsbyNi

/-- A tube takes the open set of a complement into itself off the core. -/
theorem tube_mem_complement {m : ℕ} {L : Link (𝓡 3) SphereThree m} (T : Tube L) (i : Fin m)
    (θ : ℝ) {w : ℂ} (hw : w ≠ 0) : T i (θ, w) ∈ (L.complement : Set SphereThree) := by
  refine (Link.mem_complement _ _).2 fun j φ h => ?_
  rw [← T.core] at h
  exact hw (T.injective h).2.1.symm

/-- The zeros of the height of the exterior are the unit tori. -/
theorem height_eq_zero_iff {m : ℕ} {L : Link (𝓡 3) SphereThree m} (T : Tube L)
    {P : Piece SphereThree}
    (hh : ∀ i z, ∀ w : ℂ, ‖w‖ < 2 → P.height (T.circleTube i (z, w)) = ‖w‖ ^ 2 - 1)
    (hfar : ∀ x, (∀ i, x ∉ T.circleTube i '' (univ ×ˢ ball 0 2)) → 1 ≤ P.height x)
    (x : SphereThree) :
    P.height x = 0 ↔ x ∈ ⋃ i, T.circleTube i '' (univ ×ˢ {w : ℂ | ‖w‖ ∈ ({1} : Set ℝ)}) := by
  constructor
  · intro h0
    by_cases h : ∀ i, x ∉ T.circleTube i '' (univ ×ˢ ball 0 2)
    · linarith [hfar x h]
    · push Not at h
      obtain ⟨i, ⟨z, w⟩, ⟨-, hw⟩, rfl⟩ := h
      rw [mem_ball_zero_iff] at hw
      rw [hh i z w hw] at h0
      exact mem_iUnion.2 ⟨i, (z, w), ⟨trivial, show ‖w‖ = 1 by nlinarith [norm_nonneg w]⟩, rfl⟩
  · intro h
    obtain ⟨i, ⟨z, w⟩, ⟨-, hw⟩, rfl⟩ := mem_iUnion.1 h
    rw [hh i z w (by rw [show ‖w‖ = 1 from hw]; norm_num), show ‖w‖ = 1 from hw]
    norm_num

variable {n : ℕ} {E : StrandFamily n} {ρ : ℝ} {τ : Fin (numCycles E.next) → ℝ × ℂ → ℂ × ℝ}

/-- **The lifted exterior of a closed tangle in a round solid torus.** -/
theorem exists_liftedExterior (hτ : IsLiftedTube E ρ τ) {A s : ℝ} (hA : 0 < A) (hs : 0 ≤ s)
    (hρ : A * ρ ≤ √s) (hR : 1 + s < A ^ 2) {L₀ : Link (𝓡 3) SphereThree (numCycles E.next + 1)}
    (hL₀ : IsTwistedClosure E 0 false L₀) (T₀ : Tube L₀)
    (hT₀ : ∀ θ w, T₀ 0 (θ, w) = axisTube A s hA hs 0 (θ, w))
    (hT₀s : ∀ j p, T₀ j.succ p = torusProj 0 (τ j p)) {P : Piece SphereThree}
    (hside : P.side = (⋃ i, T₀.circleTube i '' (univ ×ˢ ball 0 1))ᶜ)
    (hh : ∀ i z, ∀ w : ℂ, ‖w‖ < 2 → P.height (T₀.circleTube i (z, w)) = ‖w‖ ^ 2 - 1)
    (hfar : ∀ x, (∀ i, x ∉ T₀.circleTube i '' (univ ×ˢ ball 0 2)) → 1 ≤ P.height x)
    {c : Fin (numCycles E.next) → ℤ} {tube : Fin n → ℝ × ℂ → ℂ × ℝ}
    (htube : IsStrandTube E τ c tube) :
    ∃ X : LiftedExterior L₀.complement n, X.tube = tube ∧ X.next = E.next ∧
      X.radius = √(1 + s) / A ∧ (∀ x, X.side x = P.height (x : SphereThree)) ∧
      ∀ p, (∀ i t, tube i (t, 0) ≠ p) → (X.proj p : SphereThree) = torusProj 0 p := by
  classical
  set R := √(1 + s) / A with hRdef
  have hR0 : 0 < R := div_pos (Real.sqrt_pos.2 (by linarith)) hA
  have hAR : A * R = √(1 + s) := by rw [hRdef]; field_simp
  have hR1 : R < 1 := by
    rw [hRdef, div_lt_one hA, Real.sqrt_lt' hA]
    exact hR
  have hρR : ρ < R := by
    have : √s < √(1 + s) := Real.sqrt_lt_sqrt hs (by linarith)
    nlinarith
  have hmem := fun (S : Set ℝ) (p : ℂ × ℝ) =>
    torusProj_mem_tubes_iff (S := S) hA hs hL₀ T₀ hT₀ hT₀s p
  -- the cores
  have hcore : ∀ p, torusProj 0 p ∈ (L₀.complement : Set SphereThree) ↔ ∀ i t, tube i (t, 0) ≠ p := by
    intro p
    rw [← not_iff_not, ← mem_compl_iff, ← iUnion_range_eq T₀, hmem, htube.exists_iff hτ,
      or_iff_left fun h => ?_]
    · simp only [mem_singleton_iff, norm_eq_zero, not_forall, not_not, Prod.exists]
      exact exists_congr fun i => exists_congr fun t => by simp
    · have hr : (√(A ^ 2 * ‖p.1‖ ^ 2 - s))⁻¹ = 0 := h.2
      rw [inv_eq_zero, Real.sqrt_eq_zero'] at hr
      nlinarith [h.1, Real.sq_sqrt hs, Real.sqrt_nonneg s]
  have hne : Nonempty L₀.complement := ⟨⟨T₀ 0 (0, 1), tube_mem_complement T₀ 0 0 one_ne_zero⟩⟩
  let proj : ℂ × ℝ → L₀.complement := fun p =>
    if h : torusProj 0 p ∈ (L₀.complement : Set SphereThree) then ⟨torusProj 0 p, h⟩ else hne.some
  have hproj : ∀ p, (∀ i t, tube i (t, 0) ≠ p) → (proj p : SphereThree) = torusProj 0 p :=
    fun p hp => congrArg Subtype.val (dif_pos ((hcore p).2 hp))
  have hprojev : ∀ p, (∀ i t, tube i (t, 0) ≠ p) →
      (fun q => (proj q : SphereThree)) =ᶠ[𝓝 p] torusProj 0 := fun p hp => by
    filter_upwards [(contMDiff_torusProj 0).continuous.continuousAt.eventually
      ((L₀.complement).isOpen.mem_nhds ((hcore p).2 hp))] with q hq
    exact congrArg Subtype.val (dif_pos hq)
  have hprojc : ∀ p, (∀ i t, tube i (t, 0) ≠ p) →
      ContMDiffAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ proj p := fun p hp =>
    (ContMDiffAt.subtypeVal_comp_iff _ proj p).1
      ((contMDiff_torusProj 0).contMDiffAt.congr_of_eventuallyEq (hprojev p hp))
  -- the exterior and its edge
  have hext : ∀ p : ℂ × ℝ, ‖p.1‖ ≤ R → (0 ≤ P.height (torusProj 0 p) ↔
      ∀ i (q : ℝ × ℂ), ‖q.2‖ < 1 → tube i q ≠ p) := by
    intro p hp
    rw [show (0 ≤ P.height (torusProj 0 p)) ↔ torusProj 0 p ∈ P.side from Iff.rfl, hside,
      mem_compl_iff, ← setOf_norm_mem_Iio, hmem, htube.exists_iff hτ, or_iff_left fun h => ?_]
    · simp only [mem_Iio, not_exists, not_and]
    · obtain ⟨h1, h2 : (√(A ^ 2 * ‖p.1‖ ^ 2 - s))⁻¹ < 1⟩ := h
      have h0 : 0 < A ^ 2 * ‖p.1‖ ^ 2 - s := by nlinarith [Real.sq_sqrt hs, Real.sqrt_nonneg s]
      have hAp : A * ‖p.1‖ ≤ √(1 + s) := hAR ▸ mul_le_mul_of_nonneg_left hp hA.le
      refine h2.not_ge ((one_le_inv₀ (Real.sqrt_pos.2 h0)).2 (Real.sqrt_le_one.2 ?_))
      have := pow_le_pow_left₀ (by positivity) hAp 2
      rw [mul_pow, Real.sq_sqrt (by linarith)] at this
      linarith
  have hedge : ∀ p : ℂ × ℝ, ‖p.1‖ ≤ R → (P.height (torusProj 0 p) = 0 ↔
      ‖p.1‖ = R ∨ ∃ i, ∃ q : ℝ × ℂ, ‖q.2‖ = 1 ∧ tube i q = p) := by
    intro p hp
    rw [height_eq_zero_iff T₀ hh hfar, hmem, htube.exists_iff hτ, or_comm]
    refine or_congr ⟨fun ⟨h1, h2⟩ => ?_, fun h => ?_⟩ (by simp only [mem_singleton_iff])
    · rw [mem_singleton_iff, inv_eq_one, Real.sqrt_eq_one] at h2
      have h3 : A * ‖p.1‖ = A * R := by
        rw [hAR, ← Real.sqrt_sq (show 0 ≤ A * ‖p.1‖ by positivity), mul_pow]
        congr 1
        linarith
      exact mul_left_cancel₀ hA.ne' h3
    · have h2 : A ^ 2 * ‖p.1‖ ^ 2 = 1 + s := by
        rw [h, ← mul_pow, hAR, Real.sq_sqrt (by linarith)]
      refine ⟨?_, ?_⟩
      · rw [h, hAR]
        exact Real.sqrt_lt_sqrt hs (by linarith)
      · rw [mem_singleton_iff, h2, add_sub_cancel_right, Real.sqrt_one, inv_one]
  have hP := P.isCompactSide
  refine ⟨{
    proj := proj
    side := fun x => P.height (x : SphereThree)
    radius := R
    tube := tube
    next := E.next
    radius_pos := hR0
    radius_lt_one := hR1
    contMDiffOn_proj := fun p hp => (hprojc p hp.2).contMDiffWithinAt
    proj_add_one := fun p => ?_
    bijective_mfderiv := fun p _ hp => ?_
    exists_raise := fun p q _ hp _ hq h => ?_
    contDiff_tube := htube.contDiff hτ
    tube_add_one := htube.add_one hτ
    norm_tube_lt := fun i q _ => (htube.norm_lt hτ i q).trans hρR
    tube_injective := fun i j q q' _ _ h => htube.injective hτ i j q q' h
    det_tube_pos := fun i q _ => htube.det_pos hτ i q
    isCompactSide := ⟨hP.contMDiff.comp contMDiff_subtype_val, fun x hx => ?_, ?_⟩
    side_iff := fun p hp hp' => ?_
    edge_iff := fun p hp hp' => ?_
    exists_lift := fun x hx => ?_ }, rfl, rfl, rfl, fun _ => rfl, hproj⟩
  · have h1 : torusProj 0 (p.1, p.2 + 1) = torusProj 0 p := by
      simpa using torusProj_add_int 0 p 1
    refine Subtype.ext ?_
    by_cases h : torusProj 0 p ∈ (L₀.complement : Set SphereThree)
    · rw [show proj (p.1, p.2 + 1) = ⟨torusProj 0 (p.1, p.2 + 1), by rwa [h1]⟩ from dif_pos _,
        show proj p = ⟨torusProj 0 p, h⟩ from dif_pos h]
      exact h1
    · rw [show proj (p.1, p.2 + 1) = hne.some from dif_neg (by rwa [h1]),
        show proj p = hne.some from dif_neg h]
  · have hd : MDifferentiableAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) proj p :=
      (hprojc p hp).mdifferentiableAt (by simp)
    have h := mfderiv_comp p
      ((contMDiff_subtype_val (n := (∞ : ℕ∞ω))).mdifferentiableAt (x := proj p) (by simp)) hd
    rw [Manifold.mfderiv_opens_subtype_val, (show (Subtype.val ∘ proj) =ᶠ[𝓝 p] torusProj 0 from
      hprojev p hp).mfderiv_eq] at h
    have hb := bijective_mfderiv_torusProj 0 p
    rw [h] at hb
    exact hb
  · exact (torusProj_eq_iff 0).1
      ((hproj p hp).symm.trans ((congrArg Subtype.val h).trans (hproj q hq)))
  · intro h0
    refine hP.regular _ hx ?_
    have h := mfderiv_comp x (hP.contMDiff.mdifferentiableAt (by simp) (x := (x : SphereThree)))
      ((contMDiff_subtype_val (n := (∞ : ℕ∞ω))).mdifferentiableAt (x := x) (by simp))
    rw [Manifold.mfderiv_opens_subtype_val] at h
    exact h.symm.trans h0
  · refine IsInducing.subtypeVal.isCompact_iff.2 ?_
    convert hP.isCompact using 1
    ext y
    refine ⟨fun ⟨x, hx, he⟩ => he ▸ hx, fun hy => ⟨⟨y, ?_⟩, hy, rfl⟩⟩
    refine (Link.mem_complement _ y).2 fun i θ h => ?_
    have hy' : y ∈ P.side := hy
    rw [hside] at hy'
    exact hy' ((mem_iUnion_circleTube_image_iff T₀).2
      ⟨i, θ, 0, mem_ball_self one_pos, (T₀.core i θ).trans h⟩)
  · rw [hproj p hp']
    exact hext p hp
  · rw [hproj p hp']
    exact hedge p hp
  · have hxo : (x : SphereThree) ∈ offAxis := by_contra fun h => by
      obtain ⟨θ, hθ⟩ := hL₀.range_axis.ge h
      exact (Link.mem_complement _ _).1 x.2 0 θ hθ
    obtain ⟨p, hp⟩ := (range_torusProj 0).ge hxo
    have hc : ∀ i t, tube i (t, 0) ≠ p := (hcore p).1 (by rw [hp]; exact x.2)
    refine ⟨p, ?_, hc, Subtype.ext ((hproj p hc).trans hp)⟩
    by_contra hlt
    push Not at hlt
    have hgt : √(1 + s) < A * ‖p.1‖ := hAR ▸ mul_lt_mul_of_pos_left hlt hA
    have hy' : (x : SphereThree) ∈ P.side := hx
    rw [hside, ← hp, mem_compl_iff, ← setOf_norm_mem_Iio, hmem] at hy'
    refine hy' (Or.inr ⟨(Real.sqrt_le_sqrt (by linarith)).trans_lt hgt, ?_⟩)
    rw [mem_Iio, inv_lt_one_iff₀]
    refine Or.inr (Real.lt_sqrt_of_sq_lt ?_)
    nlinarith [Real.sq_sqrt (show 0 ≤ 1 + s by linarith), Real.sqrt_nonneg (1 + s)]

end FloerLinks.GrigsbyNi

end
