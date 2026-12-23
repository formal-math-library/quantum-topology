/-
The ball over a cell of dimension three after surgery on circles.
-/
import Canon.Bridge.Proofs.Manifold.ClosedOriented
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.PuncturedLevel
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Disjoint.SphereLevel
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Disjoint.TwoBalls
import Canon.Lemmas.SimplyConnectedFour.Proofs.Stabilisation.System

/-!
# The ball over a cell

Let the part of a closed four-manifold over a cell of dimension three contain a closed
three-manifold `L` less a point, which is the outer part of the cell near this point.  If `L` is
surgery on a link in the three-sphere and the four-manifold is changed by surgery on circle tubes
about the new cores, then `L` becomes a three-sphere and the part over the cell a ball.

## Main results

* `HandleCalculus.Gompf.IsPuncturedCollar.exists_ball`: the ball.
-/

open Set Function Filter Topology Metric
open Canon (Link SphereThree tubeCores toSphereThree unitPoint exists_exp_two_pi_eq)
open HandleCalculus.Wall
open FurtherTheorems.StableTheory (FourOver)
open EuclideanGeometry (inversion)
open SimplyConnectedFour (IsSurgerySystem)
open scoped Manifold ContDiff Real

noncomputable section

namespace HandleCalculus.Gompf

variable {M M' N : ClosedFour}

/-- The surgery on several circles exchanges their tubes. -/
theorem isMultiExchange_of_isSurgerySystem {n : ℕ} {U : Fin n → CircleModel → M.carrier}
    {G : Fin n → SphereModel → M'.carrier} {K : M.carrier → M'.carrier}
    (h : IsSurgerySystem M M' U G K) : IsMultiExchange M M' U G K := by
  have hU : ⋃ j, circleCore (U j) = SimplyConnectedFour.circleCores U := iUnion_congr fun j => by
    ext y
    exact ⟨fun ⟨⟨a, θ⟩, ha, hy⟩ => ⟨θ, by rw [← hy, show a = 0 from ha]⟩,
      fun ⟨θ, hy⟩ => ⟨(0, θ), rfl, hy⟩⟩
  have hG : ⋃ j, sphereCore (G j) = SimplyConnectedFour.sphereCores G := iUnion_congr fun j => by
    ext y
    exact ⟨fun ⟨⟨s, w⟩, hw, hy⟩ => ⟨s, by rw [← hy, show w = 0 from hw]⟩,
      fun ⟨s, hy⟩ => ⟨(s, 0), rfl, hy⟩⟩
  exact
    { sphereTube := fun j => ⟨(h.sphereTube j).1, (h.sphereTube j).2, (h.sphereTube j).3⟩
      disjoint_cores := fun i j hij => (h.disjoint_spheres hij).mono (image_subset_range _ _)
        (image_subset_range _ _)
      isLocalDiffeomorphAt := hU ▸ h.isLocalDiffeomorphAt
      preservesAt := hU ▸ h.preservesAt
      injOn := hU ▸ h.injOn
      image_eq := by rw [hU, hG, h.image_eq]
      map_tube := h.map_tube }

/-- The points of a tube over a compact part of its range are bounded. -/
theorem IsCellTube.exists_norm_le {k l : ℕ} {φ : CellModel k l → N.carrier} (hφ : IsCellTube N φ)
    {C : Set N.carrier} (hC : IsCompact C) (hCφ : C ⊆ range φ) : ∃ R, ∀ p, φ p ∈ C → ‖p‖ ≤ R := by
  obtain ⟨R, hR⟩ :=
    (hC.image_of_continuousOn (hφ.continuousOn_invFun.mono hCφ)).isBounded.exists_norm_le
  exact ⟨R, fun p hp => hR p ⟨φ p, hp, leftInverse_invFun hφ.injective p⟩⟩

variable {A B : FourOver N.carrier} {L : BordismB.ClosedOrientedManifold 3}
  {b : ℝ × L.carrier → A.space.carrier} {i : EuclideanSpace ℝ (Fin 3) → L.carrier} {δ : ℝ}
  {φ : CellModel 3 1 → N.carrier} {E : Link}
  {τ : Fin E.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} {ψ : SphereThree → L.carrier}
  {σ : Fin E.numComponents → ℝ × ℂ → L.carrier}
  {U : Fin E.numComponents → CircleModel → A.space.carrier}
  {G : Fin E.numComponents → SphereModel → B.space.carrier}
  {K : A.space.carrier → B.space.carrier}

/-- **The ball over a cell.**  Let a closed three-manifold less a point have a collar over the tube
`φ` of a cell, be the outer part of the cell near the point, and be surgery on a link in the
three-sphere.  After surgery on circle tubes about the new cores there is a ball over the tube,
which is the outer part of the cell at its end. -/
theorem IsPuncturedCollar.exists_ball (hb : IsPuncturedCollar b (i 0) δ)
    (hi : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ i) (hij : Injective i)
    (g : E.IsSurgeryGluing L.toOther.orientation τ ψ σ) {ρ : ℝ} (hρ : 0 < ρ)
    (hσ : ∀ j t, σ j (t, 0) ≠ i 0)
    (hU : ∀ j (a : EuclideanSpace ℝ (Fin 3)) (t : ℝ), a 2 = 0 → U j (a, Circle.exp (2 * π * t)) =
      b (0, σ j (t, (((squash ρ a) 0 : ℝ) : ℂ) + (((squash ρ a) 1 : ℝ) : ℂ) * Complex.I)))
    (hK : IsSurgerySystem A.space B.space U G K) (hφ : IsCellTube N φ)
    (hbφ : ∀ y, y ≠ i 0 → A.map (b (0, y)) ∈ range φ)
    (hend : ∀ a, a ≠ 0 → ‖a‖ ≤ 1 → A.map (b (0, i a)) = φ (inversion 0 1 a, 0))
    (hUφ : ∀ j p, A.map (U j p) ∈ range φ)
    (hBK : ∀ z, (∀ j, z ∉ U j '' (ball 0 1 ×ˢ univ)) → B.map (K z) = A.map z)
    (hBG : ∀ j q, ‖q.2‖ < 1 → B.map (G j q) ∈ range φ) :
    ∃ β : EuclideanSpace ℝ (Fin 3) → B.space.carrier, ContMDiff (𝓡 3) (𝓡∂ 4) ∞ β ∧ Injective β ∧
      (∀ x, Injective (mfderiv (𝓡 3) (𝓡∂ 4) β x)) ∧ (∀ x, B.map (β x) ∈ range φ) ∧
      ∃ R, ∀ x, R ≤ ‖x‖ → B.map (β x) = φ (x, 0) := by
  have hEx := g.isSurgeryExchange
  set τS : Fin E.numComponents → ℝ × ℂ → SphereThree := fun j p => toSphereThree (τ j p)
  have : Nonempty SphereThree := ⟨SphereThree.northPole⟩
  have hδ0 : |(0 : ℝ)| < δ := by
    rw [abs_zero]
    exact hb.pos
  have hbi : InjOn (fun y => b (0, y)) {i 0}ᶜ := fun y hy z hz h =>
    (Prod.ext_iff.1 (hb.injOn (x₁ := (0, y)) ⟨hδ0, hy⟩ (x₂ := (0, z)) ⟨hδ0, hz⟩ h)).2
  have hUz : ∀ j z t, U j (planeIncl z, Circle.exp (2 * π * t)) = b (0, σ j (t, squash ρ z)) := by
    intro j z t
    rw [hU j _ t (planeIncl_coords _).2, squash_planeIncl, (planeIncl_coords _).1]
  have hU0 : ∀ j t, U j (0, Circle.exp (2 * π * t)) = b (0, σ j (t, 0)) := fun j t => by
    have h := hUz j 0 t
    rwa [map_zero, squash_zero] at h
  obtain ⟨J, hJ, hJc, hJd, hJi⟩ := (isMultiExchange_of_isSurgerySystem hK).exists_sphereLevel g
    (S := {i 0}ᶜ) (ι := fun y => b (0, y))
    (fun y hy => (hb.isLocalDiffeomorphAt (0, y) hδ0 hy).contMDiffAt.comp y
      (contMDiffAt_const.prodMk contMDiffAt_id))
    (fun y hy => injective_mfderiv_slice (hb.isLocalDiffeomorphAt (0, y) hδ0 hy)) hbi hσ
    (φ := fun _ => squash ρ) (fun _ => squash_zero _)
    (fun _ q => isLocalDiffeomorphAt_squash_snd hρ q) (fun _ s hs => exists_squash_mul hρ hs) hUz
  -- the end of the level is off the tubes
  have hUcpt : IsCompact (⋃ j, A.map '' (U j '' (closedBall 0 1 ×ˢ univ))) :=
    isCompact_iUnion fun j => (((isCompact_closedBall _ _).prod isCompact_univ).image
      (hK.circleTube j).isLocalDiffeomorph.contMDiff.continuous).image A.map.continuous
  obtain ⟨R, hR⟩ := hφ.exists_norm_le hUcpt (iUnion_subset fun j => by
    rintro _ ⟨_, ⟨p, -, rfl⟩, rfl⟩
    exact hUφ j p)
  obtain ⟨c, hc, hc1, hcU⟩ : ∃ c : ℝ, 0 < c ∧ 4 * c ≤ 1 ∧ ∀ a, a ≠ 0 → ‖a‖ < 4 * c →
      ∀ j, b (0, i a) ∉ U j '' (closedBall 0 1 ×ˢ univ) := by
    have hR0 : 0 < |R| + 1 := by positivity
    have h4 : 4 * (1 / (4 * (|R| + 1))) = 1 / (|R| + 1) := by field_simp
    have h1 : 1 / (|R| + 1) ≤ 1 := by
      rw [div_le_one hR0]
      linarith [abs_nonneg R]
    refine ⟨1 / (4 * (|R| + 1)), by positivity, h4.trans_le h1, fun a ha hac j hj => ?_⟩
    rw [h4] at hac
    have h2 := hR (inversion 0 1 a, 0) (mem_iUnion.2 ⟨j, _, hj, hend a ha (hac.le.trans h1)⟩)
    have h3 := (norm_fst_le ((inversion 0 1 a, 0) : CellModel 3 1)).trans h2
    rw [FurtherTheory.Disorientation.norm_inversion, ← one_div,
      div_le_iff₀ (norm_pos_iff.2 ha)] at h3
    rw [lt_div_iff₀ hR0] at hac
    nlinarith [le_abs_self R, norm_nonneg a]
  have hn : ∀ a, ‖a‖ < 4 * c → i a ∉ tubeCores σ := fun a ha hm => by
    obtain ⟨j, t, hjt⟩ := mem_iUnion.1 hm
    change σ j (t, 0) = i a at hjt
    refine hcU a (fun h => hσ j t (hjt.trans (congrArg i h))) ha j
      ⟨(0, Circle.exp (2 * π * t)), ⟨mem_closedBall_self zero_le_one, trivial⟩, ?_⟩
    rw [hU0, hjt]
  let k := invFunOn ψ (tubeCores τS)ᶜ
  have hk : ∀ {y}, y ∉ tubeCores σ → k y ∉ tubeCores τS ∧ ψ (k y) = y := fun hy =>
    hEx.invFunOn_spec hy
  -- two balls of the three-sphere
  have hball : ∀ v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
      IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ v → Injective v → (∀ a, ‖v a‖ < 4 * c) →
      IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (fun a => k (i (v a))) ∧
        Injective fun a => k (i (v a)) := fun v hv hvi hvc =>
    ⟨fun a => ((hv a).comp _ _ (hi _)).comp _ _ (hEx.isLocalDiffeomorphAt_invFunOn (hn _ (hvc a))),
      fun a a' h => hvi (hij ((hk (hn _ (hvc a))).2.symm.trans ((congrArg ψ h).trans
        (hk (hn _ (hvc a'))).2)))⟩
  have hsc : ∀ m : ℝ, m ≠ 0 →
      IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ fun a : EuclideanSpace ℝ (Fin 3) => m • a := fun m hm =>
    (ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (M₁ := EuclideanSpace ℝ (Fin 3))
      (Units.mk0 m hm)).toDiffeomorph.isLocalDiffeomorph
  obtain ⟨w, hw, hwi, hw2, hw1, -⟩ := exists_unitSqueeze (E := EuclideanSpace ℝ (Fin 3))
  obtain ⟨a₁, ha₁⟩ := exists_norm_eq (EuclideanSpace ℝ (Fin 3)) (show 0 ≤ 3 * c by positivity)
  have hv₀ : ∀ a, 2 * c < ‖a₁ + squash c a‖ ∧ ‖a₁ + squash c a‖ < 4 * c := fun a => by
    have h1 := norm_squash_lt hc a
    have h2 := norm_sub_le (a₁ + squash c a) (squash c a)
    rw [add_sub_cancel_right, ha₁] at h2
    exact ⟨by linarith, (norm_add_le _ _).trans_lt (by linarith)⟩
  have hv₁ : ∀ a, ‖c • w a‖ < 2 * c := fun a => by
    rw [norm_smul, Real.norm_of_nonneg hc.le, mul_comm 2]
    exact mul_lt_mul_of_pos_left (hw2 a) hc
  let T : Diffeomorph (𝓡 3) (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) ∞ :=
    { toEquiv := Equiv.addLeft a₁
      contMDiff_toFun := (contDiff_const.add contDiff_id).contMDiff
      contMDiff_invFun := (contDiff_const.add contDiff_id).contMDiff }
  obtain ⟨h₀, j₀⟩ := hball (fun a => a₁ + squash c a)
    (fun a => (isLocalDiffeomorph_squash hc a).comp _ _ (T.isLocalDiffeomorph _))
    (fun a a' h => injective_squash hc (add_left_cancel h)) fun a => (hv₀ a).2
  obtain ⟨h₁, j₁⟩ := hball (fun a => c • w a) (fun a => (hw a).comp _ _ (hsc c hc.ne' _))
    (fun a a' h => hwi (smul_right_injective _ hc.ne' h)) fun a => (hv₁ a).trans (by linarith)
  obtain ⟨G₀, s, r, hs, hr, hG₀, hG₀i, hG₀r, -, hG₀e⟩ := exists_radialChart h₀ h₁ j₀ j₁
    (disjoint_left.2 (by
      rintro _ ⟨a, rfl⟩ ⟨a', h⟩
      have h1 := (hk (hn _ ((hv₁ a').trans (by linarith)))).2.symm.trans ((congrArg ψ h).trans
        (hk (hn _ (hv₀ a).2)).2)
      have h2 := (hv₀ a).1
      rw [← hij h1] at h2
      exact h2.not_gt (hv₁ a')))
  have hi0 : i 0 ∉ tubeCores σ := hn 0 (by rw [norm_zero]; positivity)
  have hG₀0 : ∀ x, G₀ x ∉ tubeCores τS → ψ (G₀ x) ∈ ({i 0}ᶜ : Set L.carrier) := fun x hx h => by
    have h1 : G₀ x ∈ ({k (i (c • w 0))}ᶜ : Set SphereThree) := hG₀r ▸ mem_range_self x
    refine h1 ?_
    rw [hw1 0 (by simp), smul_zero]
    exact hEx.injOn hx (hk hi0).1 (h.trans (hk hi0).2.symm)
  -- the part of the three-sphere off the point lies over the tube
  have hJφ : ∀ y, (y ∉ tubeCores τS → ψ y ∈ ({i 0}ᶜ : Set L.carrier)) → B.map (J y) ∈ range φ := by
    intro y hy
    by_cases hyc : y ∈ tubeCores τS
    · obtain ⟨j, v, rfl⟩ := mem_iUnion.1 hyc
      show B.map (J (toSphereThree (τ j (v, 0)))) ∈ _
      rw [hJc]
      exact hBG j _ (by simp [equatorModel])
    rw [hJ y hyc]
    by_cases hU1 : ∀ j, b (0, ψ y) ∉ U j '' (ball 0 1 ×ˢ univ)
    · rw [hBK _ hU1]
      exact hbφ _ (hy hyc)
    push Not at hU1
    obtain ⟨j, ⟨a, θ⟩, ⟨ha, -⟩, hz⟩ := hU1
    rcases eq_or_ne a 0 with rfl | ha0
    · obtain ⟨t, rfl⟩ := exists_exp_two_pi_eq θ
      exact (hEx.notMem_tubeCores hyc (mem_iUnion.2 ⟨j, t, hbi (hσ j t) (hy hyc)
        ((hU0 j t).symm.trans hz)⟩)).elim
    · rw [← hz, hK.map_tube j a ha0 θ]
      refine hBG j _ ?_
      rw [norm_smul, norm_norm, Manifold.CircleSurgery.norm_circleVector, mul_one]
      exact mem_ball_zero_iff.1 ha
  -- the ball
  have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hm : s * c * r ≠ 0 :=
    mul_ne_zero (mul_ne_zero (left_ne_zero_of_mul_eq_one hs2) hc.ne') hr.ne'
  let D : EuclideanSpace ℝ (Fin 3) → SphereThree := fun x => G₀ ((s * c * r) • x)
  have hDd : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ D := fun x => (hsc _ hm x).comp _ _ (hG₀ _)
  have hDJ : ∀ x, ContMDiffAt (𝓡 3) (𝓡∂ 4) ∞ J (D x) ∧ Injective (mfderiv (𝓡 3) (𝓡∂ 4) J (D x)) :=
    fun x => hJd _ (hG₀0 _)
  refine ⟨J ∘ D, fun x => (hDJ x).1.comp x (hDd x).contMDiffAt,
    fun x y h => smul_right_injective _ hm (hG₀i (hJi (hG₀0 _) (hG₀0 _) h)), fun x => ?_,
    fun x => hJφ _ (hG₀0 _), max 1 r / (c * r), fun x hx => ?_⟩
  · rw [mfderiv_comp x ((hDJ x).1.mdifferentiableAt (by simp))
      ((hDd x).mdifferentiableAt (by simp))]
    exact (hDJ x).2.comp ((hDd x).mfderivToContinuousLinearEquiv (by simp)).injective
  · have hcr : 0 < c * r := mul_pos hc hr
    rw [div_le_iff₀ hcr] at hx
    have hx1 : 1 ≤ ‖x‖ * (c * r) := (le_max_left _ _).trans hx
    have hxc : 1 ≤ c * ‖x‖ := by
      have := (le_max_right _ _).trans hx
      nlinarith
    have hx0 : 0 < ‖x‖ := pos_of_mul_pos_right (by linarith) hc.le
    have hn1 : ‖(s * c * r) • x‖ = ‖x‖ * (c * r) := by
      have h1 : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
      rw [norm_smul, Real.norm_eq_abs, mul_assoc s, abs_mul, h1, one_mul, abs_of_pos hcr, mul_comm]
    have he : (s * r / ‖(s * c * r) • x‖ ^ 2) • (s * c * r) • x = (c⁻¹ * (‖x‖ ^ 2)⁻¹) • x := by
      rw [hn1, smul_smul]
      congr 1
      field_simp
      linear_combination hs2
    have ha : inversion 0 1 x = (‖x‖ ^ 2)⁻¹ • x := by
      simp [inversion]
    have han : ‖inversion 0 1 x‖ ≤ c := by
      rw [FurtherTheory.Disorientation.norm_inversion, inv_le_iff_one_le_mul₀ hx0]
      exact hxc
    have ha0 : inversion 0 1 x ≠ 0 := fun h => (norm_pos_iff.1 hx0)
      ((EuclideanGeometry.inversion_eq_center one_ne_zero).1 h)
    have hDx : D x = k (i (inversion 0 1 x)) := by
      refine (hG₀e _ (hn1 ▸ hx1)).trans ?_
      rw [he]
      show k (i (c • w _)) = _
      have h1 : c • (c⁻¹ * (‖x‖ ^ 2)⁻¹) • x = inversion 0 1 x := by
        rw [ha, smul_smul, mul_inv_cancel_left₀ hc.ne']
      have h2 := congrArg norm h1
      rw [norm_smul, Real.norm_of_nonneg hc.le] at h2
      rw [hw1 _ (le_of_mul_le_mul_left (by rw [h2, mul_one]; exact han) hc), h1]
    show B.map (J (D x)) = _
    have hic := hk (hn (inversion 0 1 x) (han.trans_lt (by linarith)))
    rw [hDx, hJ _ hic.1, hic.2, hBK _ fun j hj => hcU _ ha0 (han.trans_lt (by linarith)) j
      (image_mono (prod_mono ball_subset_closedBall subset_rfl) hj), hend _ ha0 (by linarith),
      EuclideanGeometry.inversion_inversion 0 one_ne_zero]

end HandleCalculus.Gompf
