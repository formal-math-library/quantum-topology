/-
Rotations of discs.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.Discs
import Canon.Lemmas.FurtherProofs.OoguriVafa.DiscOfDegreeOne

/-!
# Rotations of discs

A disjoint union of discs can be rotated, each disc by itself.  These are the biholomorphisms that
preserve the maps `t ↦ t ^ m` up to constants.

## Main definitions

* `GromovWitten.FixedMaps.turnDisc`: the rotations of a disc.
* `GromovWitten.FixedMaps.turnDiscsDiffeo`: the rotations of a family of discs.

## Main results

* `GromovWitten.FixedMaps.isBiholomorphism_turnDiscs`
* `GromovWitten.FixedMaps.exists_eq_turnDisc`
* `GromovWitten.FixedMaps.forall_discCoord_eq_iff`
-/

open BorderedRiemannSurface Canon.Models CayleyDisc EuclideanHalfSpace FloerTheory.BorderedNice Set
open Filter SkeinsOnBranes Topology
open scoped ContDiff Manifold

noncomputable section

namespace GromovWitten.FixedMaps

variable {ι : Type}

/-- In the charts a family of discs is the disc. -/
theorem contMDiff_snd_discFamily :
    ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ fun p : DiscFamily ι => (p.2 : Surface) := fun p => by
  obtain ⟨i, q, rfl⟩ := DiscFamily.exists_mk_eq p
  refine contMDiffAt_iff.2 ⟨(DiscFamily.continuous_iff (f := fun p : DiscFamily ι =>
    (p.2 : Surface)).2 fun i => continuous_id).continuousAt, ?_⟩
  have h := (contMDiffAt_iff.1 (contMDiffAt_id (I := 𝓡∂ 2) (n := ∞) (x := q))).2
  have h1 : extChartAt (𝓡∂ 2) (DiscFamily.mk i q) (DiscFamily.mk i q) = extChartAt (𝓡∂ 2) q q :=
    congrArg (𝓡∂ 2) (chartAt_mk i q q)
  rw [h1]
  exact h

/-- The rotations of a disc. -/
def turnDisc (ζ : Circle) (q : Surface) : Surface :=
  ⟨ζ * val q, by
    rw [mem_closedBall_zero_iff, norm_mul, Circle.norm_coe, one_mul]
    exact norm_val_le _⟩

@[simp]
theorem val_turnDisc (ζ : Circle) (q : Surface) : val (turnDisc ζ q) = ζ * val q :=
  rfl

/-- The rotations of a family of discs. -/
def turnDiscs (ζ : ι → Circle) (p : DiscFamily ι) : DiscFamily ι :=
  DiscFamily.mk p.1 (turnDisc (ζ p.1) p.2)

theorem turnDiscs_inv (ζ : ι → Circle) (p : DiscFamily ι) : turnDiscs ζ⁻¹ (turnDiscs ζ p) = p :=
  congrArg (DiscFamily.mk p.1) (val_injective (by simp [turnDiscs, DiscFamily.mk]))

theorem turnDiscs_injective : Function.Injective (turnDiscs : (ι → Circle) → _) := fun ζ ζ' h => by
  funext i
  have h1 := (DiscFamily.mk_eq_mk.1 (congrFun h (DiscFamily.mk i ⟨1, by simp⟩))).2
  have h2 : (ζ i : ℂ) * 1 = ζ' i * 1 := congrArg val h1
  exact Circle.ext (by simpa using h2)

theorem contMDiff_turnDiscs (ζ : ι → Circle) : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ (turnDiscs ζ) := by
  intro p
  obtain ⟨i, q, rfl⟩ := DiscFamily.exists_mk_eq p
  have h : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ (turnDisc (ζ i)) :=
    FurtherProofs.OoguriVafa.contMDiff_of_val ((contDiff_const.mul contDiff_id).contMDiff.comp
      SkeinsOnBranes.Disc.contMDiff_val)
  refine (((contMDiff_mk i).comp (h.comp contMDiff_snd_discFamily)) _).congr_of_eventuallyEq ?_
  filter_upwards [(DiscFamily.isOpenEmbedding_mk i).isOpen_range.mem_nhds (mem_range_self q)]
  rintro _ ⟨r, rfl⟩
  rfl

theorem isHolomorphic_turnDiscs (ζ : ι → Circle) : IsHolomorphic (turnDiscs ζ) := by
  refine ⟨(contMDiff_turnDiscs ζ).continuous, fun e he e' he' => ?_⟩
  obtain ⟨i, b, rfl⟩ := DiscFamily.exists_chart he
  obtain ⟨j, c, rfl⟩ := DiscFamily.exists_chart he'
  refine isHolomorphicInside_of_eventuallyEq fun z hz hs => ?_
  have hv (u : ℂ) (hu : 0 < u.im) : val ((chart b).symm (ofComplex u)) = invCayley b u := by
    rw [val_chart_symm, toComplex_ofComplex hu.le]
  obtain ⟨-, r, hr, hri⟩ := hs
  obtain ⟨rfl, hr'⟩ := DiscFamily.mk_eq_mk.1 hri
  have h1 : (ζ j : ℂ) * invCayley b z ≠ centre c := fun h => hr (by
    rw [hr', ← h, ← hv z hz]
    rfl)
  have h2 : DifferentiableAt ℂ (fun u => (ζ j : ℂ) * invCayley b u) z :=
    (SkeinsOnBranes.Disc.hasDerivAt_invCayley (add_I_ne_zero hz.le)).differentiableAt.const_mul _
  refine ⟨fun u => cayley c (ζ j * invCayley b u),
    ((h2.const_add _).const_mul _).div (h2.const_sub _) (sub_ne_zero.2 h1.symm), ?_⟩
  filter_upwards [Complex.continuous_im.continuousAt.eventually (lt_mem_nhds hz)] with u hu
  refine (congrArg toComplex (OpenPartialHomeomorph.lift_openEmbedding_apply _
    (DiscFamily.isOpenEmbedding_mk j))).trans ((toComplex_chart c _).trans ?_)
  rw [← hv u hu]
  rfl

/-- The rotations of a family of discs as a diffeomorphism. -/
def turnDiscsDiffeo (ζ : ι → Circle) : DiscFamily ι ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ DiscFamily ι where
  toFun := turnDiscs ζ
  invFun := turnDiscs ζ⁻¹
  left_inv := turnDiscs_inv ζ
  right_inv p := by simpa using turnDiscs_inv ζ⁻¹ p
  contMDiff_toFun := contMDiff_turnDiscs ζ
  contMDiff_invFun := contMDiff_turnDiscs ζ⁻¹

theorem isBiholomorphism_turnDiscs (ζ : ι → Circle) : IsBiholomorphism (turnDiscsDiffeo ζ) :=
  ⟨isHolomorphic_turnDiscs ζ, isHolomorphic_turnDiscs ζ⁻¹⟩

/-- A continuous map `φ` of the disc with `φ(q) ^ m = c q ^ m` is a rotation. -/
theorem exists_eq_turnDisc {m : ℕ} (hm : 0 < m) {c : Circle} {φ : Surface → Surface}
    (hφ : Continuous φ) (h : ∀ q, val (φ q) ^ m = c * val q ^ m) :
    ∃ ζ : Circle, ζ ^ m = c ∧ ∀ q, φ q = turnDisc ζ q := by
  let T : Set ℂ := {z | z ^ m = c}
  have hT : T.Finite := (Polynomial.nthRoots m (c : ℂ)).toFinset.finite_toSet.subset fun z hz =>
    Multiset.mem_toFinset.2 ((Polynomial.mem_nthRoots hm).2 hz)
  let j : Ioc (0 : ℝ) 1 × Circle → Surface := fun p => ⟨p.1 * p.2, by
    rw [mem_closedBall_zero_iff, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_of_nonneg p.1.2.1.le]
    exact p.1.2.2⟩
  have hj : Continuous j := Continuous.subtype_mk (by fun_prop) _
  have hj0 (p) : val (j p) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.2 p.1.2.1.ne') p.2.coe_ne_zero
  let r : Ioc (0 : ℝ) 1 × Circle → ℂ := fun p => val (φ (j p)) / val (j p)
  have hr : Continuous r := (continuous_val.comp (hφ.comp hj)).div (continuous_val.comp hj) hj0
  have hrT (p) : r p ∈ T := by
    show (_ / _) ^ m = _
    rw [div_pow, h, mul_div_cancel_right₀ _ (pow_ne_zero m (hj0 p))]
  have : PreconnectedSpace (Ioc (0 : ℝ) 1) :=
    isPreconnected_iff_preconnectedSpace.1 isPreconnected_Ioc
  have hc (p p') : r p = r p' := isPreconnected_univ.constant_of_mapsTo hT.isDiscrete
    hr.continuousOn (fun p _ => hrT p) (mem_univ p) (mem_univ p')
  let p₀ : Ioc (0 : ℝ) 1 × Circle := (⟨1, by simp⟩, 1)
  have h1 : r p₀ ^ m = c := hrT p₀
  have h2 : ‖r p₀‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) hm.ne').1 (by
    rw [← norm_pow, h1, Circle.norm_coe])
  obtain ⟨ζ, hζ⟩ : ∃ ζ : Circle, (ζ : ℂ) = r p₀ := ⟨⟨_, mem_sphere_zero_iff_norm.2 h2⟩, rfl⟩
  refine ⟨ζ, Circle.ext (by rw [Circle.coe_pow, hζ, h1]), fun q => val_injective ?_⟩
  rw [val_turnDisc, hζ]
  by_cases hq : val q = 0
  · have h3 := h q
    rw [hq, zero_pow hm.ne', mul_zero] at h3
    rw [hq, mul_zero, pow_eq_zero_iff hm.ne' |>.1 h3]
  · have h3 : 0 < ‖val q‖ := norm_pos_iff.2 hq
    let p : Ioc (0 : ℝ) 1 × Circle := (⟨‖val q‖, h3, norm_val_le q⟩,
      ⟨val q / ‖val q‖, mem_sphere_zero_iff_norm.2 (by simp [hq])⟩)
    have h4 : j p = q := val_injective (mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 h3.ne'))
    rw [← div_eq_iff hq]
    have h5 := hc p p₀
    change val (φ (j p)) / val (j p) = _ at h5
    rwa [h4] at h5

/-- The rotations preserve the boundary circles. -/
theorem turnDiscs_image_loop {h : ℕ} (ζ : Fin h → Circle) (j : Fin h) :
    turnDiscs ζ '' range (discLoop j) = range (discLoop j) := by
  have h1 (ζ : Fin h → Circle) : turnDiscs ζ '' range (discLoop j) ⊆ range (discLoop j) := by
    rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
    obtain ⟨⟨_, s⟩, ⟨-, hs⟩, -⟩ := Disc.existsUnique_circleCurve
      (p := turnDisc (ζ j) (Disc.circleCurve t)) ((mem_boundary_iff _).2 (by
        rw [val_turnDisc, norm_mul, Circle.norm_coe, one_mul]
        exact (mem_boundary_iff _).1 (Disc.circleCurve_mem_boundary t)))
    exact ⟨s, congrArg (DiscFamily.mk j) hs⟩
  refine (h1 ζ).antisymm fun p hp => ⟨_, h1 ζ⁻¹ (mem_image_of_mem _ hp), ?_⟩
  simpa using turnDiscs_inv ζ⁻¹ p

variable {P Q h : ℕ} {μ : Fin h → ℕ}

/-- A component of a family of discs goes to itself if its boundary circle does. -/
theorem exists_mk_eq_of_image_loop {e' : DiscFamily (Fin h) → DiscFamily (Fin h)}
    (he' : Continuous e') {j : Fin h} (hj : e' '' range (discLoop j) = range (discLoop j)) :
    ∃ φ : Surface → Surface, Continuous φ ∧
      ∀ q, e' (DiscFamily.mk j q) = DiscFamily.mk j (φ q) := by
  obtain ⟨t, ht⟩ := hj.le (mem_image_of_mem e' (mem_range_self 0))
  have h1 : Continuous (e' ∘ DiscFamily.mk j) :=
    he'.comp (DiscFamily.isOpenEmbedding_mk j).continuous
  have h2 (q) : e' (DiscFamily.mk j q) ∈ range (DiscFamily.mk j) := by
    refine (DiscFamily.connectedComponent_mk j (Disc.circleCurve t)).le ?_
    exact (isPreconnected_range h1).subset_connectedComponent ⟨_, ht.symm⟩ (mem_range_self q)
  choose φ hφ using h2
  exact ⟨φ, (DiscFamily.isOpenEmbedding_mk j).isInducing.continuous_iff.2
    (h1.congr fun q => (hφ q).symm), fun q => (hφ q).symm⟩

/-- Numbers with the same powers for two coprime exponents are equal. -/
theorem eq_of_pow_eq_pow {m n : ℕ} (h : m.Coprime n) {a b : ℂ} (hm : a ^ m = b ^ m)
    (hn : a ^ n = b ^ n) : a = b := by
  by_cases hb : b = 0
  · subst hb
    rcases m.eq_zero_or_pos with rfl | h0
    · rw [Nat.coprime_zero_left] at h
      simpa [h] using hn
    · rw [zero_pow h0.ne'] at hm
      exact (pow_eq_zero_iff h0.ne').1 hm
  · have h1 (k : ℕ) (hk : a ^ k = b ^ k) : (a / b) ^ k = 1 := by
      rw [div_pow, hk, div_self (pow_ne_zero k hb)]
    have h2 := pow_gcd_eq_one.2 ⟨h1 m hm, h1 n hn⟩
    rw [h, pow_one] at h2
    exact (div_eq_one_iff_eq hb).1 h2

/-- **The automorphisms of the discs** `t ↦ (t^(Q μ_j), t^(P μ_j), 0)`, up to a rotation of the
target, are rotations. -/
theorem forall_discCoord_eq_iff (hPQ : P.Coprime Q) (hμ : ∀ j, 0 < μ j) {c : Circle}
    {e : DiscFamily (Fin h) ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ DiscFamily (Fin h)} :
    ((∀ j, e '' range (discLoop j) = range (discLoop j)) ∧
      ∀ p, discCoord P Q μ (e p) = turnCoord P Q c (discCoord P Q μ p)) ↔
        ∃ ζ : Fin h → Circle, (∀ j, ζ j ^ μ j = c) ∧ e = turnDiscsDiffeo ζ := by
  constructor
  · rintro ⟨h1, h2⟩
    have h3 (j : Fin h) : ∃ ζ : Circle, ζ ^ μ j = c ∧
        ∀ q, e (DiscFamily.mk j q) = DiscFamily.mk j (turnDisc ζ q) := by
      obtain ⟨φ, hφ, hj⟩ := exists_mk_eq_of_image_loop e.continuous (h1 j)
      have h4 (q : Surface) : val (φ q) ^ μ j = c * val q ^ μ j := by
        have h5 := h2 (DiscFamily.mk j q)
        rw [hj] at h5
        have h6 : val (φ q) ^ (Q * μ j) = c ^ Q * val q ^ (Q * μ j) := congrFun h5 0
        have h7 : val (φ q) ^ (P * μ j) = c ^ P * val q ^ (P * μ j) := congrFun h5 1
        rw [pow_mul', pow_mul', ← mul_pow] at h6 h7
        exact eq_of_pow_eq_pow hPQ h7 h6
      obtain ⟨ζ, h5, h6⟩ := exists_eq_turnDisc (hμ j) hφ h4
      exact ⟨ζ, h5, fun q => (hj q).trans (congrArg _ (h6 q))⟩
    choose ζ hζ hζ' using h3
    refine ⟨ζ, hζ, ?_⟩
    ext p
    obtain ⟨j, q, rfl⟩ := DiscFamily.exists_mk_eq p
    exact hζ' j q
  · rintro ⟨ζ, hζ, rfl⟩
    refine ⟨turnDiscs_image_loop ζ, fun p => ?_⟩
    obtain ⟨j, q, rfl⟩ := DiscFamily.exists_mk_eq p
    have h1 (m : ℕ) : val (turnDisc (ζ j) q) ^ (m * μ j) =
        (c ^ (m : ℤ) : Circle) • val q ^ (m * μ j) := by
      rw [val_turnDisc, mul_pow, pow_mul', ← Circle.coe_pow, hζ, zpow_natCast, Circle.smul_def,
        Circle.coe_pow, smul_eq_mul]
    funext i
    fin_cases i
    exacts [h1 Q, h1 P, (smul_zero _).symm, (smul_zero _).symm]

end GromovWitten.FixedMaps
