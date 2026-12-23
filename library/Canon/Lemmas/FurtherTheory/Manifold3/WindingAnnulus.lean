/-
Annuli on the boundary of the solid torus that wind around it several times.
-/
import Canon.Lemmas.Kirby.DiscPoint
import Canon.Lemmas.Manifold3.CharacteristicPairExamples
import Canon.Lemmas.Manifold3.Pi1Injective
import Canon.Lemmas.Manifold3.SeifertFibred.Basic
import Canon.Lemmas.Manifold3.SeifertFibred.RegimeModels
import Canon.Lemmas.TopManifold.Boundary
import Canon.Lemmas.Topology.CircleDegree

/-!
# Annuli winding around the solid torus

The exterior of a torus knot of type `(2, n)` cut along its Möbius band is a solid torus, and the
two sides of the band form an annulus on its boundary which winds `n` times around it.  This annulus
is a union of fibres of a Seifert fibration whose core is an exceptional fibre of order `n`.  The
solid torus is an interval bundle with its ends in this annulus only for `n = 1` and `n = 2`: a loop
around the annulus and its image under the involution of the bundle have a norm, which is twice the
loop on the annulus but `n` times something in the solid torus.

## Main results

* `FurtherTheory.isPi1Injective_windingAnnulus`.
* `FurtherTheory.dvd_two_of_involution`.
-/

open Set Metric Topology TopManifold Manifold3
open scoped ComplexConjugate

namespace FurtherTheory

/-- The annulus on the boundary of the solid torus that winds `n` times around it. -/
def windingAnnulus (n : ℕ) : Set (closedBall (0 : ℂ) 1 × Circle) :=
  {x | ‖(x.1 : ℂ)‖ = 1 ∧ 0 ≤ ((x.1 : ℂ) ^ n * conj (x.2 : ℂ)).re}

/-- The annulus as an embedded product. -/
noncomputable def windingMap (n : ℕ) (p : Circle × unitInterval) :
    closedBall (0 : ℂ) 1 × Circle :=
  (Circle.toClosedBall p.1, p.1 ^ n * Circle.exp (Real.pi * (1 / 2 - p.2)))

theorem continuous_windingMap (n : ℕ) : Continuous (windingMap n) := by
  unfold windingMap
  fun_prop

theorem angle_mem (s : unitInterval) :
    Real.pi * (1 / 2 - (s : ℝ)) ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) := by
  have := Real.pi_pos
  have := s.2.1
  have := s.2.2
  constructor <;> nlinarith

theorem injective_windingMap (n : ℕ) : Function.Injective (windingMap n) := by
  rintro ⟨u, s⟩ ⟨v, t⟩ h
  obtain rfl : u = v := Circle.ext (congrArg (fun x : closedBall (0 : ℂ) 1 × Circle => (x.1 : ℂ)) h)
  have h2 : Circle.exp (Real.pi * (1 / 2 - s)) = Circle.exp (Real.pi * (1 / 2 - t)) :=
    mul_left_cancel (congrArg Prod.snd h)
  have hs := angle_mem s
  have ht := angle_mem t
  have hπ := Real.pi_pos
  have h3 := congrArg (fun z : Circle => Complex.arg z) h2
  rw [Circle.arg_exp (by linarith [hs.1]) (by linarith [hs.2]),
    Circle.arg_exp (by linarith [ht.1]) (by linarith [ht.2])] at h3
  have h4 := mul_left_cancel₀ hπ.ne' h3
  exact Prod.ext rfl (Subtype.ext (by linarith))

theorem isEmbedding_windingMap (n : ℕ) : IsEmbedding (windingMap n) :=
  ((continuous_windingMap n).isClosedEmbedding (injective_windingMap n)).isEmbedding

theorem range_windingMap (n : ℕ) : range (windingMap n) = windingAnnulus n := by
  ext ⟨z, w⟩
  constructor
  · rintro ⟨⟨u, s⟩, h⟩
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
    refine ⟨Circle.norm_coe u, ?_⟩
    have e : (u : ℂ) ^ n * conj ((u ^ n * Circle.exp (Real.pi * (1 / 2 - s)) : Circle) : ℂ) =
        conj (Circle.exp (Real.pi * (1 / 2 - s)) : ℂ) := by
      rw [Circle.coe_mul, Circle.coe_pow, map_mul, ← mul_assoc, Complex.mul_conj,
        Complex.normSq_eq_norm_sq, norm_pow, Circle.norm_coe]
      simp
    show 0 ≤ ((u : ℂ) ^ n * conj ((u ^ n * Circle.exp (Real.pi * (1 / 2 - s)) : Circle) : ℂ)).re
    rw [e, Complex.conj_re, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
    exact Real.cos_nonneg_of_mem_Icc (angle_mem s)
  · rintro ⟨hz, hre⟩
    let u : Circle := Circle.ofNormOne z hz
    have hu : (u : ℂ) = z := rfl
    let v : Circle := w * (u ^ n)⁻¹
    have hv : 0 ≤ (v : ℂ).re := by
      have e : (v : ℂ) = conj ((z : ℂ) ^ n * conj (w : ℂ)) := by
        simp only [v, Circle.coe_mul, Circle.coe_inv_eq_conj, Circle.coe_pow, hu, map_mul,
          Complex.conj_conj, map_pow]
        ring
      rw [e, Complex.conj_re]
      exact hre
    have harg := abs_le.1 (Complex.abs_arg_le_pi_div_two_iff.2 hv)
    have hπ := Real.pi_pos
    refine ⟨(u, ⟨1 / 2 - Complex.arg v / Real.pi, ?_, ?_⟩), Prod.ext rfl ?_⟩
    · have : Complex.arg v / Real.pi ≤ 1 / 2 := by
        rw [div_le_iff₀ hπ]
        linarith [harg.2]
      linarith
    · have : -(1 / 2) ≤ Complex.arg v / Real.pi := by
        rw [le_div_iff₀ hπ]
        linarith [harg.1]
      linarith
    · show u ^ n * Circle.exp (Real.pi * (1 / 2 - (1 / 2 - Complex.arg v / Real.pi))) = w
      have e : Real.pi * (1 / 2 - (1 / 2 - Complex.arg v / Real.pi)) = Complex.arg v := by
        field_simp
        ring
      rw [e, Circle.exp_arg]
      simp [v]

/-- The annulus as a product. -/
noncomputable def windingHomeomorph (n : ℕ) : Circle × unitInterval ≃ₜ ↥(windingAnnulus n) :=
  (isEmbedding_windingMap n).toHomeomorph.trans (Homeomorph.setCongr (range_windingMap n))

theorem coe_windingHomeomorph (n : ℕ) (p : Circle × unitInterval) :
    (windingHomeomorph n p : closedBall (0 : ℂ) 1 × Circle) = windingMap n p := rfl

theorem isClosed_windingAnnulus (n : ℕ) : IsClosed (windingAnnulus n) :=
  range_windingMap n ▸ (isCompact_range (continuous_windingMap n)).isClosed

theorem windingAnnulus_subset_boundary (n : ℕ) :
    windingAnnulus n ⊆ boundary 3 (closedBall (0 : ℂ) 1 × Circle) := by
  rw [boundary_solidTorus]
  exact fun _ h => h.1

theorem isTopologicalManifold_windingAnnulus (n : ℕ) :
    IsTopologicalManifold 2 ↥(windingAnnulus n) :=
  CharacteristicPairExamples.isTopologicalManifold_circle_prod_unitInterval.of_homeomorph
    (windingHomeomorph n)

/-- A loop on the annulus winds `n` times as often around the solid torus as around the meridian. -/
theorem degree_windingMap (n : ℕ) (a : C(Circle, Circle)) (s : C(Circle, unitInterval))
    {w : C(Circle, Circle)} (hw : ∀ z, w z = (windingMap n (a z, s z)).2) :
    Circle.degree w = n * Circle.degree a := by
  let e : C(Circle, Circle) := ⟨fun z => Circle.exp (Real.pi * (1 / 2 - s z)), by fun_prop⟩
  have he : Circle.degree e = 0 := by
    rw [Circle.degree_eq_zero_iff_nullhomotopic]
    have h1 : (ContinuousMap.id ℝ).Nullhomotopic := id_nullhomotopic ℝ
    exact ((h1.comp_left ⟨fun z : Circle => Real.pi * (1 / 2 - (s z : ℝ)), by fun_prop⟩).comp_right
      Circle.exp)
  have h := Circle.degree_zpow_mul_zpow a e n 1
  rw [he, mul_zero, add_zero] at h
  rw [← h]
  congr 1
  ext z
  rw [hw]
  simp [windingMap, e]

/-- The annulus is `π₁`-injective. -/
theorem isPi1Injective_windingAnnulus {n : ℕ} (hn : n ≠ 0) : IsPi1Injective (windingAnnulus n) := by
  refine isPi1Injective_of_forall_exists_extension fun d hd hb => ?_
  let β : C(Circle, Circle × unitInterval) :=
    ⟨fun z => (windingHomeomorph n).symm ⟨d (Circle.toClosedBall z), hb _ (Circle.norm_coe z)⟩,
      (windingHomeomorph n).symm.continuous.comp
        ((hd.comp Circle.toClosedBall.continuous).subtype_mk _)⟩
  have hβ : ∀ z, windingMap n (β z) = d (Circle.toClosedBall z) := fun z => by
    rw [← coe_windingHomeomorph]
    exact congrArg Subtype.val ((windingHomeomorph n).apply_symm_apply _)
  let a : C(Circle, Circle) := ⟨fun z => (β z).1, by fun_prop⟩
  let s : C(Circle, unitInterval) := ⟨fun z => (β z).2, by fun_prop⟩
  have hdeg : Circle.degree a = 0 := by
    have h1 := degree_windingMap n a s (w := ⟨fun z => (d (Circle.toClosedBall z)).2, by fun_prop⟩)
      fun z => congrArg Prod.snd (hβ z).symm
    rw [Circle.degree_eq_zero_iff_nullhomotopic.2
      ((Circle.nullhomotopic_iff_exists_extension_closedBall _).2
        ⟨⟨fun z => (d z).2, by fun_prop⟩, fun _ => rfl⟩)] at h1
    exact (mul_eq_zero.1 h1.symm).resolve_left (Nat.cast_ne_zero.2 hn)
  obtain ⟨A, hA⟩ := Circle.exists_extension_closedBall_of_nullhomotopic
    (Circle.degree_eq_zero_iff_nullhomotopic.1 hdeg)
  have : ContractibleSpace unitInterval :=
    (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by norm_num⟩
  obtain ⟨S, hS⟩ := Circle.exists_extension_closedBall_of_nullhomotopic
    ((id_nullhomotopic unitInterval).comp_left s)
  refine ⟨fun z => windingMap n (A z, S z), (continuous_windingMap n).comp (by fun_prop), ?_,
    fun z hz => ?_⟩
  · rintro _ ⟨z, rfl⟩
    exact range_windingMap n ▸ mem_range_self _
  · rw [← Circle.toClosedBall_ofNormOne z hz, ← hβ]
    exact congrArg (windingMap n) (Prod.ext (hA _) (hS _))

open Kirby.UnknotZeroTrace in
/-- The solid torus is an orientable 3-manifold. -/
theorem isOrientableManifold_discCircle :
    IsOrientableManifold (closedBall (0 : ℂ) 1 × Circle) := by
  let ι := Complex.orthonormalBasisOneI.repr
  have hf : Continuous fun x : Disc =>
      (⟨ι.symm x.val, by simpa using x.norm_val_le⟩ : closedBall (0 : ℂ) 1) :=
    (ι.symm.continuous.comp Disc.continuous_val).subtype_mk _
  have hb : Function.Bijective fun x : Disc =>
      (⟨ι.symm x.val, by simpa using x.norm_val_le⟩ : closedBall (0 : ℂ) 1) :=
    ⟨fun x y h => Disc.ext (ι.symm.injective (congrArg Subtype.val h)), fun z =>
      ⟨Disc.mk (ι z) (by simpa using mem_closedBall_zero_iff.1 z.2),
        Subtype.ext (by simp [Disc.val_mk])⟩⟩
  have := Disc.isEmbedding_val.secondCountableTopology
  exact (isOrientableManifold_circle_prod ⟨Disc.orientation⟩).of_homeomorph
    ((Homeomorph.prodComm _ _).trans
      ((Continuous.homeoOfEquivCompactToT2 (f := .ofBijective _ hb) hf).prodCongr (.refl _)))

/-- The solid torus has a Seifert fibration in which the annulus and the boundary are unions of
fibres. -/
theorem exists_seifertFibration_windingAnnulus {n : ℕ} (hn : n ≠ 0) :
    ∃ S : SeifertFibration ↥(univ : Set (closedBall (0 : ℂ) 1 × Circle)), ∀ x y, S.fibres.r x y →
      (x.1 ∈ windingAnnulus n → y.1 ∈ windingAnnulus n) ∧
        (x.1 ∈ boundary 3 (closedBall (0 : ℂ) 1 × Circle) →
          y.1 ∈ boundary 3 (closedBall (0 : ℂ) 1 × Circle)) := by
  refine ⟨(SeifertFibration.ofLocalModels isOrientableManifold_discCircle (fibredSolidTorus 1 n)
    fun _ => ⟨univ, 1, n, Homeomorph.Set.univ _, Filter.univ_mem, fun _ _ _ _ => mem_univ _,
      isCoprime_one_left, Nat.cast_ne_zero.2 hn, fun _ _ => Iff.rfl⟩).map
        (Homeomorph.Set.univ _).symm, ?_⟩
  rintro ⟨⟨z, w⟩, _⟩ ⟨⟨z', w'⟩, _⟩ ⟨θ, h1, h2⟩
  change (z' : ℂ) = (θ ^ (1 : ℤ) : Circle) * (z : ℂ) at h1
  change w' = θ ^ (n : ℤ) * w at h2
  have hnorm : ‖(z' : ℂ)‖ = ‖(z : ℂ)‖ := by rw [h1, norm_mul, Circle.norm_coe, one_mul]
  rw [boundary_solidTorus]
  refine ⟨fun ⟨h3, h4⟩ => ⟨hnorm.trans h3, ?_⟩, fun h3 => hnorm.trans h3⟩
  have e : (z' : ℂ) ^ n * conj (w' : ℂ) = (z : ℂ) ^ n * conj (w : ℂ) := by
    have h5 : (θ : ℂ) ^ n * conj ((θ : ℂ) ^ n) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_pow, Circle.norm_coe]
      simp
    rw [h1, h2]
    simp only [zpow_one, zpow_natCast, Circle.coe_mul, Circle.coe_pow, map_mul, mul_pow]
    linear_combination (z : ℂ) ^ n * conj (w : ℂ) * h5
  exact (congrArg Complex.re e).symm ▸ h4

/-- **The solid torus is an interval bundle over the annulus only for `n = 1` and `n = 2`.** -/
theorem dvd_two_of_involution {n : ℕ} (hn : n ≠ 0) {E : Set (closedBall (0 : ℂ) 1 × Circle)}
    (hE : E = windingAnnulus n) {τ : ↥E → ↥E}
    {h : ↥E × unitInterval → closedBall (0 : ℂ) 1 × Circle} (hτ : Continuous τ)
    (hne : ∀ x, τ x ≠ x) (hh : Continuous h) (hcl : IsClosedMap h) (h1 : ∀ x, h (x, 1) = x)
    (hinj : ∀ x y s t, h (x, s) = h (y, t) ↔ s = t ∧ (x = y ∨ (s = 0 ∧ y = τ x)))
    (hr : range h = univ) : n ∣ 2 := by
  subst hE
  have hinv : ∀ x, τ (τ x) = x := fun x => by
    have h1 : h (τ x, 0) = h (x, 0) := ((hinj x (τ x) 0 0).2 ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩).symm
    exact (((hinj _ _ _ _).1 h1).2.resolve_left (hne x)).2.symm
  -- the coordinate around the annulus, and the loop around it
  let a : C(↥(windingAnnulus n), Circle) :=
    ⟨fun x => ((windingHomeomorph n).symm x).1, by fun_prop⟩
  let γ : C(Circle, ↥(windingAnnulus n)) := ⟨fun z => windingHomeomorph n (z, 0), by fun_prop⟩
  have haγ : ∀ z, a (γ z) = z := fun z =>
    congrArg Prod.fst ((windingHomeomorph n).symm_apply_apply (z, 0))
  -- a loop on the annulus winds `n` times as often in the solid torus
  have hdeg : ∀ δ : C(Circle, ↥(windingAnnulus n)),
      Circle.degree ⟨fun z => (δ z).1.2, by fun_prop⟩ = n * Circle.degree (a.comp δ) := fun δ =>
    degree_windingMap n (a.comp δ) ⟨fun z => ((windingHomeomorph n).symm (δ z)).2, by fun_prop⟩
      fun z => congrArg Prod.snd (congrArg Subtype.val
        ((windingHomeomorph n).apply_symm_apply (δ z))).symm
  -- the image of the loop under the involution is homotopic to it in the solid torus
  let τγ : C(Circle, ↥(windingAnnulus n)) := ⟨fun z => τ (γ z), by fun_prop⟩
  have hmid : ∀ δ : C(Circle, ↥(windingAnnulus n)),
      ContinuousMap.Homotopic ⟨fun z => (h (δ z, 0)).2, by fun_prop⟩
        ⟨fun z => (δ z).1.2, by fun_prop⟩ := fun δ =>
    ⟨{ toFun := fun p => (h (δ p.2, p.1)).2
       continuous_toFun := by fun_prop
       map_zero_left := fun _ => rfl
       map_one_left := fun z => congrArg Prod.snd (h1 (δ z)) }⟩
  have hτγ : Circle.degree (a.comp τγ) = 1 := by
    have e : Circle.degree ⟨fun z => (τγ z).1.2, by fun_prop⟩ =
        Circle.degree ⟨fun z => (γ z).1.2, by fun_prop⟩ := by
      rw [← Circle.degree_eq_of_homotopic (hmid τγ), ← Circle.degree_eq_of_homotopic (hmid γ)]
      congr 1
      ext z
      exact congrArg (fun x : closedBall (0 : ℂ) 1 × Circle => (x.2 : ℂ))
        ((hinj (γ z) (τ (γ z)) 0 0).2 ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩).symm
    rw [hdeg, hdeg, show a.comp γ = ContinuousMap.id Circle from ContinuousMap.ext haγ,
      Circle.degree_id] at e
    exact mul_left_cancel₀ (Nat.cast_ne_zero.2 hn) e
  -- the norm of the coordinate is defined on the solid torus
  have hq : IsQuotientMap (⟨h, hh⟩ : C(↥(windingAnnulus n) × unitInterval, _)) :=
    hcl.isQuotientMap hh (range_eq_univ.1 hr)
  let G : C(↥(windingAnnulus n) × unitInterval, Circle) :=
    ⟨fun p => a p.1 * a (τ p.1), by fun_prop⟩
  have hG : Function.FactorsThrough G (⟨h, hh⟩ : C(↥(windingAnnulus n) × unitInterval, _)) := by
    intro p q hpq
    rcases ((hinj _ _ _ _).1 hpq).2 with h2 | ⟨-, h2⟩
    · simp only [G, ContinuousMap.coe_mk, h2]
    · simp only [G, ContinuousMap.coe_mk, h2, hinv]
      exact mul_comm _ _
  let g : C(closedBall (0 : ℂ) 1 × Circle, Circle) := hq.lift G hG
  have hg : ∀ x, g x.1 = a x * a (τ x) := fun x => by
    have h2 := congrArg (fun f : C(_, Circle) => f (x, 1)) (hq.lift_comp G hG)
    rw [← h1 x]
    exact h2
  have h2 : Circle.degree ⟨fun z => g (γ z).1, by fun_prop⟩ = 2 := by
    have h3 := Circle.degree_zpow_mul_zpow (a.comp γ) (a.comp τγ) 1 1
    rw [hτγ, show a.comp γ = ContinuousMap.id Circle from ContinuousMap.ext haγ,
      Circle.degree_id] at h3
    refine Eq.trans ?_ (h3.trans (by norm_num))
    congr 1
    ext z
    simp [hg, haγ, τγ]
  -- the disc shrinks to its centre, so the degree is a multiple of `n`
  let κ : C(Circle, Circle) := ⟨fun z => g (0, z), by fun_prop⟩
  let ω : C(Circle, Circle) := ⟨fun z => (γ z).1.2, by fun_prop⟩
  have hball : ∀ (t : unitInterval) (x : closedBall (0 : ℂ) 1),
      (t : ℝ) • (x : ℂ) ∈ closedBall (0 : ℂ) 1 := fun t x => by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg t.2.1]
    exact mul_le_one₀ t.2.2 (norm_nonneg _) (mem_closedBall_zero_iff.1 x.2)
  have h3 : ContinuousMap.Homotopic (κ.comp ω) ⟨fun z => g (γ z).1, by fun_prop⟩ :=
    ⟨{ toFun := fun p => g (⟨(p.1 : ℝ) • ((γ p.2).1.1 : ℂ), hball _ _⟩, ω p.2)
       continuous_toFun := by fun_prop
       map_zero_left := fun z => congrArg (fun x => g (x, ω z)) (Subtype.ext (zero_smul ℝ _))
       map_one_left := fun z => congrArg (fun x => g (x, ω z)) (Subtype.ext (one_smul ℝ _)) }⟩
  have h4 : Circle.degree ω = n := by
    rw [hdeg, show a.comp γ = ContinuousMap.id Circle from ContinuousMap.ext haγ,
      Circle.degree_id, mul_one]
  have h5 : (n : ℤ) ∣ (2 : ℕ) := by
    rw [← Circle.degree_eq_of_homotopic h3, Circle.degree_comp, h4] at h2
    exact ⟨_, by rw [← h2.symm.trans (mul_comm _ _)]; rfl⟩
  exact Int.natCast_dvd_natCast.1 h5

end FurtherTheory
