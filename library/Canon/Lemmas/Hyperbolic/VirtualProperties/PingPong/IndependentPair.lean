/-
Two loxodromic elements with different ends.
-/
import Canon.Lemmas.Hyperbolic.VirtualProperties.PingPong.BoundaryProduct
import Canon.Lemmas.Hyperbolic.VirtualProperties.PingPong.Chain
import Canon.Lemmas.Hyperbolic.VirtualProperties.PingPong.FixedPoint

/-!
# An independent pair

## Main results

* `Hyperbolic.tendsto_smul_axis`: the limit of an image of the axis at the end `0`.
* `Hyperbolic.exists_independent_pair`: two elements whose powers and inverse powers move a point
  a long way in four directions with bounded Gromov products.
-/

open Matrix Filter Topology ComplexConjugate Metric.FourPoint

namespace Hyperbolic

open UpperHalfSpace

/-- The boundary point of a complex number. -/
noncomputable def boundaryPoint (z : ℂ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[z.re, z.im, 0]

/-- The boundary point determines the complex number. -/
theorem boundaryPoint_injective : Function.Injective boundaryPoint := fun z w h => by
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
  exact Complex.ext (by simpa [boundaryPoint] using h0) (by simpa [boundaryPoint] using h1)

/-- Convergence of the coordinates gives convergence in Euclidean space. -/
theorem tendsto_euclideanPoint {ι : Type*} {l : Filter ι} {p : ι → UpperHalfSpace} {z : ℂ}
    (hz : Tendsto (fun i => (p i).z) l (𝓝 z)) (ht : Tendsto (fun i => (p i).t) l (𝓝 0)) :
    Tendsto (fun i => euclideanPoint (p i)) l (𝓝 (boundaryPoint z)) := by
  rw [(PiLp.homeomorph 2 fun _ : Fin 3 => ℝ).isInducing.tendsto_nhds_iff, tendsto_pi_nhds]
  intro j
  fin_cases j
  · exact (Complex.continuous_re.tendsto z).comp hz
  · exact (Complex.continuous_im.tendsto z).comp hz
  · exact ht

/-- The image of the axis near `0` tends to the image of `0`. -/
theorem tendsto_smul_axis {ι : Type*} {l : Filter ι} {p : ι → UpperHalfSpace}
    (hp : ∀ i, (p i).z = 0) (ht : Tendsto (fun i => (p i).t) l (𝓝 0))
    {K : SpecialLinearGroup (Fin 2) ℂ} (hK : K 1 1 ≠ 0) :
    Tendsto (fun i => euclideanPoint (K • p i)) l (𝓝 (boundaryPoint (K 0 1 / K 1 1))) := by
  have hden : Tendsto (fun i => Complex.normSq (K 1 1) + Complex.normSq (K 1 0) * (p i).t ^ 2) l
      (𝓝 (Complex.normSq (K 1 1))) := by
    simpa using ((ht.pow 2).const_mul (Complex.normSq (K 1 0))).const_add (Complex.normSq (K 1 1))
  have hne : Complex.normSq (K 1 1) ≠ 0 := fun h => hK (Complex.normSq_eq_zero.1 h)
  refine tendsto_euclideanPoint ?_ ?_
  · simp only [smul_z_eq, hp, mul_zero, zero_add]
    have h1 : Tendsto (fun i => K 0 1 * conj (K 1 1) +
        K 0 0 * conj (K 1 0) * ((p i).t : ℂ) ^ 2) l (𝓝 (K 0 1 * conj (K 1 1))) := by
      have h0 : Tendsto (fun i => ((p i).t : ℂ)) l (𝓝 0) := by
        simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto 0).comp ht
      simpa using ((h0.pow 2).const_mul (K 0 0 * conj (K 1 0))).const_add (K 0 1 * conj (K 1 1))
    have h2 : Tendsto (fun i => ((Complex.normSq (K 1 1) + Complex.normSq (K 1 0) * (p i).t ^ 2 :
        ℝ) : ℂ)) l (𝓝 ((Complex.normSq (K 1 1) : ℝ) : ℂ)) :=
      (Complex.continuous_ofReal.tendsto _).comp hden
    have h := h1.div h2 (Complex.ofReal_ne_zero.2 hne)
    rwa [← Complex.mul_conj, mul_div_mul_right _ _ ((map_ne_zero _).2 hK)] at h
  · simp only [smul_t_eq, hp, mul_zero, zero_add]
    simpa [Pi.div_def] using ht.div hden hne

/-- The turn of the axis that exchanges `0` and `∞`. -/
noncomputable def axisFlip : SpecialLinearGroup (Fin 2) ℂ :=
  ⟨!![0, -1; 1, 0], by simp [det_fin_two_of]⟩

/-- The entries of the turn. -/
theorem axisFlip_apply :
    axisFlip 0 0 = 0 ∧ axisFlip 0 1 = -1 ∧ axisFlip 1 0 = 1 ∧ axisFlip 1 1 = 0 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The turn inverts the heights on the axis. -/
theorem axisFlip_smul {p : UpperHalfSpace} (hp : p.z = 0) :
    (axisFlip • p).z = 0 ∧ (axisFlip • p).t = p.t⁻¹ := by
  obtain ⟨e00, e01, e10, e11⟩ := axisFlip_apply
  refine ⟨by simp [smul_z_eq, e00, e01, e10, e11, hp], ?_⟩
  simp [smul_t_eq, e10, e11, hp]
  field_simp

/-- The image of the axis near `∞` tends to the image of `∞`. -/
theorem tendsto_smul_axis_atTop {ι : Type*} {l : Filter ι} {p : ι → UpperHalfSpace}
    (hp : ∀ i, (p i).z = 0) (ht : Tendsto (fun i => (p i).t) l atTop)
    {K : SpecialLinearGroup (Fin 2) ℂ} (hK : K 1 0 ≠ 0) :
    Tendsto (fun i => euclideanPoint (K • p i)) l (𝓝 (boundaryPoint (K 0 0 / K 1 0))) := by
  have hq : ∀ i, (K * axisFlip) • (axisFlip • p i) = K • p i := fun i => by
    rw [← mul_smul, mul_assoc, mul_smul]
    congr 1
    refine UpperHalfSpace.ext ?_ ?_
    · rw [mul_smul, (axisFlip_smul (axisFlip_smul (hp i)).1).1, hp i]
    · rw [mul_smul, (axisFlip_smul (axisFlip_smul (hp i)).1).2, (axisFlip_smul (hp i)).2, inv_inv]
  have e : (K * axisFlip) 0 1 = -K 0 0 ∧ (K * axisFlip) 1 1 = -K 1 0 := by
    obtain ⟨-, e01, -, e11⟩ := axisFlip_apply
    constructor <;>
      simp [SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, e01, e11]
  have h := tendsto_smul_axis (p := fun i => axisFlip • p i) (l := l)
    (fun i => (axisFlip_smul (hp i)).1)
    ((tendsto_inv_atTop_zero.comp ht).congr fun i => ((axisFlip_smul (hp i)).2).symm)
    (K := K * axisFlip) (by rw [e.2]; exact neg_ne_zero.2 hK)
  simp only [hq, e.1, e.2, neg_div_neg_eq] at h
  exact h

variable {G : Type*} [Group G] (φ : G →* (UpperHalfSpace ≃ᵢ UpperHalfSpace)) {o : UpperHalfSpace}
  {D : ℝ}

/-- When the group contains a dilation: four far directions. -/
theorem exists_independent_pair_of_dilation (hD : ∀ p, ∃ g : G, dist p (φ g o) ≤ D) {a : G}
    {u : ℂ} (hu : 0 < u.re) (hfin : ∀ r : ℝ, {g : G | dist o (φ g o) ≤ r}.Finite)
    (ha : φ a = moebius (affineMatrix u 0)) :
    ∃ (b : G) (E : ℝ), ∀ M : ℝ, ∃ n : ℕ,
      (∀ x : Fin 2 × Bool, M ≤ dist basePoint
        (φ (cond x.2 (![a, b] x.1 ^ n) (![a, b] x.1 ^ n)⁻¹) basePoint)) ∧
      ∀ x y : Fin 2 × Bool, x ≠ y → product basePoint
        (φ (cond x.2 (![a, b] x.1 ^ n) (![a, b] x.1 ^ n)⁻¹) basePoint)
        (φ (cond y.2 (![a, b] y.1 ^ n) (![a, b] y.1 ^ n)⁻¹) basePoint) ≤ E := by
  obtain ⟨g, K, hK, k00, k01, k10, k11⟩ := exists_entries_ne_zero φ hD hu hfin ha
  set b := g * a * g⁻¹
  -- the points on the axis
  let P : Bool → ℕ → UpperHalfSpace := fun s n =>
    UpperHalfSpace.mk 0 (Real.exp (cond s 1 (-1) * (n * u.re))) (Real.exp_pos _)
  have hP : ∀ s (n : ℕ), φ (cond s (a ^ n) (a ^ n)⁻¹) basePoint = P s n := by
    intro s n
    have hneg : φ (a ^ n)⁻¹ = moebius (affineMatrix (-(n * u)) 0) := by
      rw [map_inv, map_pow, ha, moebius_affineMatrix_pow, inv_eq_iff_mul_eq_one, ← map_mul,
        affineMatrix_mul, mul_zero, add_zero, add_neg_cancel, affineMatrix_zero_zero, map_one]
    cases s
    · simp only [cond_false, hneg, moebius_apply]
      refine UpperHalfSpace.ext ?_ ?_ <;>
        simp [P, affineMatrix_smul_z, affineMatrix_smul_t, basePoint]
    · simp only [cond_true, map_pow, ha, moebius_affineMatrix_pow, moebius_apply]
      refine UpperHalfSpace.ext ?_ ?_ <;>
        simp [P, affineMatrix_smul_z, affineMatrix_smul_t, basePoint]
  set c := dist (φ g⁻¹ basePoint) basePoint with hc
  -- the letters of `b` shadow the translates of the axis
  have hQ : ∀ s (n : ℕ), dist (φ (cond s (b ^ n) (b ^ n)⁻¹) basePoint) (K • P s n) ≤ c := by
    intro s n
    have e : cond s (b ^ n) (b ^ n)⁻¹ = g * cond s (a ^ n) (a ^ n)⁻¹ * g⁻¹ := by
      have e0 : b ^ n = g * a ^ n * g⁻¹ := conj_pow
      cases s <;> simp only [cond_true, cond_false, e0]
      group
    have e2 : K • P s n = φ g (φ (cond s (a ^ n) (a ^ n)⁻¹) basePoint) := by
      rw [hP, hK, moebius_apply]
    rw [e, e2, map_mul, map_mul, IsometryEquiv.mul_apply, IsometryEquiv.mul_apply,
      (φ g).dist_eq, (φ _).dist_eq]
  have hbot : Tendsto (fun n : ℕ => (P false n).t) atTop (𝓝 0) := by
    refine Real.tendsto_exp_atBot.comp ?_
    exact (tendsto_neg_atTop_atBot.comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const hu)).congr fun n => by simp
  have htop : Tendsto (fun n : ℕ => (P true n).t) atTop atTop := by
    refine Real.tendsto_exp_atTop.comp ?_
    simpa [P] using (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const hu
  have la : Tendsto (fun n : ℕ => euclideanPoint (P false n)) atTop (𝓝 (boundaryPoint 0)) :=
    tendsto_euclideanPoint (by simp [P]) hbot
  have lbf := tendsto_smul_axis (p := P false) (fun n => rfl) hbot k11
  have lbt := tendsto_smul_axis_atTop (p := P true) (fun n => rfl) htop k10
  -- the shadows
  let R : Fin 2 × Bool → ℕ → UpperHalfSpace := fun x n =>
    ![P x.2 n, K • P x.2 n] x.1
  have hR : ∀ (x : Fin 2 × Bool) (n : ℕ),
      dist (φ (cond x.2 (![a, b] x.1 ^ n) (![a, b] x.1 ^ n)⁻¹) basePoint) (R x n) ≤ c := by
    rintro ⟨i, s⟩ n
    fin_cases i
    · simp only [R, Matrix.cons_val_zero, Fin.zero_eta]
      rw [hP, dist_self]
      exact dist_nonneg
    · simpa [R] using hQ s n
  have hlimR : ∀ x : Fin 2 × Bool, x ≠ (0, true) → Tendsto (fun n => euclideanPoint (R x n)) atTop
      (𝓝 (boundaryPoint
        (![0, cond x.2 (K 0 0 / K 1 0) (K 0 1 / K 1 1)] x.1))) := by
    rintro ⟨i, s⟩ hx
    fin_cases i <;> cases s
    · simpa [R] using la
    · exact absurd rfl hx
    · simpa [R] using lbf
    · simpa [R] using lbt
  have hdet := Geodesic.det_eq K
  have hne : K 0 0 / K 1 0 ≠ K 0 1 / K 1 1 := fun h => by
    rw [div_eq_div_iff k10 k11] at h
    rw [h, sub_self] at hdet
    exact zero_ne_one hdet
  have hev : ∀ x y : Fin 2 × Bool, ∃ E, ∀ᶠ n in atTop, x ≠ y →
      product basePoint (φ (cond x.2 (![a, b] x.1 ^ n) (![a, b] x.1 ^ n)⁻¹) basePoint)
        (φ (cond y.2 (![a, b] y.1 ^ n) (![a, b] y.1 ^ n)⁻¹) basePoint) ≤ E := by
    intro x y
    by_cases hxy : x = y
    · exact ⟨0, Eventually.of_forall fun n h => absurd hxy h⟩
    suffices ∃ E, ∀ᶠ n in atTop, product basePoint (R x n) (R y n) ≤ E by
      obtain ⟨E, hE⟩ := this
      refine ⟨E + (c + c), hE.mono fun n hn _ => ?_⟩
      refine (product_le_product_add basePoint _ (R x n) _ (R y n)).trans ?_
      linarith [hR x n, hR y n]
    have htopR : Tendsto (fun n => (R (0, true) n).t) atTop atTop := by simpa [R] using htop
    rcases eq_or_ne x (0, true) with rfl | hx
    · exact eventually_product_le_of_tendsto_atTop htopR (hlimR y (Ne.symm hxy)) _
    rcases eq_or_ne y (0, true) with rfl | hy
    · simp only [product_comm basePoint (R x _)]
      exact eventually_product_le_of_tendsto_atTop htopR (hlimR x hx) _
    refine eventually_product_le_of_tendsto (hlimR x hx) (hlimR y hy)
      (boundaryPoint_injective.ne ?_) _
    obtain ⟨i, s⟩ := x
    obtain ⟨j, t⟩ := y
    have n1 : (0 : ℂ) ≠ K 0 0 / K 1 0 := (div_ne_zero k00 k10).symm
    have n2 : (0 : ℂ) ≠ K 0 1 / K 1 1 := (div_ne_zero k01 k11).symm
    fin_cases i <;> fin_cases j <;> cases s <;> cases t <;>
      first
      | exact absurd rfl hxy
      | exact absurd rfl hx
      | exact absurd rfl hy
      | simpa using hne
      | simpa using hne.symm
      | simpa using n1
      | simpa using n1.symm
      | simpa using n2
      | simpa using n2.symm
  choose E hE using hev
  obtain ⟨Emax, hEmax⟩ := Finite.exists_le fun p : (Fin 2 × Bool) × (Fin 2 × Bool) => E p.1 p.2
  refine ⟨b, Emax, fun M => ?_⟩
  have hall : ∀ᶠ n in atTop, ∀ x y : Fin 2 × Bool, x ≠ y →
      product basePoint (φ (cond x.2 (![a, b] x.1 ^ n) (![a, b] x.1 ^ n)⁻¹) basePoint)
        (φ (cond y.2 (![a, b] y.1 ^ n) (![a, b] y.1 ^ n)⁻¹) basePoint) ≤ Emax := by
    simp only [eventually_all]
    intro x y
    by_cases hxy : x = y
    · exact absurd hxy
    exact fun h => (hE x y).mono fun n hn => (hn h).trans (hEmax (x, y))
  obtain ⟨n, hn1, hn2⟩ := (hall.and (((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const
    hu).eventually_ge_atTop (M + c + dist (φ g basePoint) basePoint))).exists
  refine ⟨n, fun x => ?_, hn1⟩
  have hdP : ∀ s, dist basePoint (P s n) = n * u.re := fun s => by
    show dist (UpperHalfSpace.mk 0 1 one_pos) (P s n) = _
    rw [dist_mk_mk_of_z_eq, div_one, Real.log_exp, abs_mul,
      abs_of_nonneg (mul_nonneg n.cast_nonneg hu.le)]
    cases s <;> simp
  obtain ⟨i, s⟩ := x
  have hRd : (n : ℝ) * u.re - dist (φ g basePoint) basePoint ≤ dist basePoint (R (i, s) n) := by
    fin_cases i
    · simp only [R, Matrix.cons_val_zero, Fin.zero_eta]
      linarith [hdP s, dist_nonneg (x := φ g basePoint) (y := basePoint)]
    · have h := dist_triangle (φ g basePoint) basePoint (K • P s n)
      have h' : dist (φ g basePoint) (K • P s n) = n * u.re := by
        rw [show K • P s n = φ g (P s n) by rw [hK, moebius_apply], (φ g).dist_eq, hdP]
      simp only [R, Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.mk_one]
      linarith
  have h := dist_triangle basePoint
    (φ (cond s (![a, b] i ^ n) (![a, b] i ^ n)⁻¹) basePoint) (R (i, s) n)
  linarith [hR (i, s) n]

/-- A cobounded free discrete group of isometries has two elements whose powers and inverse
powers move a given point far in four directions with bounded Gromov products. -/
theorem exists_independent_pair (hD : ∀ p, ∃ g : G, dist p (φ g o) ≤ D)
    (hfin : ∀ r : ℝ, {g : G | dist o (φ g o) ≤ r}.Finite)
    (hfree : ∀ g : G, ∀ p, φ g p = p → g = 1) :
    ∃ (a b : G) (E : ℝ), 0 ≤ E ∧ ∀ M : ℝ, ∃ n : ℕ,
      (∀ x : Fin 2 × Bool, M ≤ dist o
        (φ (cond x.2 (![a, b] x.1 ^ n) (![a, b] x.1 ^ n)⁻¹) o)) ∧
      ∀ x y : Fin 2 × Bool, x ≠ y → product o
        (φ (cond x.2 (![a, b] x.1 ^ n) (![a, b] x.1 ^ n)⁻¹) o)
        (φ (cond y.2 (![a, b] y.1 ^ n) (![a, b] y.1 ^ n)⁻¹) o) ≤ E := by
  obtain ⟨a, u, P, hu, ha⟩ := exists_conj_dilation φ hD hfin hfree
  set ψ : G →* (UpperHalfSpace ≃ᵢ UpperHalfSpace) :=
    (MulAut.conj (moebius P)⁻¹).toMonoidHom.comp φ
  have hψ : ∀ g p, ψ g p = (moebius P)⁻¹ (φ g (moebius P p)) := fun g p => by
    simp [ψ, IsometryEquiv.mul_apply]
  set o' := (moebius P)⁻¹ o
  have ho : moebius P o' = o := (moebius P).apply_symm_apply o
  have hψo : ∀ g, ψ g o' = (moebius P)⁻¹ (φ g o) := fun g => by rw [hψ, ho]
  obtain ⟨b, E, hE⟩ := exists_independent_pair_of_dilation ψ (o := o') (D := D)
    (fun p => by
      obtain ⟨g, hg⟩ := hD (moebius P p)
      refine ⟨g, ?_⟩
      rw [hψo, ← (moebius P).dist_eq]
      simpa using hg)
    (a := a) (u := u) hu
    (fun r => (hfin r).subset fun g hg => by
      simpa [hψo, o', IsometryEquiv.dist_eq] using hg)
    (by
      show (moebius P)⁻¹ * φ a * ((moebius P)⁻¹)⁻¹ = _
      rw [ha]; group)
  set d := dist basePoint o'
  refine ⟨a, b, max 0 (E + 3 * d), le_max_left _ _, fun M => ?_⟩
  obtain ⟨n, h1, h2⟩ := hE (M + 2 * d)
  have hd : ∀ g, dist (ψ g basePoint) (ψ g o') = d := fun g => (ψ g).dist_eq _ _
  have hdist : ∀ g g' : G, dist (ψ g o') (ψ g' o') = dist (φ g o) (φ g' o) := fun g g' => by
    rw [hψo, hψo, IsometryEquiv.dist_eq]
  have hdist' : ∀ g : G, dist o' (ψ g o') = dist o (φ g o) := fun g => by
    rw [hψo, IsometryEquiv.dist_eq]
  refine ⟨n, fun x => ?_, fun x y hxy => ?_⟩
  · rw [← hdist']
    set g := cond x.2 (![a, b] x.1 ^ n) (![a, b] x.1 ^ n)⁻¹
    linarith [h1 x, dist_triangle4 basePoint o' (ψ g o') (ψ g basePoint), hd g,
      dist_comm (ψ g o') (ψ g basePoint)]
  · refine le_trans ?_ (le_max_right _ _)
    have h := h2 x y hxy
    set g := cond x.2 (![a, b] x.1 ^ n) (![a, b] x.1 ^ n)⁻¹
    set g' := cond y.2 (![a, b] y.1 ^ n) (![a, b] y.1 ^ n)⁻¹
    have h3 : product o' (ψ g o') (ψ g' o') =
        product o (φ g o) (φ g' o) := by simp only [product, hdist, hdist']
    have h4 : product o' (ψ g o') (ψ g' o') ≤ product basePoint (ψ g o') (ψ g' o') + d := by
      simp only [product]
      linarith [dist_triangle o' basePoint (ψ g o'), dist_triangle o' basePoint (ψ g' o'),
        dist_comm o' basePoint]
    have h5 := product_le_product_add basePoint (ψ g o') (ψ g basePoint) (ψ g' o')
      (ψ g' basePoint)
    linarith [hd g, hd g', dist_comm (ψ g o') (ψ g basePoint),
      dist_comm (ψ g' o') (ψ g' basePoint)]

end Hyperbolic
