/-
Links in the product of the circle with the 2-sphere which consist of two fibres and an unknot.
-/
import Canon.Lemmas.Manifold.EquationSystem.Pull
import Canon.Lemmas.Manifold.EquationSystem.Unique
import Canon.Lemmas.Manifold.ImplantDiffeomorph
import Canon.Lemmas.FurtherProofs.SingularCube.Neck.HalfTurn
import Canon.Lemmas.FurtherProofs.SingularCube.Neck.Point
import Canon.Lemmas.FurtherProofs.SplitCircles.PoleMap
import Canon.Lemmas.FurtherProofs.SplitCircles.SphereRowDiscs

/-!
# Two fibres and an unknot

A link in the product of the circle with the 2-sphere consists of the fibres over the poles and of
an unknot in a small ball.  A diffeomorphism carries it to the zeros of a standard function.

## Main result

* `FurtherProofs.SingularCube.exists_diffeomorph_poleMap`
-/

open Function Manifold Metric Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace FurtherProofs.SingularCube

open SplitCircles

/-- The unit sphere of 3-space. -/
private abbrev S2 : Type := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- The circles of radius three about the odd multiples of `π` are a row. -/
private theorem isRow {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 100) :
    IsRow (rowCentres 1) (3 * ε) (1 / 4) where
  pos := by positivity
  lt := by linarith
  le := fun hc hc' h => by
    have h1 := (isRow_rowCentres 1).le hc hc' h
    have h2 : rowGap 1 = Real.pi / 2 := by norm_num [rowGap]
    linarith [Real.two_le_pi]
  add_mem_iff := (isRow_rowCentres 1).add_mem_iff

private theorem norm_sq_eq (n : S2) : n.1 0 ^ 2 + n.1 1 ^ 2 + n.1 2 ^ 2 = 1 := by
  have h := EuclideanSpace.norm_sq_eq n.1
  rw [norm_eq_of_mem_sphere, Fin.sum_univ_three] at h
  simpa using h.symm

/-- The centres are the odd multiples of `π`. -/
private theorem mem_rowCentres_one_iff {c : ℝ} : c ∈ rowCentres 1 ↔ (Circle.exp c : ℂ) = -1 := by
  have h1 : 2 * rowGap 1 = Real.pi := by
    rw [rowGap]
    push_cast
    ring
  have h2 : ((Circle.exp Real.pi : Circle) : ℂ) = -1 := by
    rw [Circle.coe_exp, Complex.exp_pi_mul_I]
  rw [← h2, Circle.coe_inj, Circle.exp_eq_exp]
  constructor
  · rintro ⟨k, hk, rfl⟩
    obtain ⟨m, rfl⟩ := Int.not_even_iff_odd.1 fun h => hk h.two_dvd
    refine ⟨m, ?_⟩
    rw [h1]
    push_cast
    ring
  · rintro ⟨m, rfl⟩
    refine ⟨2 * m + 1, by simp, ?_⟩
    rw [h1]
    push_cast
    ring

section

variable {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 100) {x : EuclideanSpace ℝ (Fin 3)}

include hε hε'

private theorem abs_mul_lt (hx : ‖x‖ ≤ 5) (i : Fin 3) : |ε * x i| < 1 / 10 := by
  rw [abs_mul, abs_of_pos hε, ← Real.norm_eq_abs]
  nlinarith [norm_nonneg (x i), (PiLp.norm_apply_le x i).trans hx]

private theorem halfTurn_neckPoint {Θ : Circle × S2 → Circle × S2}
    (hΘ : ∀ u : Circle × S2, |u.2.1 0| ≤ 1 / 4 → 9 / 10 ≤ (u.1 : ℂ).re → u.2.1 1 ≤ -9 / 10 →
      ((Θ u).1 : ℂ) = -u.1 ∧ (Θ u).2.1 = !₂[u.2.1 0, -u.2.1 1, -u.2.1 2])
    (hx : ‖x‖ ≤ 5) (h2 : x 2 = 0) : ((Θ (neckPoint ε x)).1 : ℂ) = -Circle.exp (ε * x 1) ∧
      (Θ (neckPoint ε x)).2.1 0 = ε * x 0 ∧ 0 < (Θ (neckPoint ε x)).2.1 1 ∧
        (Θ (neckPoint ε x)).2.1 2 = 0 := by
  have h0 := abs_mul_lt hε hε' hx
  have h1 := norm_sq_eq (neckPoint ε x).2
  obtain ⟨h3, h4, r, hr, h5⟩ := isNeckPoint_neckPoint ((h0 0).trans (by norm_num))
  rw [h2, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one, Complex.ext_iff] at h5
  simp only [Complex.neg_re, Complex.ofReal_re, Complex.neg_im, Complex.ofReal_im, neg_zero] at h5
  have h6 : (ε * x 0) ^ 2 < 1 / 100 := by
    have := (sq_lt_sq₀ (abs_nonneg _) (by norm_num)).2 (h0 0)
    rw [sq_abs] at this
    linarith
  have h7 : 9 / 10 ≤ r := by
    rw [h4, h5.1, h5.2] at h1
    nlinarith
  obtain ⟨h8, h9⟩ := hΘ (neckPoint ε x) (by rw [h4]; linarith [h0 0]) (by
    rw [h3, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
    have := Real.one_sub_sq_div_two_le_cos (x := ε * x 1)
    have h := (sq_lt_sq₀ (abs_nonneg _) (by norm_num)).2 (h0 1)
    rw [sq_abs] at h
    linarith) (by rw [h5.1]; linarith)
  rw [h9, h8, h3]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, h4, h5, neg_neg, neg_zero]
  exact ⟨trivial, trivial, hr, trivial⟩

/-- The small circle of the standard function is round in the coordinates of the moved ball. -/
private theorem exists_neckPoint_iff {Θ : Circle × S2 → Circle × S2}
    (hΘ : ∀ u : Circle × S2, |u.2.1 0| ≤ 1 / 4 → 9 / 10 ≤ (u.1 : ℂ).re → u.2.1 1 ≤ -9 / 10 →
      ((Θ u).1 : ℂ) = -u.1 ∧ (Θ u).2.1 = !₂[u.2.1 0, -u.2.1 1, -u.2.1 2])
    {g : ℝ × ℝ → ℝ} (hg : IsRowBump (rowCentres 1) (3 * ε) (1 / 4) g) {u : Circle × S2} :
    (0 < u.2.1 1 ∧ u.2.1 2 = 0 ∧ g (Complex.arg u.1, u.2.1 0) = 1) ↔
      ∃ x, ‖x‖ = 3 ∧ x 2 = 0 ∧ Θ (neckPoint ε x) = u := by
  have hn (x : EuclideanSpace ℝ (Fin 3)) (h : x 2 = 0) : ‖x‖ = 3 ↔
      (ε * x 1) ^ 2 + (ε * x 0) ^ 2 = (3 * ε) ^ 2 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 3), EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_three, h]
    simp only [Real.norm_eq_abs, sq_abs]
    constructor
    · intro h1
      linear_combination ε ^ 2 * h1
    · intro h1
      refine mul_left_cancel₀ (pow_ne_zero 2 hε.ne') ?_
      linear_combination h1
  rw [hg.eq_one_iff]
  constructor
  · rintro ⟨h1, h2, c, hc, h3⟩
    let x : EuclideanSpace ℝ (Fin 3) := !₂[u.2.1 0 / ε, (Complex.arg u.1 - c) / ε, 0]
    have hx0 : ε * x 0 = u.2.1 0 := mul_div_cancel₀ _ hε.ne'
    have hx1 : ε * x 1 = Complex.arg u.1 - c := mul_div_cancel₀ _ hε.ne'
    have hx : ‖x‖ = 3 := (hn x rfl).2 (by rw [hx0, hx1]; exact h3)
    refine ⟨x, hx, rfl, ?_⟩
    obtain ⟨h4, h5, h6, h7⟩ := halfTurn_neckPoint hε hε' hΘ (by linarith : ‖x‖ ≤ 5) rfl
    rw [hx1, Circle.exp_sub, Circle.exp_arg, Circle.coe_div, mem_rowCentres_one_iff.1 hc, div_neg,
      div_one, neg_neg] at h4
    rw [hx0] at h5
    have h8 := norm_sq_eq (Θ (neckPoint ε x)).2
    have h9 := norm_sq_eq u.2
    refine Prod.ext (Circle.ext h4) (Subtype.ext (PiLp.ext fun i => ?_))
    fin_cases i
    · exact h5
    · refine (sq_eq_sq₀ h6.le h1.le).1 ?_
      rw [h5, h7] at h8
      rw [h2] at h9
      linarith
    · exact h7.trans h2.symm
  · rintro ⟨x, hx, h2, rfl⟩
    obtain ⟨h3, h4, h5, h6⟩ := halfTurn_neckPoint hε hε' hΘ (by linarith) h2
    refine ⟨h5, h6, Complex.arg (Θ (neckPoint ε x)).1 - ε * x 1, ?_, ?_⟩
    · rw [mem_rowCentres_one_iff, Circle.exp_sub, Circle.exp_arg, Circle.coe_div, h3, neg_div,
        div_self (Circle.coe_ne_zero _)]
    · rw [h4, sub_sub_cancel]
      exact (hn x h2).1 hx

end

/-- **Two fibres and an unknot.**  A diffeomorphism carries the link, with its local equations, to
the zeros of a standard function. -/
theorem exists_diffeomorph_poleMap {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 100)
    {S : Set (Circle × S2)} {ι : Type*} {V : ι → Set (Circle × S2)} {f : ι → Circle × S2 → ℂ}
    (h : IsEquationSystem ((𝓡 1).prod (𝓡 2)) S V f) (hV : S ⊆ ⋃ i, V i)
    (h0 : ∀ i, ∀ u ∈ V i, |u.2.1 0| = 1 →
      IsConformalAt ((𝓡 1).prod (𝓡 2)) (f i) (fun u => ⟨u.2.1 1, u.2.1 2⟩) u)
    (ψ : EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)),
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3))⟯ EuclideanSpace ℝ (Fin 3)) (hψ : ∀ x, 4 ≤ ‖x‖ → ψ x = x)
    (hS : ∀ u, u ∈ S ↔ |u.2.1 0| = 1 ∨ ∃ x, IsNeckPoint ε (ψ x) u ∧ ‖x‖ = 3 ∧ x 2 = 0) :
    ∃ (g : ℝ × ℝ → ℝ)
      (Θ : (Circle × S2) ≃ₘ^∞⟮(𝓡 1).prod (𝓡 2), (𝓡 1).prod (𝓡 2)⟯ (Circle × S2)),
      IsRowBump (rowCentres 1) (3 * ε) (1 / 4) g ∧ (∀ u ∈ poleArc, Θ u = u) ∧
        ∀ i u, Θ u ∈ V i →
          IsConformalAt ((𝓡 1).prod (𝓡 2)) (f i ∘ Θ) (fun u => (poleMap g u).1) u := by
  obtain ⟨g, hg⟩ := (isRow hε hε').exists_isRowBump
  obtain ⟨Θ, hΘ0, hΘ⟩ := exists_halfTurn
  have hpi := Real.two_le_pi
  have hq {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ ball 0 5) :
      IsNeckPoint ε x (neckPoint ε x) ∧ ∀ i, |ε * x i| < 1 / 10 := by
    have h1 := abs_mul_lt hε hε' (mem_ball_zero_iff.1 hx).le
    exact ⟨isNeckPoint_neckPoint ((h1 0).trans (by norm_num)), h1⟩
  have hinj : InjOn (neckPoint ε) (ball 0 5) := fun x hx y hy hxy =>
    (hq hx).1.eq hε.ne' (hxy ▸ (hq hy).1) (fun i => ((hq hx).2 i).trans (by linarith))
      fun i => ((hq hy).2 i).trans (by linarith)
  obtain ⟨Ψ, hΨ0, hΨ⟩ := exists_diffeomorph_extend_of_injOn (I := (𝓡 1).prod (𝓡 2)) isOpen_ball
    (fun x hx => isLocalDiffeomorphAt_neckPoint hε.ne' (((hq hx).2 0).trans (by norm_num))) hinj
    (isCompact_closedBall 0 4) (closedBall_subset_ball (by norm_num)) ψ
    fun x hx => hψ x (by rw [mem_closedBall_zero_iff] at hx; linarith)
  let Φ := Θ.symm.trans Ψ
  have hΦ0 (u) (hu : 1 / 2 ≤ |u.2.1 0| ∨ u ∈ poleArc) : Φ u = u := by
    have h1 : Θ.symm u = u := by
      conv_lhs => rw [← hΘ0 u hu]
      exact Θ.symm_apply_apply u
    change Ψ (Θ.symm u) = u
    rw [h1]
    refine hΨ0 u ?_
    rintro ⟨x, hx, rfl⟩
    obtain ⟨⟨-, h2, r, hr, h3⟩, h4⟩ := hq (closedBall_subset_ball (by norm_num) hx)
    rcases hu with hu | hu
    · rw [h2] at hu
      linarith [h4 0]
    · have h5 : (neckPoint ε x).2.1 1 = -(r * Real.cos (ε * x 2)) := by
        have h6 := congrArg Complex.re h3
        rw [← Complex.ofReal_mul ε, Complex.neg_re, Complex.re_ofReal_mul,
          Complex.exp_ofReal_mul_I_re] at h6
        exact h6
      have h7 := abs_lt.1 (h4 2)
      have h8 := mul_pos hr (Real.cos_pos_of_mem_Ioo (x := ε * x 2) ⟨by linarith, by linarith⟩)
      linarith [hu.2.1]
  have hψ' {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ ball 0 5) : ψ x ∈ ball 0 5 := by
    by_contra h1
    have h2 : ψ x = x := ψ.injective (hψ _ (by
      rw [mem_ball_zero_iff, not_lt] at h1
      linarith))
    exact h1 (h2.symm ▸ hx)
  have h3 {x : EuclideanSpace ℝ (Fin 3)} (hx : ‖x‖ = 3) : x ∈ ball 0 5 := by
    rw [mem_ball_zero_iff, hx]
    norm_num
  have hS' (u) : Φ u ∈ S ↔ (poleMap g u).1 = 0 := by
    rw [poleMap_fst_eq_zero_iff hg, exists_neckPoint_iff hε hε' hΘ hg, hS]
    refine or_congr ⟨fun h1 => ?_, fun h1 => ?_⟩ ⟨?_, ?_⟩
    · have h2 : Φ u = u := Φ.injective (hΦ0 _ (.inl (by rw [h1]; norm_num)))
      rwa [h2] at h1
    · rwa [hΦ0 u (.inl (by rw [h1]; norm_num))]
    · rintro ⟨x, h1, h2, h4⟩
      have h5 : Ψ (Θ.symm u) = Ψ (neckPoint ε x) := h1.eq_neckPoint.2.trans (hΨ x (h3 h2)).symm
      exact ⟨x, h2, h4, by rw [← Ψ.injective h5, Θ.apply_symm_apply]⟩
    · rintro ⟨x, h1, h2, rfl⟩
      refine ⟨x, ?_, h1, h2⟩
      change IsNeckPoint ε (ψ x) (Ψ (Θ.symm (Θ (neckPoint ε x))))
      rw [Θ.symm_apply_apply, hΨ x (h3 h1)]
      exact (hq (hψ' (h3 h1))).1
  have hgm := isHopfMap_poleMap hg (by norm_num)
  have he : IsEquation ((𝓡 1).prod (𝓡 2)) (Φ ⁻¹' S) fun u => (poleMap g u).1 :=
    ⟨contDiff_fst.contMDiff.comp hgm.contMDiff, fun u => (hS' u).symm,
      fun u hu => hgm.surjective_fst ((hS' u).1 hu)⟩
  have hsys := h.comp_isLocalDiffeomorph Φ.isLocalDiffeomorph
  obtain ⟨e, he', hec⟩ := he.exists_isConformalAt isClosed_univ hsys fun u hu => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hV hu.1)
    exact mem_iUnion.2 ⟨i, hi⟩
  let O : Set (Circle × S2) := {u | |u.2.1 0| < 1 / 4 ∧ (u.1 : ℂ).re < 0}
  have hn : Continuous fun u : Circle × S2 => |u.2.1 0| := by fun_prop
  have hr : Continuous fun u : Circle × S2 => (u.1 : ℂ).re := by fun_prop
  have hO : IsOpen O := (isOpen_lt hn continuous_const).inter (isOpen_lt hr continuous_const)
  have hSO {u} (hu : Φ u ∈ S) : |u.2.1 0| = 1 ∨ u ∈ O ∧ |u.2.1 0| ≤ 1 / 10 := by
    rw [hS', poleMap_fst_eq_zero_iff hg, exists_neckPoint_iff hε hε' hΘ hg] at hu
    refine hu.imp id ?_
    rintro ⟨x, h1, h2, rfl⟩
    obtain ⟨h4, h5, -⟩ := halfTurn_neckPoint hε hε' hΘ (by linarith) h2
    have h6 := (hq (h3 h1)).2
    have h7 := abs_lt.1 (h6 1)
    have h8 := h6 0
    rw [← h5] at h8
    refine ⟨⟨h8.trans (by norm_num), ?_⟩, h8.le⟩
    rw [h4, Complex.neg_re, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, neg_lt_zero]
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hSO' : IsCompact (Φ ⁻¹' S ∩ O) := by
    have h1 : Φ ⁻¹' S ∩ O = Φ ⁻¹' S ∩ {u | |u.2.1 0| ≤ 1 / 10} := by
      ext u
      refine and_congr_right fun hu => ⟨fun h1 => ?_, fun h1 => ?_⟩
      · exact ((hSO hu).resolve_left fun h2 => by linarith [h1.1]).2
      · exact ((hSO hu).resolve_left fun h2 => by linarith [mem_ofPred.1 h1]).1
    rw [h1]
    exact (he.isClosed.inter (isClosed_le hn continuous_const)).isCompact
  obtain ⟨χ, -, hχ, hχe⟩ := he'.exists_isotopy he hO hSO' fun u hu => by
    have h1 := (hSO hu.1).resolve_right fun h1 => hu.2 h1.1
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hV hu.1)
    have h2 : ∀ᶠ w : Circle × S2 in 𝓝 u, 1 / 2 < |w.2.1 0| :=
      hn.continuousAt.eventually_const_lt (by simp only [h1]; norm_num)
    have h4 : Φ u = u := hΦ0 u (.inl (by rw [h1]; norm_num))
    refine (hec i u ⟨hi, trivial⟩).trans ((h0 i u (h4 ▸ hi) h1).congr ?_ ?_)
    · filter_upwards [h2] with w hw
      exact congrArg (f i) (hΦ0 w (.inl hw.le))
    · filter_upwards [h2] with w hw
      simp [poleMap, hg.eq_zero (Complex.arg w.1, w.2.1 0) fun c _ => .inr (by linarith)]
  refine ⟨g, (χ 1).trans Φ, hg, fun u hu => ?_, fun i u hu =>
    ((hec i (χ 1 u) ⟨hu, trivial⟩).symm.comp (χ 1).contMDiff).trans (hχe u)⟩
  change Φ (χ 1 u) = u
  rw [hχ 1 u (.inl fun h1 => ?_), hΦ0 u (.inr hu)]
  have h2 := h1.2
  rw [hu.1] at h2
  norm_num at h2

end FurtherProofs.SingularCube
