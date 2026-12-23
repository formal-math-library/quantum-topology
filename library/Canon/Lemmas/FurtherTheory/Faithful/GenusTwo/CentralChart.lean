/-
The conical chart of the quadruples of quaternions at the trivial one.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Coplanar
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.QuadChart
import Mathlib.Analysis.Normed.Module.Connected

/-!
# The chart at the trivial representation

A coplanar quadruple of unit quaternions near the trivial one is given by the coordinates of its
imaginary parts in the plane, two vectors `X`, `Y` of a space of dimension four, which is identified
with the quaternions.  The sum of the vector products vanishes when `Y = q X` with `q` without `i`.

## Main definitions

* `FurtherTheory.Faithful.Tip.centralCone`: the cone of these pairs of vectors.

## Main results

* `FurtherTheory.Faithful.Tip.isQuadChart_centralCone`: the conical chart.
-/

open Quaternion Filter Topology Set Metric
open scoped ContDiff

noncomputable section

namespace FurtherTheory.Faithful.Tip

/-- Four real numbers, one for each generator. -/
abbrev Coord : Type := Fin 2 × Fin 2 → ℝ

/-- Four real numbers as a quaternion. -/
def coordEquiv : ℍ[ℝ] ≃L[ℝ] Coord := LinearEquiv.toContinuousLinearEquiv
  { toFun := fun q x => ![![q.re, q.imI], ![q.imJ, q.imK]] x.1 x.2
    invFun := fun v => ⟨v (0, 0), v (0, 1), v (1, 0), v (1, 1)⟩
    map_add' := fun p q => by
      ext ⟨i, j⟩
      fin_cases i <;> fin_cases j <;> simp
    map_smul' := fun c q => by
      ext ⟨i, j⟩
      fin_cases i <;> fin_cases j <;> simp
    left_inv := fun q => by ext <;> rfl
    right_inv := fun v => by
      ext ⟨i, j⟩
      fin_cases i <;> fin_cases j <;> rfl }

theorem coordEquiv_apply (q : ℍ[ℝ]) : coordEquiv q (0, 0) = q.re ∧ coordEquiv q (0, 1) = q.imI ∧
    coordEquiv q (1, 0) = q.imJ ∧ coordEquiv q (1, 1) = q.imK := ⟨rfl, rfl, rfl, rfl⟩

/-- The parametrisation of the cone. -/
def coneMap (v : ℍ[ℝ] × ℍ[ℝ]) : Coord × Coord := (coordEquiv v.1, coordEquiv (v.2 * v.1))

/-- The pairs `X`, `q X` with `q` neither real nor with a coordinate `i`. -/
def centralCone : Set (Coord × Coord) :=
  coneMap '' ({v | v.1 ≠ 0 ∧ (v.2.imJ ≠ 0 ∨ v.2.imK ≠ 0)} ∩ {v | v.2.imI = 0})

theorem smoothCone_centralCone : SmoothCone centralCone := by
  have hJ : Continuous fun v : ℍ[ℝ] × ℍ[ℝ] => v.2.imJ :=
    Quaternion.continuous_imJ.comp continuous_snd
  have hK : Continuous fun v : ℍ[ℝ] × ℍ[ℝ] => v.2.imK :=
    Quaternion.continuous_imK.comp continuous_snd
  refine smoothCone_image ?_ ?_ ?_ ?_ (g := fun y =>
    (coordEquiv.symm y.1, coordEquiv.symm y.2 * (coordEquiv.symm y.1)⁻¹)) ?_ ?_
  · exact (coordEquiv.contDiff.comp contDiff_fst).prodMk
      (coordEquiv.contDiff.comp (contDiff_snd.mul contDiff_fst))
  · exact (isOpen_ne_fun continuous_fst continuous_const).inter
      ((isOpen_ne_fun hJ continuous_const).union (isOpen_ne_fun hK continuous_const))
  · intro v hv w hw a b _ _ _
    simp only [mem_ofPred_eq] at hv hw ⊢
    simp [hv, hw]
  · have h1 : {q : ℍ[ℝ] | q.imI = 0 ∧ (q.imJ ≠ 0 ∨ q.imK ≠ 0)} =
        (fun p : ℝ × ℂ => coordEquiv.symm fun x => ![![p.1, 0], ![p.2.re, p.2.im]] x.1 x.2) ''
          (univ ×ˢ {0}ᶜ) := by
      ext q
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨(q.re, ⟨q.imJ, q.imK⟩), ⟨mem_univ _, fun h3 => ?_⟩, ?_⟩
        · have h4 := Complex.ext_iff.1 (mem_singleton_iff.1 h3)
          exact h2.elim (fun h => h h4.1) fun h => h h4.2
        · ext
          exacts [rfl, h1.symm, rfl, rfl]
      · rintro ⟨p, ⟨-, hp⟩, rfl⟩
        refine ⟨rfl, ?_⟩
        by_contra! h2
        exact hp (Complex.ext h2.1 h2.2)
    have h2 : IsPreconnected {q : ℍ[ℝ] | q.imI = 0 ∧ (q.imJ ≠ 0 ∨ q.imK ≠ 0)} := h1 ▸
      (isPreconnected_univ.prod (isConnected_compl_singleton_of_one_lt_rank
        (by simp) (0 : ℂ)).isPreconnected).image _ (coordEquiv.symm.continuous.comp
          (continuous_pi fun x => by
            obtain ⟨i, j⟩ := x
            fin_cases i <;> fin_cases j
            exacts [continuous_fst, continuous_const, Complex.continuous_re.comp continuous_snd,
              Complex.continuous_im.comp continuous_snd])).continuousOn
    have h3 := (isConnected_compl_singleton_of_one_lt_rank (E := ℍ[ℝ])
      (by rw [Quaternion.rank_eq_four]; norm_num) 0).isPreconnected.prod h2
    refine (congrArg IsPreconnected (?_ : _ = _)).mp h3
    ext ⟨X, q⟩
    simp only [mem_prod, mem_inter_iff, mem_ofPred_eq, mem_compl_iff, mem_singleton_iff]
    tauto
  · rintro ⟨X, q⟩ ⟨⟨hX, -⟩, -⟩
    have hX' : X ≠ 0 := hX
    constructor
    · simp [coneMap, hX']
    · have h1 : ContinuousAt (fun y : Coord × Coord => coordEquiv.symm y.1) (coneMap (X, q)) :=
        (coordEquiv.symm.continuous.comp continuous_fst).continuousAt
      have h2 : ContinuousAt (fun y : Coord × Coord => coordEquiv.symm y.2) (coneMap (X, q)) :=
        (coordEquiv.symm.continuous.comp continuous_snd).continuousAt
      exact h1.prodMk (h2.mul (h1.inv₀ (by simpa [coneMap] using hX')))
  · rintro s hs ⟨X, q⟩ ⟨⟨hX, hq⟩, hq'⟩
    exact ⟨(s • X, q), ⟨⟨smul_ne_zero hs.ne' hX, hq⟩, hq'⟩, by
      simp only [coneMap, mul_smul_comm, map_smul, Prod.smul_mk]⟩

/-- The sum of the vector products of four vectors in the plane. -/
def pairing (y : Coord × Coord) : ℝ :=
  y.1 (0, 0) * y.2 (0, 1) - y.2 (0, 0) * y.1 (0, 1) +
    (y.1 (1, 0) * y.2 (1, 1) - y.2 (1, 0) * y.1 (1, 1))

/-- The four vectors in the plane are parallel. -/
def IsParallel (y : Coord × Coord) : Prop := ∀ x x', y.1 x * y.2 x' = y.2 x * y.1 x'

theorem mul_star_parts (X Y : ℍ[ℝ]) : (Y * star X).imI = pairing (coordEquiv X, coordEquiv Y) ∧
    (IsParallel (coordEquiv X, coordEquiv Y) → (Y * star X).imJ = 0 ∧ (Y * star X).imK = 0) := by
  obtain ⟨h0, h1, h2, h3⟩ := coordEquiv_apply X
  obtain ⟨h0', h1', h2', h3'⟩ := coordEquiv_apply Y
  refine ⟨?_, fun h => ?_⟩
  · simp only [pairing, h0, h1, h2, h3, h0', h1', h2', h3']
    simp
    ring
  · have e1 := h (0, 0) (1, 0)
    have e2 := h (0, 1) (1, 1)
    have e3 := h (0, 0) (1, 1)
    have e4 := h (0, 1) (1, 0)
    simp only [h0, h1, h2, h3, h0', h1', h2', h3'] at e1 e2 e3 e4
    simp
    exact ⟨by linarith, by linarith⟩

theorem pairing_eq_zero {y : Coord × Coord} (hy : y ∈ centralCone) : pairing y = 0 := by
  obtain ⟨⟨X, q⟩, ⟨-, hq⟩, rfl⟩ := hy
  have h := (mul_star_parts X (q * X)).1
  rw [mul_assoc, Quaternion.self_mul_star, ← Quaternion.coe_commutes, Quaternion.coe_mul_eq_smul,
    Quaternion.imI_smul, show q.imI = 0 from hq, smul_zero] at h
  exact h.symm

theorem mem_centralCone_iff {y : Coord × Coord} (h : pairing y = 0) :
    y ∈ centralCone ↔ ¬ IsParallel y := by
  constructor
  · rintro ⟨⟨X, q⟩, ⟨⟨hX, hq⟩, -⟩, rfl⟩ hp
    have h1 := (mul_star_parts X (q * X)).2 hp
    rw [mul_assoc, Quaternion.self_mul_star, ← Quaternion.coe_commutes, Quaternion.coe_mul_eq_smul,
      Quaternion.imJ_smul, Quaternion.imK_smul, smul_eq_zero, smul_eq_zero] at h1
    have h2 : normSq X ≠ 0 := Quaternion.normSq_ne_zero.2 hX
    exact hq.elim (fun h => h (h1.1.resolve_left h2)) fun h => h (h1.2.resolve_left h2)
  · intro hp
    obtain ⟨u, v⟩ := y
    obtain ⟨X, rfl⟩ := coordEquiv.surjective u
    obtain ⟨Y, rfl⟩ := coordEquiv.surjective v
    have hX : X ≠ 0 := fun h0 => hp fun x x' => by simp [h0]
    have h1 : Y * X⁻¹ * X = Y := by rw [mul_assoc, inv_mul_cancel₀ hX, mul_one]
    have h2 : (Y * X⁻¹).imI = 0 := by
      rw [Quaternion.inv_def, mul_smul_comm, Quaternion.imI_smul, (mul_star_parts X Y).1, h,
        smul_zero]
    refine ⟨(X, Y * X⁻¹), ⟨⟨hX, ?_⟩, h2⟩, by rw [coneMap, h1]⟩
    by_contra! h3
    have h4 : Y * X⁻¹ = (((Y * X⁻¹).re : ℝ) : ℍ[ℝ]) := by
      ext
      exacts [rfl, h2, h3.1, h3.2]
    refine hp fun x x' => ?_
    rw [h4, Quaternion.coe_mul_eq_smul] at h1
    have h5 : coordEquiv Y = (Y * X⁻¹).re • coordEquiv X := by rw [← map_smul, h1]
    simp only [h5, Pi.smul_apply, smul_eq_mul]
    ring

/-- The coplanar quadruple with given coordinates of the imaginary parts. -/
def centralFamily (y : Coord × Coord) : Quadruple := fun x =>
  flat (√(1 - y.1 x ^ 2 - y.2 x ^ 2), y.1 x, y.2 x)

theorem lt_of_mem_ball {y : Coord × Coord} (hy : y ∈ ball (0 : Coord × Coord) (1 / 2))
    (x : Fin 2 × Fin 2) : 0 < 1 - y.1 x ^ 2 - y.2 x ^ 2 := by
  have h := mem_ball_zero_iff.1 hy
  have h1 := (norm_le_pi_norm y.1 x).trans (norm_fst_le y)
  have h2 := (norm_le_pi_norm y.2 x).trans (norm_snd_le y)
  rw [Real.norm_eq_abs] at h1 h2
  have h3 := sq_lt_sq' (abs_lt.1 (h1.trans_lt h)).1 (abs_lt.1 (h1.trans_lt h)).2
  have h4 := sq_lt_sq' (abs_lt.1 (h2.trans_lt h)).1 (abs_lt.1 (h2.trans_lt h)).2
  linarith

theorem pairing_eq_zero_of_mem_closure {y : Coord × Coord} (hy : y ∈ closure centralCone) :
    pairing y = 0 := by
  have h : Continuous pairing := by
    unfold pairing
    fun_prop
  exact closure_minimal (fun y hy => pairing_eq_zero hy) (isClosed_eq h continuous_const) hy

theorem isCommuting_centralFamily_iff (y : Coord × Coord) :
    IsCommuting (centralFamily y) ↔ IsParallel y :=
  forall_congr' fun _ => forall_congr' fun _ => commute_flat_iff _ _

theorem altSum_centralFamily_eq_zero_iff (y : Coord × Coord) :
    altSum (centralFamily y) = 0 ↔ pairing y = 0 :=
  altSum_flat_eq_zero_iff fun x => (√(1 - y.1 x ^ 2 - y.2 x ^ 2), y.1 x, y.2 x)

/-- **The conical chart at the trivial quadruple.** -/
theorem isQuadChart_centralCone :
    IsQuadChart (fun _ => 1) centralCone (1 / 2) centralFamily where
  smoothCone := smoothCone_centralCone
  nonempty := ⟨_, (1, flat (0, 0, 1)), ⟨⟨one_ne_zero, Or.inl one_ne_zero⟩, rfl⟩, rfl⟩
  pos := by norm_num
  contDiffAt := fun y hy => contDiffAt_pi.2 fun x => by
    have h1 : ContDiffAt ℝ ∞ (fun y : Coord × Coord => y.1 x) y := by fun_prop
    have h2 : ContDiffAt ℝ ∞ (fun y : Coord × Coord => y.2 x) y := by fun_prop
    exact flat.contDiff.contDiffAt.comp y ((((contDiffAt_const.sub (h1.pow 2)).sub (h2.pow 2)).sqrt
      (lt_of_mem_ball hy x).ne').prodMk (h1.prodMk h2))
  isUnitary := fun y hy x => (norm_flat_eq_one_iff _).2 (by
    simp only [Real.sq_sqrt (lt_of_mem_ball hy.2 x).le]
    ring)
  altSum_eq := fun y hy =>
    (altSum_centralFamily_eq_zero_iff y).2 (pairing_eq_zero_of_mem_closure hy.1)
  isCommuting_iff := fun y hy => by
    rw [isCommuting_centralFamily_iff, mem_centralCone_iff (pairing_eq_zero_of_mem_closure hy.1),
      not_not]
  apply_zero := funext fun x => by
    ext <;> simp [centralFamily]
  exists_eq := fun N hN => by
    obtain ⟨ε, hε, hεN⟩ := Metric.mem_nhds_iff.1 hN
    have h1 : ∀ᶠ b in 𝓝 (fun _ => 1 : Quadruple), ∀ x, 0 < (b x).re ∧ 1 - (b x).re ^ 2 < ε ^ 2 :=
      eventually_all.2 fun x => by
        have h2 : Continuous fun b : Quadruple => (b x).re :=
          Quaternion.continuous_re.comp (continuous_apply x)
        exact (h2.continuousAt.eventually_const_lt (by simp)).and
          ((continuous_const.sub (h2.pow 2)).continuousAt.eventually_lt_const (by simp [hε]))
    filter_upwards [h1] with b hb hu ha hc
    obtain ⟨k, hk, hkb⟩ := exists_conj_imK_eq_zero ha
    have hn : ∀ x, (b x).re ^ 2 + (conjQuad k b x).imI ^ 2 + (conjQuad k b x).imJ ^ 2 = 1 := by
      intro x
      have h2 := Quaternion.normSq_eq_norm_mul_self (conjQuad k b x)
      rw [hu.conjQuad hk x, Quaternion.normSq_def', hkb x, conjQuad, re_conj hk] at h2
      rw [conjQuad]
      linarith
    have hy : centralFamily (fun x => (conjQuad k b x).imI, fun x => (conjQuad k b x).imJ) =
        conjQuad k b := funext fun x => by
      rw [← flat_eq (hkb x), centralFamily]
      congr 2
      rw [show 1 - (conjQuad k b x).imI ^ 2 - (conjQuad k b x).imJ ^ 2 = (b x).re ^ 2 by
        linarith [hn x], Real.sqrt_sq (hb x).1.le, conjQuad, re_conj hk]
    refine ⟨_, ⟨hεN ?_, (mem_centralCone_iff ?_).2 fun h2 => hc ?_⟩, star k, by rwa [norm_star],
      (congrArg _ hy).trans (conjQuad_star_conjQuad hk b)⟩
    · rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff, pi_norm_lt_iff hε, pi_norm_lt_iff hε]
      exact ⟨fun x => abs_lt_of_sq_lt_sq (by nlinarith [hn x, (hb x).2]) hε.le, fun x =>
        abs_lt_of_sq_lt_sq (by nlinarith [hn x, (hb x).2]) hε.le⟩
    · rw [← altSum_centralFamily_eq_zero_iff, hy, altSum_conjQuad hk, ha, mul_zero, zero_mul]
    · rw [← isCommuting_centralFamily_iff, hy] at h2
      rw [← conjQuad_star_conjQuad hk b]
      exact h2.conjQuad (by rwa [norm_star])
  homogeneous := fun y hy z hz k hk h s hs => by
    refine ⟨k, hk, funext fun x => ?_⟩
    have h1 (c u v : ℝ) : flat (c, u, v) = (c : ℍ[ℝ]) + flat (0, u, v) := by ext <;> simp
    have h2 (c u v : ℝ) :
        k * flat (c, u, v) * star k = (c : ℍ[ℝ]) + k * flat (0, u, v) * star k := by
      rw [h1, mul_add, add_mul, ← Quaternion.coe_commutes, mul_assoc (c : ℍ[ℝ]),
        mul_star_of_norm hk, mul_one]
    have h3 := congrFun h x
    have h4 := congrArg (·.re) h3
    simp only [conjQuad, centralFamily, re_conj hk, re_flat] at h4
    have h5 : 1 - y.1 x ^ 2 - y.2 x ^ 2 = 1 - z.1 x ^ 2 - z.2 x ^ 2 := (Real.sqrt_inj
      (lt_of_mem_ball hy.2 x).le (lt_of_mem_ball hz.2 x).le).1 h4
    rw [conjQuad, centralFamily, h2, centralFamily, h1 (√(1 - z.1 x ^ 2 - z.2 x ^ 2)), h4,
      add_right_inj] at h3
    have h6 (u v : ℝ) : flat (0, s * u, s * v) = s • flat (0, u, v) := by
      rw [← map_smul]
      simp
    simp only [conjQuad, centralFamily, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
    rw [h2, h6, mul_smul_comm, smul_mul_assoc, h3, ← h6, ← h1]
    congr 3
    linear_combination s ^ 2 * h5

end FurtherTheory.Faithful.Tip

end
