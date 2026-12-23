import Canon.Lemmas.HigherFusion.GappedBoundary.FingerFan
import Canon.Lemmas.HigherFusion.GappedBoundary.FingerSurface

/-!
# The fan of a bump on a surface

Where the height of a pushed surface is a constant less the square of the distance in translated
box coordinates, its part over a band below that constant is the beginning of a fan with linear
times.

## Main definitions

* `HigherFusion.Push.IsSpot`: the height is such a bump over a graph.

## Main results

* `HigherFusion.Push.exists_isSpot`: there are small bumps.
* `HigherFusion.Push.IsSpot.exists_slope`: the height is not critical between `0` and the top.
* `HigherFusion.Push.IsSpot.exists_fan_cell_eq`: the band is the beginning of a fan.
-/

open CategoryTheory Simplicial Opposite Bundle Filter Topology Set
open scoped ContDiff

noncomputable section

namespace HigherFusion.Push

open HigherCat HigherCat.NUpleSimplicialSpace HigherBord CobordismProgram CobordismProgram.Fold
open FingerArc (profile profileDeriv)

variable {n r : ℕ} {K : Fin n → ℕ}

/-- The height is positive only over the graph `γ` of the translated coordinates nearer than
`√κ` to `z`, where it is `κ` less the square of the distance. -/
structure IsSpot (P : Push n r) (σ : StrSimplex (EuclideanSpace ℝ (Fin n))
    (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) r n n K 0)
    (γ : (Fin n → ℝ) → (Fin r → ℝ) × (Fin n → ℝ)) (z : Fin n → ℝ) (κ : ℝ) : Prop where
  pos : 0 < κ
  smooth : ContDiff ℝ ∞ γ
  of_pos : ∀ y, atVertex y ∈ σ.M → 0 < P.height y →
    γ (y.2 + P.shift y) = y ∧ sideSq n z (y.2 + P.shift y) < κ
  graph : ∀ u, sideSq n z u < κ → atVertex (γ u) ∈ σ.M ∧ (γ u).2 + P.shift (γ u) = u ∧
    (P.height =ᶠ[𝓝 (γ u)] fun y => κ - sideSq n z (y.2 + P.shift y)) ∧
    (∀ e, fderiv ℝ γ u e ∈ verticalSpace σ.M (atVertex (γ u)) ∧
      (fderiv ℝ γ u e).2 + fderiv ℝ P.shift (γ u) (fderiv ℝ γ u e) = e) ∧
    ∀ v ∈ verticalSpace σ.M (atVertex (γ u)),
      fderiv ℝ γ u (v.2 + fderiv ℝ P.shift (γ u) v) = v

/-- The square of the distance in all coordinates. -/
theorem sideSq_self (z u : Fin n → ℝ) : sideSq n z u = ∑ i, (u i - z i) ^ 2 := by
  simp [sideSq]

/-- Small bumps at a point where the translated box directions are coordinates. -/
theorem exists_isSpot {σ : StrSimplex (EuclideanSpace ℝ (Fin n))
    (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) r n n K 0}
    (L : (Fin r → ℝ) →L[ℝ] Fin n → ℝ) {y₀ : (Fin r → ℝ) × (Fin n → ℝ)}
    (hy : atVertex y₀ ∈ σ.M)
    (hiso : ∀ v ∈ verticalSpace σ.M (atVertex y₀), v.2 + L v.1 = 0 → v = 0) {μ : ℝ} (hμ : 0 < μ) :
    ∃ (P : Push n r) (γ : (Fin n → ℝ) → (Fin r → ℝ) × (Fin n → ℝ)) (κ : ℝ),
      (∀ y, P.shift y = L y.1) ∧ P.IsSpot σ γ (y₀.2 + L y₀.1) κ ∧ κ ≤ μ ∧
        (∀ y, |P.height y| ≤ μ) ∧ ∀ y, P.height y ≤ κ := by
  let P₀ : Push n r :=
    { shift := fun y => L y.1
      height := 0
      contDiff_shift := L.contDiff.comp contDiff_fst
      contDiff_height := contDiff_const
      shift_shift := fun _ _ _ => rfl }
  have hd : ∀ y v, fderiv ℝ P₀.shift y v = L v.1 := fun y v => by
    rw [(show HasFDerivAt P₀.shift _ y from L.hasFDerivAt.comp y hasFDerivAt_fst).fderiv]
    rfl
  obtain ⟨γ, R, κ, δ, hγ, hR, hκ, -, hRμ, hRκ, hpos, hgr⟩ :=
    P₀.exists_bump σ hy (fun v hv h => hiso v hv (hd y₀ v ▸ h)) n hμ
  have hvac : ∀ {p : Fin n → Prop} (i : Fin n), n ≤ (i : ℕ) → p i := fun i h =>
    absurd i.2 (not_lt.2 h)
  refine ⟨{ P₀ with height := R, contDiff_height := hR }, γ, κ, fun _ => rfl,
    ⟨hκ, hγ, fun y hyM h => hpos y hyM hvac h, fun u hu => hgr u hu hvac⟩, ?_, hRμ, hRκ⟩
  obtain ⟨-, hS, hev, -⟩ := hgr (y₀.2 + P₀.shift y₀)
    (show sideSq n (y₀.2 + P₀.shift y₀) (y₀.2 + P₀.shift y₀) < κ by simpa [sideSq_self] using hκ)
    hvac
  have h : R (γ (y₀.2 + P₀.shift y₀)) = κ := by simpa [hS, sideSq_self] using hev.self_of_nhds
  exact h ▸ (le_abs_self _).trans (hRμ _)

variable {P : Push n r} {σ : StrSimplex (EuclideanSpace ℝ (Fin n))
  (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) r n n K 0}
  {γ : (Fin n → ℝ) → (Fin r → ℝ) × (Fin n → ℝ)} {z : Fin n → ℝ} {κ : ℝ}

/-- The derivative of the height on the bump. -/
theorem IsSpot.fderiv_height (hs : P.IsSpot σ γ z κ) {u : Fin n → ℝ} (hu : sideSq n z u < κ)
    (v : (Fin r → ℝ) × (Fin n → ℝ)) :
    fderiv ℝ P.height (γ u) v =
      -(2 * ∑ i, (u i - z i) * (v.2 + fderiv ℝ P.shift (γ u) v) i) := by
  obtain ⟨-, hS, hev, -⟩ := hs.graph u hu
  rw [hev.fderiv_eq]
  have hy : HasDerivAt (fun ε : ℝ => γ u + ε • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add (γ u)
  have hSd : HasDerivAt (fun ε : ℝ => (γ u + ε • v).2 + P.shift (γ u + ε • v))
      (v.2 + fderiv ℝ P.shift (γ u) v) 0 :=
    ((ContinuousLinearMap.snd ℝ (Fin r → ℝ) (Fin n → ℝ)).hasFDerivAt.comp_hasDerivAt 0 hy).add
      ((P.contDiff_shift.differentiable (by simp) (γ u)).hasFDerivAt
        |>.comp_hasDerivAt_of_eq 0 hy (by simp))
  have hsq : HasDerivAt (fun ε : ℝ => κ - sideSq n z ((γ u + ε • v).2 + P.shift (γ u + ε • v)))
      (-(2 * ∑ i, (u i - z i) * (v.2 + fderiv ℝ P.shift (γ u) v) i)) 0 := by
    simp only [sideSq_self]
    refine ((HasDerivAt.fun_sum fun i _ => ((hasDerivAt_pi.1 hSd i).sub_const (z i)).pow 2)
      |>.const_sub κ).congr_deriv ?_
    have hS' : ∀ i, (γ u).2 i + P.shift (γ u) i = u i := fun i => congrFun hS i
    simp [Finset.mul_sum, mul_assoc, hS']
  have hc : ContDiff ℝ ∞ fun y => κ - sideSq n z (y.2 + P.shift y) :=
    contDiff_const.sub ((contDiff_sideSq n z).comp (contDiff_snd.add P.contDiff_shift))
  exact ((hc.differentiable (by simp) (γ u)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hy
    (by simp)).unique hsq

/-- Between `0` and the top the height is not critical. -/
theorem IsSpot.exists_slope (hs : P.IsSpot σ γ z κ) {y : (Fin r → ℝ) × (Fin n → ℝ)}
    (hy : atVertex y ∈ σ.M) (h₀ : 0 < P.height y) (h₁ : P.height y < κ) :
    ∃ v ∈ verticalSpace σ.M (atVertex y), fderiv ℝ P.height y v ≠ 0 := by
  obtain ⟨hγy, hlt⟩ := hs.of_pos y hy h₀
  obtain ⟨-, hS, hev, hV, -⟩ := hs.graph _ hlt
  generalize y.2 + P.shift y = u at hγy hlt hS hev hV
  subst hγy
  refine ⟨fderiv ℝ γ u (u - z), (hV _).1, ?_⟩
  rw [hs.fderiv_height hlt, (hV _).2]
  have h : P.height (γ u) = κ - sideSq n z u := by simpa only [hS] using hev.self_of_nhds
  rw [sideSq_self] at h
  have : 0 < ∑ i, (u i - z i) * (u - z) i := by
    simp only [Pi.sub_apply, ← sq]
    linarith
  linarith

/-! ### The fan -/

variable {K₂ : Fin 2 → ℕ} {P' : Push 2 r} {σ' : StrSimplex (EuclideanSpace ℝ (Fin 2))
  (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 2))) r 2 2 K₂ 0}
  {γ' : (Fin 2 → ℝ) → (Fin r → ℝ) × (Fin 2 → ℝ)} {z' : Fin 2 → ℝ}

/-- The coordinates of a parameter of the fan. -/
def fanPoint (z : Fin 2 → ℝ) (a b : ℝ) (w : ℝ × ℝ) : Fin 2 → ℝ :=
  ![z 0 + a * (w.1 - 1), z 1 + b * (w.2 - 1)]

/-- A parameter moved into the middle square. -/
def fanClamp (w : ℝ × ℝ) : ℝ × ℝ :=
  ((Set.projIcc (11 / 25 : ℝ) (39 / 25) (by norm_num) w.1 : ℝ),
    (Set.projIcc (11 / 25 : ℝ) (39 / 25) (by norm_num) w.2 : ℝ))

/-- A parameter of the middle square stays. -/
theorem fanClamp_eq {w : ℝ × ℝ} (h : (w.1 - 1) ^ 2 + (w.2 - 1) ^ 2 ≤ 7 / 24) :
    fanClamp w = w := by
  have hx : ∀ {x : ℝ}, (x - 1) ^ 2 ≤ 7 / 24 → x ∈ Icc (11 / 25 : ℝ) (39 / 25) := fun {x} hx =>
    ⟨by nlinarith, by nlinarith⟩
  refine Prod.ext ?_ ?_
  · simp [fanClamp, projIcc_of_mem _ (hx (le_of_add_le_of_nonneg_left h (sq_nonneg (w.2 - 1))))]
  · simp [fanClamp, projIcc_of_mem _ (hx (le_of_add_le_of_nonneg_right h (sq_nonneg (w.1 - 1))))]

/-- The middle square is inside the disc. -/
theorem sideSq_fanPoint_lt {κ a b : ℝ} (hκ : 0 < κ) (ha : a ^ 2 = 3 / 2 * κ)
    (hb : b ^ 2 = 3 / 2 * κ) (z : Fin 2 → ℝ) (w : ℝ × ℝ) :
    sideSq 2 z (fanPoint z a b (fanClamp w)) < κ := by
  have hx : ∀ x : ℝ,
      ((Set.projIcc (11 / 25 : ℝ) (39 / 25) (by norm_num) x : ℝ) - 1) ^ 2 ≤ 196 / 625 := fun x => by
    obtain ⟨h₁, h₂⟩ := (Set.projIcc (11 / 25 : ℝ) (39 / 25) (by norm_num) x).2
    nlinarith
  simp only [sideSq_self, fanPoint, fanClamp, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, add_sub_cancel_left, mul_pow, ha, hb]
  nlinarith [hx w.1, hx w.2]

/-- **The band under the top of a bump is the beginning of a fan.** -/
theorem IsSpot.exists_fan_cell_eq (hs : P'.IsSpot σ' γ' z' κ) {c m : ℝ} (hc : c = m + 5 / 8 * κ)
    {P₀ P₁ : IntSimplex 1 0} {B : IntSimplex 0 0}
    (hB : ∀ y ∈ Icc (B.a 0 (ExtSimplex.vertex 0)) (B.b 0 (ExtSimplex.vertex 0)), |y - m| ≤ κ / 16)
    (h₀ : ∀ x : ℝ, (x - z' 0) ^ 2 ≤ κ →
      P₀.b 0 (ExtSimplex.vertex 0) < x ∧ x < P₀.a 1 (ExtSimplex.vertex 0))
    (h₁ : ∀ x : ℝ, (x - z' 1) ^ 2 ≤ κ →
      P₁.b 0 (ExtSimplex.vertex 0) < x ∧ x < P₁.a 1 (ExtSimplex.vertex 0))
    {T : Set ℝ} (h : P'.IsCell (Fin.last 2) c σ' T
      (Snake.ints (K := loopIndex 2 (zeroIndex 1)) P₀ P₁ B)
      (Snake.ints (K := loopIndex 2 (zeroIndex 1)) P₀ P₁ B))
    (hw : ∀ s, ExtSimplex.stepTime (fun _ : Fin 1 => (1 : ℝ)) s ∈ T) :
    ∃ S : FingerFan.Fan r,
      Push.cell h (fun _ : Fin 1 => (1 : ℝ)) hw =
        BdryChart.cell S.isCell_start (fun _ : Fin 1 => (0 : ℝ)) := by
  have hκ := hs.pos
  -- the bases over the middle square
  let s := Real.sqrt (3 / 2 * κ)
  have hs2 : s ^ 2 = 3 / 2 * κ := Real.sq_sqrt (by positivity)
  have hs0 : 0 < s := Real.sqrt_pos.2 (by positivity)
  have hfanc : Continuous fanClamp :=
    ((continuous_subtype_val.comp continuous_projIcc).comp continuous_fst).prodMk
      ((continuous_subtype_val.comp continuous_projIcc).comp continuous_snd)
  have hU : ∀ a b, ContDiff ℝ ∞ (fanPoint z' a b) := fun a b =>
    contDiff_pi.2 fun i => by fin_cases i <;> simp [fanPoint] <;> fun_prop
  let pt : ∀ a, a ^ 2 = 3 / 2 * κ → ℝ × ℝ → σ'.M := fun a ha w =>
    ⟨atVertex (γ' (fanPoint z' a s (fanClamp w))),
      (hs.graph _ (sideSq_fanPoint_lt hκ ha hs2 z' w)).1⟩
  let E : ∀ a, a ^ 2 = 3 / 2 * κ → ℝ × ℝ → Fin 2 → Fin 2 → ℝ := fun a ha w i =>
    (Fold.frame σ' (pt a ha w) i).2 +
      fderiv ℝ P'.shift (γ' (fanPoint z' a s (fanClamp w))) (Fold.frame σ' (pt a ha w) i)
  let D : ∀ a, a ^ 2 = 3 / 2 * κ → ℝ × ℝ → ℝ := fun a ha w =>
    E a ha w 0 0 * E a ha w 1 1 - E a ha w 0 1 * E a ha w 1 0
  have hEc : ∀ a ha i, Continuous fun w => E a ha w i := fun a ha i => by
    have hy : Continuous fun w => γ' (fanPoint z' a s (fanClamp w)) :=
      hs.smooth.continuous.comp ((hU a s).continuous.comp hfanc)
    have hpt : Continuous (pt a ha) :=
      ((continuous_fst.prodMk (continuous_snd.prodMk continuous_const)).comp hy).subtype_mk _
    have hF : Continuous fun w => Fold.frame σ' (pt a ha w) i :=
      (continuous_apply i).comp ((Fold.continuous_frame σ').comp hpt)
    exact (continuous_snd.comp hF).add
      (((P'.contDiff_shift.continuous_fderiv (by simp)).comp hy).clm_apply hF)
  have hDc : ∀ a ha, Continuous (D a ha) := fun a ha => by
    have e : ∀ i j, Continuous fun w => E a ha w i j := fun i j =>
      (continuous_apply j).comp (hEc a ha i)
    exact ((e 0 0).mul (e 1 1)).sub ((e 0 1).mul (e 1 0))
  have hD0 : ∀ a ha w, D a ha w ≠ 0 := fun a ha w hD => by
    obtain ⟨-, -, -, -, hback⟩ := hs.graph _ (sideSq_fanPoint_lt hκ ha hs2 z' w)
    have hmem : ∀ i, Fold.frame σ' (pt a ha w) i ∈
        verticalSpace σ'.M (atVertex (γ' (fanPoint z' a s (fanClamp w)))) :=
      Fold.frame_mem σ' (pt a ha w)
    have hlin : ∀ g : Fin 2 → ℝ, ∑ i, g i • E a ha w i = 0 → g = 0 := fun g hg => by
      refine funext (Fintype.linearIndependent_iff.1
        (Fold.linearIndependent_frame σ' (pt a ha w)) g ?_)
      rw [← Finset.sum_congr rfl fun i _ => congrArg (g i • ·) (hback _ (hmem i))]
      simp only [← map_smul, ← map_sum]
      show fderiv ℝ γ' _ (∑ i, g i • E a ha w i) = 0
      rw [hg, map_zero]
    simp only [D] at hD
    have g₁ := hlin ![E a ha w 1 1, -E a ha w 0 1] (funext fun j => by
      fin_cases j <;> simp [Fin.sum_univ_two] <;> linarith)
    have g₀ := hlin ![E a ha w 1 0, -E a ha w 0 0] (funext fun j => by
      fin_cases j <;> simp [Fin.sum_univ_two] <;> linarith)
    have q₁ : E a ha w 0 1 = 0 := by simpa using congrFun g₁ 1
    have q₀ : E a ha w 0 0 = 0 := by simpa using congrFun g₀ 1
    have := congrFun (hlin ![1, 0] (funext fun j => by
      fin_cases j <;> simp [Fin.sum_univ_two, q₀, q₁])) 0
    simp at this
  have hsign : ∀ a ha w, 0 < D a ha (1, 1) * D a ha w := fun a ha w => by
    by_contra hle
    obtain ⟨w', hw'⟩ : (0 : ℝ) ∈ range fun w' => D a ha (1, 1) * D a ha w' :=
      intermediate_value_univ w (1, 1) (continuous_const.mul (hDc a ha))
        ⟨not_lt.1 hle, mul_self_nonneg _⟩
    exact mul_ne_zero (hD0 a ha (1, 1)) (hD0 a ha w') hw'
  have hone : ∀ a, fanPoint z' a s (fanClamp (1, 1)) = z' := fun a => by
    rw [fanClamp_eq (by norm_num)]
    funext i
    fin_cases i <;> simp [fanPoint]
  -- the orientation
  obtain ⟨a, ha, hdet⟩ : ∃ (a : ℝ) (ha : a ^ 2 = 3 / 2 * κ),
      ∀ w, 0 < D a ha w / (a * s) := by
    have hs2' : (-s) ^ 2 = 3 / 2 * κ := by rw [neg_sq, hs2]
    have heq : D (-s) hs2' (1, 1) = D s hs2 (1, 1) := by
      have e : pt (-s) hs2' (1, 1) = pt s hs2 (1, 1) :=
        Subtype.ext (congrArg (fun u => atVertex (γ' u)) ((hone _).trans (hone _).symm))
      simp only [D, E, e, hone]
    rcases (hD0 s hs2 (1, 1)).lt_or_gt with hneg | hpos
    · refine ⟨-s, hs2', fun w => div_pos_of_neg_of_neg ?_ (by nlinarith)⟩
      exact neg_of_mul_pos_right (hsign _ hs2' w) (heq ▸ hneg.le)
    · exact ⟨s, hs2, fun w => div_pos (pos_of_mul_pos_right (hsign _ hs2 w) hpos.le)
        (mul_pos hs0 hs0)⟩
  have ha0 : a ≠ 0 := by rintro rfl; simp at ha; linarith
  have hmem : ∀ (b x : ℝ), b ^ 2 = 3 / 2 * κ → x ∈ Icc (3 / 10 : ℝ) (17 / 10) → ∀ y : ℝ,
      (y + b * (x - 1) - y) ^ 2 ≤ κ := fun b x hb hx y => by
    rw [add_sub_cancel_left, mul_pow, hb]
    have : (x - 1) ^ 2 ≤ 49 / 100 := by nlinarith [hx.1, hx.2]
    nlinarith
  let S : FingerFan.Fan r :=
    { κ := 3 / 2 * κ
      m := m
      outer₀ := P₀
      outer₁ := P₁
      J₂ := B
      surface := fun w => (γ' (fanPoint z' a s w)).1
      timeFst := fun w => z' 0 + a * (w.1 - 1)
      timeSnd := fun w => z' 1 + s * (w.2 - 1)
      param := fun x => (1 + (x.2.1 - z' 0) / a, 1 + (x.2.2 - z' 1) / s)
      field := fun w i => (E a ha w i 0 / a, E a ha w i 1 / s)
      κ_pos := by positivity
      abs_sub_le := fun y hy => (hB y hy).trans (by linarith)
      contDiff_surface := (hs.smooth.comp (hU a s)).fst
      contDiff_timeFst := by fun_prop
      contDiff_timeSnd := by fun_prop
      contDiff_param := by fun_prop
      param_surface := fun w => by simp [ha0, hs0.ne']
      continuous_field := continuous_pi fun i =>
        (((continuous_apply 0).comp (hEc a ha i)).div_const a).prodMk
          (((continuous_apply 1).comp (hEc a ha i)).div_const s)
      field_det := fun w => (hdet w).trans_eq (by
        simp only [D]
        field_simp)
      time_mem := fun w hw₀ hw₁ => ⟨h₀ _ (hmem a _ ha hw₀ _), h₁ _ (hmem s _ hs2 hw₁ _)⟩ }
  refine ⟨S, ?_⟩
  -- the points and the frames over the disc
  have hkey : ∀ p : Fin 3 → ℝ, (p 0 - 1) ^ 2 + (p 1 - 1) ^ 2 ≤ 7 / 24 → ∃ y : σ'.M,
      (y.1.1, y.1.2.1) = γ' (fanPoint z' a s (p 0, p 1)) ∧
      extendZeroProd (r + 4 + 1) 3 (S.startChart.pos (0, p)) =
          extendZeroProd (r + 1) 3 (P'.pos (Fin.last 2) c (1, (y.1.1, y.1.2.1), p 2)) ∧
        ∀ i, extendZeroProd (r + 4 + 1) 3 (S.startChart.frame (0, p) i) =
          extendZeroProd (r + 1) 3 (P'.frame (Fin.last 2) c (1, (y.1.1, y.1.2.1), p 2)
            (Fold.frame σ' y) i) := by
    intro p hp
    have hρ := fanClamp_eq (w := (p 0, p 1)) hp
    obtain ⟨hyM, hS, hev, -, hback⟩ :=
      hs.graph _ (sideSq_fanPoint_lt hκ ha hs2 z' (p 0, p 1))
    rw [hρ] at hyM hS hev hback
    have h0' : (p 0 - 1) ^ 2 < 9 / 25 := by nlinarith
    have h1' : (p 1 - 1) ^ 2 < 9 / 25 := by nlinarith
    refine ⟨⟨_, hyM⟩, rfl, ?_, fun i => ?_⟩
    · have hR : P'.height (γ' (fanPoint z' a s (p 0, p 1))) =
          κ - 3 / 2 * κ * ((p 0 - 1) ^ 2 + (p 1 - 1) ^ 2) := by
        simp only [hev.self_of_nhds, hS]
        simp [sideSq_self, fanPoint, Fin.sum_univ_two, mul_pow, ha, hs2]
        ring
      rw [S.pos_start h0'.le h1'.le]
      refine Prod.ext ?_ ?_
      · refine congrArg (extendZero (r + 1)) ?_
        show _ = (Fin.cons _ _ : Fin (r + 1) → ℝ)
        refine congrArg₂ Fin.cons ?_ rfl
        show 3 / 2 * κ * (profile (p 0) - (p 1 - 1) ^ 2) + (p 2 - m) =
          p 2 - c + 1 * P'.height (γ' (fanPoint z' a s (p 0, p 1)))
        rw [hR, hc]
        simp only [profile]
        ring
      · show ![z' 0 + a * (p 0 - 1), z' 1 + s * (p 1 - 1), p 2] =
          (Fin.last 2).insertNth (α := fun _ => ℝ) (p 2)
            ((γ' (fanPoint z' a s (p 0, p 1))).2 + (1 : ℝ) • P'.shift
                (γ' (fanPoint z' a s (p 0, p 1))))
        rw [one_smul, hS, Fin.insertNth_last']
        funext j
        fin_cases j <;> rfl
    · rw [S.frame_start h0' h1']
      have hsurf : ∀ f : ℝ × ℝ, fderiv ℝ S.surface (p 0, p 1) f =
          (fderiv ℝ γ' (fanPoint z' a s (p 0, p 1)) ![a * f.1, s * f.2]).1 ∧
          fderiv ℝ S.timeFst (p 0, p 1) f = a * f.1 ∧
          fderiv ℝ S.timeSnd (p 0, p 1) f = s * f.2 := fun f => by
        have hl : HasDerivAt (fun ε : ℝ => (p 0, p 1) + ε • f) f 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const f).const_add (p 0, p 1)
        have e₁ : HasDerivAt (fun ε : ℝ => ((p 0, p 1) + ε • f).1) f.1 0 := hl.fst
        have e₂ : HasDerivAt (fun ε : ℝ => ((p 0, p 1) + ε • f).2) f.2 0 := hl.snd
        have a₁ := ((e₁.sub_const 1).const_mul a).const_add (z' 0)
        have a₂ := ((e₂.sub_const 1).const_mul s).const_add (z' 1)
        have hUl : HasDerivAt (fun ε : ℝ => fanPoint z' a s ((p 0, p 1) + ε • f))
            ![a * f.1, s * f.2] 0 := hasDerivAt_pi.2 fun j => by
          fin_cases j
          · simpa [fanPoint] using a₁
          · simpa [fanPoint] using a₂
        refine ⟨((S.contDiff_surface.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt_of_eq
          0 hl (by simp)).unique ?_,
          ((S.contDiff_timeFst.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt_of_eq
            0 hl (by simp)).unique a₁,
          ((S.contDiff_timeSnd.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt_of_eq
            0 hl (by simp)).unique a₂⟩
        exact ((hs.smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt_of_eq 0 hUl
          (by simp)).fst
      induction i using Fin.lastCases with
      | last =>
        have hA : FingerFan.adapted S.κ (p 0, p 1) (S.field (p 0, p 1)) (Fin.last 2) = ![0, 0, 1] :=
          rfl
        have h00 : (![0, 0] : Fin 2 → ℝ) = 0 := by simp
        rw [hA]
        simp only [hsurf, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, h00, map_zero]
        simp only [frame, deriv_apply, Fin.lastCases_last, Fin.insertNth_last']
        simp [extendZeroProd]
        funext j
        fin_cases j <;> rfl
      | cast i =>
        have hv := Fold.frame_mem σ' (⟨_, hyM⟩ : σ'.M) i
        generalize hv' : Fold.frame σ' (⟨_, hyM⟩ : σ'.M) i = v at hv
        have hpt : pt a ha (p 0, p 1) = ⟨_, hyM⟩ :=
          Subtype.ext (congrArg (fun w => atVertex (γ' (fanPoint z' a s w))) hρ)
        have hE : E a ha (p 0, p 1) i =
            v.2 + fderiv ℝ P'.shift (γ' (fanPoint z' a s (p 0, p 1))) v := by
          simp only [E, hpt, hρ, hv']
        have hdR : fderiv ℝ P'.height (γ' (fanPoint z' a s (p 0, p 1))) v =
            3 / 2 * κ * profileDeriv (p 0) * (E a ha (p 0, p 1) i 0 / a) +
              3 / 2 * κ * profileDeriv (p 1) * (E a ha (p 0, p 1) i 1 / s) := by
          rw [hs.fderiv_height (hρ ▸ sideSq_fanPoint_lt hκ ha hs2 z' (p 0, p 1)), ← hE]
          have e₀ : 3 / 2 * κ / a = a := by rw [← ha]; field_simp
          have e₁ : 3 / 2 * κ / s = s := by rw [← hs2]; field_simp
          simp [fanPoint, Fin.sum_univ_two, profileDeriv]
          linear_combination (2 * (p 0 - 1) * E a ha (p 0, p 1) i 0) * e₀ +
            (2 * (p 1 - 1) * E a ha (p 0, p 1) i 1) * e₁
        have hvec : ![a * (E a ha (p 0, p 1) i 0 / a), s * (E a ha (p 0, p 1) i 1 / s)] =
            v.2 + fderiv ℝ P'.shift (γ' (fanPoint z' a s (p 0, p 1))) v := by
          rw [← hE]
          funext j
          fin_cases j <;> simp [mul_div_cancel₀, ha0, hs0.ne']
        have hA : FingerFan.adapted S.κ (p 0, p 1) (S.field (p 0, p 1)) i.castSucc =
            ![E a ha (p 0, p 1) i 0 / a, E a ha (p 0, p 1) i 1 / s,
              -fderiv ℝ P'.height (γ' (fanPoint z' a s (p 0, p 1))) v] := by
          rw [hdR]
          fin_cases i <;> rfl
        rw [hA, (hsurf _).1, (hsurf _).2.1, (hsurf _).2.2]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
          Matrix.head_cons, hvec]
        rw [hback v hv]
        simp only [frame, deriv_apply, extendZeroProd, Fin.lastCases_castSucc, hv', one_mul,
          one_smul]
        refine Prod.ext (congrArg (extendZero (r + 1)) (congrArg₂ Fin.cons ?_ rfl)) ?_
        · show 3 / 2 * κ * profileDeriv (p 0) * _ + 3 / 2 * κ * profileDeriv (p 1) * _ + _ = _
          rw [hdR]
          ring
        · show _ = (Fin.last 2).insertNth (α := fun _ => ℝ)
            (-fderiv ℝ P'.height (γ' (fanPoint z' a s (p 0, p 1))) v)
            (v.2 + fderiv ℝ P'.shift (γ' (fanPoint z' a s (p 0, p 1))) v)
          rw [← hE, Fin.insertNth_last']
          funext j
          fin_cases j
          · exact mul_div_cancel₀ _ ha0
          · exact mul_div_cancel₀ _ hs0.ne'
          · rfl
  refine cell_eq_chartCell h S.isCell_start _ _ hw
    (by rw [BdryChart.moving_one, BdryChart.moving_zero]; rfl) (fun t y b hbox hpos => ?_)
    (fun t p hbox hpos => ?_)
  · rw [ExtSimplex.stepTime_one] at hbox hpos ⊢
    rw [ExtSimplex.stepTime_zero]
    have hy : atVertex (y.1.1, y.1.2.1) ∈ σ'.M := (atVertex_fst y.1).symm ▸ y.2
    have hb := hbox 2
    rw [BdryChart.intA_self, BdryChart.intB_self] at hb
    have hb' := abs_le.1 (hB b ⟨(hb.1.trans_eq (by simp [Push.pos])).le,
      ((Eq.trans_lt (by simp [Push.pos]) hb.2)).le⟩)
    have hpos' : 0 ≤ b - c + 1 * P'.height (y.1.1, y.1.2.1) := by simpa [Push.pos] using hpos
    obtain ⟨hγy, hlt⟩ := hs.of_pos _ hy (by linarith)
    obtain ⟨-, hS, hev, -, -⟩ := hs.graph _ hlt
    have hR := hev.self_of_nhds
    rw [hγy] at hR
    set u := y.1.2.1 + P'.shift (y.1.1, y.1.2.1)
    let p : Fin 3 → ℝ := ![1 + (u 0 - z' 0) / a, 1 + (u 1 - z' 1) / s, b]
    have hu : fanPoint z' a s (p 0, p 1) = u := by
      funext j
      fin_cases j <;> simp [fanPoint, p, mul_div_cancel₀, ha0, hs0.ne']
    have hsum : 3 / 2 * κ * ((p 0 - 1) ^ 2 + (p 1 - 1) ^ 2) = sideSq 2 z' u := by
      rw [← hu]
      simp [sideSq_self, fanPoint, Fin.sum_univ_two, mul_pow, ha, hs2]
      ring
    have hp : (p 0 - 1) ^ 2 + (p 1 - 1) ^ 2 ≤ 7 / 24 := by
      have : P'.height (y.1.1, y.1.2.1) = κ - sideSq 2 z' u := hR
      by_contra hlt'
      nlinarith [mul_lt_mul_of_pos_left (not_le.1 hlt') (show 0 < 3 / 2 * κ by positivity)]
    obtain ⟨y', hy', e₁, e₂⟩ := hkey p hp
    obtain rfl : y' = y := Subtype.ext (by
      rw [← atVertex_fst y'.1, ← atVertex_fst y.1, hy', hu]
      exact congrArg atVertex hγy)
    exact ⟨p, e₁, e₂⟩
  · rw [ExtSimplex.stepTime_zero] at hbox hpos ⊢
    rw [ExtSimplex.stepTime_one]
    have hb := hbox 2
    rw [BdryChart.intA_self, BdryChart.intB_self] at hb
    have hb' := abs_le.1 (hB (p 2) ⟨hb.1.le, hb.2.le⟩)
    have hpos' : 0 ≤ 3 / 2 * κ * (profile (p 0) - (p 1 - 1) ^ 2) + (p 2 - m) := hpos
    have hp : (p 0 - 1) ^ 2 + (p 1 - 1) ^ 2 ≤ 7 / 24 := by
      simp only [profile] at hpos'
      by_contra hlt'
      nlinarith [mul_lt_mul_of_pos_left (not_le.1 hlt') (show 0 < 3 / 2 * κ by positivity)]
    obtain ⟨y, -, e₁, e₂⟩ := hkey p hp
    exact ⟨y, p 2, e₁, e₂⟩

end HigherFusion.Push

end
