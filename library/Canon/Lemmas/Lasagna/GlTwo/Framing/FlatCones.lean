/-
The index of two cones over curves of space.
-/
import Canon.Lemmas.Knot.GaussLinking
import Canon.Lemmas.Lasagna.GlTwo.Framing.Homotopy

/-!
# Flat cones

The cone over a closed curve of `ℝ³` in `ℝ × ℝ³` first spreads from a vertex below the slice
`{0} × ℝ³` to a copy of the curve and then rises to the slice.  The index of two such cones, the
second with the deeper vertex, is the Gauss linking integral of the curves over `4π`: the kernel
integrates to one in the height and to the flux of the Gauss field in space.

## Main definitions

* `Lasagna.GlTwo.point4`, `Lasagna.GlTwo.flatCone`: the coordinates and the cones.

## Main results

* `Lasagna.GlTwo.edgesApart_flatCone`: when the two cones are apart.
* `Lasagna.GlTwo.exists_index_flatCone_eq`: their index is a linking number.
-/

open scoped BoundedContinuousFunction ContDiff
open MeasureTheory Set Function intervalIntegral GaussLinking

noncomputable section

namespace Lasagna.GlTwo

/-- Euclidean three-space. -/
abbrev Space3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The point of height `h` over a point of space. -/
def point4 (h : ℝ) (x : Space3) : R4 := !₂[h, x 0, x 1, x 2]

@[simp]
theorem point4_zero (h : ℝ) (x : Space3) : point4 h x 0 = h := rfl

theorem contDiff_point4 {n : WithTop ℕ∞} : ContDiff ℝ n fun q : ℝ × Space3 => point4 q.1 q.2 := by
  have hx : ∀ i, ContDiff ℝ n fun q : ℝ × Space3 => q.2 i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_snd
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  exacts [contDiff_fst, hx 0, hx 1, hx 2]

theorem point4_injective {h h' : ℝ} {x x' : Space3} (e : point4 h x = point4 h' x') :
    h = h' ∧ x = x' := by
  refine ⟨congrArg (fun z : R4 => z 0) e, ?_⟩
  ext i
  fin_cases i
  exacts [congrArg (fun z : R4 => z 1) e, congrArg (fun z : R4 => z 2) e,
    congrArg (fun z : R4 => z 3) e]

/-- How far a cone is spread: from `0` to `1` on `[1/8, 3/8]`. -/
def spread (r : ℝ) : ℝ := Real.smoothTransition (4 * r - 1 / 2)

/-- How far a cone is raised: from `0` to `1` on `[5/8, 7/8]`. -/
def lift (r : ℝ) : ℝ := Real.smoothTransition (4 * r - 5 / 2)

theorem contDiff_spread : ContDiff ℝ ∞ spread :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

theorem contDiff_lift : ContDiff ℝ ∞ lift :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

theorem spread_of_le {r : ℝ} (h : r ≤ 1 / 8) : spread r = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem spread_of_ge {r : ℝ} (h : 3 / 8 ≤ r) : spread r = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem lift_of_le {r : ℝ} (h : r ≤ 5 / 8) : lift r = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem lift_of_ge {r : ℝ} (h : 7 / 8 ≤ r) : lift r = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem deriv_spread_of_gt {r : ℝ} (h : 3 / 8 < r) : deriv spread r = 0 :=
  (Filter.EventuallyEq.deriv_eq ((eventually_gt_nhds h).mono fun _ hx =>
    spread_of_ge hx.le)).trans (deriv_const r 1)

/-- The cone over a curve, with vertex `c` at the height `h`. -/
def flatCone (h : ℝ) (c : Space3) (α : ℝ → Space3) : ℝ × ℝ → R4 := fun p =>
  point4 (h * (1 - lift p.1)) (c + spread p.1 • (α p.2 - c))

theorem flatCone_zero (h : ℝ) (c : Space3) (α : ℝ → Space3) (θ : ℝ) :
    flatCone h c α (0, θ) = point4 h c := by
  simp [flatCone, spread_of_le (show (0 : ℝ) ≤ 1 / 8 by norm_num),
    lift_of_le (show (0 : ℝ) ≤ 5 / 8 by norm_num)]

theorem flatCone_one (h : ℝ) (c : Space3) (α : ℝ → Space3) (θ : ℝ) :
    flatCone h c α (1, θ) = point4 0 (α θ) := by
  simp [flatCone, spread_of_ge (show (3 / 8 : ℝ) ≤ 1 by norm_num),
    lift_of_ge (show (7 / 8 : ℝ) ≤ 1 by norm_num)]

theorem contDiff_flatCone {n : ℕ} (h : ℝ) (c : Space3) {α : ℝ → Space3} (hα : ContDiff ℝ n α) :
    ContDiff ℝ n (flatCone h c α) := by
  have hl : ContDiff ℝ n fun p : ℝ × ℝ => h * (1 - lift p.1) :=
    contDiff_const.mul (contDiff_const.sub
      ((contDiff_lift.of_le (by exact_mod_cast le_top)).comp contDiff_fst))
  have hs : ContDiff ℝ n fun p : ℝ × ℝ => c + spread p.1 • (α p.2 - c) :=
    contDiff_const.add (((contDiff_spread.of_le (by exact_mod_cast le_top)).comp contDiff_fst).smul
      ((hα.comp contDiff_snd).sub contDiff_const))
  exact (contDiff_point4 (n := (n : WithTop ℕ∞))).comp (hl.prodMk hs)

theorem isSquare_flatCone (h : ℝ) (c : Space3) {α : ℝ → Space3} (hα : ContDiff ℝ 2 α)
    (hp : Periodic α (2 * Real.pi)) : IsSquare (flatCone h c α) :=
  ⟨contDiff_flatCone (n := 2) h c hα, fun r θ => by simp [flatCone, hp θ]⟩

/-- The cones are apart: the curves are disjoint and the second misses the vertex of the
first. -/
theorem edgesApart_flatCone {c : Space3} {α β : ℝ → Space3} (hne : ∀ s t, α s ≠ β t)
    (hc : ∀ t, β t ≠ c) : EdgesApart (flatCone (-1 / 2) c α) (flatCone (-3 / 4) c β) := by
  intro r hr θ θ' s hs
  have hl : 0 ≤ lift r ∧ lift r ≤ 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have htop : ∀ {h : ℝ}, h ≠ 0 → h * (1 - lift r) = 0 → spread r = 1 := by
    intro h h0 e
    refine spread_of_ge ?_
    by_contra hlt
    rw [lift_of_le (by linarith [not_le.1 hlt])] at e
    exact h0 (by simpa using e)
  rcases hs with rfl | rfl
  · rw [flatCone_zero, flatCone_zero]
    refine ⟨fun e => ?_, fun e => ?_⟩
    · obtain ⟨e0, e1⟩ := point4_injective e
      have hb : spread r = 1 := by
        refine spread_of_ge ?_
        by_contra hlt
        rw [lift_of_le (by linarith [not_le.1 hlt])] at e0
        norm_num at e0
      exact hc θ' (by simpa [hb] using e1.symm)
    · have e0 := (point4_injective e).1
      nlinarith
  · rw [flatCone_one, flatCone_one]
    refine ⟨fun e => ?_, fun e => ?_⟩
    · obtain ⟨e0, e1⟩ := point4_injective e
      exact hne θ θ' (by simpa [htop (by norm_num) e0.symm] using e1)
    · obtain ⟨e0, e1⟩ := point4_injective e
      exact hne θ' θ (by simpa [htop (by norm_num) e0.symm] using e1.symm)

/-- The six minors of two pairs of tangent vectors, paired. -/
def squareDet (F G : ℝ × ℝ → R4) (p q : ℝ × ℝ) : ℝ :=
  squareJac F 0 1 p * squareJac G 2 3 q - squareJac F 0 2 p * squareJac G 1 3 q +
    squareJac F 0 3 p * squareJac G 1 2 q + squareJac F 1 2 p * squareJac G 0 3 q -
    squareJac F 1 3 p * squareJac G 0 2 q + squareJac F 2 3 p * squareJac G 0 1 q

/-- The intersection number of two squares as a fourfold integral. -/
theorem pairing_squareCurrent_squareCurrent {F G : ℝ × ℝ → R4} (hF : ContDiff ℝ 1 F)
    (hG : ContDiff ℝ 1 G) {f : R4 →ᵇ ℝ} (hf : UniformContinuous f) :
    pairing hf (squareCurrent F) (squareCurrent G) =
      boxIntegral fun p => boxIntegral fun q => f (F p - G q) * squareDet F G p q := by
  let T : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ × ℝ → ℝ := fun i j k l p =>
    conv (squareCurrent G k l) hf (F p) * squareJac F i j p
  have hT : ∀ i j k l, Continuous (T i j k l) := fun i j k l =>
    ((conv _ hf).continuous.comp hF.continuous).mul (continuous_squareJac hF i j)
  have e : ∀ i j k l, squareCurrent F i j (conv (squareCurrent G k l) hf) =
      boxIntegral (T i j k l) := fun i j k l => squareCurrent_apply hF i j _
  have hn : ∀ {u : ℝ × ℝ → ℝ}, boxIntegral (fun p => -u p) = -boxIntegral u := fun {u} => by
    simpa using boxIntegral_const_mul (-1) u
  have sub : ∀ {u v : ℝ × ℝ → ℝ}, Continuous u → Continuous v →
      boxIntegral u - boxIntegral v = boxIntegral fun p => u p - v p := fun hu hv => by
    rw [sub_eq_add_neg, ← hn]
    exact (boxIntegral_add hu hv.neg).symm
  have six : ∀ {a b c d a' b' : ℝ × ℝ → ℝ}, Continuous a → Continuous b → Continuous c →
      Continuous d → Continuous a' → Continuous b' →
      boxIntegral a - boxIntegral b + boxIntegral c + boxIntegral d - boxIntegral a' +
        boxIntegral b' = boxIntegral fun p => a p - b p + c p + d p - a' p + b' p := by
    intro a b c d a' b' ha hb hc hd ha' hb'
    have h2 : Continuous fun p => a p - b p := ha.sub hb
    have h3 : Continuous fun p => a p - b p + c p := h2.add hc
    have h4 : Continuous fun p => a p - b p + c p + d p := h3.add hd
    have h5 : Continuous fun p => a p - b p + c p + d p - a' p := h4.sub ha'
    rw [sub ha hb, ← boxIntegral_add h2 hc, ← boxIntegral_add h3 hd, sub h4 ha',
      ← boxIntegral_add h5 hb']
  have inner : ∀ p, T 0 1 2 3 p - T 0 2 1 3 p + T 0 3 1 2 p + T 1 2 0 3 p - T 1 3 0 2 p +
      T 2 3 0 1 p = boxIntegral fun q => f (F p - G q) * squareDet F G p q := by
    intro p
    let S : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ × ℝ → ℝ := fun i j k l q =>
      squareJac F i j p * (f (F p - G q) * squareJac G k l q)
    have hS : ∀ i j k l, Continuous (S i j k l) := fun i j k l =>
      continuous_const.mul ((f.continuous.comp (continuous_const.sub hG.continuous)).mul
        (continuous_squareJac hG k l))
    have e' : ∀ i j k l, T i j k l p = boxIntegral (S i j k l) := fun i j k l => by
      simp only [T, S, conv_apply, squareCurrent_apply hG, shift_apply, boxIntegral_const_mul]
      ring
    simp only [e']
    rw [six (hS _ _ _ _) (hS _ _ _ _) (hS _ _ _ _) (hS _ _ _ _) (hS _ _ _ _) (hS _ _ _ _)]
    refine congrArg boxIntegral (funext fun q => ?_)
    simp only [S, squareDet]
    ring
  simp only [pairing, e]
  rw [six (hT _ _ _ _) (hT _ _ _ _) (hT _ _ _ _) (hT _ _ _ _) (hT _ _ _ _) (hT _ _ _ _)]
  exact congrArg boxIntegral (funext inner)

open Knot (coords3)

/-- The two tangent vectors of a flat cone. -/
theorem fderiv_flatCone (h : ℝ) (c : Space3) {α : ℝ → Space3} (hα : ContDiff ℝ 1 α) (r θ : ℝ) :
    fderiv ℝ (flatCone h c α) (r, θ) (1, 0) =
        point4 (-(h * deriv lift r)) (deriv spread r • (α θ - c)) ∧
      fderiv ℝ (flatCone h c α) (r, θ) (0, 1) = point4 0 (spread r • deriv α θ) := by
  have hl : HasDerivAt lift (deriv lift r) r :=
    ((contDiff_lift.differentiable (by norm_num)) r).hasDerivAt
  have hs : HasDerivAt spread (deriv spread r) r :=
    ((contDiff_spread.differentiable (by norm_num)) r).hasDerivAt
  have ha : HasDerivAt α (deriv α θ) θ := (hα.differentiable one_ne_zero θ).hasDerivAt
  have hd : DifferentiableAt ℝ (flatCone h c α) (r, θ) :=
    (contDiff_flatCone (n := 1) h c hα).differentiable one_ne_zero _
  have hcomp : ∀ {v : ℝ × ℝ} {γ : ℝ → ℝ × ℝ} {t : ℝ}, HasDerivAt γ v t → γ t = (r, θ) → ∀ i,
      HasDerivAt (fun s => flatCone h c α (γ s) i) (fderiv ℝ (flatCone h c α) (r, θ) v i) t :=
    fun hγ e i => ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp (r, θ)
      hd.hasFDerivAt).comp_hasDerivAt_of_eq _ hγ e.symm
  have h1 := hcomp ((hasDerivAt_id r).prodMk (hasDerivAt_const r θ)) rfl
  have h2 := hcomp ((hasDerivAt_const θ r).prodMk (hasDerivAt_id θ)) rfl
  have hs' : ∀ i, HasDerivAt (fun s => c i + spread s * (α θ i - c i))
      (deriv spread r * (α θ i - c i)) r := fun i => (hs.mul_const _).const_add _
  have ha' : ∀ i, HasDerivAt (fun s => c i + spread r * (α s i - c i))
      (spread r * deriv α θ i) θ := fun i => ((((EuclideanSpace.proj (𝕜 := ℝ)
        i).hasFDerivAt.comp_hasDerivAt θ ha).sub_const (c i)).const_mul _).const_add _
  have hl' : HasDerivAt (fun s => h * (1 - lift s)) (-(h * deriv lift r)) r := by
    simpa using (hl.const_sub 1).const_mul h
  constructor <;> ext i <;> fin_cases i
  · exact (h1 0).unique hl'
  · exact (h1 1).unique (hs' 0)
  · exact (h1 2).unique (hs' 1)
  · exact (h1 3).unique (hs' 2)
  · exact (h2 0).unique (hasDerivAt_const θ (h * (1 - lift r)))
  · exact (h2 1).unique (ha' 0)
  · exact (h2 2).unique (ha' 1)
  · exact (h2 3).unique (ha' 2)

/-- The pairing of the tangents of two flat cones. -/
theorem squareDet_flatCone (h h' : ℝ) (c : Space3) {α β : ℝ → Space3} (hα : ContDiff ℝ 1 α)
    (hβ : ContDiff ℝ 1 β) (r θ r' θ' : ℝ) :
    squareDet (flatCone h c α) (flatCone h' c β) (r, θ) (r', θ') =
      -(h * deriv lift r) * (spread r * deriv spread r' * spread r') *
          det3 (coords3 (deriv α θ)) (coords3 (β θ' - c)) (coords3 (deriv β θ')) +
        -(h' * deriv lift r') * (deriv spread r * spread r * spread r') *
          det3 (coords3 (α θ - c)) (coords3 (deriv α θ)) (coords3 (deriv β θ')) := by
  obtain ⟨u, v⟩ := fderiv_flatCone h c hα r θ
  obtain ⟨u', v'⟩ := fderiv_flatCone h' c hβ r' θ'
  simp only [squareDet, squareJac, u, v, u', v', det3, Knot.coords3_apply]
  simp [point4]
  ring

/-- The difference between a point of a cone and one of the curve, in coordinates. -/
def coneGap (c : Space3) (α β : ℝ → Space3) (r θ θ' : ℝ) : ℝ × ℝ × ℝ :=
  coords3 c + spread r • coords3 (α θ - c) - coords3 (β θ')

/-- The integrand of the spatial flux of the kernel. -/
def fluxIntegrand (δ : ℝ) (c : Space3) (α β : ℝ → Space3) (r θ θ' : ℝ) : ℝ :=
  density δ (dot3 (coneGap c α β r θ θ') (coneGap c α β r θ θ')) * (deriv spread r * spread r) *
    det3 (coords3 (α θ - c)) (coords3 (deriv α θ)) (coords3 (deriv β θ'))

section

variable {δ : ℝ} {c : Space3} {α β : ℝ → Space3}

theorem continuous_det3 {X : Type*} [TopologicalSpace X] {a b d : X → ℝ × ℝ × ℝ}
    (ha : Continuous a) (hb : Continuous b) (hd : Continuous d) :
    Continuous fun q => det3 (a q) (b q) (d q) := by
  unfold det3
  fun_prop

theorem continuous_dot3 {X : Type*} [TopologicalSpace X] {a b : X → ℝ × ℝ × ℝ}
    (ha : Continuous a) (hb : Continuous b) : Continuous fun q => dot3 (a q) (b q) := by
  unfold dot3
  fun_prop

/-- The inner integral of the kernel over the deeper cone. -/
theorem boxIntegral_kernel_flatCone (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4) (hα : ContDiff ℝ 1 α)
    (hβ : ContDiff ℝ 1 β) (r θ : ℝ) :
    boxIntegral (fun q => kernel δ (flatCone (-1 / 2) c α (r, θ) - flatCone (-3 / 4) c β q) *
        squareDet (flatCone (-1 / 2) c α) (flatCone (-3 / 4) c β) (r, θ) q) =
      ∫ θ' in (0 : ℝ)..(2 * Real.pi), fluxIntegrand δ c α β r θ θ' := by
  refine intervalIntegral.integral_congr fun θ' _ => ?_
  set a : ℝ := -1 / 2 * (1 - lift r) with ha
  have hlr : 0 ≤ lift r ∧ lift r ≤ 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  set φ : ℝ → ℝ := fun r' => deriv (step δ) (a - -3 / 4 * (1 - lift r')) * (3 / 4 * deriv lift r')
  -- pointwise, only the rise of the deeper cone counts
  have point : ∀ r', kernel δ (flatCone (-1 / 2) c α (r, θ) - flatCone (-3 / 4) c β (r', θ')) *
      squareDet (flatCone (-1 / 2) c α) (flatCone (-3 / 4) c β) (r, θ) (r', θ') =
      φ r' * fluxIntegrand δ c α β r θ θ' := by
    intro r'
    have hlow : r' < 5 / 8 → deriv (step δ) (a - -3 / 4 * (1 - lift r')) = 0 := fun hr' => by
      refine deriv_step_eq_zero hδ ?_
      rw [lift_of_le hr'.le, ha, abs_of_pos] <;> nlinarith
    rw [squareDet_flatCone _ _ _ hα hβ, kernel_apply hδ, kernelFun]
    have e0 : (flatCone (-1 / 2) c α (r, θ) - flatCone (-3 / 4) c β (r', θ')) 0 =
        a - -3 / 4 * (1 - lift r') := by simp [flatCone, ha]
    rw [e0]
    rcases lt_or_ge r' (5 / 8) with hr' | hr'
    · simp [φ, hlow hr']
    · have hb' : spread r' = 1 := spread_of_ge (le_trans (by norm_num) hr')
      have hd' : deriv spread r' = 0 := deriv_spread_of_gt (lt_of_lt_of_le (by norm_num) hr')
      have e1 : spatialSq (flatCone (-1 / 2) c α (r, θ) - flatCone (-3 / 4) c β (r', θ')) =
          dot3 (coneGap c α β r θ θ') (coneGap c α β r θ θ') := by
        simp [spatialSq, coneGap, dot3, flatCone, point4, hb', Knot.coords3_apply]
        ring
      rw [e1, hd', hb', fluxIntegrand]
      simp only [φ]
      ring
  simp only [point]
  rw [intervalIntegral.integral_mul_const]
  -- the height integrates to one where the first cone spreads
  have hH : ∀ r', HasDerivAt (fun s => -step δ (a - -3 / 4 * (1 - lift s))) (φ r') r' :=
      fun r' => by
    have hl : HasDerivAt (fun s => a - -3 / 4 * (1 - lift s)) (-(3 / 4 * deriv lift r')) r' := by
      exact (((((contDiff_lift.differentiable (by norm_num)) r').hasDerivAt.const_sub
        1).const_mul (-3 / 4 : ℝ)).const_sub a).congr_deriv (by ring)
    exact ((((contDiff_step δ).differentiable (by simp) _).hasDerivAt.comp r' hl).neg).congr_deriv
      (by simp only [φ]; exact neg_eq_iff_eq_neg.2 (mul_neg _ _))
  have hcφ : Continuous φ :=
    (((contDiff_infty_iff_deriv.1 (contDiff_step δ)).2.continuous.comp
      (continuous_const.sub (continuous_const.mul (continuous_const.sub
        contDiff_lift.continuous))))).mul
      (continuous_const.mul (contDiff_infty_iff_deriv.1 contDiff_lift).2.continuous)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r' _ => hH r')
    (hcφ.intervalIntegrable _ _)]
  by_cases hd : deriv spread r = 0
  · simp [fluxIntegrand, hd]
  · have hr : r ≤ 3 / 8 := not_lt.1 fun h => hd (deriv_spread_of_gt h)
    have ha' : a = -1 / 2 := by rw [ha, lift_of_le (hr.trans (by norm_num))]; ring
    rw [lift_of_le (show (0 : ℝ) ≤ 5 / 8 by norm_num),
      lift_of_ge (show (7 / 8 : ℝ) ≤ 1 by norm_num),
      ha', step_of_le hδ (show -1 / 2 - -3 / 4 * (1 - 1) ≤ -(δ / 2) by linarith),
      step_of_ge hδ (show δ / 2 ≤ -1 / 2 - -3 / 4 * (1 - 0) from (div_le_iff₀ zero_lt_two).2
          (hδ'.trans (by norm_num)))]
    ring

/-- The spatial flux of the kernel is the linking integral. -/
theorem integral_fluxIntegrand (hδ : 0 < δ) (hα : ContDiff ℝ 1 α) (hβ : ContDiff ℝ 1 β)
    (hpα : Periodic α (2 * Real.pi)) (hpβ : Periodic β (2 * Real.pi))
    (hne : ∀ s t, δ ≤ dist (α s) (β t)) :
    boxIntegral (fun p => ∫ θ' in (0 : ℝ)..(2 * Real.pi), fluxIntegrand δ c α β p.1 p.2 θ') =
      Knot.linkingIntegral α β := by
  let A : ℝ → ℝ × ℝ × ℝ := fun θ => coords3 (α θ - c)
  let A' : ℝ → ℝ × ℝ × ℝ := fun θ => coords3 (deriv α θ)
  let N : ℝ → ℝ × ℝ × ℝ := fun θ' => -coords3 (deriv β θ')
  let X := coneGap c α β
  let wt := weight δ
  let wt' := deriv (weight δ)
  -- the three fluxes and their derivatives
  let U : ℝ → ℝ → ℝ → ℝ := fun r θ θ' =>
    wt (dot3 (X r θ θ') (X r θ θ')) * spread r * det3 (X r θ θ') (A' θ) (N θ')
  let W : ℝ → ℝ → ℝ → ℝ := fun r θ θ' =>
    wt (dot3 (X r θ θ') (X r θ θ')) * deriv spread r * det3 (X r θ θ') (N θ') (A θ)
  let Q : ℝ → ℝ → ℝ → ℝ := fun r θ θ' =>
    wt (dot3 (X r θ θ') (X r θ θ')) * (deriv spread r * spread r) * det3 (X r θ θ') (A θ) (A' θ)
  let U' : ℝ → ℝ → ℝ → ℝ := fun r θ θ' =>
    wt' (dot3 (X r θ θ') (X r θ θ')) * (2 * dot3 (X r θ θ') (deriv spread r • A θ)) * spread r *
        det3 (X r θ θ') (A' θ) (N θ') +
      wt (dot3 (X r θ θ') (X r θ θ')) * deriv spread r * det3 (X r θ θ') (A' θ) (N θ') +
      wt (dot3 (X r θ θ') (X r θ θ')) * spread r * det3 (deriv spread r • A θ) (A' θ) (N θ')
  let W' : ℝ → ℝ → ℝ → ℝ := fun r θ θ' =>
    wt' (dot3 (X r θ θ') (X r θ θ')) * (2 * dot3 (X r θ θ') (spread r • A' θ)) * deriv spread r *
        det3 (X r θ θ') (N θ') (A θ) +
      wt (dot3 (X r θ θ') (X r θ θ')) * deriv spread r *
        (det3 (spread r • A' θ) (N θ') (A θ) + det3 (X r θ θ') (N θ') (A' θ))
  let Q' : ℝ → ℝ → ℝ → ℝ := fun r θ θ' =>
    wt' (dot3 (X r θ θ') (X r θ θ')) * (2 * dot3 (X r θ θ') (N θ')) * (deriv spread r * spread r) *
        det3 (X r θ θ') (A θ) (A' θ) +
      wt (dot3 (X r θ θ') (X r θ θ')) * (deriv spread r * spread r) * det3 (N θ') (A θ) (A' θ)
  have key : ∀ r θ θ', fluxIntegrand δ c α β r θ θ' = -(U' r θ θ' + W' r θ θ' + Q' r θ θ') := by
    intro r θ θ'
    simp only [fluxIntegrand, density, U', W', Q', X, A, A', N, wt, wt']
    generalize coneGap c α β r θ θ' = x
    generalize weight δ (dot3 x x) = k
    generalize deriv (weight δ) (dot3 x x) = k'
    generalize coords3 (α θ - c) = u
    generalize coords3 (deriv α θ) = v
    generalize coords3 (deriv β θ') = w
    simp only [det3, dot3, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.fst_neg, Prod.snd_neg]
    ring
  have hwt : ∀ u, HasDerivAt wt (wt' u) u := fun u =>
    ((contDiff_weight hδ).differentiable (by simp) u).hasDerivAt
  have hb : ∀ r, HasDerivAt spread (deriv spread r) r := fun r =>
    ((contDiff_spread.differentiable (by simp)) r).hasDerivAt
  have hA : ∀ θ, HasDerivAt A (A' θ) θ := fun θ =>
    coords3.hasFDerivAt.comp_hasDerivAt θ ((hα.differentiable one_ne_zero θ).hasDerivAt.sub_const c)
  have hX1 : ∀ r θ θ', HasDerivAt (fun s => X s θ θ') (deriv spread r • A θ) r := fun r θ θ' =>
    (((hb r).smul_const (A θ)).const_add (coords3 c)).sub_const (coords3 (β θ'))
  have hX2 : ∀ r θ θ', HasDerivAt (fun s => X r s θ') (spread r • A' θ) θ := fun r θ θ' =>
    (((hA θ).const_smul (spread r)).const_add (coords3 c)).sub_const (coords3 (β θ'))
  have hX3 : ∀ r θ θ', HasDerivAt (fun s => X r θ s) (N θ') θ' := fun r θ θ' =>
    (coords3.hasFDerivAt.comp_hasDerivAt θ'
      (hβ.differentiable one_ne_zero θ').hasDerivAt).const_sub _
  have hw : ∀ {γ : ℝ → ℝ × ℝ × ℝ} {γ' : ℝ × ℝ × ℝ} {t : ℝ}, HasDerivAt γ γ' t →
      HasDerivAt (fun s => wt (dot3 (γ s) (γ s)))
        (wt' (dot3 (γ t) (γ t)) * (2 * dot3 (γ t) γ')) t :=
    fun hγ => (hwt _).comp _ (hasDerivAt_dot3_self hγ)
  have zero3 : ∀ a b : ℝ × ℝ × ℝ, det3 0 a b = 0 ∧ det3 a 0 b = 0 ∧ det3 a b 0 = 0 := fun a b => by
    simp [det3]
  have dU : ∀ r θ θ', HasDerivAt (fun s => U s θ θ') (U' r θ θ') r := fun r θ θ' =>
    (((hw (hX1 r θ θ')).fun_mul (hb r)).fun_mul (hasDerivAt_det3 (hX1 r θ θ')
      (hasDerivAt_const r _) (hasDerivAt_const r _))).congr_deriv (by
        simp only [U', zero3, add_zero]; ring)
  have dW : ∀ r θ θ', HasDerivAt (fun s => W r s θ') (W' r θ θ') θ := fun r θ θ' =>
    (((hw (hX2 r θ θ')).mul_const _).fun_mul (hasDerivAt_det3 (hX2 r θ θ')
      (hasDerivAt_const θ _) (hA θ))).congr_deriv (by simp only [W', zero3, add_zero])
  have dQ : ∀ r θ θ', HasDerivAt (fun s => Q r θ s) (Q' r θ θ') θ' := fun r θ θ' =>
    (((hw (hX3 r θ θ')).mul_const _).fun_mul (hasDerivAt_det3 (hX3 r θ θ')
      (hasDerivAt_const θ' _) (hasDerivAt_const θ' _))).congr_deriv (by
        simp only [Q', zero3, add_zero])
  -- continuity
  have cb : Continuous fun q : ℝ × ℝ × ℝ => spread q.1 :=
    contDiff_spread.continuous.comp continuous_fst
  have cb' : Continuous fun q : ℝ × ℝ × ℝ => deriv spread q.1 :=
    (contDiff_infty_iff_deriv.1 contDiff_spread).2.continuous.comp continuous_fst
  have c1 : Continuous fun q : ℝ × ℝ × ℝ => q.2.1 := continuous_fst.comp continuous_snd
  have c2 : Continuous fun q : ℝ × ℝ × ℝ => q.2.2 := continuous_snd.comp continuous_snd
  have cA : Continuous fun q : ℝ × ℝ × ℝ => A q.2.1 :=
    coords3.continuous.comp ((hα.continuous.comp c1).sub continuous_const)
  have cA' : Continuous fun q : ℝ × ℝ × ℝ => A' q.2.1 :=
    coords3.continuous.comp (hα.continuous_deriv_one.comp c1)
  have cN : Continuous fun q : ℝ × ℝ × ℝ => N q.2.2 :=
    (coords3.continuous.comp (hβ.continuous_deriv_one.comp c2)).neg
  have cX : Continuous fun q : ℝ × ℝ × ℝ => X q.1 q.2.1 q.2.2 :=
    (continuous_const.add (cb.smul cA)).sub (coords3.continuous.comp (hβ.continuous.comp c2))
  have cw : Continuous fun q : ℝ × ℝ × ℝ => wt (dot3 (X q.1 q.2.1 q.2.2) (X q.1 q.2.1 q.2.2)) :=
    (contDiff_weight hδ).continuous.comp (continuous_dot3 cX cX)
  have cw' : Continuous fun q : ℝ × ℝ × ℝ => wt' (dot3 (X q.1 q.2.1 q.2.2) (X q.1 q.2.1 q.2.2)) :=
    (contDiff_infty_iff_deriv.1 (contDiff_weight hδ)).2.continuous.comp (continuous_dot3 cX cX)
  have cU : Continuous fun q : ℝ × ℝ × ℝ => U' q.1 q.2.1 q.2.2 :=
    ((((cw'.mul (continuous_const.mul (continuous_dot3 cX (cb'.smul cA)))).mul cb).mul
      (continuous_det3 cX cA' cN)).add ((cw.mul cb').mul (continuous_det3 cX cA' cN))).add
      ((cw.mul cb).mul (continuous_det3 (cb'.smul cA) cA' cN))
  have cW : Continuous fun q : ℝ × ℝ × ℝ => W' q.1 q.2.1 q.2.2 :=
    (((cw'.mul (continuous_const.mul (continuous_dot3 cX (cb.smul cA')))).mul cb').mul
      (continuous_det3 cX cN cA)).add ((cw.mul cb').mul
      ((continuous_det3 (cb.smul cA') cN cA).add (continuous_det3 cX cN cA')))
  have cQ : Continuous fun q : ℝ × ℝ × ℝ => Q' q.1 q.2.1 q.2.2 :=
    (((cw'.mul (continuous_const.mul (continuous_dot3 cX cN))).mul (cb'.mul cb)).mul
      (continuous_det3 cX cA cA')).add ((cw.mul (cb'.mul cb)).mul (continuous_det3 cN cA cA'))
  have par : ∀ {Y : Type} [TopologicalSpace Y] {k : Y → ℝ → ℝ}, Continuous (uncurry k) →
      ∀ a b : ℝ, Continuous fun y => ∫ t in a..b, k y t := fun hk a b =>
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hk a b
  clear_value U' W' Q'
  -- the periodic directions contribute nothing
  have hperX : ∀ r θ θ', X r (θ + (2 * Real.pi)) θ' = X r θ θ' ∧
      X r θ (θ' + (2 * Real.pi)) = X r θ θ' := fun r θ θ' => by
    simp [X, coneGap, hpα θ, hpβ θ']
  have hA'p : A' (2 * Real.pi) = A' 0 := by
    have e : deriv α (2 * Real.pi) = deriv α 0 := by
      simpa [funext hpα] using (deriv_comp_add_const (f := α) (2 * Real.pi) 0).symm
    simp [A', e]
  have eQ : ∀ r θ, ∫ θ' in (0 : ℝ)..(2 * Real.pi), Q' r θ θ' = 0 := fun r θ => by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => dQ r θ t)
      ((cQ.comp
        (continuous_const.prodMk (continuous_const.prodMk continuous_id))).intervalIntegrable _ _)]
    have := (hperX r θ 0).2
    rw [zero_add] at this
    simp [Q, this]
  have eW : ∀ r θ', ∫ θ in (0 : ℝ)..(2 * Real.pi), W' r θ θ' = 0 := fun r θ' => by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => dW r t θ')
      ((cW.comp
        (continuous_const.prodMk (continuous_id.prodMk continuous_const))).intervalIntegrable _ _)]
    have := (hperX r 0 θ').1
    rw [zero_add] at this
    have e : A (2 * Real.pi) = A 0 := by simp [A, show α (2 * Real.pi) = α 0 by simpa using hpα 0]
    simp [W, this, e]
  have eU : ∀ θ θ', ∫ r in (0 : ℝ)..1, U' r θ θ' =
      -gaussIntegrand (A' θ) (coords3 (deriv β θ')) (coords3 (α θ) - coords3 (β θ')) := by
    intro θ θ'
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => dU t θ θ')
      ((cU.comp
        (continuous_id.prodMk (continuous_const.prodMk continuous_const))).intervalIntegrable _ _)]
    have h0 : spread 0 = 0 := spread_of_le (by norm_num)
    have h1 : spread 1 = 1 := spread_of_ge (by norm_num)
    have ex : X 1 θ θ' = coords3 (α θ) - coords3 (β θ') := by
      simp [X, coneGap, h1]
    have hd : δ ^ 2 / 2 ≤ dot3 (X 1 θ θ') (X 1 θ θ') := by
      have e : dot3 (X 1 θ θ') (X 1 θ θ') = dist (α θ) (β θ') ^ 2 := by
        rw [ex, dist_eq_norm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        simp [dot3, Knot.coords3_apply]
        ring
      rw [e]
      nlinarith [hne θ θ']
    have hpos : 0 < dot3 (X 1 θ θ') (X 1 θ θ') := lt_of_lt_of_le (by positivity) hd
    simp only [U, h0, h1, mul_zero, zero_mul, sub_zero, mul_one]
    rw [show wt (dot3 (X 1 θ θ') (X 1 θ θ')) = _ from weight_of_ge hδ hd, ← ex, gaussIntegrand]
    rw [show Real.sqrt (dot3 (X 1 θ θ') (X 1 θ θ')) ^ 3 = dot3 (X 1 θ θ') (X 1 θ θ') *
      Real.sqrt (dot3 (X 1 θ θ') (X 1 θ θ')) by rw [pow_succ, Real.sq_sqrt hpos.le]]
    simp only [N, det3, Prod.fst_neg, Prod.snd_neg]
    ring
  -- assemble
  have cross : ∀ θ,
      ∫ r in (0 : ℝ)..1, ∫ θ' in (0 : ℝ)..(2 * Real.pi), fluxIntegrand δ c α β r θ θ' =
      (∫ θ' in (0 : ℝ)..(2 * Real.pi), gaussIntegrand (A' θ) (coords3 (deriv β θ'))
          (coords3 (α θ) - coords3 (β θ'))) -
        ∫ r in (0 : ℝ)..1, ∫ θ' in (0 : ℝ)..(2 * Real.pi), W' r θ θ' := by
    intro θ
    have i1 : ∀ {k : ℝ → ℝ → ℝ → ℝ}, Continuous (fun q : ℝ × ℝ × ℝ => k q.1 q.2.1 q.2.2) →
        Continuous (uncurry fun r θ' => k r θ θ') := fun hk =>
      hk.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))
    have e : ∀ r, ∫ θ' in (0 : ℝ)..(2 * Real.pi), fluxIntegrand δ c α β r θ θ' =
        -(∫ θ' in (0 : ℝ)..(2 * Real.pi), U' r θ θ') - ∫ θ' in (0 : ℝ)..(2 * Real.pi), W' r θ θ' :=
        fun r => by
      have cont : ∀ {k : ℝ → ℝ → ℝ → ℝ}, Continuous (fun q : ℝ × ℝ × ℝ => k q.1 q.2.1 q.2.2) →
          IntervalIntegrable (fun θ' => k r θ θ') volume 0 (2 * Real.pi) := fun hk =>
        (hk.comp (continuous_const.prodMk
          (continuous_const.prodMk continuous_id))).intervalIntegrable _ _
      simp only [key, intervalIntegral.integral_neg]
      rw [intervalIntegral.integral_add ((cont cU).add (cont cW)) (cont cQ),
        intervalIntegral.integral_add (cont cU) (cont cW), eQ]
      ring
    simp only [e]
    have hU : Continuous fun r => -∫ θ' in (0 : ℝ)..(2 * Real.pi), U' r θ θ' :=
      (par (i1 cU) _ _).neg
    have hW : Continuous fun r => ∫ θ' in (0 : ℝ)..(2 * Real.pi), W' r θ θ' := par (i1 cW) _ _
    rw [intervalIntegral.integral_sub (hU.intervalIntegrable _ _)
      (hW.intervalIntegrable _ _), intervalIntegral.integral_neg,
      intervalIntegral_swap_of_continuous (i1 cU)]
    simp only [eU, intervalIntegral.integral_neg, neg_neg]
  have slice : ∀ {k : ℝ → ℝ → ℝ → ℝ}, Continuous (fun q : ℝ × ℝ × ℝ => k q.1 q.2.1 q.2.2) →
      Continuous (fun y : ℝ × ℝ => ∫ r in (0 : ℝ)..1, k r y.1 y.2) ∧
        Continuous fun y : ℝ × ℝ => ∫ θ' in (0 : ℝ)..(2 * Real.pi), k y.2 y.1 θ' := fun {k} hk => by
    refine ⟨par (k := fun (y : ℝ × ℝ) r => k r y.1 y.2) ?_ 0 1,
      par (k := fun (y : ℝ × ℝ) θ' => k y.2 y.1 θ') ?_ 0 (2 * Real.pi)⟩
    · exact hk.comp (continuous_snd.prodMk ((continuous_fst.comp continuous_fst).prodMk
        (continuous_snd.comp continuous_fst)))
    · exact hk.comp ((continuous_snd.comp continuous_fst).prodMk
        ((continuous_fst.comp continuous_fst).prodMk continuous_snd))
  have cG : Continuous fun θ => ∫ θ' in (0 : ℝ)..(2 * Real.pi), gaussIntegrand (A' θ)
      (coords3 (deriv β θ'))
      (coords3 (α θ) - coords3 (β θ')) := by
    have h2 : Continuous fun y : ℝ × ℝ => ∫ r in (0 : ℝ)..1, U' r y.1 y.2 := (slice cU).1
    have h3 : Continuous (uncurry fun θ θ' => gaussIntegrand (A' θ) (coords3 (deriv β θ'))
        (coords3 (α θ) - coords3 (β θ'))) :=
      (h2.neg).congr fun y => by simp [uncurry, eU]
    exact par h3 0 (2 * Real.pi)
  have cWθ : Continuous (uncurry fun θ r => ∫ θ' in (0 : ℝ)..(2 * Real.pi), W' r θ θ') :=
    (slice cW).2
  have eWtot : ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ r in (0 : ℝ)..1,
      ∫ θ' in (0 : ℝ)..(2 * Real.pi), W' r θ θ' = 0 := by
    rw [intervalIntegral_swap_of_continuous cWθ]
    refine (intervalIntegral.integral_congr fun r _ => ?_).trans intervalIntegral.integral_zero
    rw [intervalIntegral_swap_of_continuous (f := fun θ θ' => W' r θ θ')
      (cW.comp (continuous_const.prodMk (continuous_fst.prodMk continuous_snd)))]
    simp [eW]
  rw [boxIntegral]
  simp only [cross]
  rw [intervalIntegral.integral_sub (cG.intervalIntegrable _ _)
      ((par cWθ _ _).intervalIntegrable _ _),
    eWtot, sub_zero]
  simp only [Knot.linkingIntegral, GaussLinking.gaussLinking]
  refine intervalIntegral.integral_congr fun θ _ => intervalIntegral.integral_congr fun θ' _ => ?_
  have ed : ∀ {γ : ℝ → Space3}, ContDiff ℝ 1 γ → ∀ t, deriv (fun s => coords3 (γ s)) t =
      coords3 (deriv γ t) := fun hγ t =>
    (coords3.hasFDerivAt.comp_hasDerivAt t (hγ.differentiable one_ne_zero t).hasDerivAt).deriv
  simp only [ed hα, ed hβ, A']

end

/-- **The index of two flat cones is the linking number of their curves.** -/
theorem exists_index_flatCone_eq (c : Space3) {α β : ℝ → Space3} (hα : ContDiff ℝ 1 α)
    (hβ : ContDiff ℝ 1 β) (hpα : Periodic α (2 * Real.pi)) (hpβ : Periodic β (2 * Real.pi))
    (hne : ∀ s t, α s ≠ β t) :
    ∃ δ₀ > 0, ∀ δ, 0 < δ → δ < δ₀ →
      index δ (squareCurrent (flatCone (-1 / 2) c α)) (squareCurrent (flatCone (-3 / 4) c β)) =
        Knot.linkingIntegral α β / (4 * Real.pi) := by
  obtain ⟨⟨x, y⟩, ⟨⟨s, rfl⟩, ⟨t, rfl⟩⟩, hmin⟩ :=
    ((hpα.compact_of_continuous Real.two_pi_pos.ne' hα.continuous).prod
      (hpβ.compact_of_continuous Real.two_pi_pos.ne' hβ.continuous)).exists_isMinOn
      ((range_nonempty α).prod (range_nonempty β))
      (f := fun z : Space3 × Space3 => dist z.1 z.2) continuous_dist.continuousOn
  refine ⟨min (1 / 4) (dist (α s) (β t)), lt_min (by norm_num) (dist_pos.2 (hne s t)),
    fun δ hδ hδ' => ?_⟩
  rw [lt_min_iff] at hδ'
  rw [index, pairing_squareCurrent_squareCurrent (contDiff_flatCone (n := 1) _ c hα)
      (contDiff_flatCone (n := 1) _ c hβ),
    ← integral_fluxIntegrand (c := c) hδ hα hβ hpα hpβ fun s' t' =>
      hδ'.2.le.trans (isMinOn_iff.1 hmin (α s', β t') ⟨mem_range_self _, mem_range_self _⟩)]
  exact congrArg (fun I => boxIntegral I / (4 * Real.pi))
    (funext fun p => boxIntegral_kernel_flatCone hδ hδ'.1.le hα hβ p.1 p.2)

end Lasagna.GlTwo

end
