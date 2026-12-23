/-
Heights of the pictures of the skein relations in a coordinate square of the plane.
-/
import Canon.Lemmas.Diagram.OfLink
import Canon.Lemmas.Homfly.DiagramSkein.OuterHeight
import Canon.Lemmas.Homfly.Writhe.CrossingPictures

/-!
# Heights of the pictures of the skein relations

The pictures of the skein relations lie in the middle plane of the standard cube, but for a hill on
which the strand along the first axis and the strand along the second pass each other. So in a
coordinate square of the plane the height of a strand of the picture is a function of its point and
its direction.

## Main definitions

* `Homfly.squareHill`, `Homfly.hillIn g`: the hill in the middle of the standard square and of the
  coordinate square `g`.
* `Homfly.strandsAlong g σ`: the strands in a coordinate square that are nearer to one of its axes.
* `Homfly.IsHillPicture P c`: the picture `P` has the heights of `c` times the hill.

## Main results

* `Homfly.IsSquareIn.bumpHeight_hillIn`: the heights of the strands in a coordinate square.
* `Homfly.exists_isHillPicture`: the pictures of the skein relations have such heights.
-/

open Diagram Set Filter Topology
open scoped ContDiff Manifold

noncomputable section

namespace Homfly

/-- The plane. -/
private abbrev R2 : Type := EuclideanSpace ℝ (Fin 2)

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

/-! ### The hill in a coordinate square -/

/-- The hill in the middle of the standard square. -/
def squareHill (x : R2) : ℝ :=
  Skein.hill (x 0) * Skein.hill (x 1)

/-- The hill is smooth. -/
theorem contDiff_squareHill : ContDiff ℝ ∞ squareHill :=
  (Skein.contDiff_hill.comp (contDiff_piLp_apply 2)).mul
    (Skein.contDiff_hill.comp (contDiff_piLp_apply 2))

/-- The hill vanishes where a coordinate is at least `1`. -/
theorem squareHill_eq_zero {x : R2} {k : Fin 2} (h : 1 ≤ |x k|) : squareHill x = 0 := by
  fin_cases k
  · exact mul_eq_zero_of_left (Skein.hill_of_one_le h) _
  · exact mul_eq_zero_of_right _ (Skein.hill_of_one_le h)

/-- The derivative of the hill in the middle of the standard square. -/
theorem fderiv_squareHill (x w : R2) : fderiv ℝ squareHill x w =
    deriv Skein.hill (x 0) * w 0 * Skein.hill (x 1) +
      Skein.hill (x 0) * (deriv Skein.hill (x 1) * w 1) := by
  have hd : ∀ k : Fin 2, HasFDerivAt (Skein.hill ∘ fun y : R2 => y k)
      (deriv Skein.hill (x k) • (EuclideanSpace.proj k : R2 →L[ℝ] ℝ)) x := fun k =>
    HasDerivAt.comp_hasFDerivAt (h₂ := Skein.hill) x
      ((Skein.contDiff_hill.differentiable (by simp)) (x k)).hasDerivAt
      (EuclideanSpace.proj k : R2 →L[ℝ] ℝ).hasFDerivAt
  have h : HasFDerivAt squareHill _ x := (hd 0).mul (hd 1)
  rw [h.fderiv]
  simp
  ring

/-- The derivative of the hill vanishes where a coordinate is greater than `1`. -/
theorem fderiv_squareHill_eq_zero {x : R2} {k : Fin 2} (h : 1 < |x k|) (w : R2) :
    fderiv ℝ squareHill x w = 0 := by
  have h1 : squareHill =ᶠ[𝓝 x] 0 := by
    have : ∀ᶠ y in 𝓝 x, 1 < |y k| :=
      (contDiff_piLp_apply (𝕜 := ℝ) (n := 0) 2).continuous.abs.continuousAt.eventually_const_lt h
    filter_upwards [this] with y hy
    exact squareHill_eq_zero hy.le
  rw [h1.fderiv_eq]
  simp

/-- The hill is at most `1`. -/
theorem abs_squareHill_le (x : R2) : |squareHill x| ≤ 1 := by
  rw [squareHill, abs_of_nonneg (mul_nonneg (Skein.hill_nonneg _) (Skein.hill_nonneg _))]
  exact mul_le_one₀ (Skein.hill_le_one _) (Skein.hill_nonneg _) (Skein.hill_le_one _)

/-- The closed squares of the plane are compact. -/
theorem isCompact_square (r : ℝ) : IsCompact {x : R2 | ∀ k, |x k| ≤ r} := by
  have h : {x : R2 | ∀ k, |x k| ≤ r} =
      (EuclideanSpace.equiv (Fin 2) ℝ) ⁻¹' (Set.pi univ fun _ => Icc (-r) r) := by
    ext p
    exact ⟨fun h k _ => abs_le.1 (h k), fun h k => abs_le.2 (h k (mem_univ k))⟩
  rw [h]
  exact (EuclideanSpace.equiv (Fin 2) ℝ).toHomeomorph.isCompact_preimage.mpr
    (isCompact_univ_pi fun _ => isCompact_Icc)

/-- The open squares of the plane are open. -/
theorem isOpen_square (r : ℝ) : IsOpen {x : R2 | ∀ k, |x k| < r} := by
  rw [ofPred_forall]
  exact isOpen_iInter_of_finite fun k =>
    isOpen_lt ((contDiff_piLp_apply (𝕜 := ℝ) (n := 0) 2).continuous.abs) continuous_const

/-- The hill in the coordinate square `g`. -/
def hillIn (g : R2 → R2) : R2 → ℝ :=
  Function.extend (fun x : standardSquare => g x) (fun x => squareHill x) 0

variable {U : Set R2} {g : R2 → R2}

/-- The hill in a coordinate square, in its coordinates. -/
theorem IsSquareIn.hillIn_apply (hg : IsSquareIn U g) {x : R2} (hx : x ∈ standardSquare) :
    hillIn g (g x) = squareHill x :=
  (show Function.Injective fun x : standardSquare => g x from
    hg.2.2.1.injective).extend_apply _ _ (⟨x, hx⟩ : standardSquare)

/-- The hill vanishes outside the middle of the coordinate square. -/
theorem IsSquareIn.hillIn_eq_zero (hg : IsSquareIn U g) {p : R2}
    (hp : p ∉ g '' {x | ∀ k, |x k| ≤ 1}) : hillIn g p = 0 := by
  by_cases h : ∃ x : standardSquare, g x = p
  · obtain ⟨x, rfl⟩ := h
    have h1 : ¬ ∀ k, |x.1 k| ≤ 1 := fun h1 => hp ⟨x, h1, rfl⟩
    push Not at h1
    obtain ⟨k, hk⟩ := h1
    rw [hg.hillIn_apply x.2, squareHill_eq_zero hk.le]
  · exact Function.extend_apply' _ _ _ h

/-- The hill vanishes near each point outside the middle of the coordinate square. -/
theorem IsSquareIn.eventually_hillIn_eq_zero (hg : IsSquareIn U g) {p : R2}
    (hp : p ∉ g '' {x | ∀ k, |x k| ≤ 1}) : hillIn g =ᶠ[𝓝 p] 0 := by
  filter_upwards [((isCompact_square 1).image hg.1.continuous).isClosed.isOpen_compl.mem_nhds hp]
    with q hq
  exact hg.hillIn_eq_zero hq

/-- The differential of a coordinate square. -/
theorem IsSquareIn.hasFDerivAt (hg : IsSquareIn U g) (x : R2) : HasFDerivAt g
    (((fderiv ℝ g x).toContinuousLinearEquivOfDetNeZero (hg.2.1 x).ne' : R2 ≃L[ℝ] R2) :
      R2 →L[ℝ] R2) x := by
  rw [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]
  exact (hg.1.differentiable (by simp) x).hasFDerivAt

/-- The differential of a coordinate square is injective. -/
theorem IsSquareIn.fderiv_injective (hg : IsSquareIn U g) (x : R2) :
    Function.Injective (fderiv ℝ g x) := by
  rw [(hg.hasFDerivAt x).fderiv]
  exact ContinuousLinearEquiv.injective _

/-- A coordinate square is an open map. -/
theorem IsSquareIn.isOpenMap (hg : IsSquareIn U g) : IsOpenMap g :=
  isOpenMap_of_hasStrictFDerivAt_equiv fun x =>
    hg.1.contDiffAt.hasStrictFDerivAt' (hg.hasFDerivAt x) (by simp)

/-- The hill in a coordinate square is smooth. -/
theorem IsSquareIn.contDiff_hillIn (hg : IsSquareIn U g) : ContDiff ℝ ∞ (hillIn g) := by
  refine contDiff_iff_contDiffAt.2 fun p => ?_
  by_cases hp : p ∈ g '' {x | ∀ k, |x k| ≤ 1}
  · obtain ⟨x, hx, rfl⟩ := hp
    have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
    have hs := hg.1.contDiffAt.hasStrictFDerivAt' (hg.hasFDerivAt x) hn
    have h1 := hg.1.contDiffAt.to_localInverse (hg.hasFDerivAt x) hn
    refine (contDiff_squareHill.contDiffAt.comp (g x) h1).congr_of_eventuallyEq ?_
    have h2 : ∀ᶠ y in 𝓝 x, y ∈ {x : R2 | ∀ k, |x k| < 3} :=
      (isOpen_square 3).mem_nhds fun k => (hx k).trans_lt (by norm_num)
    filter_upwards [hs.eventually_right_inverse, hs.localInverse_tendsto.eventually h2] with q h3 h4
    have h5 := hg.hillIn_apply (x := hs.localInverse g _ x q) fun k => (h4 k).le
    rw [h3] at h5
    exact h5
  · exact contDiffAt_const.congr_of_eventuallyEq (hg.eventually_hillIn_eq_zero hp)

/-- The derivative of the hill in a coordinate square, in its coordinates. -/
theorem IsSquareIn.fderiv_hillIn (hg : IsSquareIn U g) {x : R2} (hx : x ∈ standardSquare)
    (w : R2) :
    fderiv ℝ (hillIn g) (g x) (fderiv ℝ g x w) = fderiv ℝ squareHill x w := by
  by_cases h : ∀ k, |x k| < 3
  · have h1 : hillIn g ∘ g =ᶠ[𝓝 x] squareHill := by
      filter_upwards [(isOpen_square 3).mem_nhds h] with y hy
      exact hg.hillIn_apply fun k => (hy k).le
    rw [← h1.fderiv_eq, fderiv_comp x (hg.contDiff_hillIn.differentiable (by simp) _)
      (hg.1.differentiable (by simp) x)]
    rfl
  · push Not at h
    obtain ⟨k, hk⟩ := h
    have h1 : g x ∉ g '' {x | ∀ k, |x k| ≤ 1} := by
      rintro ⟨y, hy, hyx⟩
      have := hg.2.2.1 (fun k => (hy k).trans (by norm_num)) hx hyx
      have := hy k
      subst y
      linarith
    rw [(hg.eventually_hillIn_eq_zero h1).fderiv_eq,
      fderiv_squareHill_eq_zero (k := k) (by linarith)]
    simp

/-- The support of the hill lies in the middle of the coordinate square. -/
theorem IsSquareIn.tsupport_hillIn_subset (hg : IsSquareIn U g) :
    tsupport (hillIn g) ⊆ g '' {x | ∀ k, |x k| ≤ 1} :=
  closure_minimal (fun p hp => by
    by_contra h
    exact hp (hg.hillIn_eq_zero h)) ((isCompact_square 1).image hg.1.continuous).isClosed

/-! ### The two directions in a coordinate square -/

/-- A positive number if the strand `v` at the point `g x` is nearer to the first axis of the
coordinate square `g`, and a negative one if it is nearer to the second; here `q = (x, v)`. -/
def leaning (g : R2 → R2) (q : R2 × R2) : ℝ :=
  |planeDet q.2 (fderiv ℝ g q.1 (EuclideanSpace.single 1 1))| -
    |planeDet (fderiv ℝ g q.1 (EuclideanSpace.single 0 1)) q.2|

/-- The leaning is continuous. -/
theorem IsSquareIn.continuous_leaning (hg : IsSquareIn U g) : Continuous (leaning g) := by
  have h : ∀ e : R2, Continuous fun q : R2 × R2 => fderiv ℝ g q.1 e := fun e =>
    ((hg.1.continuous_fderiv (by simp)).comp continuous_fst).clm_apply continuous_const
  exact ((Reidemeister.continuous_planeDet.comp (continuous_snd.prodMk (h _))).abs).sub
    (Reidemeister.continuous_planeDet.comp ((h _).prodMk continuous_snd)).abs

/-- The leaning in the coordinates of the square. -/
theorem IsSquareIn.exists_leaning_eq (hg : IsSquareIn U g) (x : R2) : ∃ d > (0 : ℝ), ∀ w : R2,
    leaning g (x, fderiv ℝ g x w) = d * (|w 0| - |w 1|) := by
  set a := fderiv ℝ g x (EuclideanSpace.single 0 1) with ha
  set b := fderiv ℝ g x (EuclideanSpace.single 1 1) with hb
  have hw : ∀ w : R2, fderiv ℝ g x w = w 0 • a + w 1 • b := fun w => by
    rw [ha, hb, ← map_smul, ← map_smul, ← map_add]
    congr 1
    ext k
    fin_cases k <;> simp
  refine ⟨|planeDet a b|, abs_pos.2 (planeDet_ne_zero_of_linearIndependent ?_), fun w => ?_⟩
  · rw [LinearIndependent.pair_iff]
    intro s t hst
    have h2 : (!₂[s, t] : R2) = 0 :=
      hg.fderiv_injective x ((hw !₂[s, t]).trans (hst.trans (map_zero _).symm))
    exact ⟨by simpa using congrArg (fun v : R2 => v 0) h2,
      by simpa using congrArg (fun v : R2 => v 1) h2⟩
  · simp only [leaning, ← ha, ← hb, hw]
    have h1 : planeDet (w 0 • a + w 1 • b) b = w 0 * planeDet a b := by
      simp only [planeDet, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    have h2 : planeDet a (w 0 • a + w 1 • b) = w 1 * planeDet a b := by
      simp only [planeDet, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [h1, h2, abs_mul, abs_mul]
    ring

/-- The strands in the coordinate square `g` that are nearer to its first axis, for `σ = 1`, and
those that are nearer to its second axis, for `σ = -1`. -/
def strandsAlong (g : R2 → R2) (σ : ℝ) : Set (R2 × R2) :=
  Prod.map g id '' {q | (∀ k, |q.1 k| < 3) ∧ 0 < σ * leaning g q}

/-- The strands nearer to an axis form an open set. -/
theorem IsSquareIn.isOpen_strandsAlong (hg : IsSquareIn U g) (σ : ℝ) : IsOpen (strandsAlong g σ) :=
  hg.isOpenMap.prodMap IsOpenMap.id _ (((isOpen_square 3).preimage continuous_fst).inter
    (isOpen_lt continuous_const (continuous_const.mul hg.continuous_leaning)))

/-- The strands nearer to an axis, in the coordinates of the square. -/
theorem IsSquareIn.mem_strandsAlong (hg : IsSquareIn U g) {σ : ℝ} {x w : R2}
    (hx : ∀ k, |x k| < 3) :
    (g x, fderiv ℝ g x w) ∈ strandsAlong g σ ↔ 0 < σ * (|w 0| - |w 1|) := by
  obtain ⟨d, hd, h⟩ := hg.exists_leaning_eq x
  have h1 : 0 < σ * leaning g (x, fderiv ℝ g x w) ↔ 0 < σ * (|w 0| - |w 1|) := by
    rw [h, show σ * (d * (|w 0| - |w 1|)) = d * (σ * (|w 0| - |w 1|)) by ring]
    exact mul_pos_iff_of_pos_left hd
  rw [← h1]
  constructor
  · rintro ⟨⟨y, v⟩, ⟨hy, h2⟩, h3⟩
    obtain ⟨h4, rfl⟩ := Prod.mk.inj h3
    obtain rfl : y = x := hg.2.2.1 (fun k => (hy k).le) (fun k => (hx k).le) h4
    exact h2
  · exact fun h2 => ⟨(x, fderiv ℝ g x w), ⟨hx, h2⟩, rfl⟩

/-- No strand is nearer to both axes. -/
theorem IsSquareIn.disjoint_strandsAlong (hg : IsSquareIn U g) :
    Disjoint (strandsAlong g 1) (strandsAlong g (-1)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨⟨x, v⟩, ⟨hx, h⟩, rfl⟩ ⟨⟨y, v'⟩, ⟨hy, h'⟩, h3⟩
  obtain ⟨h4, h5⟩ := Prod.mk.inj h3
  obtain rfl := hg.2.2.1 (fun k => (hy k).le) (fun k => (hx k).le) h4
  obtain rfl : v' = v := h5
  linarith

/-! ### The pictures -/

/-- The sign of the axis to which a vector is nearer: `1` for the first and `-1` for the second. -/
def axisSign (v : R2) : ℝ :=
  if |v 1| < |v 0| then 1 else -1

/-- The sign depends on the ray of the vector only. -/
theorem axisSign_smul {a : ℝ} (ha : 0 < a) (v : R2) : axisSign (a • v) = axisSign v := by
  simp [axisSign, abs_mul, abs_of_pos ha, mul_lt_mul_iff_right₀ ha]

/-- The sign is `1` or `-1`. -/
theorem axisSign_eq (w : R2) : axisSign w = 1 ∨ axisSign w = -1 :=
  ite_eq_or_eq _ _ _

/-- The sign has the absolute value `1`. -/
theorem abs_axisSign (w : R2) : |axisSign w| = 1 := by
  rcases axisSign_eq w with h | h <;> simp [h]

/-- Independent vectors along the axes have opposite signs. -/
theorem axisSign_eq_neg {w w' : R2} (h : planeDet w w' ≠ 0) (hw : w 0 = 0 ∨ w 1 = 0)
    (hw' : w' 0 = 0 ∨ w' 1 = 0) : axisSign w' = -axisSign w := by
  simp only [planeDet] at h
  rcases hw with hw | hw <;> rcases hw' with hw' | hw' <;>
    simp_all [axisSign, (abs_nonneg _).not_gt]

/-- The height and the slope of the hill in a coordinate square, in its coordinates. -/
theorem IsSquareIn.bumpHeight_hillIn (hg : IsSquareIn U g) (c : ℝ) {x : R2}
    (hx : x ∈ standardSquare) (w : R2) :
    bumpHeight (fun p => c * hillIn g p) (strandsAlong g 1) (-1) (g x, fderiv ℝ g x w) =
        axisSign w * (c * squareHill x) ∧
      bumpSlope (fun p => c * hillIn g p) (strandsAlong g 1) (-1) (g x, fderiv ℝ g x w) =
        axisSign w * (c * fderiv ℝ squareHill x w) := by
  classical
  have hd : fderiv ℝ (fun p => c * hillIn g p) (g x) (fderiv ℝ g x w) =
      c * fderiv ℝ squareHill x w := by
    rw [fderiv_const_mul (hg.contDiff_hillIn.differentiable (by simp) _),
      ← hg.fderiv_hillIn hx w]
    rfl
  simp only [bumpHeight, bumpSlope, hd, hg.hillIn_apply hx]
  by_cases h : ∀ k, |x k| < 3
  · have hs : (if (g x, fderiv ℝ g x w) ∈ strandsAlong g 1 then (1 : ℝ) else -1) = axisSign w := by
      simp only [hg.mem_strandsAlong h, axisSign, one_mul, sub_pos]
    rw [hs]
    exact ⟨rfl, rfl⟩
  · push Not at h
    obtain ⟨k, hk⟩ := h
    rw [squareHill_eq_zero (k := k) (by linarith), fderiv_squareHill_eq_zero (k := k) (by linarith)]
    simp

/-- The strands of the picture `P` have the heights of the hill in the middle of the square, `c`
times on the strands along the first axis and `-c` times on those along the second, and the vertical
framing. -/
structure IsHillPicture (P : Set (R3 × R3 × R3)) (c : ℝ) : Prop where
  /-- The heights. -/
  height : ∀ q ∈ P, q.1 2 = axisSign (vertProj q.2.1) * (c * squareHill (vertProj q.1))
  /-- The slopes of the strands. -/
  slope : ∀ q ∈ P, q.2.1 2 =
    axisSign (vertProj q.2.1) * (c * fderiv ℝ squareHill (vertProj q.1) (vertProj q.2.1))
  /-- If the hill is not flat, the strands run along the axes. -/
  axis : c ≠ 0 → ∀ q ∈ P, q.2.1 0 = 0 ∨ q.2.1 1 = 0
  /-- The framing is vertical. -/
  frame : ∀ q ∈ P, ∃ e b : ℝ, 0 < e ∧ q.2.2 = e • vertical + b • q.2.1
  /-- The picture contains all framed points at each of its strands. -/
  mem : ∀ q ∈ P, ∀ a e b : ℝ, 0 < a → 0 < e → (q.1, a • q.2.1, e • vertical + b • q.2.1) ∈ P

/-- Two pictures with such heights together. -/
theorem IsHillPicture.union {P P' : Set (R3 × R3 × R3)} {c : ℝ} (h : IsHillPicture P c)
    (h' : IsHillPicture P' c) : IsHillPicture (P ∪ P') c where
  height q hq := hq.elim (h.height q) (h'.height q)
  slope q hq := hq.elim (h.slope q) (h'.slope q)
  axis hc q hq := hq.elim (h.axis hc q) (h'.axis hc q)
  frame q hq := hq.elim (h.frame q) (h'.frame q)
  mem q hq a e b ha he := hq.imp (fun h1 => h.mem q h1 a e b ha he)
    fun h1 => h'.mem q h1 a e b ha he

/-- The framed points of a curve with such heights and the vertical field. -/
theorem isHillPicture_framedPointsOn {γ γ' : ℝ → R3} {c : ℝ} (hγ : ∀ t, HasDerivAt γ (γ' t) t)
    (h1 : ∀ t, γ t 2 = axisSign (vertProj (γ' t)) * (c * squareHill (vertProj (γ t))))
    (h2 : ∀ t, γ' t 2 = axisSign (vertProj (γ' t)) *
      (c * fderiv ℝ squareHill (vertProj (γ t)) (vertProj (γ' t))))
    (h3 : c ≠ 0 → ∀ t, γ' t 0 = 0 ∨ γ' t 1 = 0) :
    IsHillPicture (framedPointsOn γ (fun _ => vertical) univ) c where
  height := by
    rintro _ ⟨t, -, a, e, b, ha, he, rfl⟩
    simp only [(hγ t).deriv]
    rw [← vertProjL_apply, map_smul, axisSign_smul ha]
    exact h1 t
  slope := by
    rintro _ ⟨t, -, a, e, b, ha, he, rfl⟩
    simp only [(hγ t).deriv]
    rw [← vertProjL_apply, map_smul, axisSign_smul ha, map_smul, PiLp.smul_apply, h2 t]
    simp only [smul_eq_mul, vertProjL_apply]
    ring
  axis := by
    rintro hc _ ⟨t, -, a, e, b, ha, he, rfl⟩
    simp only [(hγ t).deriv]
    exact (h3 hc t).imp (fun h => by simp [h]) fun h => by simp [h]
  frame := by
    rintro _ ⟨t, -, a, e, b, ha, he, rfl⟩
    refine ⟨e, b / a, he, ?_⟩
    simp only [smul_smul]
    rw [div_mul_cancel₀ _ ha.ne']
  mem := by
    rintro _ ⟨t, -, a, e, b, ha, he, rfl⟩ a' e' b' ha' he'
    exact ⟨t, mem_univ t, a' * a, e', b' * a, mul_pos ha' ha, he', by simp only [smul_smul]⟩

/-- The framed points of a curve in the middle plane with the vertical field. -/
theorem isHillPicture_flat {γ : ℝ → R3} (hγ : Differentiable ℝ γ) (h : ∀ t, γ t 2 = 0) :
    IsHillPicture (framedPointsOn γ (fun _ => vertical) univ) 0 := by
  refine isHillPicture_framedPointsOn (fun t => (hγ t).hasDerivAt) (fun t => by simp [h t])
    (fun t => ?_) fun h => absurd rfl h
  have h1 := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp_hasDerivAt t
    (hγ t).hasDerivAt
  have h2 : (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) ∘ γ = fun _ => (0 : ℝ) := funext h
  rw [h2] at h1
  simpa using h1.unique (hasDerivAt_const t 0)

/-- The pictures of the skein relations have the heights of a multiple of the hill. -/
theorem exists_isHillPicture {P : Set (R3 × R3 × R3)}
    (hP : P ∈ ({positiveCrossing, negativeCrossing, orientedSmoothing, ∅, trivialCircle} :
      Set (Set (R3 × R3 × R3)))) : ∃ c : ℝ, |c| ≤ 1 ∧ IsHillPicture P c := by
  have hm : ∀ {γ : ℝ → R3} {v : R3} {t : ℝ}, HasDerivAt γ v t →
      HasDerivAt (fun t => Knot.mirrorMap (γ t)) (Knot.mirrorMap v) t := fun h =>
    Knot.mirrorMap.hasFDerivAt.comp_hasDerivAt _ h
  rcases hP with rfl | rfl | rfl | rfl | rfl
  · refine ⟨1, by simp, .union
      (isHillPicture_framedPointsOn (fun t => (Writhe.hasDerivAt_crossArcs t).1) ?_ ?_ ?_)
      (isHillPicture_framedPointsOn (fun t => (Writhe.hasDerivAt_crossArcs t).2) ?_ ?_ ?_)⟩ <;>
    simp [Knot.overArc, Knot.underArc, axisSign, vertProj, squareHill, fderiv_squareHill,
      Skein.hill_zero]
  · refine ⟨-1, by simp, .union
      (isHillPicture_framedPointsOn (fun t => hm (Writhe.hasDerivAt_crossArcs t).1) ?_ ?_ ?_)
      (isHillPicture_framedPointsOn (fun t => hm (Writhe.hasDerivAt_crossArcs t).2) ?_ ?_ ?_)⟩ <;>
    simp [Knot.overArc, Knot.underArc, axisSign, vertProj, squareHill, fderiv_squareHill,
      Skein.hill_zero, Knot.mirrorMap_apply, zero_le_one.not_gt]
  · exact ⟨0, by simp, .union
      (isHillPicture_flat (fun t => (Writhe.hasDerivAt_smoothingArc 1 t).differentiableAt)
        fun t => by simp [smoothingArc])
      (isHillPicture_flat (fun t => (Writhe.hasDerivAt_smoothingArc (-1) t).differentiableAt)
        fun t => by simp [smoothingArc])⟩
  · exact ⟨0, by simp, by constructor <;> simp⟩
  · exact ⟨0, by simp, isHillPicture_flat ((Knot.unknot.contDiff 0).differentiable (by simp))
      fun t => rfl⟩

end Homfly
