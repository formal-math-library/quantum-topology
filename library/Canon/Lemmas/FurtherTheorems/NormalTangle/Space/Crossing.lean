/-
The class of a crossing of framed curves in space.
-/
import Canon.Lemmas.FurtherTheorems.NormalTangle.Curves.Crossing
import Canon.Lemmas.FurtherTheorems.NormalTangle.Space.Box
import Canon.Lemmas.Tangle.Ribbon.Classes
import Canon.Lemmas.Tangle.MorseWordStandard

/-!
# Crossings in space

The class of framed tangles of a crossing of framed curves in the cube of dimension three is that
of the elementary crossing.

## Main results

* `FurtherTheorems.FramedCurves.hasClass_crossing`
-/

open Set Filter Topology HigherBord
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace FurtherTheorems.FramedCurves

open TangleB (FramedHom crossSign)
open TangleB.Curve (smoothStep directed)
open HigherFusion.Ribbon (toBox)

/-- The coordinates in the box of a point of the cube. -/
def ofCube (x : EuclideanSpace ℝ (Fin (1 + 2))) : ℝ × ℝ × ℝ :=
  (x row, 1 - 2 * x (depth 0), x height)

theorem toBox_eq_ofCube (x : Space) : toBox x = ofCube (toCube x) := by
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  change x 1 = 1 - 2 * ((1 - x 1) / 2)
  ring

theorem toCube_toBox_symm (x : EuclideanSpace ℝ (Fin (1 + 2))) :
    toCube (toBox.symm (ofCube x)) = x := by
  refine ext_coords rfl rfl fun j => ?_
  obtain rfl : j = 0 := Subsingleton.elim _ _
  change (1 - (1 - 2 * x (depth 0))) / 2 = x (depth 0)
  ring

theorem ofCube_strand (r d e h : ℝ) : ofCube (strand 0 r d e h) =
    (r + d * smoothStep h, -2 * e * (smoothStep h * (1 - smoothStep h)), h) := by
  rw [ofCube, strand_row, strand_depth, strand_height, if_pos rfl]
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  change 1 - 2 * (1 / 2 + _) = _
  ring

theorem hasDerivAt_ofCube {c : ℝ → EuclideanSpace ℝ (Fin (1 + 2))}
    {v : EuclideanSpace ℝ (Fin (1 + 2))} {h : ℝ} (hc : HasDerivAt c v h) :
    HasDerivAt (fun h => ofCube (c h)) (v row, -2 * v (depth 0), v height) h := by
  have key : ∀ i, HasDerivAt (fun h => c h i) (v i) h := fun i =>
    let L : EuclideanSpace ℝ (Fin (1 + 2)) →L[ℝ] ℝ := EuclideanSpace.proj i
    L.hasFDerivAt.comp_hasDerivAt h hc
  refine (key row).prodMk (HasDerivAt.prodMk ?_ (key height))
  simpa using ((key (depth 0)).const_mul 2).const_sub 1

section Vector

variable {v : EuclideanSpace ℝ (Fin (1 + 2))}

/-- The vectors in the box of the normal parts of a standard basis. -/
theorem boxVec_normalPart (hv : v height = 1) (s : Bool) :
    boxVec (normalPart v s 0) = !₂[-(v 0 * v 1) / (v 0 ^ 2 + v 1 ^ 2 + 1),
      -(v 1 ^ 2 + 1) / (2 * (v 0 ^ 2 + v 1 ^ 2 + 1)), -v 0 / (v 0 ^ 2 + v 1 ^ 2 + 1)] ∧
    boxVec (normalPart v s 1) = (bif s then 1 else -1 : ℝ) •
      !₂[(v 0 ^ 2 + 1) / (v 0 ^ 2 + v 1 ^ 2 + 1), v 0 * v 1 / (2 * (v 0 ^ 2 + v 1 ^ 2 + 1)),
        -v 1 / (v 0 ^ 2 + v 1 ^ 2 + 1)] := by
  have hn : v 0 ^ 2 + v 1 ^ 2 + 1 ≠ 0 := by positivity
  have h2 : v 2 = 1 := hv
  have h : ⟪v, v⟫ = v 0 ^ 2 + v 1 ^ 2 + 1 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    have h3 : v.ofLp ⬝ᵥ v.ofLp = v 0 * v 0 + v 1 * v 1 + v 2 * v 2 := Fin.sum_univ_three _
    rw [star_trivial, h3, h2]
    ring
  have h0 : (signFrame s 0 : EuclideanSpace ℝ (Fin (1 + 2))) = EuclideanSpace.single 0 1 :=
    signFrame_depth s 0
  have h1 : (signFrame s 1 : EuclideanSpace ℝ (Fin (1 + 2))) =
    (bif s then 1 else -1 : ℝ) • EuclideanSpace.single 1 1 := signFrame_row s
  constructor
  · rw [normalPart, h, h0, EuclideanSpace.inner_single_right]
    ext i
    fin_cases i <;> simp [boxVec, h2] <;> field_simp
    all_goals ring
  · rw [normalPart, h, h1, real_inner_smul_right, EuclideanSpace.inner_single_right]
    ext i
    fin_cases i <;> simp [boxVec, h2] <;> field_simp
    all_goals ring

/-- The tangent vector in the box of a strand with a standard basis. -/
theorem cross_normalPart (hv : v height = 1) (s : Bool) :
    (-2 : ℝ) • cross (boxVec (normalPart v s 0)) (boxVec (normalPart v s 1)) =
      ((bif s then -1 else 1) / (v 0 ^ 2 + v 1 ^ 2 + 1)) •
        toBox.symm (v row, -2 * v (depth 0), v height) := by
  have hn : v 0 ^ 2 + v 1 ^ 2 + 1 ≠ 0 := by positivity
  have hr : v row = v 1 := rfl
  have hd : v (depth 0) = v 0 := rfl
  have ht : ∀ q : ℝ × ℝ × ℝ, toBox.symm q = !₂[q.1, q.2.1, q.2.2] := fun q => rfl
  have hs : (bif s then -1 else 1 : ℝ) = -(bif s then 1 else -1) := by cases s <;> simp
  obtain ⟨h0, h1⟩ := boxVec_normalPart hv s
  rw [h0, h1, cross, hv, hr, hd, ht, hs]
  ext i
  fin_cases i <;> simp [cross_apply] <;> field_simp
  all_goals ring

/-- The framing vector in the box is nowhere tangent, and neither are the vectors between it and the
standard one. -/
theorem ne_smul_of_segment (hv : v height = 1) (s : Bool) {u : ℝ × ℝ × ℝ}
    (hu : u ∈ segment ℝ (toBox ((2 : ℝ) • boxVec (normalPart v s 0))) (0, -1, 0)) (r : ℝ) :
    u ≠ r • (v row, -2 * v (depth 0), v height) := by
  have hn : 0 < v 0 ^ 2 + v 1 ^ 2 + 1 := by positivity
  have hr : v row = v 1 := rfl
  have hd : v (depth 0) = v 0 := rfl
  have ht : ∀ x, toBox x = (x 0, x 1, x 2) := fun x => rfl
  obtain ⟨α, β, hα, hβ, hαβ, rfl⟩ := hu
  rw [(boxVec_normalPart hv s).1, hv, hr, hd, ht]
  intro h
  have h1 : α * (2 * (-(v 1 ^ 2 + 1) / (2 * (v 0 ^ 2 + v 1 ^ 2 + 1)))) + β * -1 = r * (-2 * v 0) :=
    congrArg (fun q : ℝ × ℝ × ℝ => q.2.1) h
  have h2 : α * (2 * (-v 0 / (v 0 ^ 2 + v 1 ^ 2 + 1))) + β * 0 = r * 1 :=
    congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) h
  obtain rfl : r = -2 * α * v 0 / (v 0 ^ 2 + v 1 ^ 2 + 1) := by linear_combination -h2
  field_simp at h1
  nlinarith [mul_nonneg hα (sq_nonneg (v 0)), mul_nonneg hα (sq_nonneg (v 1)),
    mul_nonneg hβ (sq_nonneg (v 0)), mul_nonneg hβ (sq_nonneg (v 1))]

end Vector

/-- A strand with the normal parts of a standard basis, read in the box: it runs forward, and its
framing is that of the blackboard. -/
theorem strand_forward {c : ℝ → EuclideanSpace ℝ (Fin (1 + 2))} (hc : ContDiff ℝ ∞ c)
    (hh : ∀ h, c h height = h) (s : Bool)
    {f : EuclideanSpace ℝ (Fin (1 + 2)) × ℝ → Fin (1 + 1) → EuclideanSpace ℝ (Fin (1 + 2))}
    (hf : ∀ h, f (c h, 0) = normalPart (deriv c h) s) {γ : ℝ → ℝ × ℝ × ℝ}
    (hγ : γ = directed (!s) fun h => ofCube (c h)) (t : ℝ) :
    0 < ⟪toBox.symm (deriv γ t), boxTangent f (toBox.symm (γ t), 0)⟫ ∧
      ∀ u ∈ segment ℝ (toBox (boxFraming f (toBox.symm (γ t), 0))) (0, -1, 0), ∀ r : ℝ,
        u ≠ r • deriv γ t := by
  set h := if (!s) = true then t else 1 - t
  set v := deriv c h
  have hv1 : v height = 1 := deriv_height hc hh h
  have hd : deriv γ t = (bif s then -1 else 1 : ℝ) • (v row, -2 * v (depth 0), v height) := by
    rw [hγ, TangleB.Curve.deriv_directed,
      (hasDerivAt_ofCube (hc.differentiable (by simp) h).hasDerivAt).deriv]
    cases s <;> rfl
  have hx : toCube (toBox.symm (γ t)) = c h := by
    rw [hγ]
    exact toCube_toBox_symm (c h)
  have hfr : ∀ j, boxFrame f (toBox.symm (γ t), 0) j = boxVec (normalPart v s j) := fun j => by
    rw [boxFrame, hx, hf]
  rw [boxTangent, boxFraming, hfr, hfr, cross_normalPart hv1, hd]
  refine ⟨?_, fun u hu r => by
    rw [smul_smul]
    exact ne_smul_of_segment hv1 s hu _⟩
  have h0 : toBox.symm (v row, -2 * v (depth 0), v height) ≠ 0 := fun h => by
    have := congrArg (fun x : Space => x 2) h
    exact one_ne_zero (hv1.symm.trans this)
  rw [map_smul, real_inner_smul_left, real_inner_smul_right, ← mul_assoc]
  refine mul_pos ?_ (real_inner_self_pos.2 h0)
  have hn : 0 < v 0 ^ 2 + v 1 ^ 2 + 1 := by positivity
  cases s
  · simpa using hn
  · simpa [neg_div] using hn

/-- **The class of a crossing.** -/
theorem hasClass_crossing (p s t : Bool) :
    (crossing 0 p s t : FramedCurves 1 _ _).HasClass (FramedHom.crossing p s t) := by
  have he := crossSign_ne_zero p
  set e := -crossSign p / 2
  have hcl : ContDiff ℝ ∞ (leftStrand (0 : Fin 1) e) := contDiff_strand
  have hcr : ContDiff ℝ ∞ (rightStrand (0 : Fin 1) e) := contDiff_strand
  have hhl : ∀ h, leftStrand (0 : Fin 1) e h height = h := fun h => strand_height
  have hhr : ∀ h, rightStrand (0 : Fin 1) e h height = h := fun h => strand_height
  let T := (FramedTangleB.crossing p (!s) (!t)).rescale (fun x => 1 / 2 * x) (fun z => z)
    (TangleB.isIncrDiffeo_mul_left (by norm_num)) TangleB.isIncrDiffeo_id (mul_zero _) rfl
  have hfl : ∀ h, crossingFrame (0 : Fin 1) e s t (leftStrand 0 e h, 0) =
      normalPart (deriv (leftStrand 0 e) h) s := by
    intro h
    have := crossingFrame_left s t (y := (leftStrand (0 : Fin 1) e h, 0)) (by rw [hhl])
    rwa [hhl] at this
  have hfr : ∀ h, crossingFrame (0 : Fin 1) e s t (rightStrand 0 e h, 0) =
      normalPart (deriv (rightStrand 0 e) h) t := by
    intro h
    have := crossingFrame_right s t he (y := (rightStrand (0 : Fin 1) e h, 0)) (by rw [hhr])
    rwa [hhr] at this
  have h0 : T.arc 0 = directed (!s) fun h => ofCube (leftStrand 0 e h) := funext fun τ => by
    refine Eq.trans ?_ (ofCube_strand _ _ _ (if (!s) = true then τ else 1 - τ)).symm
    refine Prod.ext ?_ (Prod.ext ?_ rfl)
    · change 1 / 2 * (1 / 2 + 1 * smoothStep _) = _
      ring
    · change crossSign p * _ = -2 * (-crossSign p / 2) * _
      ring
  have h1 : T.arc 1 = directed (!t) fun h => ofCube (rightStrand 0 e h) := funext fun τ => by
    refine Eq.trans ?_ (ofCube_strand _ _ _ (if (!t) = true then τ else 1 - τ)).symm
    refine Prod.ext ?_ (Prod.ext ?_ rfl)
    · change 1 / 2 * (3 / 2 + -1 * smoothStep _) = _
      ring
    · change -crossSign p * _ = -2 * -(-crossSign p / 2) * _
      ring
  have hl := strand_forward hcl hhl s hfl h0
  have hr := strand_forward hcr hhr t hfr h1
  have hF : ∀ i τ, T.arcFrame i τ = (0, -1, 0) := fun i τ =>
    Prod.ext (mul_zero _) (Prod.ext rfl (mul_zero _))
  have key : ∀ {c : ℝ → EuclideanSpace ℝ (Fin (1 + 2))} (s : Bool), (∀ h, c h height = h) →
      (directed s fun h => ofCube (c h)) '' Icc 0 1 = toBox '' {x | toCube x = c (toCube x height) ∧
        toCube x height ∈ Icc (0 : ℝ) 1} := by
    intro c s hc
    rw [TangleB.Curve.directed_image]
    ext q
    constructor
    · rintro ⟨h, hh, rfl⟩
      refine ⟨toBox.symm (ofCube (c h)), ?_, toBox.apply_symm_apply _⟩
      rw [mem_ofPred_eq, toCube_toBox_symm, hc]
      exact ⟨rfl, hh⟩
    · rintro ⟨x, ⟨hx, hh⟩, rfl⟩
      exact ⟨_, hh, (congrArg ofCube hx.symm).trans (toBox_eq_ofCube x).symm⟩
  refine (has_crossing s t).isCurveClass_iff.1 ⟨2, 0, T, ⟨?_, rfl, ?_,
    Fin.forall_fin_two.2 ⟨fun τ _ => (hl τ).1, fun τ _ => (hr τ).1⟩, fun j => j.elim0,
    Fin.forall_fin_two.2 ⟨fun τ _ => hF _ _ ▸ (hl τ).2, fun τ _ => hF _ _ ▸ (hr τ).2⟩,
    fun j => j.elim0⟩, (FramedHom.isClassOf_mk _ _).of_freeEndIsotopic
      (FramedTangleB.isRescaling_rescale _ _ _ _ _).isotopic.freeEndIsotopic⟩
  · change 1 / 2 * (2 : ℝ) = 1
    norm_num
  · have h2 : T.carrier = T.arc 0 '' Icc 0 1 ∪ T.arc 1 '' Icc 0 1 := by
      change (⋃ i, T.arc i '' Icc (0 : ℝ) 1) ∪ (⋃ j, range (T.circle j)) = _
      ext q
      simp [Fin.exists_fin_two]
    rw [h2, h0, h1, key _ hhl, key _ hhr, ← image_union]
    refine congrArg _ (Set.ext fun x => ?_)
    refine Iff.trans or_and_right.symm (and_congr_left fun hh => ⟨fun hx => ⟨hx, ?_⟩, And.left⟩)
    exact ⟨lt_of_lt_of_le (by norm_num) hh.1, lt_of_le_of_lt hh.2 (by norm_num)⟩

/-- **Crossings** of framed curves in space exist, and they and their mirror images have the classes
of the elementary crossings. -/
theorem exists_isCrossing (s t : Bool) : ∃ (M : FramedCurves 1 [s, t] [t, s])
    (N : FramedCurves 1 [t, s] [s, t]), M.IsCrossing ∧ M.HasClass (FramedHom.crossing true s t) ∧
      N.IsMirror M ∧ N.HasClass (FramedHom.crossing false t s) :=
  ⟨crossing 0 true s t, crossing 0 false t s, isCrossing_crossing s t, hasClass_crossing true s t,
    isMirror_crossing s t (p := true), hasClass_crossing false t s⟩

end FurtherTheorems.FramedCurves
