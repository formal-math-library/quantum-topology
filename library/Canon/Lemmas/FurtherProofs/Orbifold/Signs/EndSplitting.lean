/-
The linearised equations at a far cut of an end of a four-orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Constant
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.Dimension
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.EndStretching
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.TwoNecks
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.FieldSplitting

/-!
# Linearised equations on ends

Let connections on a four-orbifold be constant far out on its ends.  If an end is cut further and
further out, the linearised equations split into themselves and those at the constant connection on
the cylinder.  If a connection over the cylinder is joined to the end, they split into those of the
two parts.

## Main definition

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.constant W B`: the connections which are
  equal to `B k` far out on the end `k`.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.isSplitting_constant`: the limits at the
  ends.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.isSplitting_operator`: connections which are
  equal to given ones before and after the cut.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.exists_isSplitting_joined`: a connection over
  the cylinder is joined to an end.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Function Filter Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace lateTime lateTime_lt_iff lateTime_nonpos lateTime_of_ge
  lateTime_pos_iff)

noncomputable section

namespace FurtherProofs.Orbifold

open InstantonKnot (ImaginaryForm IsSplitting)

/-- What holds at late places holds at places which are moved. -/
private theorem eventually_add {p : Ioi (0 : ℝ) → Prop} (h : ∀ᶠ r in atTop, p r) {R : ℝ}
    (hR : 0 ≤ R) :
    ∀ᶠ r : Ioi (0 : ℝ) in atTop,
      p ⟨r + R / 2, mem_Ioi.2 (lt_add_of_lt_of_nonneg r.2 (div_nonneg hR zero_le_two))⟩ := by
  obtain ⟨a, h⟩ := eventually_atTop.1 h
  filter_upwards [eventually_ge_atTop a] with r hr
  exact h _ (Subtype.coe_le_coe.1 ((Subtype.coe_le_coe.2 hr).trans (by
    simp only
    linarith)))

section Glue

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] [I.Boundaryless] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [OrbifoldSpace I' N] [I'.Boundaryless] {n : ℕ}
  {T : MetricFrame I X n} {T' : MetricFrame I' N n} {s : X → ℝ} {s' : N → ℝ} {r : ℝ}
  {Z : LongNeck T s T' s' T r} {V : Type*} [AddCommGroup V] [Module ℝ V] {f : X → V} {g : N → V}
  (hX : Z.IsSelf) (hfg : ∀ p, r / 4 < s' p → s' p < 7 / 4 * r → f (Z.right p) = g p)
include hX hfg

omit [I.Boundaryless] [I'.Boundaryless] in
/-- Sections which agree on the neck are glued without a change on the left half. -/
private theorem glue_left {x : X} (hx : s x < 7 / 4 * r) : Z.glue f g x = f x := by
  have hr := Z.pos
  have h1 := Z.glue_sub f g x
  have h2 := Z.isNeckHalf_left.apply_eq x (by linarith)
  rw [hX.left_apply] at h2
  rw [hX.left_symm_apply] at h1
  rw [← sub_eq_zero, h1]
  rcases le_or_gt (s x) (r / 2) with h3 | h3
  · rw [Z.swap.weight_eq_zero, zero_smul]
    change r / 2 ≤ -Z.time x
    linarith
  · have h4 : x ∈ Z.right.target := by
      rw [Z.isNeckHalf_right.target_eq]
      change -Z.time x < r
      linarith
    have h5 := Z.right.map_target h4
    rw [Z.isNeckHalf_right.source_eq] at h5
    have h6 := Z.isNeckHalf_right.apply_eq _ h5
    rw [Z.right.right_inv h4] at h6
    rw [← hfg _ (by linarith) (by linarith), Z.right.right_inv h4, sub_self, smul_zero]

omit [I.Boundaryless] [I'.Boundaryless] in
/-- The same on the right half. -/
private theorem glue_right {p : N} (hp : s' p < 7 / 4 * r) : Z.glue f g (Z.right p) = g p := by
  have hr := Z.pos
  have h0 : p ∈ Z.right.source := by
    rw [Z.isNeckHalf_right.source_eq]
    change s' p < 2 * r
    linarith
  have h1 := Z.swap.glue_sub g f (Z.right p)
  have h2 := Z.isNeckHalf_right.apply_eq p (by linarith)
  change _ - g (Z.right.symm _) = _ • (f (Z.left.symm _) - g (Z.right.symm _)) at h1
  rw [hX.left_symm_apply, Z.right.left_inv h0, Z.swap_glue] at h1
  rw [← sub_eq_zero, h1]
  rcases le_or_gt (s' p) (r / 2) with h3 | h3
  · rw [Z.swap_swap, Z.weight_eq_zero (by linarith), zero_smul]
  · rw [hfg p (by linarith) hp, sub_self, smul_zero]

end Glue

namespace QuaternionBundle.Ends

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] [I.Boundaryless]
  {T : MetricFrame I X 4} {F : QuaternionBundle T} {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ}
  (W : F.Ends N ε) {B : ∀ k, {B // (N k).term.IsCritical B}} {A : X → FormSpace} {k : κ}
  {C : {B // (N k).term.IsCritical B}} {b : (N k).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
  {A₂ : ℝ × (N k).Slice → FormSpace} {R R₀ r : ℝ}

/-- The connections which are equal to `B k` far out on the end `k`. -/
def constant (B : ∀ k, {B // (N k).term.IsCritical B}) : Set (X → FormSpace) :=
  {A | F.IsConnection A ∧ ∃ R, ∀ k t y, R < ε k * t → A ((W.endAt k).map (t, y)) =
    liftForm ((B k).1 y)}

variable {W}

omit [J.Boundaryless] [I.Boundaryless] in
/-- The time on the end `k` before the start of the ends. -/
private theorem lateTimeOn_neg {x : X} (hx : W.time x ≤ 0) :
    lateTimeOn W.time (fun k => (W.toEnd k).toEnd) {k} x < 0 := by
  rw [lateTimeOn, indicator_of_notMem, zero_sub]
  · norm_num
  intro h
  obtain ⟨j, rfl, hj⟩ := mem_iUnion₂.1 h
  exact hx.not_gt ((W.isEndSystem.iUnion_target ▸ mem_iUnion.2 ⟨_, hj⟩ : x ∈ {x | 0 < W.time x}))

omit [J.Boundaryless] [I.Boundaryless] in
/-- The time on the end `k` off this end. -/
private theorem lateTimeOn_of_notMem {x : X} (hx : x ∉ (W.endAt k).map.target) :
    lateTimeOn W.time (fun k => (W.toEnd k).toEnd) {k} x = -1 := by
  rw [lateTimeOn, indicator_of_notMem, zero_sub]
  exact fun h => hx ((biUnion_singleton k _).subset h)

omit [J.Boundaryless] [I.Boundaryless] in
/-- A connection which is constant far out on the end, seen on the cylinder. -/
private theorem apply_right (hr : 0 < r) (hRr : 4 * R < r)
    (hA : ∀ t y, R < ε k * t → A ((W.endAt k).map (t, y)) = liftForm (b y))
    {p : ℝ × (N k).Slice} (hp : lateTime (2 + -ε k * p.1) < 7 / 4 * r) :
    A ((W.endNeck k hr).right p) = liftForm (b p.2) := by
  rw [lateTime_lt_iff (by positivity)] at hp
  refine hA (p.1 + ε k * (2 * r + 3)) p.2 ?_
  rw [mul_add, ← mul_assoc, W.sign_mul_self, one_mul]
  linarith

omit [J.Boundaryless] in
/-- Connections which are constant far out are bounded. -/
theorem isField_of_mem_constant [Finite κ] (hA : A ∈ W.constant B) : F.theory.IsField A :=
  ⟨hA.1, hA.2.elim fun _ h => W.isEndSystem.exists_norm_le_of_isConnection (Φ := W.toEnd) hA.1
    (fun k => (B k).2.1) h⟩

omit [J.Boundaryless] [I.Boundaryless] in
variable (W) in
include W in
private theorem sign_mul_add (k : κ) (t u : ℝ) : ε k * (t + ε k * u) = ε k * t + u := by
  rw [mul_add, ← mul_assoc, W.sign_mul_self, one_mul]

/-- Connections which are constant far out on the later ends. -/
private theorem constant_late (hR : 0 ≤ R) : (W.late hR).constant B = W.constant B := by
  ext A
  refine and_congr_right fun _ => ⟨fun ⟨S, hS⟩ => ⟨S + R, fun k t y ht => ?_⟩, fun ⟨S, hS⟩ =>
    ⟨S, fun k t y ht => hS k (t + ε k * R) y (by
      rw [W.sign_mul_add]
      linarith)⟩⟩
  have h := hS k (t + ε k * -R) y (by
    rw [W.sign_mul_add]
    linarith)
  rwa [late_map, show t + ε k * -R + ε k * R = t by ring] at h

omit [J.Boundaryless] [I.Boundaryless] in
private theorem endNeck_right (hr : 0 < r) (p : ℝ × (N k).Slice) :
    (W.endNeck k hr).right p = (W.endAt k).map (p.1 + ε k * (2 * r + 3), p.2) := rfl

/-- A connection over the cylinder is joined to an end. -/
private theorem exists_joined [DecidableEq κ] [Finite κ] (hA : A ∈ W.constant B)
    (hA₂ : (N k).bundle.cylinder.theory.IsField A₂)
    (h₁ : ∀ t y, ε k * t < -R₀ → A₂ (t, y) = liftForm ((B k).1 y))
    (h₂ : ∀ t y, R₀ < ε k * t → A₂ (t, y) = liftForm (C.1 y)) :
    ∃ g : ℝ → X → FormSpace, (∀ r, g r ∈ W.constant (update B k C)) ∧
      (∀ r x, lateTimeOn W.time (fun k => (W.toEnd k).toEnd) {k} x < 7 / 4 * r → g r x = A x) ∧
      ∃ m, ∀ {r} (hr : 0 < r), m ≤ r → ∀ p : ℝ × (N k).Slice,
        lateTime (2 + -ε k * p.1) < 7 / 4 * r → g r ((W.endNeck k hr).right p) = A₂ p := by
  obtain ⟨-, R₁, hR₁⟩ := id hA
  obtain ⟨m, hm0, hm, hm₁⟩ : ∃ m, 0 ≤ m ∧ R₀ ≤ m ∧ R₁ ≤ m :=
    ⟨max 0 (max R₀ R₁), by simp, by simp, by simp⟩
  let c (r : ℝ) : ℝ := max r (4 * m + 1)
  have hc' (r : ℝ) : 4 * m < c r := (lt_add_one _).trans_le (le_max_right _ _)
  have hc (r : ℝ) : 0 < c r := (by positivity : 0 ≤ 4 * m).trans_lt (hc' r)
  have hX (r : ℝ) : (W.endNeck k (hc r)).IsSelf := ⟨fun _ => rfl, fun _ => rfl⟩
  have hfg (r : ℝ) (p : ℝ × (N k).Slice) (hp : c r / 4 < lateTime (2 + -ε k * p.1))
      (hp' : lateTime (2 + -ε k * p.1) < 7 / 4 * c r) :
      A ((W.endNeck k (hc r)).right p) = A₂ p := by
    refine (apply_right (hc r) ?_ (hR₁ k) hp').trans (h₁ p.1 p.2 ?_).symm
    · linarith [hc' r]
    · rw [lateTime_of_ge (lateTime_pos_iff.1 (by linarith [hc r])).le] at hp
      linarith [hc' r]
  refine ⟨fun r => (W.endNeck k (hc r)).glue A A₂,
    fun r => ⟨?_, 2 * c r + 3 + m, fun j t y ht => ?_⟩,
    fun r x hx => glue_left (hX r) (hfg r) (hx.trans_le ?_), 4 * m + 1, fun {r} hr hmr p hp => ?_⟩
  · exact LongNeck.isConnection_glue _ (W.isEndSystem.isIdentification_neck_left k (hc r) _)
      (W.isEndSystem.isIdentification_neck_right k (hc r)
        (fun c => (N k).bundle.toMetricBundle.isIdentification_translate c)
          (W.endAt k).isIdentification) hA.1 hA₂.1
  · have hcr := hc r
    rcases eq_or_ne k j with rfl | hj
    · have h3 : (W.endAt k).map (t, y) =
          (W.endNeck k (hc r)).right (t + ε k * -(2 * c r + 3), y) := by
        rw [endNeck_right, show t + ε k * -(2 * c r + 3) + ε k * (2 * c r + 3) = t by ring]
      have h4 := W.sign_mul_add k t (-(2 * c r + 3))
      have h5 : lateTime (2 + -ε k * (t + ε k * -(2 * c r + 3))) ≤ 0 :=
        lateTime_nonpos (by linarith)
      rw [h3, update_self]
      exact (glue_right (hX r) (hfg r) (h5.trans_lt (by positivity))).trans
        (h₂ _ _ (by linarith))
    · have h3 : (W.endAt j).map (t, y) ∉ (W.endAt k).map.target := fun h =>
        (W.isEndSystem.disjoint hj).notMem_of_mem_left h
          ((W.endAt j).map.map_source (((W.endAt j).mem_source_map (t, y)).2 (by linarith)))
      rw [update_of_ne hj.symm]
      refine (glue_left (hX r) (hfg r) ((lateTimeOn_of_notMem h3).trans_lt (by linarith))).trans ?_
      exact hR₁ j t y (by linarith)
  · exact mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)
  · have h3 : c r = r := max_eq_left hmr
    have h4 : (W.endNeck k hr).right p = (W.endNeck k (hc r)).right p := by
      rw [endNeck_right, endNeck_right, h3]
    rw [h4]
    exact glue_right (hX r) (hfg r) (by rwa [h3])

section Splitting

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace X] [BorelSpace X] {Λ : Type*}
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {P : Family F Λ} {l : Λ}
  {A' : Ioi (0 : ℝ) → X → FormSpace}

section After

variable (hP : P.IsCylindricalAfter W 0)
include hP

omit [J.Boundaryless] in
/-- The equation on the orbifold without conditions. -/
private theorem isHalfProblem_left (k : κ) (hr : 0 < r) : (W.endNeck k hr).IsHalfProblem
    (P.problem (Φ := Unit) fun _ _ => ()) (P.problem (Φ := Unit) fun _ _ => ()) (.id ℝ Λ)
    (.id ℝ Unit) :=
  have h := isHalfProblem_endNeck k hP (.id ℝ Λ) hr (C := fun _ _ => ()) (c := fun _ _ => ())
    (ϖ := .id ℝ Unit) (fun _ _ => rfl) fun _ _ _ _ _ _ => rfl
  ⟨h.1, h.2, h.3, h.4⟩

omit [J.Boundaryless] in
private theorem isSlicewise_left (k : κ) : (P.problem (Φ := Unit) fun _ _ => ()).IsSlicewise
    (lateTimeOn W.time (fun k => (W.toEnd k).toEnd) {k}) where
  metric_eq_one _ _ hx := hP.metric_eq_one (not_le.1 fun h => (lateTimeOn_neg h).not_ge hx)
  term_eq l A B x hA hB hAB := by
    obtain ⟨r, hr, hxr⟩ : ∃ r : ℝ, 0 < r ∧
        lateTimeOn W.time (fun k => (W.toEnd k).toEnd) {k} x < 2 * r :=
      ⟨_, one_pos.trans_le (le_max_left 1 _), (le_max_right _ _).trans_lt
        (lt_two_mul_self (one_pos.trans_le (le_max_left _ _)))⟩
    exact (isHalfProblem_left hP k hr).term_eq l hA hB hxr hAB

/-- The equation on the cylinder without conditions. -/
private theorem isHalfProblem_right (k : κ) (hr : 0 < r) : (W.endNeck k hr).swap.IsHalfProblem
    (P.problem (Φ := Unit) fun _ _ => ()) (((N k).family Unit).problem (Φ := Unit) fun _ _ => ())
    (0 : Λ →L[ℝ] Unit) (.id ℝ Unit) :=
  have h := isHalfProblem_swap_endNeck k hP (.id ℝ Λ) hr (π' := (0 : Λ →L[ℝ] Unit)) (a := 0)
    (S := (N k).term) (ρ := 0) (R := 1) (ϖ := .id ℝ ℝ)
    (c := fun _ A => W.clock (N k).term 0 (1 + (2 * r + 4)) A - 0)
    (c' := fun _ A => InstantonKnot.clock 0 1 (fun t => (N k).term.function fun y =>
      WithLp.toLp 2 fun i : Fin 3 => A (ε k * (t + 1), y) i.succ) - 0) one_pos (fun _ _ => rfl)
    fun _ => rfl
  ⟨h.1, h.2, h.3, fun _ {_ _} _ _ _ => rfl⟩

omit hP in
private theorem isSlicewise_right (k : κ) :
    (((N k).family Unit).problem (Φ := Unit) fun _ _ => ()).IsSlicewise
      fun p => lateTime (2 + -ε k * p.1) where
  metric_eq_one _ _ _ := rfl
  term_eq l A B x hA hB hAB :=
    have h := (N k).isLocalOver_perturbation.toFun_eq hA hB (x := x) fun y hy => hAB y (by rw [hy])
    (congrFun (congrFun ((N k).perturbation.family_term l) A) x).trans (h.trans
      (congrFun (congrFun ((N k).perturbation.family_term l) B) x).symm)

variable [T2Space X]

omit hP in
variable (W) in
include W in
/-- Forms of class `L²_1` are in `L⁴`. -/
theorem exists_isEmbedded [Finite κ] : ∃ C, F.imaginaryForms.IsEmbedded C :=
  W.isEndSystem.exists_isSobolevPiece_univ.imp' _ fun _ => F.imaginaryForms.isEmbedded

/-- The linearised equations at a far cut of an end, if the family is cylindrical from the start. -/
private theorem isSplitting_operator_after [Finite κ] [FiniteDimensional ℝ Λ]
    (hA : F.theory.IsField A) (hA₂ : (N k).bundle.cylinder.theory.IsField A₂)
    (hA' : ∀ᶠ r in atTop, F.theory.IsField (A' r))
    (h₁ : ∀ᶠ r : Ioi (0 : ℝ) in atTop, ∀ x,
      lateTimeOn W.time (fun k => (W.toEnd k).toEnd) {k} x < 7 / 4 * r → A' r x = A x)
    (h₂ : ∀ᶠ r : Ioi (0 : ℝ) in atTop, ∀ p : ℝ × (N k).Slice,
      lateTime (2 + -ε k * p.1) < 7 / 4 * r → A' r ((W.endNeck k r.2).right p) = A₂ p) :
    IsSplitting atTop (W.pieces k) (fun r => P.operator l (A' r))
      ((P.operator l A).prodMap (((N k).family Unit).operator () A₂)) := by
  have := OrbifoldSpace.sigmaCompactSpace_quotient I X
  have h1 := LongNeck.isSplitting_operator (m := fun _ => l) (m' := l) (m'' := ())
    (fun r : Ioi (0 : ℝ) => isHalfProblem_left hP k r.2) (fun r => isHalfProblem_right hP k r.2)
    (map_val_Ioi_atTop 0).le (isSlicewise_left hP k) (isSlicewise_right k)
    (fun _ => W.exists_isEmbedded) W.exists_isEmbedded (N k).cylinder.exists_isEmbedded hA' hA hA₂
    tendsto_const_nhds tendsto_const_nhds h₁ h₂
  have h2 : W.pieces k = fun r : Ioi (0 : ℝ) => (W.endNeck k r.2).pieces (ImaginaryForm 4)
      (isHalfProblem_left hP k r.2).isIdentification_imaginaryForms
      (isHalfProblem_right hP k r.2).isIdentification_imaginaryForms :=
    funext fun r => ((W.isEndSystem.neck k r.2).pieces_late _ _ _).symm
  rw [h2]
  exact h1

end After

variable [T2Space X]

/-- Operators which split far out on the later end split far out on the end. -/
private theorem isSplitting_of_late (hR : 0 ≤ R)
    {U U' : Ioi (0 : ℝ) → F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume}
    {S : F.imaginaryForms.jets × (N k).bundle.cylinder.imaginaryForms.jets →L[ℝ]
      Lp (ImaginaryForm 4) 2 T.volume × Lp (ImaginaryForm 4) 2 (N k).frame.cylinder.volume}
    (h : IsSplitting atTop ((W.late hR).pieces k) U S)
    (hU : ∀ r r' : Ioi (0 : ℝ), (r' : ℝ) = r + R / 2 → U' r' = U r) :
    IsSplitting atTop (W.pieces k) U' S :=
  W.isEndSystem.isSplitting_of_later (Φ := fun k => (W.toEnd k).toEnd) (k := k)
    (F' := (N k).bundle.cylinder.imaginaryForms) hR
    (fun c => ((N k).bundle.toMetricBundle.isIdentification_translate c).forms.restrict _ _)
    ((W.endAt k).isIdentification.forms.restrict _ _)
    (((W.late hR).endAt k).isIdentification.forms.restrict _ _) h hU

variable [Finite κ] [FiniteDimensional ℝ Λ] (hP : P.IsCylindrical W)
include hP

/-- **The limits at an end** of the linearised equations at a connection which is constant far out
on this end. -/
theorem isSplitting_constant (hA : F.theory.IsField A) (hb : (N k).bundle.IsConnection b)
    (h : ∀ t y, R < ε k * t → A ((W.endAt k).map (t, y)) = liftForm (b y)) (l : Λ) :
    IsSplitting atTop (W.pieces k) (fun _ => P.operator l A) ((P.operator l A).prodMap
      (((N k).family Unit).operator () fun p => liftForm (b p.2))) := by
  obtain ⟨R₀, hP, hR₀⟩ := (hP.eventually.and (eventually_ge_atTop 0)).exists
  refine isSplitting_of_late hR₀ (isSplitting_operator_after (hP.late hR₀) hA
    (SliceDatum.isField_constant hb) (.of_forall fun _ => hA) (.of_forall fun _ _ _ => rfl) ?_)
    fun _ _ _ => rfl
  filter_upwards [Tendsto.eventually_gt_atTop (map_val_Ioi_atTop 0).le (4 * R)] with r hr p hp
  refine apply_right (W := W.late hR₀) r.2 hr (fun t y ht => ?_) hp
  refine h (t + ε k * R₀) y ?_
  rw [mul_add, ← mul_assoc, W.sign_mul_self, one_mul]
  linarith

/-- **The linearised equations split at a far cut of an end** at connections which are equal to `A`
before the cut and to the connection `A₂` over the cylinder after it. -/
theorem isSplitting_operator (hA : F.theory.IsField A)
    (hA₂ : (N k).bundle.cylinder.theory.IsField A₂) (hA' : ∀ᶠ r in atTop, F.theory.IsField (A' r))
    (h₁ : ∀ᶠ r : Ioi (0 : ℝ) in atTop, ∀ x, (∀ p : ℝ × (N k).Slice, 0 < ε k * p.1 →
      (W.endAt k).map p = x → ε k * p.1 < 15 / 8 * r) → A' r x = A x)
    (h₂ : ∀ᶠ r : Ioi (0 : ℝ) in atTop, ∀ p : ℝ × (N k).Slice, r / 4 < ε k * p.1 →
      A' r ((W.endAt k).map p) = A₂ (p.1 - ε k * (2 * r + 3), p.2)) (l : Λ) :
    IsSplitting atTop (W.pieces k) (fun r => P.operator l (A' r))
      ((P.operator l A).prodMap (((N k).family Unit).operator () A₂)) := by
  obtain ⟨R, hP, hR⟩ := (hP.eventually.and (eventually_ge_atTop 0)).exists
  let B (r : Ioi (0 : ℝ)) : Ioi (0 : ℝ) :=
    ⟨r + R / 2, mem_Ioi.2 (lt_add_of_lt_of_nonneg r.2 (div_nonneg hR zero_le_two))⟩
  refine isSplitting_of_late hR (isSplitting_operator_after (A' := fun r => A' (B r)) (hP.late hR)
    hA hA₂ (eventually_add hA' hR) ?_ ?_) fun r r' h => ?_
  · filter_upwards [eventually_add h₁ hR, eventually_ge_atTop (⟨24 + R, by
      simp only [mem_Ioi]
      positivity⟩ : Ioi (0 : ℝ))] with r h1 hr x hx
    have hr' : 24 + R ≤ r.1 := hr
    refine h1 x fun p hp hpx => ?_
    subst hpx
    rcases le_or_gt (ε k * p.1) (R + 3) with h2 | h2
    · exact h2.trans_lt (by linarith)
    · have h3 : (W.endAt k).map p = ((W.late hR).endAt k).map (p.1 - ε k * R, p.2) := by
        rw [late_map, sub_add_cancel]
      have h4 : ε k * (p.1 - ε k * R) = ε k * p.1 - R := by
        linear_combination -R * W.sign_mul_self k
      have h5 := ((W.late hR).isEndSystem.lateTimeOn_map (S := {k}) rfl
        (p := (p.1 - ε k * R, p.2)) ((((W.late hR).endAt k).mem_source_map _).2 (by
          rw [h4]
          linarith))).trans (lateTime_of_ge (by
            change 2 ≤ ε k * (p.1 - ε k * R) - 1
            rw [h4]
            linarith))
      change _ = ε k * (p.1 - ε k * R) - 1 - 2 at h5
      rw [h3] at hx
      have h6 := h5.symm.trans_lt hx
      rw [h4] at h6
      change ε k * p.1 < 15 / 8 * (r + R / 2)
      linarith
  · filter_upwards [eventually_add h₂ hR] with r h1 p hp
    have h2 : ((W.late hR).endNeck k r.2).right p =
        (W.endAt k).map (p.1 + ε k * (2 * r + 3) + ε k * R, p.2) := rfl
    have hr : 0 < r.1 := r.2
    rw [lateTime_lt_iff (by positivity)] at hp
    have h3 : ε k * (p.1 + ε k * (2 * r + 3) + ε k * R) = ε k * p.1 + (2 * r + 3) + R := by
      linear_combination (2 * r.1 + 3 + R) * W.sign_mul_self k
    rw [h2, h1 _ (by
      rw [h3]
      linarith)]
    refine congrArg A₂ (Prod.ext ?_ rfl)
    simp only
    ring
  · exact congrArg (P.operator l) (congrArg A' (Subtype.ext h))

/-- **A connection over the cylinder is joined to an end**: the linearised equations split. -/
theorem exists_isSplitting_joined [DecidableEq κ] (hA : A ∈ W.constant B) (l : Λ)
    (hA₂ : (N k).bundle.cylinder.theory.IsField A₂)
    (h₁ : ∀ t y, ε k * t < -R₀ → A₂ (t, y) = liftForm ((B k).1 y))
    (h₂ : ∀ t y, R₀ < ε k * t → A₂ (t, y) = liftForm (C.1 y)) :
    ∃ A' : Ioi (0 : ℝ) → X → FormSpace, (∀ r, A' r ∈ W.constant (update B k C)) ∧
      IsSplitting atTop (W.pieces k) (fun r => P.operator l (A' r))
        ((P.operator l A).prodMap (((N k).family Unit).operator () A₂)) := by
  obtain ⟨R, hP, hR⟩ := (hP.eventually.and (eventually_ge_atTop 0)).exists
  obtain ⟨g, hg, h3, m, hm⟩ := exists_joined ((constant_late hR).superset hA) hA₂ h₁ h₂
  refine ⟨fun r => g (r - R / 2), fun r => (constant_late hR).subset (hg _), isSplitting_of_late hR
    (isSplitting_operator_after (A' := fun r => g r) (hP.late hR) (isField_of_mem_constant hA) hA₂
      (.of_forall fun r => isField_of_mem_constant (hg r)) (.of_forall fun r => h3 r) ?_)
      fun r r' h => ?_⟩
  · filter_upwards [Tendsto.eventually_ge_atTop (map_val_Ioi_atTop 0).le m] with r hr p hp
    exact hm r.2 hr p hp
  · beta_reduce
    rw [h, add_sub_cancel_right]

end Splitting

end QuaternionBundle.Ends

end FurtherProofs.Orbifold
