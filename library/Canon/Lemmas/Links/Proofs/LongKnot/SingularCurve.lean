/-
Singular long knots recorded by their plane projection and their height.
-/
import Canon.Lemmas.GaussDiagram.Descending.Heights
import Canon.Lemmas.GaussDiagram.Formula.SingularOrder
import Canon.Published.LongKnot.SingularIsotopy.Witnesses.Branches
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Singular long knots as plane curves with a height

A singular long knot in space is the same as its projection to the plane of the first two
coordinates together with its height and the parameters of its double points, provided that the
projected velocities at each double point are linearly independent. This condition, with the signs
of the double points, is not part of the notion of a singular long knot.

* `Published.Links.SingularCurve.curve`: the projection and the height of a singular long knot.
* `Published.Links.SingularCurve.exists_isSingularLong_iff`: the curves which arise in this way.
* `Published.Links.SingularCurve.singularIsotopic_of_isotopic`: families of projections and heights
  are isotopies. The converse is `Published.Links.SingularIsotopy.isotopic_iff`.
-/

open Descending Knot Published.LongKnot Set

open scoped ContDiff

namespace Published.Links.SingularCurve

variable {k : ℕ} {ε : Fin k → ℝ} {K K' K'' : SingularLongKnot k}

/-- The singular long knot `K` as a plane curve with a height. -/
def curve (K : SingularLongKnot k) : LongCurve k where
  times :=
    { L := fun i => K.branch i true
      R := fun i => K.branch i false
      lt := K.branch_lt'
      mono := K.branch_strictMono'
      R_ne_L := fun _ _ h => by simpa using (K.branch_injective' _ _ _ _ h).2
      R_injective := fun _ _ h => (K.branch_injective' _ _ _ _ h).1 }
  proj t := (K.toFun t 0, K.toFun t 1)
  height t := K.toFun t 2

/-- The oriented area spanned by the projected velocities of the first and the second branch at the
`i`-th double point. -/
noncomputable def area (K : SingularLongKnot k) (i : Fin k) : ℝ :=
  det2 (deriv (curve K).proj (K.branch i true)) (deriv (curve K).proj (K.branch i false))

/-- The double points of `K` have, in the projection, the signs of `ε`. -/
def HasSigns (ε : Fin k → ℝ) (K : SingularLongKnot k) : Prop :=
  ∀ i, 0 < ε i * area K i

/-- The coordinates of the velocity of a curve in space. -/
theorem hasDerivAt_apply {f : ℝ → EuclideanSpace ℝ (Fin 3)} {f' : EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (h : HasDerivAt f f' t) (i : Fin 3) : HasDerivAt (fun t => f t i) (f' i) t :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t h

/-- The velocity of the projection. -/
theorem deriv_proj (K : SingularLongKnot k) (t : ℝ) :
    deriv (curve K).proj t = (deriv K.toFun t 0, deriv K.toFun t 1) :=
  have h := (K.contDiff'.differentiable (by simp) t).hasDerivAt
  HasDerivAt.deriv (HasDerivAt.prodMk (hasDerivAt_apply h 0) (hasDerivAt_apply h 1))

/-- The velocity of the height. -/
theorem deriv_height (K : SingularLongKnot k) (t : ℝ) :
    deriv (curve K).height t = deriv K.toFun t 2 :=
  (hasDerivAt_apply (K.contDiff'.differentiable (by simp) t).hasDerivAt 2).deriv

/-- A singular long knot is determined by its projection and its height. -/
theorem curve_injective (h : curve K = curve K') : K = K' := by
  refine SingularLongKnot.ext_toFun (funext fun t => ?_)
  have h1 := congrFun (congrArg LongCurve.proj h) t
  have h2 := congrFun (congrArg LongCurve.height h) t
  ext i
  fin_cases i
  · exact congrArg Prod.fst h1
  · exact congrArg Prod.snd h1
  · exact h2

/-- The projection and the height of a singular long knot with the signs `ε`. -/
theorem isSingularLong_curve {M : ℝ} (h : HasSigns ε K) (hb : ∀ j b, |K.branch j b| < M)
    (hM : 0 < M) (hl : ∀ t, M ≤ |t| → K.toFun t = LongKnot.line t) :
    IsSingularLong ε M (curve K) where
  contDiff_proj := ((contDiff_euclidean (𝕜 := ℝ)).1 K.contDiff' 0).prodMk
    ((contDiff_euclidean (𝕜 := ℝ)).1 K.contDiff' 1)
  contDiff_height := (contDiff_euclidean (𝕜 := ℝ)).1 K.contDiff' 2
  within := ⟨hM, fun i => ⟨(abs_lt.1 (hb i true)).1, (abs_lt.1 (hb i false)).2⟩⟩
  eq_axis t ht := by simp [curve, hl t ht, LongKnot.line]
  eq_pair i := by simp [curve, apply_branch]
  sign_pos := h
  unique t s hp hz := by
    have he : K.toFun t = K.toFun s := by
      ext i
      fin_cases i
      · exact congrArg Prod.fst hp
      · exact congrArg Prod.snd hp
      · exact hz
    refine ((K.eq_iff' t s).1 he).imp_right fun ⟨j, b, ht, hs⟩ => ⟨j, ?_⟩
    cases b
    · exact Or.inr ⟨ht, hs⟩
    · exact Or.inl ⟨ht, hs⟩
  deriv_ne_zero t := by
    rw [deriv_proj, deriv_height, ← not_and_or]
    refine fun h => K.deriv_ne_zero' t ?_
    ext i
    fin_cases i
    · exact congrArg Prod.fst h.1
    · exact congrArg Prod.snd h.1
    · exact h.2

/-- A plane curve with a height and double points with the signs `ε` is a singular long knot. -/
theorem exists_curve_eq {M : ℝ} {γ : LongCurve k} (h : IsSingularLong ε M γ) :
    ∃ K : SingularLongKnot k, curve K = γ := by
  let f (t : ℝ) : EuclideanSpace ℝ (Fin 3) := !₂[(γ.proj t).1, (γ.proj t).2, γ.height t]
  have hf : ContDiff ℝ ∞ f := by
    refine (contDiff_euclidean (𝕜 := ℝ)).2 fun i => ?_
    fin_cases i
    · exact contDiff_fst.comp h.contDiff_proj
    · exact contDiff_snd.comp h.contDiff_proj
    · exact h.contDiff_height
  have hd (t : ℝ) := (hf.differentiable (by simp) t).hasDerivAt
  have hp (t : ℝ) : deriv γ.proj t = (deriv f t 0, deriv f t 1) :=
    HasDerivAt.deriv (HasDerivAt.prodMk (hasDerivAt_apply (hd t) 0) (hasDerivAt_apply (hd t) 1))
  have hz (t : ℝ) : deriv γ.height t = deriv f t 2 := (hasDerivAt_apply (hd t) 2).deriv
  refine ⟨⟨f, fun i b => bif b then γ.times.L i else γ.times.R i, hf, fun t e => ?_,
    fun s t => ⟨fun e => ?_, ?_⟩, fun j b j' b' e => ?_, γ.times.lt, γ.times.mono, fun j => ?_, M,
    fun t ht => ?_⟩, rfl⟩
  · have := h.deriv_ne_zero t
    simp [hp, hz, e] at this
  · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) e
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) e
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) e
    refine (h.unique s t (Prod.ext h0 h1) h2).imp_right fun ⟨j, hj⟩ => ⟨j, ?_⟩
    exact hj.elim (fun hj => ⟨true, hj⟩) fun hj => ⟨false, hj⟩
  · rintro (rfl | ⟨j, b, rfl, rfl⟩)
    · rfl
    · cases b <;> simp [f, h.eq_pair j]
  · cases b <;> cases b'
    · exact ⟨γ.times.R_injective e, rfl⟩
    · exact absurd e (γ.times.R_ne_L j j')
    · exact absurd e.symm (γ.times.R_ne_L j' j)
    · exact ⟨γ.times.mono.injective e, rfl⟩
  · refine LinearIndependent.pair_iff.2 fun a b e => ?_
    have hs := right_ne_zero_of_mul (h.sign_pos j).ne'
    rw [hp, hp] at hs
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) e
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) e
    simp only [cond_true, cond_false, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      PiLp.zero_apply] at h0 h1
    constructor <;> refine (mul_eq_zero.1 ?_).resolve_right hs <;> simp only [det2]
    · linear_combination deriv f (γ.times.R j) 1 * h0 - deriv f (γ.times.R j) 0 * h1
    · linear_combination deriv f (γ.times.L j) 0 * h1 - deriv f (γ.times.L j) 1 * h0
  · obtain ⟨h1, h2⟩ := h.eq_axis t ht
    simp [f, h1, h2, LongKnot.line]

/-- A plane curve with a height is a singular long knot whose double points have the signs `ε` in
the projection exactly when it comes from one. -/
theorem exists_isSingularLong_iff {γ : LongCurve k} :
    (∃ M, IsSingularLong ε M γ) ↔ ∃ K, HasSigns ε K ∧ curve K = γ := by
  constructor
  · rintro ⟨M, h⟩
    obtain ⟨K, rfl⟩ := exists_curve_eq h
    exact ⟨K, h.sign_pos, rfl⟩
  · rintro ⟨K, hK, rfl⟩
    obtain ⟨R, hR⟩ := K.eq_line'
    obtain ⟨B, hB⟩ := Finite.bddAbove_range fun p : Fin k × Bool => |K.branch p.1 p.2|
    exact ⟨max R (|B| + 1), isSingularLong_curve hK (fun j b => lt_max_of_lt_right
      (((hB ⟨(j, b), rfl⟩).trans (le_abs_self B)).trans_lt (lt_add_one _)))
      (lt_max_of_lt_right (by positivity)) fun t ht => hR t (le_of_max_le_left ht)⟩

/-- Isotopy of singular long knots is symmetric. -/
theorem singularIsotopic_symm (h : SingularIsotopic K K') : SingularIsotopic K' K := by
  obtain ⟨F, hF, ⟨R, hR⟩, rfl, rfl⟩ := h
  exact ⟨fun u => F (1 - u), hF.comp (f := fun p : ℝ × ℝ => (1 - p.1, p.2))
    ((contDiff_const.sub contDiff_fst).prodMk contDiff_snd), ⟨R, fun u => hR _⟩, by simp, by simp⟩

/-- Isotopy of singular long knots is transitive: two families are run through one after the other,
with a pause between them. -/
theorem singularIsotopic_trans (h : SingularIsotopic K K') (h' : SingularIsotopic K' K'') :
    SingularIsotopic K K'' := by
  obtain ⟨F, hF, ⟨R, hR⟩, rfl, rfl⟩ := h
  obtain ⟨G, hG, ⟨S, hS⟩, hG0, rfl⟩ := h'
  let σ := Real.smoothTransition
  have hσ : ContDiff ℝ ∞ σ := Real.smoothTransition.contDiff
  let P (p : ℝ × ℝ) := (F (σ (3 * p.1))).toFun p.2
  let Q (p : ℝ × ℝ) := (G (σ (3 * p.1 - 2))).toFun p.2
  have hP : ContDiff ℝ ∞ P := hF.comp (f := fun p : ℝ × ℝ => (σ (3 * p.1), p.2))
    ((hσ.comp (contDiff_const.mul contDiff_fst)).prodMk contDiff_snd)
  have hQ : ContDiff ℝ ∞ Q := hG.comp (f := fun p : ℝ × ℝ => (σ (3 * p.1 - 2), p.2))
    ((hσ.comp ((contDiff_const.mul contDiff_fst).sub contDiff_const)).prodMk contDiff_snd)
  have hPQ (u : ℝ) (h1 : 1 / 3 < u) (h2 : u < 2 / 3) : F (σ (3 * u)) = G (σ (3 * u - 2)) := by
    rw [show σ (3 * u) = 1 from Real.smoothTransition.one_of_one_le (by linarith),
      show σ (3 * u - 2) = 0 from Real.smoothTransition.zero_of_nonpos (by linarith), hG0]
  refine ⟨fun u => if u ≤ 1 / 2 then F (σ (3 * u)) else G (σ (3 * u - 2)),
    contDiff_iff_contDiffAt.2 fun p => ?_, ⟨max R S, fun u t ht => ?_⟩, ?_, ?_⟩
  · rcases lt_or_ge p.1 (2 / 3) with hp | hp
    · refine hP.contDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [continuousAt_fst.eventually_lt continuousAt_const hp] with q hq
      split_ifs with h
      · rfl
      · rw [← hPQ q.1 (by linarith) hq]
    · refine hQ.contDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [continuousAt_const.eventually_lt continuousAt_fst
        (show 1 / 2 < p.1 by linarith)] with q hq
      rw [if_neg (not_le.2 hq)]
  · dsimp only
    split_ifs
    · exact hR _ t (le_of_max_le_left ht)
    · exact hS _ t (le_of_max_le_right ht)
  · simp [σ]
  · norm_num [σ]

/-- The ends of a smooth family of plane curves with heights which are singular long knots are
isotopic. -/
theorem exists_singularIsotopic_of_longJoined {γ γ' : LongCurve k} (h : LongJoined ε γ γ') :
    ∃ K K', HasSigns ε K ∧ HasSigns ε K' ∧ curve K = γ ∧ curve K' = γ' ∧
      SingularIsotopic K K' := by
  obtain ⟨M, Γ, h, rfl, rfl⟩ := h
  choose F hF using fun u => exists_curve_eq (h.isSingularLong u)
  have hs (u : ℝ) : HasSigns ε (F u) := by
    have := (h.isSingularLong u).sign_pos
    rwa [← hF] at this
  refine ⟨F 0, F 1, hs 0, hs 1, hF 0, hF 1, F, (contDiff_euclidean (𝕜 := ℝ)).2 fun i => ?_, ⟨M,
    fun u t ht => ?_⟩, rfl, rfl⟩
  · have h1 := h.contDiff_proj
    have h2 := h.contDiff_height
    simp only [← hF] at h1 h2
    fin_cases i
    · exact contDiff_fst.comp h1
    · exact contDiff_snd.comp h1
    · exact h2
  · obtain ⟨h1, h2⟩ := (h.isSingularLong u).eq_axis t ht
    rw [← hF] at h1 h2
    ext i
    fin_cases i
    · exact congrArg Prod.fst h1
    · exact congrArg Prod.snd h1
    · exact h2

/-- Plane curves with heights which are isotopic as singular long knots with the signs `ε` are equal
or come from isotopic singular long knots. -/
theorem singularIsotopic_of_isotopic {γ γ' : LongCurve k} (h : Isotopic ε γ γ') :
    γ = γ' ∨ ∃ K K', HasSigns ε K ∧ HasSigns ε K' ∧ curve K = γ ∧ curve K' = γ' ∧
      SingularIsotopic K K' := by
  induction h with
  | rel _ _ h => exact Or.inr (exists_singularIsotopic_of_longJoined h)
  | refl => exact Or.inl rfl
  | symm _ _ _ h =>
    obtain rfl | ⟨K, K', hK, hK', h1, h2, h⟩ := h
    · exact Or.inl rfl
    · exact Or.inr ⟨K', K, hK', hK, h2, h1, singularIsotopic_symm h⟩
  | trans _ _ _ _ _ h h' =>
    obtain rfl | ⟨K, K', hK, hK', h1, h2, h⟩ := h
    · exact h'
    · obtain rfl | ⟨L, L', hL, hL', h3, h4, h'⟩ := h'
      · exact Or.inr ⟨K, K', hK, hK', h1, h2, h⟩
      · obtain rfl := curve_injective (h2.trans h3.symm)
        exact Or.inr ⟨K, L', hK, hL', h1, h4, singularIsotopic_trans h h'⟩

end Published.Links.SingularCurve
