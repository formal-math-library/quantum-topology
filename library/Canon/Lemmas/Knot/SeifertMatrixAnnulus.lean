/-
The flat annulus as an oriented surface bounded by two concentric circles.
-/
import Canon.Knot.Seifert
import Canon.Knot.Standard
import Canon.Lemmas.Knot.SeifertMatrixDisc
import Canon.Lemmas.Knot.LinkingNumber
import Canon.Lemmas.FundamentalGroup.CircleProduct
import Canon.Lemmas.Analysis.GaussLinking.Similarity

/-!
# The flat annulus between two concentric circles

The annulus `Knot.planeAnnulus` of the plane `z = 0` in `ℝ³` between the circles of radius `1/2`
and `2` is bounded by the link `Knot.annulusLink` of these two circles, the outer one run
counterclockwise and the inner one clockwise.  This file collects what the tests of Seifert
surfaces and Seifert matrices need about it, in terms that do not mention Seifert matrices:

* the annulus is smooth near its interior points (`Knot.isSurfaceAt_planeAnnulus`) and has the
  two circles as boundary curve (`Knot.isSurfaceWithEdgeAt_planeAnnulus`);
* a curve that stays in the annulus has a horizontal velocity, and at a boundary point its
  velocity does not point out of the annulus (`Knot.planeAnnulus_velocity`);
* polar coordinates identify the annulus with the product of the circle and the unit interval
  (`Knot.annulusHomeomorph`), so its abelianised fundamental group is free of rank one on the
  class of the unit circle (`Knot.annulusBasis`, `Knot.exists_representsLoop_annulusCore`,
  `Knot.eq_one_of_basis_planeAnnulus`);
* a closed curve in the plane `z = 0` has linking number `0` with its vertical translates
  (`Knot.curveLinkingNumber_add_vertical`).
-/

open scoped Manifold ContDiff Topology

noncomputable section

namespace Knot

/-- The flat annulus of the plane `z = 0` in `ℝ³` between the circles of radius `1/2` and `2`
about the origin. -/
def planeAnnulus : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | x 2 = 0 ∧ 1 / 4 ≤ x 0 ^ 2 + x 1 ^ 2 ∧ x 0 ^ 2 + x 1 ^ 2 ≤ 4}

/-- Membership in the flat annulus, spelled out. -/
theorem mem_planeAnnulus {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ planeAnnulus ↔ x 2 = 0 ∧ 1 / 4 ≤ x 0 ^ 2 + x 1 ^ 2 ∧ x 0 ^ 2 + x 1 ^ 2 ≤ 4 := Iff.rfl

/-! ### The two boundary circles -/

/-- The two boundary circles of the flat annulus, with the directions they get as the boundary of
the annulus seen from above: the outer circle `t ↦ (2 cos t, 2 sin t, 0)` runs counterclockwise,
the inner circle `t ↦ (cos t / 2, -sin t / 2, 0)` clockwise. -/
def annulusCurve (i : Fin 2) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  if i = 0 then (2 : ℝ) • unknotCurve t else (1 / 2 : ℝ) • unknotCurve (-t)

/-- The outer circle in coordinates. -/
theorem annulusCurve_zero (t : ℝ) :
    annulusCurve 0 t = !₂[2 * Real.cos t, 2 * Real.sin t, 0] := by
  ext j
  fin_cases j <;> simp [annulusCurve, unknotCurve]

/-- The inner circle in coordinates. -/
theorem annulusCurve_one (t : ℝ) :
    annulusCurve 1 t = !₂[Real.cos t / 2, -(Real.sin t / 2), 0] := by
  ext j
  fin_cases j <;> simp [annulusCurve, unknotCurve] <;> ring

/-- The velocity of the outer circle at `t` is `(-2 sin t, 2 cos t, 0)`. -/
theorem hasDerivAt_annulusCurve_zero (t : ℝ) :
    HasDerivAt (annulusCurve 0)
      (!₂[-(2 * Real.sin t), 2 * Real.cos t, 0] : EuclideanSpace ℝ (Fin 3)) t := by
  have h := (hasDerivAt_unknotCurve t).const_smul (2 : ℝ)
  have e : (2 : ℝ) • (!₂[-Real.sin t, Real.cos t, 0] : EuclideanSpace ℝ (Fin 3)) =
      !₂[-(2 * Real.sin t), 2 * Real.cos t, 0] := by
    ext j
    fin_cases j <;> simp
  rw [e] at h
  exact h

/-- The velocity of the inner circle at `t` is `(-sin t / 2, -cos t / 2, 0)`. -/
theorem hasDerivAt_annulusCurve_one (t : ℝ) :
    HasDerivAt (annulusCurve 1)
      (!₂[-(Real.sin t / 2), -(Real.cos t / 2), 0] : EuclideanSpace ℝ (Fin 3)) t := by
  have h1 : HasDerivAt (fun s : ℝ => unknotCurve (-s))
      ((-1 : ℝ) • (!₂[-Real.sin (-t), Real.cos (-t), 0] : EuclideanSpace ℝ (Fin 3))) t :=
    (hasDerivAt_unknotCurve (-t)).scomp t (hasDerivAt_neg t)
  have h := h1.const_smul (1 / 2 : ℝ)
  have e : (1 / 2 : ℝ) • ((-1 : ℝ) • (!₂[-Real.sin (-t), Real.cos (-t), 0] :
      EuclideanSpace ℝ (Fin 3))) = !₂[-(Real.sin t / 2), -(Real.cos t / 2), 0] := by
    ext j
    fin_cases j <;> simp <;> ring
  rw [e] at h
  exact h

/-- The two boundary circles are smooth curves. -/
theorem contDiff_annulusCurve (i : Fin 2) : ContDiff ℝ ∞ (annulusCurve i) := by
  fin_cases i
  · exact contDiff_unknotCurve.const_smul (2 : ℝ)
  · exact (contDiff_unknotCurve.comp contDiff_neg).const_smul (1 / 2 : ℝ)

/-- The two boundary circles have period `2π`. -/
theorem periodic_annulusCurve (i : Fin 2) : Function.Periodic (annulusCurve i) (2 * Real.pi) := by
  intro t
  fin_cases i
  · show (2 : ℝ) • unknotCurve (t + 2 * Real.pi) = (2 : ℝ) • unknotCurve t
    rw [periodic_unknotCurve t]
  · show (1 / 2 : ℝ) • unknotCurve (-(t + 2 * Real.pi)) = (1 / 2 : ℝ) • unknotCurve (-t)
    rw [neg_add, ← sub_eq_add_neg, periodic_unknotCurve.sub_eq]

/-- The velocity of the two boundary circles vanishes nowhere. -/
theorem deriv_annulusCurve_ne_zero (i : Fin 2) (t : ℝ) : deriv (annulusCurve i) t ≠ 0 := by
  have hcs := Real.cos_sq_add_sin_sq t
  fin_cases i
  · show deriv (annulusCurve 0) t ≠ 0
    rw [(hasDerivAt_annulusCurve_zero t).deriv]
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
    simp at h0 h1
    rw [h0, h1] at hcs
    norm_num at hcs
  · show deriv (annulusCurve 1) t ≠ 0
    rw [(hasDerivAt_annulusCurve_one t).deriv]
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
    simp at h0 h1
    rw [h0, h1] at hcs
    norm_num at hcs

/-- The squared distance of the points of the two circles from the axis. -/
theorem annulusCurve_sq (i : Fin 2) (t : ℝ) :
    annulusCurve i t 0 ^ 2 + annulusCurve i t 1 ^ 2 = if i = 0 then 4 else 1 / 4 := by
  fin_cases i
  · have := Real.cos_sq_add_sin_sq t
    simp [annulusCurve_zero]
    nlinarith
  · have := Real.cos_sq_add_sin_sq t
    simp [annulusCurve_one]
    nlinarith

/-- The two boundary circles are disjoint, and each is injective modulo its period. -/
theorem annulusCurve_injective {i j : Fin 2} {s t : ℝ} (h : annulusCurve i s = annulusCurve j t) :
    i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  have hsq : (if i = 0 then (4 : ℝ) else 1 / 4) = if j = 0 then 4 else 1 / 4 := by
    rw [← annulusCurve_sq i s, ← annulusCurve_sq j t, h]
  fin_cases i <;> fin_cases j
  · refine ⟨rfl, ?_⟩
    have h' : (2 : ℝ) • unknotCurve s = (2 : ℝ) • unknotCurve t := h
    exact unknotCurve_injective (smul_right_injective _ (two_ne_zero) h')
  · norm_num at hsq
  · norm_num at hsq
  · refine ⟨rfl, ?_⟩
    have h' : (1 / 2 : ℝ) • unknotCurve (-s) = (1 / 2 : ℝ) • unknotCurve (-t) := h
    obtain ⟨k, hk⟩ := unknotCurve_injective (smul_right_injective _ (by norm_num) h')
    refine ⟨-k, ?_⟩
    push_cast
    linarith

/-- The link formed by the two boundary circles of the flat annulus, directed as the boundary of
the annulus seen from above. -/
def annulusLink : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2 :=
  Link.ofContDiff annulusCurve contDiff_annulusCurve periodic_annulusCurve
    deriv_annulusCurve_ne_zero (fun _ _ _ _ h => annulusCurve_injective h)

/-- The components of the link of the two boundary circles are these circles. -/
theorem annulusLink_apply (i : Fin 2) (t : ℝ) : annulusLink i t = annulusCurve i t := rfl

/-- The image of the link of the two boundary circles: the points of the plane `z = 0` at
distance `2` or `1/2` from the origin. -/
theorem carrier_annulusLink : annulusLink.carrier =
    {x | x 2 = 0 ∧ (x 0 ^ 2 + x 1 ^ 2 = 4 ∨ x 0 ^ 2 + x 1 ^ 2 = 1 / 4)} := by
  ext x
  simp only [Link.carrier, Set.mem_iUnion, Set.mem_range, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨i, t, rfl⟩
    have h := annulusCurve_sq i t
    refine ⟨?_, ?_⟩
    · fin_cases i
      · show annulusCurve 0 t 2 = 0
        simp [annulusCurve_zero]
      · show annulusCurve 1 t 2 = 0
        simp [annulusCurve_one]
    · fin_cases i
      · exact Or.inl h
      · exact Or.inr h
  · rintro ⟨h2, h | h⟩
    · have hm : (1 / 2 : ℝ) • x ∈ planeCircle := by
        refine ⟨?_, ?_⟩
        · simp only [PiLp.smul_apply, smul_eq_mul]
          nlinarith
        · simp [h2]
      rw [← range_unknotCurve] at hm
      obtain ⟨t, ht⟩ := hm
      refine ⟨0, t, ?_⟩
      show (2 : ℝ) • unknotCurve t = x
      rw [ht, smul_smul]
      norm_num
    · have hm : (2 : ℝ) • x ∈ planeCircle := by
        refine ⟨?_, ?_⟩
        · simp only [PiLp.smul_apply, smul_eq_mul]
          nlinarith
        · simp [h2]
      rw [← range_unknotCurve] at hm
      obtain ⟨t, ht⟩ := hm
      refine ⟨1, -t, ?_⟩
      show (1 / 2 : ℝ) • unknotCurve (- -t) = x
      rw [neg_neg, ht, smul_smul]
      norm_num

/-! ### The annulus as a surface with boundary -/

/-- The function `(x² + y² - 1/4) (4 - x² - y²)`, positive exactly between the two circles. -/
theorem contMDiff_annulusEdge :
    ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun x : EuclideanSpace ℝ (Fin 3) =>
      (x 0 ^ 2 + x 1 ^ 2 - 1 / 4) * (4 - (x 0 ^ 2 + x 1 ^ 2)) := by
  have h0 : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 3) => x 0 :=
    (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
  have h1 : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 3) => x 1 :=
    (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
  exact ((((h0.pow 2).add (h1.pow 2)).sub contDiff_const).mul
    (contDiff_const.sub ((h0.pow 2).add (h1.pow 2)))).contMDiff

/-- The differential of the function `(x² + y² - 1/4) (4 - x² - y²)`. -/
theorem mfderiv_annulusEdge (p v : EuclideanSpace ℝ (Fin 3)) :
    mfderiv (𝓡 3) 𝓘(ℝ) (fun x : EuclideanSpace ℝ (Fin 3) =>
      (x 0 ^ 2 + x 1 ^ 2 - 1 / 4) * (4 - (x 0 ^ 2 + x 1 ^ 2))) p v =
      (2 * (p 0 * v 0 + p 1 * v 1) * (17 / 4 - 2 * (p 0 ^ 2 + p 1 ^ 2)) : ℝ) := by
  have h0 := ((EuclideanSpace.proj (0 : Fin 3) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt (x := p)).pow 2
  have h1 := ((EuclideanSpace.proj (1 : Fin 3) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt (x := p)).pow 2
  have h := ((h0.add h1).sub (hasFDerivAt_const (1 / 4 : ℝ) p)).mul
    ((hasFDerivAt_const (4 : ℝ) p).sub (h0.add h1))
  rw [mfderiv_eq_fderiv]
  refine (congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => L v) h.fderiv).trans ?_
  simp
  ring

/-- The product `(u - 1/4) (4 - u)` is non-negative exactly for `1/4 ≤ u ≤ 4`. -/
theorem annulusEdge_nonneg_iff (u : ℝ) : 0 ≤ (u - 1 / 4) * (4 - u) ↔ 1 / 4 ≤ u ∧ u ≤ 4 := by
  constructor
  · intro h
    constructor <;> nlinarith
  · rintro ⟨h1, h2⟩
    exact mul_nonneg (by linarith) (by linarith)

/-- The product `(u - 1/4) (4 - u)` vanishes exactly for `u = 4` and `u = 1/4`. -/
theorem annulusEdge_eq_zero_iff (u : ℝ) : (u - 1 / 4) * (4 - u) = 0 ↔ u = 4 ∨ u = 1 / 4 := by
  rw [mul_eq_zero]
  constructor
  · rintro (h | h)
    · exact Or.inr (by linarith)
    · exact Or.inl (by linarith)
  · rintro (h | h)
    · exact Or.inr (by linarith)
    · exact Or.inl (by linarith)

/-- Near a point off its two boundary circles, the flat annulus is a smooth surface. -/
theorem isSurfaceAt_planeAnnulus {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ planeAnnulus \ annulusLink.carrier) : IsSurfaceAt planeAnnulus p := by
  rw [carrier_annulusLink] at hp
  obtain ⟨⟨hp2, hp1, hp4⟩, hpc⟩ := hp
  have hp1' : 1 / 4 < p 0 ^ 2 + p 1 ^ 2 :=
    lt_of_le_of_ne hp1 fun h => hpc ⟨hp2, Or.inr h.symm⟩
  have hp4' : p 0 ^ 2 + p 1 ^ 2 < 4 := lt_of_le_of_ne hp4 fun h => hpc ⟨hp2, Or.inl h⟩
  refine isSurfaceAt_of_levelSet
    (U := {x : EuclideanSpace ℝ (Fin 3) | 1 / 4 < x 0 ^ 2 + x 1 ^ 2 ∧ x 0 ^ 2 + x 1 ^ 2 < 4})
    (f := fun x : EuclideanSpace ℝ (Fin 3) => x 2) ?_
    (show p ∈ {x : EuclideanSpace ℝ (Fin 3) | 1 / 4 < x 0 ^ 2 + x 1 ^ 2 ∧
      x 0 ^ 2 + x 1 ^ 2 < 4} from ⟨hp1', hp4'⟩)
    contMDiff_coord_two.contMDiffOn ?_ ?_
  · have h0 : Continuous fun x : EuclideanSpace ℝ (Fin 3) => x 0 ^ 2 + x 1 ^ 2 := by fun_prop
    exact (isOpen_lt continuous_const h0).inter (isOpen_lt h0 continuous_const)
  · intro h
    have h2 := mfderiv_coord_two p (EuclideanSpace.single 2 1)
    have h3 : (EuclideanSpace.single (2 : Fin 3) (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) 2 = 1 := by
      simp
    rw [h, h3] at h2
    have h4 : (0 : ℝ) = 1 := h2
    exact zero_ne_one h4
  · ext x
    simp only [Set.mem_inter_iff, mem_planeAnnulus, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨h2, -, -⟩, h1⟩
      exact ⟨h2, h1⟩
    · rintro ⟨h2, h1⟩
      exact ⟨⟨h2, h1.1.le, h1.2.le⟩, h1⟩

/-- Near a point of its boundary circles, the flat annulus is a smooth surface with these circles
as boundary curve. -/
theorem isSurfaceWithEdgeAt_planeAnnulus {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ annulusLink.carrier) :
    IsSurfaceWithEdgeAt planeAnnulus annulusLink.carrier p := by
  rw [carrier_annulusLink] at hp ⊢
  obtain ⟨-, hp1⟩ := hp
  refine isSurfaceWithEdgeAt_of_levelSet (U := Set.univ)
    (f := fun x : EuclideanSpace ℝ (Fin 3) => x 2)
    (h := fun x : EuclideanSpace ℝ (Fin 3) =>
      (x 0 ^ 2 + x 1 ^ 2 - 1 / 4) * (4 - (x 0 ^ 2 + x 1 ^ 2)))
    (v := (EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 3)))
    (w := (!₂[p 0, p 1, 0] : EuclideanSpace ℝ (Fin 3)))
    isOpen_univ (Set.mem_univ p) contMDiff_coord_two.contMDiffOn contMDiff_annulusEdge.contMDiffOn
    ?_ ?_ ?_ ?_ ?_
  · have h3 : (EuclideanSpace.single (2 : Fin 3) (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) 2 = 1 := by
      simp
    rw [mfderiv_coord_two, h3]
    exact one_ne_zero (α := ℝ)
  · rw [mfderiv_coord_two]
    rfl
  · rw [mfderiv_annulusEdge]
    have e0 : (!₂[p 0, p 1, 0] : EuclideanSpace ℝ (Fin 3)) 0 = p 0 := rfl
    have e1 : (!₂[p 0, p 1, 0] : EuclideanSpace ℝ (Fin 3)) 1 = p 1 := rfl
    rw [e0, e1]
    have e : p 0 * p 0 + p 1 * p 1 = p 0 ^ 2 + p 1 ^ 2 := by ring
    rw [e]
    intro hh
    have hh' : 2 * (p 0 ^ 2 + p 1 ^ 2) * (17 / 4 - 2 * (p 0 ^ 2 + p 1 ^ 2)) = (0 : ℝ) := hh
    rcases hp1 with h | h <;> rw [h] at hh' <;> norm_num at hh'
  · ext x
    simp only [Set.mem_inter_iff, mem_planeAnnulus, Set.mem_ofPred_eq, Set.mem_univ, and_true,
      annulusEdge_nonneg_iff]
  · ext x
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_univ, and_true,
      annulusEdge_eq_zero_iff]

/-! ### Curves in the annulus and the vertical normal field -/

/-- If a real function has a one-sided derivative at `0` and does not exceed its value at `0`
afterwards, then that derivative is not positive. -/
theorem nonpos_of_hasDerivWithinAt_Ici {g : ℝ → ℝ} {g' : ℝ}
    (h : HasDerivWithinAt g g' (Set.Ici 0) 0) (hg : ∀ s, 0 ≤ s → g s ≤ g 0) : g' ≤ 0 := by
  have h2 := (hasDerivWithinAt_iff_tendsto_slope' (Set.self_notMem_Ioi)).mp h.Ioi_of_Ici
  refine le_of_tendsto h2 ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs' : (0 : ℝ) < s := hs
  rw [slope_def_field]
  apply div_nonpos_of_nonpos_of_nonneg _ (by linarith)
  linarith [hg s hs'.le]

/-- For a curve that stays in the flat annulus from time `0` on, with velocity `w` at time `0`:
the velocity is orthogonal to the vertical vector `(0, 0, c)`, and if the curve starts at the
point `annulusLink i t` of a boundary circle then the determinant of `w`, `(0, 0, c)` and the
velocity of that circle is `c` times a non-negative number. -/
theorem planeAnnulus_velocity {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {w : EuclideanSpace ℝ (Fin 3)}
    (hγ : ∀ s, 0 ≤ s → γ s ∈ planeAnnulus) (hw : HasDerivWithinAt γ w (Set.Ici 0) 0) (c : ℝ) :
    inner ℝ (EuclideanSpace.single (2 : Fin 3) c) w = 0 ∧
      ∀ (i : Fin 2) (t : ℝ), γ 0 = annulusLink i t →
        ∃ d : ℝ, 0 ≤ d ∧ (Matrix.of ![w.ofLp, (EuclideanSpace.single (2 : Fin 3) c).ofLp,
          (deriv (annulusLink i) t).ofLp]).det = c * d := by
  have hc : ∀ i : Fin 3, HasDerivWithinAt (fun s => γ s i) (w i) (Set.Ici 0) 0 := fun i =>
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
      |>.comp_hasDerivWithinAt (0 : ℝ) hw
  have hw2 : w 2 = 0 := by
    have h2 : HasDerivWithinAt (fun s => γ s 2) 0 (Set.Ici 0) 0 :=
      (hasDerivWithinAt_const (0 : ℝ) (Set.Ici (0 : ℝ)) (0 : ℝ)).congr
        (fun s hs => (hγ s hs).1) (hγ 0 le_rfl).1
    exact (uniqueDiffOn_Ici (0 : ℝ) 0 Set.self_mem_Ici).eq_deriv _ (hc 2) h2
  have h1 : HasDerivWithinAt (fun s => γ s 0 ^ 2 + γ s 1 ^ 2)
      (2 * γ 0 0 ^ 1 * w 0 + 2 * γ 0 1 ^ 1 * w 1) (Set.Ici 0) 0 :=
    ((hc 0).pow 2).add ((hc 1).pow 2)
  refine ⟨by rw [inner_single_two, hw2, mul_zero], fun i t h0 => ?_⟩
  have hsq := annulusCurve_sq i t
  rw [← annulusLink_apply, ← h0] at hsq
  fin_cases i
  · have h0' : γ 0 = annulusCurve 0 t := h0
    have hle : 2 * γ 0 0 ^ 1 * w 0 + 2 * γ 0 1 ^ 1 * w 1 ≤ 0 := by
      refine nonpos_of_hasDerivWithinAt_Ici h1 fun s hs => ?_
      have := (hγ s hs).2.2
      have hsq' : γ 0 0 ^ 2 + γ 0 1 ^ 2 = 4 := hsq
      linarith
    refine ⟨-(γ 0 0 * w 0 + γ 0 1 * w 1), by linarith, ?_⟩
    have hd : deriv (annulusLink 0) t =
        (!₂[-(2 * Real.sin t), 2 * Real.cos t, 0] : EuclideanSpace ℝ (Fin 3)) :=
      (hasDerivAt_annulusCurve_zero t).deriv
    show (Matrix.of ![w.ofLp, (EuclideanSpace.single (2 : Fin 3) c).ofLp,
      (deriv (annulusLink 0) t).ofLp]).det = _
    rw [hd, Matrix.det_fin_three, h0', annulusCurve_zero]
    simp
    ring
  · have h0' : γ 0 = annulusCurve 1 t := h0
    have hle : -(2 * γ 0 0 ^ 1 * w 0 + 2 * γ 0 1 ^ 1 * w 1) ≤ 0 := by
      refine nonpos_of_hasDerivWithinAt_Ici (g := fun s => -(γ s 0 ^ 2 + γ s 1 ^ 2)) h1.neg
        fun s hs => ?_
      have := (hγ s hs).2.1
      have hsq' : γ 0 0 ^ 2 + γ 0 1 ^ 2 = 1 / 4 := hsq
      simp only
      linarith
    refine ⟨γ 0 0 * w 0 + γ 0 1 * w 1, by linarith, ?_⟩
    have hd : deriv (annulusLink 1) t =
        (!₂[-(Real.sin t / 2), -(Real.cos t / 2), 0] : EuclideanSpace ℝ (Fin 3)) :=
      (hasDerivAt_annulusCurve_one t).deriv
    show (Matrix.of ![w.ofLp, (EuclideanSpace.single (2 : Fin 3) c).ofLp,
      (deriv (annulusLink 1) t).ofLp]).det = _
    rw [hd, Matrix.det_fin_three, h0', annulusCurve_one]
    simp
    ring

/-- The curve `s ↦ (1 + exp (-s), 0, 0)`, which runs from the outer boundary circle into the
flat annulus. -/
def inwardCurve (s : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (1 + Real.exp (-s)) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)

/-- The inward curve stays in the flat annulus from time `0` on. -/
theorem inwardCurve_mem_planeAnnulus (s : ℝ) (hs : 0 ≤ s) : inwardCurve s ∈ planeAnnulus := by
  have h1 : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h0 : 0 < Real.exp (-s) := Real.exp_pos _
  refine ⟨by simp [inwardCurve], ?_, ?_⟩
  · simp [inwardCurve]
    nlinarith
  · simp [inwardCurve]
    nlinarith

/-- The inward curve starts at the point `(2, 0, 0)` of the outer circle. -/
theorem inwardCurve_zero : inwardCurve 0 = annulusLink 0 0 := by
  rw [annulusLink_apply, annulusCurve_zero]
  ext j
  fin_cases j
  · simp [inwardCurve]
    norm_num
  · simp [inwardCurve]
  · simp [inwardCurve]

/-- The inward curve starts with velocity `(-1, 0, 0)`. -/
theorem hasDerivWithinAt_inwardCurve :
    HasDerivWithinAt inwardCurve (-EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) (Set.Ici 0) 0 := by
  have h : HasDerivAt (fun s : ℝ => 1 + Real.exp (-s)) (-1) 0 := by
    have := ((hasDerivAt_neg (0 : ℝ)).exp).const_add 1
    simpa using this
  have h3 : HasDerivWithinAt
      (fun s : ℝ => (1 + Real.exp (-s)) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
      ((-1 : ℝ) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) (Set.Ici 0) 0 :=
    (h.smul_const _).hasDerivWithinAt
  rw [neg_one_smul] at h3
  exact h3

/-- The determinant of the inward vector `(-1, 0, 0)`, the vertical vector `(0, 0, c)` and the
velocity of the outer circle at its point `(2, 0, 0)` is `2 c`. -/
theorem det_inwardCurve (c : ℝ) :
    (Matrix.of ![(-EuclideanSpace.single (0 : Fin 3) (1 : ℝ)).ofLp,
      (EuclideanSpace.single (2 : Fin 3) c).ofLp, (deriv (annulusLink 0) 0).ofLp]).det = 2 * c := by
  have hd : deriv (annulusLink 0) 0 =
      (!₂[-(2 * Real.sin 0), 2 * Real.cos 0, 0] : EuclideanSpace ℝ (Fin 3)) :=
    (hasDerivAt_annulusCurve_zero 0).deriv
  rw [hd, Matrix.det_fin_three]
  simp
  ring

/-! ### Polar coordinates -/

/-- The polar parametrisation of the flat annulus: the point of the circle `z` and the number
`u ∈ [0, 1]` go to the point at distance `1/2 + 3u/2` from the origin in the direction `z`. -/
def annulusParam (q : Circle × unitInterval) : planeAnnulus :=
  ⟨!₂[(1 / 2 + 3 / 2 * (q.2 : ℝ)) * (q.1 : ℂ).re, (1 / 2 + 3 / 2 * (q.2 : ℝ)) * (q.1 : ℂ).im, 0],
    by
      have h1 : (q.1 : ℂ).re ^ 2 + (q.1 : ℂ).im ^ 2 = 1 := by
        have := Circle.normSq_coe q.1
        rw [Complex.normSq_apply] at this
        nlinarith
      have h2 : (0 : ℝ) ≤ q.2 := q.2.2.1
      have h3 : (q.2 : ℝ) ≤ 1 := q.2.2.2
      have e : ((1 / 2 + 3 / 2 * (q.2 : ℝ)) * (q.1 : ℂ).re) ^ 2 +
          ((1 / 2 + 3 / 2 * (q.2 : ℝ)) * (q.1 : ℂ).im) ^ 2 = (1 / 2 + 3 / 2 * (q.2 : ℝ)) ^ 2 := by
        linear_combination (1 / 2 + 3 / 2 * (q.2 : ℝ)) ^ 2 * h1
      refine ⟨rfl, ?_, ?_⟩
      · show 1 / 4 ≤ ((1 / 2 + 3 / 2 * (q.2 : ℝ)) * (q.1 : ℂ).re) ^ 2 +
          ((1 / 2 + 3 / 2 * (q.2 : ℝ)) * (q.1 : ℂ).im) ^ 2
        rw [e]
        nlinarith
      · show ((1 / 2 + 3 / 2 * (q.2 : ℝ)) * (q.1 : ℂ).re) ^ 2 +
          ((1 / 2 + 3 / 2 * (q.2 : ℝ)) * (q.1 : ℂ).im) ^ 2 ≤ 4
        rw [e]
        nlinarith⟩

/-- The polar parametrisation in coordinates. -/
theorem annulusParam_coe (q : Circle × unitInterval) :
    (annulusParam q : EuclideanSpace ℝ (Fin 3)) =
      !₂[(1 / 2 + 3 / 2 * (q.2 : ℝ)) * (q.1 : ℂ).re,
        (1 / 2 + 3 / 2 * (q.2 : ℝ)) * (q.1 : ℂ).im, 0] :=
  rfl

/-- The polar parametrisation is continuous. -/
theorem continuous_annulusParam : Continuous annulusParam := by
  refine Continuous.subtype_mk ?_ _
  fun_prop

/-- The polar parametrisation is injective. -/
theorem annulusParam_injective : Function.Injective annulusParam := by
  rintro ⟨z, u⟩ ⟨z', u'⟩ h
  have h' := congrArg (Subtype.val) h
  rw [annulusParam_coe, annulusParam_coe] at h'
  have h0 : (1 / 2 + 3 / 2 * (u : ℝ)) * (z : ℂ).re = (1 / 2 + 3 / 2 * (u' : ℝ)) * (z' : ℂ).re := by
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h'
  have h1 : (1 / 2 + 3 / 2 * (u : ℝ)) * (z : ℂ).im = (1 / 2 + 3 / 2 * (u' : ℝ)) * (z' : ℂ).im := by
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h'
  have hz : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
    have := Circle.normSq_coe z
    rw [Complex.normSq_apply] at this
    nlinarith
  have hz' : (z' : ℂ).re ^ 2 + (z' : ℂ).im ^ 2 = 1 := by
    have := Circle.normSq_coe z'
    rw [Complex.normSq_apply] at this
    nlinarith
  have hu : (0 : ℝ) ≤ u := u.2.1
  have hu' : (0 : ℝ) ≤ u' := u'.2.1
  have hsq : (1 / 2 + 3 / 2 * (u : ℝ)) ^ 2 = (1 / 2 + 3 / 2 * (u' : ℝ)) ^ 2 := by
    have e1 : (1 / 2 + 3 / 2 * (u : ℝ)) ^ 2 = ((1 / 2 + 3 / 2 * (u : ℝ)) * (z : ℂ).re) ^ 2 +
        ((1 / 2 + 3 / 2 * (u : ℝ)) * (z : ℂ).im) ^ 2 := by
      linear_combination -(1 / 2 + 3 / 2 * (u : ℝ)) ^ 2 * hz
    have e2 : (1 / 2 + 3 / 2 * (u' : ℝ)) ^ 2 = ((1 / 2 + 3 / 2 * (u' : ℝ)) * (z' : ℂ).re) ^ 2 +
        ((1 / 2 + 3 / 2 * (u' : ℝ)) * (z' : ℂ).im) ^ 2 := by
      linear_combination -(1 / 2 + 3 / 2 * (u' : ℝ)) ^ 2 * hz'
    rw [e1, e2, h0, h1]
  have hρ : (1 / 2 + 3 / 2 * (u : ℝ)) = 1 / 2 + 3 / 2 * (u' : ℝ) :=
    (sq_eq_sq₀ (by linarith) (by linarith)).1 hsq
  have hpos : (0 : ℝ) < 1 / 2 + 3 / 2 * (u : ℝ) := by linarith
  have huu : (u : ℝ) = u' := by linarith
  rw [← hρ] at h0 h1
  have hre : (z : ℂ).re = (z' : ℂ).re := mul_left_cancel₀ hpos.ne' h0
  have him : (z : ℂ).im = (z' : ℂ).im := mul_left_cancel₀ hpos.ne' h1
  exact Prod.ext (Circle.ext (Complex.ext hre him)) (Subtype.ext huu)

/-- The polar parametrisation reaches every point of the flat annulus. -/
theorem annulusParam_surjective : Function.Surjective annulusParam := by
  rintro ⟨x, hx2, hx1, hx4⟩
  set r : ℝ := Real.sqrt (x 0 ^ 2 + x 1 ^ 2) with hr
  have hr2 : r ^ 2 = x 0 ^ 2 + x 1 ^ 2 := Real.sq_sqrt (by positivity)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr1 : 1 / 2 ≤ r := by nlinarith
  have hr4 : r ≤ 2 := by nlinarith
  have hm : (1 / r : ℝ) • x ∈ planeCircle := by
    refine ⟨?_, by simp [hx2]⟩
    simp only [PiLp.smul_apply, smul_eq_mul]
    have hr' : r ≠ 0 := by linarith
    field_simp
    linarith
  rw [← range_unknotCurve] at hm
  obtain ⟨t, ht⟩ := hm
  refine ⟨(Circle.exp t, ⟨(r - 1 / 2) * (2 / 3), by constructor <;> nlinarith⟩), ?_⟩
  apply Subtype.ext
  rw [annulusParam_coe]
  have hre : ((Circle.exp t : Circle) : ℂ).re = Real.cos t := by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
  have him : ((Circle.exp t : Circle) : ℂ).im = Real.sin t := by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
  have hx : x = r • unknotCurve t := by
    rw [ht, smul_smul, mul_one_div_cancel (by linarith : r ≠ 0), one_smul]
  have hρ : 1 / 2 + 3 / 2 * ((r - 1 / 2) * (2 / 3)) = r := by ring
  simp only [hre, him, hρ]
  rw [hx]
  ext j
  fin_cases j <;> simp [unknotCurve]

/-- The flat annulus is homeomorphic to the product of the circle and the unit interval, by polar
coordinates. -/
def annulusHomeomorph : planeAnnulus ≃ₜ Circle × unitInterval :=
  (Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective annulusParam ⟨annulusParam_injective, annulusParam_surjective⟩)
    continuous_annulusParam).symm

/-- The polar coordinates of a point given by the polar parametrisation. -/
theorem annulusHomeomorph_param (q : Circle × unitInterval) :
    annulusHomeomorph (annulusParam q) = q :=
  (Equiv.ofBijective annulusParam
    ⟨annulusParam_injective, annulusParam_surjective⟩).symm_apply_apply q

/-- The unit circle of the plane `z = 0`, as a closed curve in the flat annulus. -/
def annulusCore : C(Circle, planeAnnulus) :=
  ⟨fun z => annulusParam (z, ⟨1 / 3, by constructor <;> norm_num⟩),
    continuous_annulusParam.comp (by fun_prop)⟩

/-- The unit circle in the flat annulus is the curve `t ↦ (cos t, sin t, 0)`. -/
theorem annulusCore_exp (t : ℝ) :
    (annulusCore (Circle.exp t) : EuclideanSpace ℝ (Fin 3)) = unknotCurve t := by
  show (annulusParam (Circle.exp t, ⟨1 / 3, _⟩) : EuclideanSpace ℝ (Fin 3)) = unknotCurve t
  rw [annulusParam_coe]
  have hre : ((Circle.exp t : Circle) : ℂ).re = Real.cos t := by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
  have him : ((Circle.exp t : Circle) : ℂ).im = Real.sin t := by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
  simp only [hre, him]
  ext j
  fin_cases j <;> simp [unknotCurve] <;> norm_num

/-- In polar coordinates the unit circle runs once around the annulus. -/
theorem degree_annulusCore :
    Circle.degree ((ContinuousMap.fst.comp
      (annulusHomeomorph : C(planeAnnulus, Circle × unitInterval))).comp annulusCore) = 1 := by
  have e : (ContinuousMap.fst.comp
      (annulusHomeomorph : C(planeAnnulus, Circle × unitInterval))).comp annulusCore =
      ContinuousMap.id Circle := by
    ext z
    show ((annulusHomeomorph (annulusParam (z, _))).1 : ℂ) = z
    rw [annulusHomeomorph_param]
  rw [e, Circle.degree_id]

/-- The unit interval is simply connected. -/
theorem simplyConnectedSpace_unitInterval : SimplyConnectedSpace unitInterval := by
  have : ContractibleSpace unitInterval :=
    (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  infer_instance

/-- The abelianised fundamental group of the flat annulus has a basis with one element, the class
of the unit circle. -/
def annulusBasis (x₀ : planeAnnulus) :
    Module.Basis (Fin 1) ℤ (Additive (Abelianization (FundamentalGroup planeAnnulus x₀))) :=
  haveI := simplyConnectedSpace_unitInterval
  FundamentalGroup.circleProdBasis annulusHomeomorph x₀

/-- The element of the basis `annulusBasis` is the class of an element of the fundamental group
that represents the unit circle. -/
theorem exists_representsLoop_annulusCore (x₀ : planeAnnulus) (i : Fin 1) :
    ∃ g : FundamentalGroup planeAnnulus x₀, FundamentalGroup.RepresentsLoop g annulusCore ∧
      annulusBasis x₀ i = Additive.ofMul (Abelianization.of g) :=
  haveI := simplyConnectedSpace_unitInterval
  FundamentalGroup.exists_representsLoop_circleProdBasis annulusHomeomorph x₀ annulusCore
    degree_annulusCore i

/-- Every basis of the abelianised fundamental group of the flat annulus has one element. -/
theorem eq_one_of_basis_planeAnnulus {x₀ : planeAnnulus} {r : ℕ}
    (b : Module.Basis (Fin r) ℤ (Additive (Abelianization (FundamentalGroup planeAnnulus x₀)))) :
    r = 1 :=
  haveI := simplyConnectedSpace_unitInterval
  FundamentalGroup.eq_one_of_basis_circleProd annulusHomeomorph b

/-! ### Linking with a vertical translate -/

/-- The Gauss linking integral does not change when both curves are translated by the same
vector. -/
theorem linkingIntegral_add_const (c₁ c₂ : ℝ → EuclideanSpace ℝ (Fin 3))
    (v : EuclideanSpace ℝ (Fin 3)) :
    linkingIntegral (fun s => c₁ s + v) (fun t => c₂ t + v) = linkingIntegral c₁ c₂ := by
  unfold linkingIntegral
  simp only [map_add]
  exact GaussLinking.gaussLinking_add_const _ _ _ _

/-- A closed curve in the plane `z = 0` has Gauss linking integral `0` with each of its vertical
translates: the reflection in the plane `z = 0` followed by a translation exchanges the curve and
its translate and changes the sign of the integral. -/
theorem linkingIntegral_add_vertical {c : ℝ → EuclideanSpace ℝ (Fin 3)} (hc : ContDiff ℝ 1 c)
    (h0 : ∀ t, c t 2 = 0) {ε : ℝ} (hε : ε ≠ 0) :
    linkingIntegral c (fun t => c t + ε • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) = 0 := by
  set e : EuclideanSpace ℝ (Fin 3) := ε • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) with he
  have he2 : e 2 = ε := by simp [he]
  have he0 : e 0 = 0 := by simp [he]
  have he1 : e 1 = 0 := by simp [he]
  have h1 := linkingIntegral_mirror c (fun t => c t + e)
  have e1 : (fun s => (!₂[c s 0, c s 1, -c s 2] : EuclideanSpace ℝ (Fin 3))) = c := by
    funext s
    ext j
    fin_cases j <;> simp [h0 s]
  have e2 : (fun t => (!₂[(c t + e) 0, (c t + e) 1, -(c t + e) 2] : EuclideanSpace ℝ (Fin 3))) =
      fun t => c t - e := by
    funext t
    ext j
    fin_cases j <;> simp [h0 t, he0, he1, he2]
  rw [e1, e2] at h1
  have h2 := linkingIntegral_add_const c (fun t => c t - e) e
  simp only [sub_add_cancel] at h2
  have hne : ∀ s t, c s + e ≠ c t := fun s t h => by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h
    simp [h0 s, h0 t, he2] at this
    exact hε this
  have h3 := linkingIntegral_symm (c₁ := fun s => c s + e) (c₂ := c)
    (hc.add contDiff_const) hc hne
  have h4 : linkingIntegral (fun s => c s + e) (fun t => c t) =
      linkingIntegral (fun s => c s + e) c := rfl
  linarith

/-- A closed curve in the plane `z = 0` has linking number `0` with each of its vertical
translates. -/
theorem curveLinkingNumber_add_vertical {c : ℝ → EuclideanSpace ℝ (Fin 3)} (hc : ContDiff ℝ 1 c)
    (h0 : ∀ t, c t 2 = 0) {ε : ℝ} (hε : ε ≠ 0) :
    curveLinkingNumber c (fun t => c t + ε • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) = 0 :=
  Link.curveLinkingNumber_eq_of_linkingIntegral_eq (m := 0)
    (by rw [linkingIntegral_add_vertical hc h0 hε]; simp)

end Knot
