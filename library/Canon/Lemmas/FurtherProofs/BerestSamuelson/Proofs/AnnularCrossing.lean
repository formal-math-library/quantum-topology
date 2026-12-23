/-
The crossing of a strand in a thickened annulus with a ring over it, and its smoothings.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.MeridianLinks
import Canon.Lemmas.FurtherProofs.BerestSamuelson.Proofs.AnnularStrand

/-!
# The crossing of a strand and a ring in a thickened annulus

A straight strand in a thickened annulus and a ring over it cross once. In coordinates in which the
ring is raised over the crossing they are the model of a crossing. Each smoothing joins them to one
curve, which runs up the strand, once round the annulus along the ring and on. That curve is given
by one formula: the sum of its angle and its position is the parameter.

## Main definitions

* `Canon.Skein.crossingMap`: the coordinates at the crossing.
* `Canon.Skein.joinedPoint`: the framed points of the joined curve.

## Main results

* `Canon.Skein.IsAnnularChart.strand_union_ring`: the strand and the ring form a crossing.
* `Canon.Skein.IsAnnularChart.image_joinedPoint`: its smoothings are the joined curves.
-/

open scoped Manifold ContDiff
open Set Function Module Bundle

noncomputable section

namespace Canon.Skein

open Encircling (upperArc lowerArc)

/-! ### The chart at the crossing -/

/-- Coordinates at the crossing of the ring at the height `1 / 32` over the strand at the height
zero, in which the ring is raised and the strand is straight. -/
def crossingMap (q : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[Torus.squash (q 0) / 8, q 1 / 8, 1 / 32 + (q 2 - bend (q 0 ^ 2)) / 2]

theorem exists_hasFDerivAt_crossingMap (q : EuclideanSpace ℝ (Fin 3)) :
    ∃ D : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3),
      HasFDerivAt crossingMap D q ∧ D vertical = (1 / 2 : ℝ) • vertical ∧
        0 < LinearMap.det D.toLinearMap := by
  have hp : ∀ i, HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) => q i)
      (EuclideanSpace.proj (𝕜 := ℝ) i) q := fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
  have hb := ((contDiff_bend.comp (contDiff_id.pow 2)).differentiable (by simp) (q 0)).hasDerivAt
  have hs := (Torus.contDiff_squash.differentiable (by simp) (q 0)).hasDerivAt
  have h := ((((hs.comp_hasFDerivAt q (hp 0)).mul_const (1 / 8)).smul_const
    (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))).add (((hp 1).mul_const (1 / 8)).smul_const
    (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)))).add
    (((((hp 2).sub (hb.comp_hasFDerivAt q (hp 0))).mul_const (1 / 2)).const_add (1 / 32)).smul_const
      (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)))
  refine ⟨_, h.congr_of_eventuallyEq (.of_forall fun p => ?_), ?_, ?_⟩
  · ext i
    fin_cases i <;> simp [crossingMap] <;> ring
  · ext i
    fin_cases i <;> simp [vertical]
  · rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
    simp [LinearMap.toMatrix_apply]
    linarith [Torus.deriv_squash_pos (q 0)]

theorem contDiff_crossingMap : ContDiff ℝ ∞ crossingMap := by
  have hs := Torus.contDiff_squash
  have hb := contDiff_bend
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i <;> simp [crossingMap] <;> fun_prop

theorem injective_crossingMap : Injective crossingMap := by
  intro p q h
  have h0 : Torus.squash (p 0) / 8 = Torus.squash (q 0) / 8 :=
    congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
  have h1 : p 1 / 8 = q 1 / 8 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
  have h2 : 1 / 32 + (p 2 - bend (p 0 ^ 2)) / 2 = 1 / 32 + (q 2 - bend (q 0 ^ 2)) / 2 :=
    congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h
  have h3 := Torus.squash_injective (a₁ := p 0) (a₂ := q 0) (by linarith)
  rw [h3] at h2
  ext i
  fin_cases i
  exacts [h3, by show p 1 = q 1; linarith, by show p 2 = q 2; linarith]

/-! ### The joined curve -/

/-- The angle along the curve that runs up the strand, once along the ring and on. -/
def joinedAngle (σ : ℝ) : ℝ := (upperArc (8 * σ + 4) - upperArc (8 * σ - 4)) / 8

/-- The position along that curve. -/
def joinedPos (σ : ℝ) : ℝ := (lowerArc (8 * σ + 4) + upperArc (8 * σ - 4)) / 8

/-- The height along that curve. -/
def joinedHeight (σ : ℝ) : ℝ :=
  1 / 32 - (bend (upperArc (8 * σ + 4) ^ 2) + bend (lowerArc (8 * σ - 4) ^ 2)) / 2

theorem joinedAngle_add_joinedPos (σ : ℝ) : joinedAngle σ + joinedPos σ = σ + 1 / 2 := by
  have := Encircling.upperArc_add_lowerArc (8 * σ + 4)
  rw [joinedAngle, joinedPos]
  linarith

/-- The first half of the curve turns from the strand into the ring. -/
theorem joined_of_nonpos {u : ℝ} (hu : u ≤ 4) : joinedAngle ((u - 4) / 8) = upperArc u / 8 ∧
    joinedPos ((u - 4) / 8) = lowerArc u / 8 ∧
    joinedHeight ((u - 4) / 8) = 1 / 32 - bend (upperArc u ^ 2) / 2 := by
  obtain ⟨h1, h2⟩ := Encircling.arcs_of_le_neg_half (u := u - 8) (by linarith)
  have h3 : 8 * ((u - 4) / 8) + 4 = u := by ring
  have h4 : 8 * ((u - 4) / 8) - 4 = u - 8 := by ring
  rw [joinedAngle, joinedPos, joinedHeight, h3, h4, h1, h2,
    bend_eq_zero (s := (u - 8) ^ 2) (by nlinarith)]
  simp

/-- The second half of the curve turns from the ring into the strand. -/
theorem joined_of_nonneg {u : ℝ} (hu : -4 ≤ u) : joinedAngle ((u + 4) / 8) = lowerArc u / 8 + 1 ∧
    joinedPos ((u + 4) / 8) = upperArc u / 8 ∧
    joinedHeight ((u + 4) / 8) = 1 / 32 - bend (lowerArc u ^ 2) / 2 := by
  obtain ⟨h1, h2⟩ := Encircling.arcs_of_half_le (u := u + 8) (by linarith)
  have h3 : 8 * ((u + 4) / 8) + 4 = u + 8 := by ring
  have h4 : 8 * ((u + 4) / 8) - 4 = u := by ring
  have h5 := Encircling.upperArc_add_lowerArc u
  rw [joinedAngle, joinedPos, joinedHeight, h3, h4, h1, h2,
    bend_eq_zero (s := (u + 8) ^ 2) (by nlinarith)]
  refine ⟨by linarith, by simp, by simp⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : ManifoldOrientation I M} {P : EuclideanSpace ℝ (Fin 3) → M}

namespace IsAnnularChart

theorem isPositiveEmbedding_crossing (hP : IsAnnularChart o P) :
    IsPositiveEmbedding o (P ∘ crossingMap) := by
  refine isPositiveEmbedding_of_isOrientationPreserving
    (hP.smooth.comp contDiff_crossingMap.contMDiff) (fun p q h => ?_)
    (hP.positive.comp (fun q => ?_) (hP.smooth.mdifferentiable (by simp))
      (contDiff_crossingMap.contMDiff.mdifferentiable (n := ∞) (by simp)))
  · obtain ⟨k, hk⟩ := hP.injective _ _ h
    have h0 : Torus.squash (q 0) / 8 = Torus.squash (p 0) / 8 + k := by
      simpa [crossingMap] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) hk
    have h1 := abs_lt.1 (Torus.squash_abs_lt (p 0))
    have h2 := abs_lt.1 (Torus.squash_abs_lt (q 0))
    have h3 : (k : ℝ) < 1 := by linarith
    have h4 : (-1 : ℝ) < k := by linarith
    obtain rfl : k = 0 := by
      have h3 : k < 1 := by exact_mod_cast h3
      have h4 : -1 < k := by exact_mod_cast h4
      omega
    refine injective_crossingMap (hk.trans ?_).symm
    ext i
    simp
  · obtain ⟨D, hD, -, h⟩ := exists_hasFDerivAt_crossingMap q
    show PreservesOrientation _ (euclideanOrientation 3) (euclideanOrientation 3)
    rwa [preservesOrientation_self_iff_det_pos, Skein.Closure.differential_eq_fderiv, hD.fderiv]


/-- The points of the annulus in the box of the crossing. -/
theorem mem_image_crossingMap (hP : IsAnnularChart o P) {x s h : ℝ}
    (hh : h ∈ Icc (0 : ℝ) (1 / 32)) :
    P !₂[x, s, h] ∈ (P ∘ crossingMap) '' modelBox ↔ |s| < 1 / 8 ∧ ∃ k : ℤ, |x + k| < 1 / 8 := by
  constructor
  · rintro ⟨p, hp, e⟩
    obtain ⟨k, hk⟩ := hP.injective _ _ e
    have h0 : x = Torus.squash (p 0) / 8 + k := by
      simpa [crossingMap] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) hk
    have h1 : s = p 1 / 8 := by
      simpa [crossingMap] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) hk
    have hp0 := abs_lt.1 (hp 0)
    have hp1 := abs_lt.1 (hp 1)
    rw [Torus.squash_eq_self (hp 0).le] at h0
    refine ⟨abs_lt.2 ⟨by linarith, by linarith⟩, -k, abs_lt.2 ?_⟩
    push_cast
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hs, k, hk⟩
    have hk := abs_lt.1 hk
    have hs := abs_lt.1 hs
    have hb := bend_le ((8 * (x + k)) ^ 2)
    have hb' := bend_nonneg ((8 * (x + k)) ^ 2)
    have h0 : |8 * (x + k)| < 1 := abs_lt.2 ⟨by linarith, by linarith⟩
    refine ⟨!₂[8 * (x + k), 8 * s, 2 * (h - 1 / 32) + bend ((8 * (x + k)) ^ 2)], fun i => ?_, ?_⟩
    · have h1 : |8 * s| < 1 := abs_lt.2 ⟨by linarith, by linarith⟩
      have h2 : |2 * (h - 1 / 32) + bend ((8 * (x + k)) ^ 2)| < 1 :=
        abs_lt.2 ⟨by linarith [hh.1], by linarith [hh.2]⟩
      fin_cases i
      exacts [h0, h1, h2]
    · have hx : P !₂[x + k, s, h] = P !₂[x, s, h] :=
        congrArg TotalSpace.proj (hP.annularPoint_add_int 0 x s h k)
      refine Eq.trans (congrArg P ?_) hx
      ext i
      fin_cases i <;> simp [crossingMap, Torus.squash_eq_self h0.le]

end IsAnnularChart

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- The framed points that a vertically framed model gives at the crossing. -/
theorem localPiece_crossingMap (hP : ContMDiff (𝓡 3) I ∞ P) (S : Set (EuclideanSpace ℝ (Fin 3))) :
    localPiece (P ∘ crossingMap) S = (fun p => annularPoint I P (1 / 2) (p 0 / 8) (p 1 / 8)
      (1 / 32 + (p 2 - bend (p 0 ^ 2)) / 2)) '' (S ∩ modelBox) := by
  refine image_congr fun p hp => ?_
  obtain ⟨D, hD, hv, -⟩ := exists_hasFDerivAt_crossingMap p
  refine (tangentMap_comp_spaceFramedPoint hP hD vertical).trans ?_
  rw [hv, crossingMap, Torus.squash_eq_self (hp.2 0).le]
  rfl

theorem bend_zero_sq : bend (0 ^ 2) = 1 / 16 := by
  simp [bend, Real.smoothTransition.one_of_one_le]

variable (I) in
/-- The framed points of a strand and of a ring over it, outside the box of their crossing. -/
def farPart (P : EuclideanSpace ℝ (Fin 3) → M) : Set (TangentBundle I M) :=
  {z ∈ annularStrand I P (1 / 2) 0 ∪ annularRing I P (1 / 2) 0 (1 / 32) |
    z.proj ∉ (P ∘ crossingMap) '' modelBox}

namespace IsAnnularChart

/-- A strand and a ring over it form a crossing. -/
theorem strand_union_ring (hP : IsAnnularChart o P) :
    annularStrand I P (1 / 2) 0 ∪ annularRing I P (1 / 2) 0 (1 / 32) =
      farPart I P ∪ localPiece (P ∘ crossingMap) crossingModel := by
  rw [localPiece_crossingMap hP.smooth]
  refine subset_antisymm (fun z hz => ?_) (union_subset (fun z hz => hz.1) ?_)
  · by_cases h : z.proj ∈ (P ∘ crossingMap) '' modelBox
    · right
      rcases hz with ⟨s, -, rfl⟩ | ⟨t, rfl⟩
      · have hs := abs_lt.1 ((hP.mem_image_crossingMap (x := 0) ⟨le_rfl, by norm_num⟩).1 h).1
        have h1 : |8 * s| < 1 := abs_lt.2 ⟨by linarith, by linarith⟩
        refine ⟨!₂[0, 8 * s, 0], ⟨.inr ⟨rfl, rfl⟩, fun i => ?_⟩, ?_⟩
        · fin_cases i
          exacts [by simp, h1, by simp]
        · show annularPoint I P (1 / 2) (0 / 8) (8 * s / 8) (1 / 32 + (0 - bend (0 ^ 2)) / 2) =
            annularPoint I P (1 / 2) 0 s 0
          rw [bend_zero_sq]
          congr 1 <;> ring
      · obtain ⟨-, k, hk⟩ := (hP.mem_image_crossingMap ⟨by norm_num, le_rfl⟩).1 h
        have hk := abs_lt.1 hk
        have h1 : |8 * (t + k)| < 1 := abs_lt.2 ⟨by linarith, by linarith⟩
        have h2 : |bend ((8 * (t + k)) ^ 2)| < 1 := by
          rw [abs_of_nonneg (bend_nonneg _)]
          linarith [bend_le ((8 * (t + k)) ^ 2)]
        refine ⟨!₂[8 * (t + k), 0, bend ((8 * (t + k)) ^ 2)], ⟨.inl ⟨rfl, rfl⟩, fun i => ?_⟩, ?_⟩
        · fin_cases i
          exacts [h1, by simp, h2]
        · refine Eq.trans ?_ (hP.annularPoint_add_int (1 / 2) t 0 (1 / 32) k)
          show annularPoint I P (1 / 2) (8 * (t + k) / 8) (0 / 8)
            (1 / 32 + (bend ((8 * (t + k)) ^ 2) - bend ((8 * (t + k)) ^ 2)) / 2) = _
          congr 1 <;> ring
    · exact .inl ⟨hz, h⟩
  · rintro _ ⟨p, ⟨⟨h1, h2⟩ | ⟨h1, h2⟩, hp⟩, rfl⟩
    · refine .inr ⟨p 0 / 8, ?_⟩
      show annularPoint I P (1 / 2) (p 0 / 8) 0 (1 / 32) = _
      simp [h1, h2]
    · have h3 := abs_lt.1 (hp 1)
      refine .inl ⟨p 1 / 8, ⟨by linarith, by linarith⟩, ?_⟩
      show annularPoint I P (1 / 2) 0 (p 1 / 8) 0 = _
      simp only [h1, h2, bend_zero_sq]
      congr 1 <;> ring

end IsAnnularChart

/-- The model of a smoothing, in the quadrants that one of the two directions joins. -/
def joinedModel (ν : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | |ν * p 0 - p 1| = smoothingWidth (ν * p 0 + p 1) ∧ p 2 = 0}

theorem abs_arcs_lt {u : ℝ} (hu : |u| < 1) : |upperArc u| < 1 ∧ |lowerArc u| < 1 := by
  rcases lt_or_ge |u| (1 / 2) with h | h
  · exact Encircling.abs_arcs_lt_one h
  · rcases le_abs'.1 h with h | h
    · obtain ⟨h1, h2⟩ := Encircling.arcs_of_le_neg_half h
      rw [h1, h2]
      exact ⟨by simp, hu⟩
    · obtain ⟨h1, h2⟩ := Encircling.arcs_of_half_le h
      rw [h1, h2]
      exact ⟨hu, by simp⟩

variable (I) in
/-- The framed points of the curve that runs up the strand, once along the ring and on. -/
def joinedPoint (P : EuclideanSpace ℝ (Fin 3) → M) (ν : ℤ) (σ : ℝ) : TangentBundle I M :=
  annularPoint I P (1 / 2) (ν * joinedAngle σ) (joinedPos σ) (joinedHeight σ)

namespace IsAnnularChart

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
theorem joinedPoint_of_nonpos {ν : ℤ} {u : ℝ} (hu : u ≤ 4) : joinedPoint I P ν ((u - 4) / 8) =
    annularPoint I P (1 / 2) (ν * upperArc u / 8) (lowerArc u / 8)
      (1 / 32 - bend (upperArc u ^ 2) / 2) := by
  obtain ⟨h1, h2, h3⟩ := joined_of_nonpos hu
  rw [joinedPoint, h1, h2, h3, mul_div_assoc]

theorem joinedPoint_of_nonneg (hP : IsAnnularChart o P) {ν : ℤ} {u : ℝ} (hu : -4 ≤ u) :
    joinedPoint I P ν ((u + 4) / 8) = annularPoint I P (1 / 2) (ν * lowerArc u / 8) (upperArc u / 8)
      (1 / 32 - bend (lowerArc u ^ 2) / 2) := by
  obtain ⟨h1, h2, h3⟩ := joined_of_nonneg hu
  rw [joinedPoint, h1, h2, h3, mul_add, mul_one, hP.annularPoint_add_int, mul_div_assoc]

/-- **The smoothed crossing** is a curve that runs once round the annulus. -/
theorem image_joinedPoint (hP : IsAnnularChart o P) {ν : ℤ} (hν : ν = 1 ∨ ν = -1) :
    joinedPoint I P ν '' Ioo (-(3 / 2)) (3 / 2) =
      farPart I P ∪ localPiece (P ∘ crossingMap) (joinedModel ν) := by
  have hν2 : (ν : ℝ) * ν = 1 := by rcases hν with rfl | rfl <;> simp
  rw [localPiece_crossingMap hP.smooth]
  have key : ∀ {a b : ℝ}, |a| < 1 → |b| < 1 → |a - b| = smoothingWidth (a + b) →
      annularPoint I P (1 / 2) (ν * a / 8) (b / 8) (1 / 32 - bend (a ^ 2) / 2) ∈
        (fun p : EuclideanSpace ℝ (Fin 3) => annularPoint I P (1 / 2) (p 0 / 8) (p 1 / 8)
          (1 / 32 + (p 2 - bend (p 0 ^ 2)) / 2)) '' (joinedModel ν ∩ modelBox) := by
    intro a b ha hb h
    have h1 : (ν : ℝ) * (ν * a) = a := by rw [← mul_assoc, hν2, one_mul]
    have h2 : |(ν : ℝ) * a| < 1 := by rcases hν with rfl | rfl <;> simpa
    refine ⟨!₂[ν * a, b, 0], ⟨⟨?_, rfl⟩, fun i => ?_⟩, ?_⟩
    · show |(ν : ℝ) * (ν * a) - b| = smoothingWidth (ν * (ν * a) + b)
      rwa [h1]
    · fin_cases i
      exacts [h2, hb, by simp]
    · show annularPoint I P (1 / 2) (ν * a / 8) (b / 8) (1 / 32 + (0 - bend ((ν * a) ^ 2)) / 2) = _
      rw [mul_pow, sq (ν : ℝ), hν2, one_mul]
      congr 1
      ring
  have harc : ∀ u, |upperArc u - lowerArc u| = smoothingWidth (upperArc u + lowerArc u) := by
    intro u
    rw [Encircling.upperArc_add_lowerArc, upperArc, lowerArc,
      show (u + smoothingWidth u) / 2 - (u - smoothingWidth u) / 2 = smoothingWidth u by ring,
      abs_of_pos (smoothingWidth_pos u)]
  refine subset_antisymm ?_ ?_
  · rintro _ ⟨σ, hσ, rfl⟩
    have hfar : ∀ {u : ℝ}, u ∈ Icc (1 : ℝ) 4 ∨ u ∈ Icc (-4 : ℝ) (-1) →
        annularPoint I P (1 / 2) (ν * u / 8) 0 (1 / 32) ∈ farPart I P := by
      intro u hu
      refine ⟨.inr ⟨_, rfl⟩, fun h => ?_⟩
      obtain ⟨-, k, hk⟩ := (hP.mem_image_crossingMap ⟨by norm_num, le_rfl⟩).1 h
      have h1 : |(ν : ℝ) * u / 8| = |u| / 8 := by
        rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
        rcases hν with rfl | rfl <;> simp
      have h2 : 1 ≤ |u| ∧ |u| ≤ 4 := by
        rcases hu with hu | hu
        · rwa [abs_of_pos (by linarith [hu.1])]
        · rw [abs_of_neg (by linarith [hu.2])]
          exact ⟨by linarith [hu.2], by linarith [hu.1]⟩
      have h3 := abs_le.1 h1.le
      have h4 := abs_lt.1 hk
      have h5 : (-1 : ℝ) < k := by linarith
      have h6 : (k : ℝ) < 1 := by linarith
      obtain rfl : k = 0 := by
        have h5 : -1 < k := by exact_mod_cast h5
        have h6 : k < 1 := by exact_mod_cast h6
        omega
      rw [Int.cast_zero, add_zero, h1] at hk
      linarith
    have hfar' : ∀ {u : ℝ}, u ∈ Ioo (-8 : ℝ) 8 → 1 ≤ |u| →
        annularPoint I P (1 / 2) 0 (u / 8) 0 ∈ farPart I P := by
      intro u hu hu'
      refine ⟨.inl ⟨u / 8, ⟨by linarith [hu.1], by linarith [hu.2]⟩, rfl⟩, fun h => ?_⟩
      have h1 := ((hP.mem_image_crossingMap ⟨le_rfl, by norm_num⟩).1 h).1
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)] at h1
      linarith
    rcases le_total σ 0 with h | h
    · obtain ⟨u, rfl⟩ : ∃ u, σ = (u - 4) / 8 := ⟨8 * σ + 4, by ring⟩
      rw [joinedPoint_of_nonpos (by linarith)]
      rcases lt_or_ge |u| 1 with hu | hu
      · exact .inr (key (abs_arcs_lt hu).1 (abs_arcs_lt hu).2 (harc u))
      · left
        rcases le_abs'.1 hu with h1 | h1
        · obtain ⟨h2, h3⟩ := Encircling.arcs_of_le_neg_half (u := u) (by linarith)
          rw [h2, h3, bend_zero_sq]
          convert hfar' (u := u) ⟨by linarith [hσ.1], by linarith⟩ hu using 1
          congr 1 <;> ring
        · obtain ⟨h2, h3⟩ := Encircling.arcs_of_half_le (u := u) (by linarith)
          rw [h2, h3, bend_eq_zero (by nlinarith)]
          convert hfar (u := u) (.inl ⟨h1, by linarith⟩) using 1
          congr 1 <;> ring
    · obtain ⟨u, rfl⟩ : ∃ u, σ = (u + 4) / 8 := ⟨8 * σ - 4, by ring⟩
      rw [hP.joinedPoint_of_nonneg (by linarith)]
      rcases lt_or_ge |u| 1 with hu | hu
      · exact .inr (key (abs_arcs_lt hu).2 (abs_arcs_lt hu).1
          (by rw [abs_sub_comm, add_comm, harc]))
      · left
        rcases le_abs'.1 hu with h1 | h1
        · obtain ⟨h2, h3⟩ := Encircling.arcs_of_le_neg_half (u := u) (by linarith)
          rw [h2, h3, bend_eq_zero (by nlinarith)]
          convert hfar (u := u) (.inr ⟨by linarith, h1⟩) using 1
          congr 1 <;> ring
        · obtain ⟨h2, h3⟩ := Encircling.arcs_of_half_le (u := u) (by linarith)
          rw [h2, h3, bend_zero_sq]
          convert hfar' (u := u) ⟨by linarith, by linarith [hσ.2]⟩ hu using 1
          congr 1 <;> ring
  · have hlow : ∀ {u : ℝ}, u ∈ Ioc (-8 : ℝ) 4 →
        annularPoint I P (1 / 2) (ν * upperArc u / 8) (lowerArc u / 8)
          (1 / 32 - bend (upperArc u ^ 2) / 2) ∈ joinedPoint I P ν '' Ioo (-(3 / 2)) (3 / 2) :=
      fun {u} hu => ⟨(u - 4) / 8, ⟨by linarith [hu.1], by linarith [hu.2]⟩,
        joinedPoint_of_nonpos hu.2⟩
    have hhigh : ∀ {u : ℝ}, u ∈ Ico (-4 : ℝ) 8 →
        annularPoint I P (1 / 2) (ν * lowerArc u / 8) (upperArc u / 8)
          (1 / 32 - bend (lowerArc u ^ 2) / 2) ∈ joinedPoint I P ν '' Ioo (-(3 / 2)) (3 / 2) :=
      fun {u} hu => ⟨(u + 4) / 8, ⟨by linarith [hu.1], by linarith [hu.2]⟩,
        hP.joinedPoint_of_nonneg hu.1⟩
    refine union_subset ?_ ?_
    · rintro _ ⟨⟨s, hs, rfl⟩ | ⟨t, rfl⟩, h⟩
      · have h1 : 1 / 8 ≤ |s| := not_lt.1 fun h1 =>
          h ((hP.mem_image_crossingMap (x := 0) ⟨le_rfl, by norm_num⟩).2 ⟨h1, 0, by simp⟩)
        rcases le_abs'.1 h1 with h1 | h1
        · obtain ⟨h2, h3⟩ := Encircling.arcs_of_le_neg_half (u := 8 * s) (by linarith)
          have h4 := hlow (u := 8 * s) ⟨by linarith [hs.1], by linarith⟩
          rw [h2, h3, bend_zero_sq] at h4
          convert h4 using 1
          show annularPoint I P (1 / 2) 0 s 0 = _
          congr 1 <;> ring
        · obtain ⟨h2, h3⟩ := Encircling.arcs_of_half_le (u := 8 * s) (by linarith)
          have h4 := hhigh (u := 8 * s) ⟨by linarith, by linarith [hs.2]⟩
          rw [h2, h3, bend_zero_sq] at h4
          convert h4 using 1
          show annularPoint I P (1 / 2) 0 s 0 = _
          congr 1 <;> ring
      · have h1 : ∀ k : ℤ, 1 / 8 ≤ |ν * t + k| := fun k => not_lt.1 fun h1 => by
          refine h ((hP.mem_image_crossingMap ⟨by norm_num, le_rfl⟩).2 ⟨by norm_num, ν * k, ?_⟩)
          have h2 : t + (ν * k : ℤ) = ν * (ν * t + k) := by
            push_cast
            linear_combination -t * hν2
          rw [h2, abs_mul]
          rcases hν with rfl | rfl <;> simpa using h1
        have h2 := Int.self_sub_floor (ν * t : ℝ)
        set r := Int.fract (ν * t : ℝ)
        set m := ⌊(ν * t : ℝ)⌋
        have hr0 : 0 ≤ r := Int.fract_nonneg _
        have hr1 : r < 1 := Int.fract_lt_one _
        have h3 := h1 (-m)
        have h4 := h1 (-m - 1)
        push_cast at h3 h4
        rw [show (ν * t + -m : ℝ) = r by linarith, abs_of_nonneg hr0] at h3
        rw [show (ν * t + (-m - 1) : ℝ) = -(1 - r) by linarith, abs_neg,
          abs_of_pos (by linarith)] at h4
        show annularPoint I P (1 / 2) t 0 (1 / 32) ∈ _
        rcases le_total r (1 / 2) with h5 | h5
        · obtain ⟨h6, h7⟩ := Encircling.arcs_of_half_le (u := 8 * r) (by linarith)
          have h8 := hlow (u := 8 * r) ⟨by linarith, by linarith⟩
          rw [h6, h7, bend_eq_zero (by nlinarith)] at h8
          rw [show t = ν * (8 * r) / 8 + (ν * m : ℤ) by
            push_cast
            linear_combination -t * hν2 + ν * h2, hP.annularPoint_add_int]
          convert h8 using 1
          congr 1 <;> ring
        · obtain ⟨h6, h7⟩ := Encircling.arcs_of_le_neg_half (u := 8 * (r - 1)) (by linarith)
          have h8 := hhigh (u := 8 * (r - 1)) ⟨by linarith, by linarith⟩
          rw [h6, h7, bend_eq_zero (by nlinarith)] at h8
          rw [show t = ν * (8 * (r - 1)) / 8 + (ν * (m + 1) : ℤ) by
            push_cast
            linear_combination -t * hν2 + ν * h2, hP.annularPoint_add_int]
          convert h8 using 1
          congr 1 <;> ring
    · rintro _ ⟨p, ⟨⟨h, h2⟩, hp⟩, rfl⟩
      have h0 : |(ν : ℝ) * p 0| < 1 := by rcases hν with rfl | rfl <;> simpa using hp 0
      have h0 := abs_lt.1 h0
      have h1 := abs_lt.1 (hp 1)
      set u := (ν : ℝ) * p 0 + p 1 with hu
      have hp0 : p 0 = ν * (ν * p 0) := by linear_combination -p 0 * hν2
      have hsq : (ν * p 0 : ℝ) ^ 2 = p 0 ^ 2 := by linear_combination p 0 ^ 2 * hν2
      rcases (abs_eq (smoothingWidth_pos u).le).1 h with h3 | h3
      · have h4 : upperArc u = ν * p 0 := by rw [upperArc]; linarith
        have h5 : lowerArc u = p 1 := by rw [lowerArc]; linarith
        have h6 := hlow (u := u) ⟨by linarith, by linarith⟩
        rw [h4, h5, ← hp0, hsq] at h6
        convert h6 using 1
        simp only [h2]
        congr 1
        ring
      · have h4 : upperArc u = p 1 := by rw [upperArc]; linarith
        have h5 : lowerArc u = ν * p 0 := by rw [lowerArc]; linarith
        have h6 := hhigh (u := u) ⟨by linarith, by linarith⟩
        rw [h4, h5, ← hp0, hsq] at h6
        convert h6 using 1
        simp only [h2]
        congr 1
        ring

end IsAnnularChart

end Canon.Skein
