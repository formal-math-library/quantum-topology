import Canon.Lemmas.FurtherProofs.ReflectionComparison.StableHopf
import Canon.Lemmas.StableHomotopy.ThomPoint
import Mathlib.Analysis.Complex.Circle

/-!
# The Hopf map to the second space of the sphere spectrum

The Thom spectrum over a point is a sphere spectrum; its second space is the unit disc of `ℂ` with
its boundary collapsed, that is, the projective line.  The Hopf map `(c, a) ↦ [a : c]` of the unit
sphere of `ℂ²` is `(c, a) ↦ c ā / |a|` in these terms.

## Main results

* `FurtherProofs.ReflectionComparison.lineMap`: the second space is the projective line.
* `FurtherProofs.ReflectionComparison.hopfLoop`: the Hopf map on the cube `[0, 1]³`.
* `FurtherProofs.ReflectionComparison.homotopyGroupOf_hopfLoop_ne_one`: its class in `π_1` of the
  sphere spectrum is not trivial.
-/

open StiefelThom Kirby Topology Matrix
open scoped unitInterval ComplexConjugate

noncomputable section

namespace FurtherProofs.ReflectionComparison

/-- The sphere spectrum, as the Thom spectrum over a point. -/
abbrev pointThom : SequentialSpectrum.{0} :=
  spectrum (1 : Unit →* orthogonalGroup (Fin 0) ℝ) Unit true 0

/-- The complex number with the coordinates of a vector of the plane. -/
def toComplex (v : Fin 2 ⊕ Fin 0 → ℝ) : ℂ :=
  ⟨v (Sum.inl 0), v (Sum.inl 1)⟩

/-- The vector of the plane with the coordinates of a complex number. -/
def ofComplex (z : ℂ) : Fin 2 ⊕ Fin 0 → ℝ :=
  Sum.elim ![z.re, z.im] Fin.elim0

/-- A vector is determined by its complex number. -/
theorem ofComplex_toComplex (v : Fin 2 ⊕ Fin 0 → ℝ) : ofComplex (toComplex v) = v := by
  funext i
  rcases i with i | i
  · fin_cases i <;> rfl
  · exact i.elim0

/-- The length of a vector is the norm of its complex number. -/
theorem normSq_toComplex (v : Fin 2 ⊕ Fin 0 → ℝ) : Complex.normSq (toComplex v) = v ⬝ᵥ v := by
  simp [Complex.normSq_apply, toComplex, dotProduct, Fintype.sum_sum_type]

/-- The length of the vector of a complex number is its norm. -/
theorem ofComplex_dotProduct (z : ℂ) : ofComplex z ⬝ᵥ ofComplex z = Complex.normSq z :=
  (normSq_toComplex (ofComplex z)).symm

/-- The point of the disc given by a complex number. -/
def discPoint (z : ℂ) (hz : Complex.normSq z ≤ 1) : Disc Unit true 2 0 0 :=
  ⟨((), 0, ofComplex z), Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _,
    (ofComplex_dotProduct z).trans_le hz⟩

/-- Homogeneous coordinates of the point of the projective line given by a complex number of norm
at most one. -/
def lineVec (z : ℂ) : Fin 3 → ℂ :=
  ![(√(1 - Complex.normSq z) : ℝ), z, 0]

/-- The homogeneous coordinates have norm one. -/
theorem normSq_lineVec {z : ℂ} (hz : Complex.normSq z ≤ 1) :
    Complex.normSq (lineVec z 0) + Complex.normSq (lineVec z 1) = 1 := by
  change Complex.normSq ((√(1 - Complex.normSq z) : ℝ) : ℂ) + Complex.normSq z = 1
  rw [Complex.normSq_ofReal, Real.mul_self_sqrt (sub_nonneg.2 hz), sub_add_cancel]

/-- The homogeneous coordinates are not all zero. -/
theorem lineVec_ne_zero {z : ℂ} (hz : Complex.normSq z ≤ 1) : lineVec z ≠ 0 := fun h => by
  have := normSq_lineVec hz
  simp [h] at this

/-- The point of the projective line given by a point of the disc. -/
def discLine (x : Disc Unit true 2 0 0) : ProjectivePlane :=
  .mk ⟨lineVec (toComplex x.1.2.2), lineVec_ne_zero ((normSq_toComplex _).trans_le x.2.2.2)⟩

/-- The boundary of the disc goes to one point. -/
theorem discLine_of_eq_one {x : Disc Unit true 2 0 0} (hx : x.1.2.2 ⬝ᵥ x.1.2.2 = 1) :
    discLine x = middlePoint := by
  refine ProjectivePlane.mk_eq_mk_iff.2 ⟨toComplex x.1.2.2, funext fun i => ?_⟩
  fin_cases i <;> simp [lineVec, normSq_toComplex, hx]

/-- The map of the second space of the sphere spectrum to the projective plane. -/
def lineMap : C(pointThom.space 2, ProjectivePlane) where
  toFun := Quotient.lift (Sum.elim discLine fun _ => middlePoint) (by
    rintro (x | u) (y | v) (⟨h, h'⟩ | ⟨γ, h⟩)
    · exact (discLine_of_eq_one h).trans (discLine_of_eq_one h').symm
    · exact (congrArg (Sum.elim discLine fun _ => middlePoint) h :)
    · exact discLine_of_eq_one h
    · exact absurd h (by simp)
    · exact (discLine_of_eq_one h').symm
    · exact absurd h (by simp)
    · rfl
    · rfl)
  continuous_toFun := by
    refine Continuous.quotient_lift (Continuous.sumElim ?_ continuous_const) _
    refine ProjectivePlane.continuous_mk.comp (Continuous.subtype_mk ?_ _)
    have hv : Continuous fun x : Disc Unit true 2 0 0 => x.1.2.2 :=
      continuous_snd.comp (continuous_snd.comp continuous_subtype_val)
    have hz : Continuous fun x : Disc Unit true 2 0 0 => toComplex x.1.2.2 :=
      Complex.equivRealProdCLM.symm.continuous.comp
        (((continuous_apply _).comp hv).prodMk ((continuous_apply _).comp hv))
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp
        (continuous_const.sub (Complex.continuous_normSq.comp hz)))
    · exact hz
    · exact continuous_const

/-- The map to the projective plane on the class of a point of the disc. -/
theorem lineMap_mk (x : Disc Unit true 2 0 0) : lineMap (Space.mk _ x) = discLine x :=
  rfl

/-- The base point goes to the middle point. -/
theorem lineMap_base : lineMap (pointThom.base 2) = middlePoint :=
  rfl

/-- Only points of the boundary of the disc go to the middle point. -/
theorem eq_one_of_discLine_eq {x : Disc Unit true 2 0 0} (h : discLine x = middlePoint) :
    x.1.2.2 ⬝ᵥ x.1.2.2 = 1 := by
  obtain ⟨a, ha⟩ := ProjectivePlane.mk_eq_mk_iff.1 h
  have h0 : (√(1 - Complex.normSq (toComplex x.1.2.2)) : ℝ) = (0 : ℂ) :=
    (congrFun ha 0).symm.trans (mul_zero a)
  rw [Complex.ofReal_eq_zero,
    Real.sqrt_eq_zero (sub_nonneg.2 ((normSq_toComplex _).trans_le x.2.2.2)),
    normSq_toComplex] at h0
  linarith

/-- Two points of the disc with the same image are equal or lie on the boundary. -/
theorem eq_of_discLine_eq {x y : Disc Unit true 2 0 0} (h : discLine x = discLine y) :
    (x.1.2.2 ⬝ᵥ x.1.2.2 = 1 ∧ y.1.2.2 ⬝ᵥ y.1.2.2 = 1) ∨ x = y := by
  by_cases hx : x.1.2.2 ⬝ᵥ x.1.2.2 = 1
  · exact Or.inl ⟨hx, eq_one_of_discLine_eq (h.symm.trans (discLine_of_eq_one hx))⟩
  obtain ⟨a, ha⟩ := ProjectivePlane.mk_eq_mk_iff.1 h
  have hx1 : Complex.normSq (toComplex x.1.2.2) ≤ 1 := (normSq_toComplex _).trans_le x.2.2.2
  have hy1 : Complex.normSq (toComplex y.1.2.2) ≤ 1 := (normSq_toComplex _).trans_le y.2.2.2
  have h0 : a * (√(1 - Complex.normSq (toComplex y.1.2.2)) : ℝ) =
      (√(1 - Complex.normSq (toComplex x.1.2.2)) : ℝ) := congrFun ha 0
  have h1 : a * toComplex y.1.2.2 = toComplex x.1.2.2 := congrFun ha 1
  have hn : Complex.normSq a = 1 := by
    have e := normSq_lineVec hx1
    rw [← show a * lineVec (toComplex y.1.2.2) 0 = lineVec (toComplex x.1.2.2) 0 from h0,
      ← show a * lineVec (toComplex y.1.2.2) 1 = lineVec (toComplex x.1.2.2) 1 from h1,
      Complex.normSq_mul, Complex.normSq_mul, ← mul_add, normSq_lineVec hy1, mul_one] at e
    exact e
  have hxy : Complex.normSq (toComplex x.1.2.2) = Complex.normSq (toComplex y.1.2.2) := by
    rw [← h1, Complex.normSq_mul, hn, one_mul]
  have hs : ((√(1 - Complex.normSq (toComplex x.1.2.2)) : ℝ) : ℂ) ≠ 0 := by
    rw [Ne, Complex.ofReal_eq_zero, Real.sqrt_eq_zero (sub_nonneg.2 hx1), normSq_toComplex]
    exact fun e => hx (by linarith)
  rw [← hxy] at h0
  have ha1 : a = 1 := mul_right_cancel₀ hs (h0.trans (one_mul _).symm)
  rw [ha1, one_mul] at h1
  refine Or.inr (Subtype.ext (Prod.ext rfl (Prod.ext (Subsingleton.elim _ _) ?_)))
  rw [← ofComplex_toComplex x.1.2.2, ← h1, ofComplex_toComplex]

/-- The second space of the sphere spectrum is a part of the projective plane. -/
theorem injective_lineMap : Function.Injective lineMap := by
  intro z z' h
  rcases Space.exists_mk_or_eq_base z with ⟨x, rfl⟩ | rfl
  · rcases Space.exists_mk_or_eq_base z' with ⟨y, rfl⟩ | rfl
    · rcases eq_of_discLine_eq h with ⟨hx, hy⟩ | rfl
      · exact (Space.mk_eq_base hx).trans (Space.mk_eq_base hy).symm
      · rfl
    · exact Space.mk_eq_base (eq_one_of_discLine_eq h)
  · rcases Space.exists_mk_or_eq_base z' with ⟨y, rfl⟩ | rfl
    · exact (Space.mk_eq_base (eq_one_of_discLine_eq h.symm)).symm
    · rfl

/-- The points of the disc that the Hopf map takes as values. -/
theorem normSq_mul_conj_le (t : Fin 3 → I) (l : Circle) :
    Complex.normSq ((cubeSphere t).1 * conj (l : ℂ)) ≤ 1 := by
  rw [Complex.normSq_mul, Complex.normSq_conj, Circle.normSq_coe, mul_one, ← normSq_cubeSphere t]
  exact le_add_of_nonneg_right (Complex.normSq_nonneg _)

/-- The value of the Hopf map at `(c, √(1 - |c|²) l)` is the point `c l̄` of the disc. -/
theorem lineMap_discPoint {t : Fin 3 → I} {l : Circle}
    (ht : (cubeSphere t).2 = (√(1 - Complex.normSq (cubeSphere t).1) : ℝ) * l) :
    lineMap (Space.mk _ (discPoint ((cubeSphere t).1 * conj (l : ℂ)) (normSq_mul_conj_le t l))) =
      coneCell (1, t) := by
  have hll : (l : ℂ) * conj (l : ℂ) = 1 := by
    rw [Complex.mul_conj, Circle.normSq_coe, Complex.ofReal_one]
  refine ProjectivePlane.mk_eq_mk_iff.2 ⟨conj (l : ℂ), funext fun i => ?_⟩
  change conj (l : ℂ) * coneVec (1, t) i = lineVec ((cubeSphere t).1 * conj (l : ℂ)) i
  fin_cases i
  · change conj (l : ℂ) * (((1 : ℝ) : ℂ) * (cubeSphere t).2) =
      (√(1 - Complex.normSq ((cubeSphere t).1 * conj (l : ℂ))) : ℝ)
    rw [Complex.normSq_mul, Complex.normSq_conj, Circle.normSq_coe, mul_one, ht, Complex.ofReal_one]
    linear_combination ((√(1 - Complex.normSq (cubeSphere t).1) : ℝ) : ℂ) * hll
  · change conj (l : ℂ) * (((1 : ℝ) : ℂ) * (cubeSphere t).1) = (cubeSphere t).1 * conj (l : ℂ)
    rw [Complex.ofReal_one]
    ring
  · change conj (l : ℂ) * ((√(1 - ((1 : I) : ℝ) ^ 2) : ℝ) : ℂ) = 0
    simp

/-- The second coordinate of a point of the sphere has a phase. -/
theorem exists_phase (t : Fin 3 → I) :
    ∃ l : Circle, (cubeSphere t).2 = (√(1 - Complex.normSq (cubeSphere t).1) : ℝ) * l := by
  have h1 : √(1 - Complex.normSq (cubeSphere t).1) = ‖(cubeSphere t).2‖ := by
    rw [← normSq_cubeSphere t, add_sub_cancel_left, Complex.normSq_eq_norm_sq,
      Real.sqrt_sq (norm_nonneg _)]
  rw [h1]
  by_cases h0 : (cubeSphere t).2 = 0
  · exact ⟨1, by rw [h0, norm_zero, Complex.ofReal_zero, zero_mul]⟩
  · exact ⟨⟨(cubeSphere t).2 / ‖(cubeSphere t).2‖, by simp [Submonoid.unitSphere, h0]⟩,
      (mul_div_cancel₀ _ (by simpa using h0)).symm⟩

/-- The Hopf map takes its values in the line. -/
theorem exists_lineMap_eq (t : Fin 3 → I) : ∃ z, lineMap z = coneCell (1, t) := by
  obtain ⟨l, ht⟩ := exists_phase t
  exact ⟨_, lineMap_discPoint ht⟩

/-- The fundamental loops of the sphere spectrum. -/
def pointThomLoops : pointThom.FundamentalLoops :=
  haveI : MulAction.IsPretransitive Unit Unit := ⟨fun _ _ => ⟨1, Subsingleton.elim _ _⟩⟩
  thomFundamentalLoops _ () true

/-- The Hopf map, as a loop of dimension three in the second space of the sphere spectrum. -/
def hopfLoop : GenLoop (Fin 3) (pointThom.space 2) (pointThom.base 2) :=
  ⟨⟨fun t => (exists_lineMap_eq t).choose, by
    have : CompactSpace (pointThom.space 2) :=
      (pointThomLoops.surjective 2 two_pos).compactSpace (pointThomLoops.loop 2).1.continuous
    refine (lineMap.continuous.isClosedEmbedding injective_lineMap).isEmbedding.continuous_iff.2 ?_
    refine (continuous_coneCell.comp (Continuous.prodMk_right 1)).congr fun t => ?_
    exact (exists_lineMap_eq t).choose_spec.symm⟩, fun t ht => injective_lineMap
      ((exists_lineMap_eq t).choose_spec.trans (coneCell_one_of_mem_boundary ht))⟩

/-- In homogeneous coordinates the Hopf map is `(c, a) ↦ [a : c]`. -/
theorem lineMap_hopfLoop (t : Fin 3 → I) : lineMap (hopfLoop t) = coneCell (1, t) :=
  (exists_lineMap_eq t).choose_spec

/-- The Hopf map takes `(c, √(1 - |c|²) l)`, for `|l| = 1`, to the point `c l̄` of the disc. -/
theorem hopfLoop_apply {t : Fin 3 → I} {l : Circle}
    (ht : (cubeSphere t).2 = (√(1 - Complex.normSq (cubeSphere t).1) : ℝ) * l) :
    hopfLoop t =
      Space.mk _ (discPoint ((cubeSphere t).1 * conj (l : ℂ)) (normSq_mul_conj_le t l)) :=
  injective_lineMap ((lineMap_hopfLoop t).trans (lineMap_discPoint ht).symm)

/-- The Hopf map is onto. -/
theorem surjective_hopfLoop : Function.Surjective hopfLoop := by
  intro z
  rcases Space.exists_mk_or_eq_base z with ⟨x, rfl⟩ | rfl
  · have hx : Complex.normSq (toComplex x.1.2.2) ≤ 1 := (normSq_toComplex _).trans_le x.2.2.2
    obtain ⟨t, ht⟩ := exists_cubeSphere_eq
      (q := (toComplex x.1.2.2, (√(1 - Complex.normSq (toComplex x.1.2.2)) : ℝ))) (by
        rw [add_comm]
        exact normSq_lineVec hx)
    refine ⟨t, (hopfLoop_apply (l := 1) (by rw [ht, Circle.coe_one, mul_one])).trans
      (congrArg (Space.mk _) (Subtype.ext (Prod.ext rfl (Prod.ext (Subsingleton.elim _ _) ?_))))⟩
    change ofComplex ((cubeSphere t).1 * conj ((1 : Circle) : ℂ)) = x.1.2.2
    rw [ht, Circle.coe_one, map_one, mul_one, ofComplex_toComplex]
  · exact ⟨fun _ => 0, hopfLoop.2 _ ⟨0, Or.inl rfl⟩⟩

/-- **The class of the Hopf map in `π_1` of the sphere spectrum is not trivial.** -/
theorem homotopyGroupOf_hopfLoop_ne_one :
    pointThom.homotopyGroupOf 1 0 (Quotient.mk _ hopfLoop) ≠ 1 :=
  homotopyGroupOf_hopf_ne_one pointThomLoops injective_lineMap surjective_hopfLoop lineMap_hopfLoop

end FurtherProofs.ReflectionComparison
