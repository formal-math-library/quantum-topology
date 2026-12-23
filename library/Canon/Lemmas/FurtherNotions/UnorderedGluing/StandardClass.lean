/-
Local degree one and the standard class of three-space, for the subdivided tetrahedron.
-/
import Canon.Lemmas.FiniteTypeFoundations.BlochInvariant.LocalClass
import Canon.Lemmas.FiniteTypeFoundations.Capping.LocalDegree
import Canon.Lemmas.FurtherNotions.UnorderedGluing.FlagCells

/-!
# The standard class of three-space

A map of local degree one carries the standard class to itself. The affine map onto the first
tetrahedron of the barycentric subdivision is one.

## Main results

* `FurtherNotions.UnorderedGluing.carries_stdClass`, `FurtherNotions.UnorderedGluing.carries_stdClass_neg`
* `FurtherNotions.UnorderedGluing.carries_flagMap`
-/

noncomputable section

open Set Topology Metric AlgebraicTopology FiniteTypeFoundations FiniteTypeFoundations.LocalDegree
  SingularSubdivision Hyperbolic DoubleModels

namespace FurtherNotions.UnorderedGluing

variable {F : E3 → E3} {U : Set E3} {u : E3}

/-- **A map of local degree one carries the standard class to itself.** -/
theorem carries_stdClass (hU : IsOpen U) (hc : ContinuousOn F U) (hi : InjOn F U) (hu : u ∈ U)
    (h : IsOrientationPreservingAt F u) : Carries stdClass stdClass F u := by
  have hs := carries_spaceClass_of_isOrientationPreservingAt hU hc hi hu h
  have hid : IsOpenEmbedding ((univ : Set E3).domRestrict id) :=
    isOpen_univ.isOpenEmbedding_subtypeVal
  rcases carries_or_carries_neg isFamilyOn_stdClass isFamilyOn_spaceClass isPreconnected_univ hid
    (mapsTo_univ _ _) with h' | h'
  · rwa [show stdClass = spaceClass from
      funext fun v => (Carries.self stdClass v).unique (h' v trivial)]
  · rw [show stdClass = -spaceClass from
      funext fun v => (Carries.self stdClass v).unique (h' v trivial)]
    exact hs.neg

/-- A map whose reflection has local degree one reverses the standard class. -/
theorem carries_stdClass_neg (hU : IsOpen U) (hc : ContinuousOn F U) (hi : InjOn F U) (hu : u ∈ U)
    (h : IsOrientationPreservingAt (reflect 3 ∘ F) u) : Carries stdClass (-stdClass) F u := by
  have h1 := (carries_stdClass hU ((continuous_reflect 3).comp_continuousOn hc)
    (fun a ha b hb e => hi ha hb (reflect_injective 3 e)) hu h).comp (carries_reflect _)
  rw [neg_one_zsmul] at h1
  exact h1.congr (Filter.Eventually.of_forall fun v => reflect_reflect 3 (F v))

/-- The affine map onto the first tetrahedron of the barycentric subdivision, in coordinates. -/
def flagMap (w : E3) : E3 :=
  affineSimplex3 (flagCell 1 (simplexRetract w))

/-- Its value is the point of the subdivided tetrahedron. -/
theorem simplexRetract_flagMap (w : E3) :
    simplexRetract (flagMap w) = flagCell 1 (simplexRetract w) :=
  simplexRetract_affineSimplex3 _

/-- The map is continuous. -/
theorem continuous_flagMap : Continuous flagMap :=
  affineSimplex3.continuous.comp ((flagCell 1).continuous.comp simplexRetract.continuous)

/-- The barycentric coordinates in the open tetrahedron. -/
theorem simplexRetract_eq_bary {w : E3} (hw : w ∈ openSimplex) (k : Fin 4) :
    simplexRetract w k = bary w k :=
  simplexRetract_apply (fun j => (mem_openSimplex_iff.1 hw j).le) k

/-- The weights of a point of the open tetrahedron are positive. -/
theorem simplexRetract_pos' {w : E3} (hw : w ∈ openSimplex) (k : Fin 4) :
    0 < simplexRetract w k := by
  rw [simplexRetract_eq_bary hw]
  exact mem_openSimplex_iff.1 hw k

/-- The open tetrahedron goes into itself. -/
theorem flagMap_mem {w : E3} (hw : w ∈ openSimplex) : flagMap w ∈ openSimplex := by
  refine mem_openSimplex_iff.2 fun k => ?_
  have hb : bary (flagMap w) = fun k => flagCell 1 (simplexRetract w) k :=
    bary_ofBary (flagCell 1 (simplexRetract w)).2.2
  rw [hb]
  exact flagCell_pos 1 (simplexRetract_pos' hw 0).ne' (Fin.zero_le k)

/-- The open tetrahedron is mapped injectively. -/
theorem injOn_flagMap : InjOn flagMap openSimplex := fun w hw w' hw' h => by
  have e := (eq_of_flagCell_eq (π' := 1) (π := 1) (x' := simplexRetract w)
    (simplexRetract_pos' hw') (by
    rw [← simplexRetract_flagMap, h, simplexRetract_flagMap])).2
  by_contra hne
  exact mapsTo_simplexRetract hw' hne e

/-- The coordinates of the map. -/
theorem flagMap_apply {w : E3} (hw : w ∈ openSimplex) :
    flagMap w 0 = (1 - (w 0 + w 1 + w 2)) / 4 + w 0 / 3 ∧
    flagMap w 1 = (1 - (w 0 + w 1 + w 2)) / 4 + w 0 / 3 + w 1 / 2 ∧
    flagMap w 2 = (1 - (w 0 + w 1 + w 2)) / 4 + w 0 / 3 + w 1 / 2 + w 2 := by
  have hf : ∀ i : Fin 3, flagMap w i = ∑ k, if k ≤ i.succ then
      Hyperbolic.bary w k * (4 - (k : ℕ) : ℝ)⁻¹ else 0 := fun i => by
    refine (flagCell_apply 1 (simplexRetract w) i.succ).trans ?_
    rw [← Finset.sum_filter]
    exact Finset.sum_congr (by ext; simp) fun k _ => by rw [simplexRetract_eq_bary hw]
  have hb : Hyperbolic.bary w 0 = 1 - (w 0 + w 1 + w 2) := by
    simp [Hyperbolic.bary, Fin.sum_univ_three]
  refine ⟨?_, ?_, ?_⟩ <;> rw [hf, Fin.sum_univ_four, hb, show Hyperbolic.bary w 1 = w 0 from rfl,
    show Hyperbolic.bary w 2 = w 1 from rfl, show Hyperbolic.bary w 3 = w 2 from rfl]
  all_goals simp [Fin.le_iff_val_le_val]
  all_goals norm_num
  all_goals ring

/-- **The map has local degree one.** -/
theorem isOrientationPreservingAt_flagMap (hu : u ∈ openSimplex) :
    IsOrientationPreservingAt flagMap u := by
  obtain ⟨r, hr, hru⟩ := Metric.isOpen_iff.1 isOpen_openSimplex u hu
  refine isOrientationPreservingAt_of_segment hr continuous_flagMap.continuousOn
    fun t ht w ⟨hw, hwu⟩ h => hwu ?_
  have e : ∀ i : Fin 3, (1 - t) * (flagMap w i - flagMap u i) + t * (w i - u i) = 0 := fun i =>
    congrArg (fun v : E3 => v i) h
  obtain ⟨w0, w1, w2⟩ := flagMap_apply (hru hw)
  obtain ⟨u0, u1, u2⟩ := flagMap_apply hu
  have e0 := e 0
  have e1 := e 1
  have e2 := e 2
  rw [w0, u0] at e0
  rw [w1, u1] at e1
  rw [w2, u2] at e2
  have hz : ∀ {c x : ℝ}, 0 < c → ((1 - t) * c + t) * x = 0 → x = 0 := fun {c x} hc h =>
    (mul_eq_zero.1 h).resolve_left (by
      rcases eq_or_lt_of_le ht.1 with h0 | h0
      · rw [← h0]; simpa using hc.ne'
      · exact (add_pos_of_nonneg_of_pos (mul_nonneg (by linarith [ht.2]) hc.le) h0).ne')
  have s0 := hz (c := 1 / 4) (x := (w 0 - u 0) + (w 1 - u 1) + (w 2 - u 2)) (by norm_num)
    (by linear_combination e0 + e1 + e2)
  have s1 := hz (c := 1 / 3) (x := w 0 - u 0) (by norm_num)
    (by linear_combination e0 + (1 - t) / 4 * s0)
  have s2 := hz (c := 1 / 2) (x := w 1 - u 1) (by norm_num)
    (by linear_combination e1 + (1 - t) / 4 * s0 - (1 - t) / 3 * s1)
  refine mem_singleton_iff.2 (PiLp.ext fun i => ?_)
  fin_cases i <;> simp <;> linarith

/-- **The map carries the standard class to itself.** -/
theorem carries_flagMap (hu : u ∈ openSimplex) : Carries stdClass stdClass flagMap u :=
  carries_stdClass isOpen_openSimplex continuous_flagMap.continuousOn injOn_flagMap hu
    (isOrientationPreservingAt_flagMap hu)

end FurtherNotions.UnorderedGluing
