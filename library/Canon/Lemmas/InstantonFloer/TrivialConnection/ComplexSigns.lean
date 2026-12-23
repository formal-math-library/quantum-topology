/-
Complex framings of the complex linear operator of the trivial connection over the round cylinder.
-/
import Canon.Lemmas.InstantonFloer.ComplexFraming
import Canon.Lemmas.InstantonFloer.TrivialConnection.Signs

/-!
# Complex framings of the trivial connection

## Main results

* `SingularInstanton.TrivialConnection.isImage_mapClass`: the operator `d/dt + K¹` is complex linear
  on the weighted spaces.
* `SingularInstanton.TrivialConnection.hasRelSign_of_isComplexFraming`: its complex framings have
  the sign of the border without unknowns and equations.
-/

open scoped Quaternion ContDiff RealInnerProductSpace Topology
open MeasureTheory Metric Filter

noncomputable section

namespace SingularInstanton.TrivialConnection

section Algebra

variable {M : Type*} [AddCommGroup M] [Module ℝ M]

variable (M) in
/-- The complex structure of the first field of the frame on pairs of a function and a 1-form. -/
def complexPair : (M × (Fin 3 → M)) →ₗ[ℝ] M × (Fin 3 → M) where
  toFun p := (-p.2 0, ![p.1, -p.2 2, p.2 1])
  map_add' p q := Prod.ext (neg_add _ _) (funext fun a => by fin_cases a <;> simp [add_comm])
  map_smul' c p := Prod.ext (by simp) (funext fun a => by fin_cases a <;> simp)

/-- It commutes with the operators `K₀ + Z` for which the first two and the last two entries of `Z`
are equal. -/
theorem frameSymbol_complexPair (e : Fin 3 → M →ₗ[ℝ] M) (y z : ℝ) (p : M × (Fin 3 → M)) :
    frameSymbol e y ![y, z, z] (complexPair M p) =
      complexPair M (frameSymbol e y ![y, z, z] p) := by
  refine Prod.ext ?_ (funext fun a => ?_)
  · simp [frameSymbol, complexPair, Fin.sum_univ_three]
    abel
  · fin_cases a <;> simp [frameSymbol, complexPair, Fin.sum_univ_three]
    · abel
    · abel
    · abel

end Algebra

/-- The complex structure on the values. -/
def complexValue : ℍ[ℝ] × (Fin 3 → ℍ[ℝ]) →L[ℝ] ℍ[ℝ] × (Fin 3 → ℍ[ℝ]) :=
  (complexPair ℍ[ℝ]).toContinuousLinearMap

/-- The complex structure on test functions is that on the values in `L²`. -/
theorem toL2_complexPair (p : testSpace × (Fin 3 → testSpace)) :
    toL2 (complexPair testSpace p) = complexValue.compLp (toL2 p) := by
  refine Lp.ext ?_
  filter_upwards [complexValue.coeFn_compLp (toL2 p), (memLp_valueAt p).coeFn_toLp,
    (memLp_valueAt (complexPair testSpace p)).coeFn_toLp] with q h1 h2 h3
  refine h3.trans (Eq.trans ?_ (h1.trans (congrArg complexValue h2)).symm)
  exact Prod.ext rfl (funext fun a => by fin_cases a <;> rfl)

/-- The closure of the operator commutes with the complex structure. -/
theorem IsClosureImage.complex {y z : ℝ} {U W : Lp (ℍ[ℝ] × (Fin 3 → ℍ[ℝ])) 2 cylinderMeasure}
    (h : IsClosureImage y ![y, z, z] U W) :
    IsClosureImage y ![y, z, z] (complexValue.compLp U) (complexValue.compLp W) := by
  obtain ⟨p, h1, h2⟩ := h
  have hc := (complexValue.compLpL 2 cylinderMeasure).continuous
  refine ⟨fun n => complexPair testSpace (p n), ((hc.tendsto U).comp h1).congr fun n =>
    (toL2_complexPair (p n)).symm, ((hc.tendsto W).comp h2).congr fun n => ?_⟩
  refine (toL2_complexPair (cylinderMap y ![y, z, z] (p n))).symm.trans (congrArg toL2 ?_)
  rw [cylinderMap, LinearMap.add_apply, LinearMap.add_apply, map_add, frameSymbol_complexPair]
  refine congrArg (· + _) (Prod.ext ?_ (funext fun a => ?_))
  · exact (map_neg timeMap _).symm
  · fin_cases a
    · rfl
    · exact (map_neg timeMap _).symm
    · rfl

/-- The complex structure of the first field of the frame on sections. -/
def fieldStructure (u : PairPath) : PairPath := fun t => complexStructure 1 firstField (u t)

/-- The complex structure commutes with multiplication by the weight. -/
theorem weighted_mapClass (ε : ℝ) (u : SectionClass) :
    weighted ε (mapClass fieldStructure u) =ᵐ[cylinderMeasure]
      fun q => complexValue (weighted ε u q) := by
  have h : valueAt (fieldStructure (ofClass u)) = fun q => complexValue (u q) := funext fun q => by
    have h1 : valueAt (fieldStructure (ofClass u)) q = complexValue (valueAt (ofClass u) q) := by
      rw [valueAt, fieldStructure, complexStructure_one_firstField]
      rfl
    rw [h1, valueAt_ofClass]
  filter_upwards [coeFn_toClass (u := fieldStructure (ofClass u))
    (h ▸ complexValue.continuous.comp_aestronglyMeasurable u.aestronglyMeasurable)] with q hq
  rw [weighted, mapClass, hq, h, weighted, map_smul]

/-- The operator `d/dt + K¹` is complex linear. -/
theorem isImage_mapClass {ε : ℝ} {u w : SectionClass}
    (h : roundData.IsImage (trivialOperator 1) ε u w) : roundData.IsImage (trivialOperator 1) ε
      (mapClass fieldStructure u) (mapClass fieldStructure w) := by
  obtain ⟨U, hU, -⟩ := mem_values_iff.1 h.1
  obtain ⟨W, hW, -⟩ := mem_values_iff.1 h.2.1
  have e : (fun a => (![1 - 2, -2, -2] : Fin 3 → ℝ) a - ε) = ![-1 - ε, -2 - ε, -2 - ε] :=
    funext fun a => by fin_cases a <;> norm_num
  have hc : ∀ {v : SectionClass} {V : Lp (ℍ[ℝ] × (Fin 3 → ℍ[ℝ])) 2 cylinderMeasure},
      V =ᵐ[cylinderMeasure] weighted ε v →
        complexValue.compLp V =ᵐ[cylinderMeasure] weighted ε (mapClass fieldStructure v) :=
    fun {v V} hV => by
      filter_upwards [complexValue.coeFn_compLp V, hV, weighted_mapClass ε v] with q h1 h2 h3
      rw [h1, h2, h3]
  have h1 := (isImage_iff (transitionOperator_testPath 1) hU hW).1 h
  refine (isImage_iff (transitionOperator_testPath 1) (hc hU) (hc hW)).2 ?_
  rw [e] at h1 ⊢
  exact h1.complex

/-- Complex framings of the operator `d/dt + K¹` have the sign of the border without unknowns and
equations. -/
theorem hasRelSign_of_isComplexFraming {b : Border PairPath PairPath}
    (hb : roundData.IsComplexFraming (trivialOperator 1) fieldStructure fieldStructure b)
    (u₀ η₀ : Fin 0 → PairPath) :
    roundData.HasRelSign (trivialOperator 1) b (squareBorder (trivialOperator 1) u₀ η₀ 0) 1 := by
  have i1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hq := isQuadratic_roundData
  have hc := isClosable_trivialOperator 1
  filter_upwards [hb.2, eventually_bijOn_trivialOperator i1, ((isFraming_trivialOperator_iff i1
    (u := u₀) (η := η₀) (fun j => j.elim0) (fun j => j.elim0) 0).2 (by simp)).2] with ε h1 h2 h3
  obtain ⟨k, l, ψ, Q, M, e, hQ, hf⟩ := h1
  rw [e] at hf ⊢
  have he : ∀ {u w}, roundData.IsImage (trivialOperator 1) ε u w →
      roundData.extend (trivialOperator 1) ε u = w :=
    SobolevData.extend_eq hq hq hc.toIsTestOperator (hc.eq_zero_of_isImage ε)
  exact relSign_ofComplex_of_bijOn (U0 := SobolevData.domainSubmodule hq hq hc.toIsTestOperator ε)
    (T0 := hq.squareSubmodule ε) (J := mapClass fieldStructure)
    (SobolevData.isLinearMap_extend hq hq hc.toIsTestOperator (hc.eq_zero_of_isImage ε))
    (fun u ⟨w, h⟩ => ⟨_, isImage_mapClass h⟩)
    (fun u ⟨w, h⟩ => (he (isImage_mapClass h)).trans (congrArg _ (he h)).symm) h2 hQ hf h3
    ⟨rfl, rfl⟩

end SingularInstanton.TrivialConnection
