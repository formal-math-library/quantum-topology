/-
The transport to symplectic Jacobi diagrams is a bijection on the series without struts.
-/
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.SurfaceBasis
import Canon.Lemmas.FiniteTypeFoundations.JacobiCategory.InternalDegree
import Canon.Lemmas.FiniteTypeFoundations.SymplecticJacobi.Inverse
import Canon.Lemmas.FurtherTheory.JacobiStruts.Ideal

/-!
# The transport is a bijection

The map `χ⁻¹ ∘ s ∘ φ` from the series on the colours `i⁺`, `i⁻` to the series of symplectic Jacobi
diagrams is injective on the series without struts when the vectors are independent, and onto when
they span, whatever the bilinear form.  The classes of the meridians and parallels of a surface are a
basis of its homology, so there it is a bijection.

## Main results

* `FurtherTheory.CylinderValues.yPart_eq_of_chiInverseSPhi_eq`: injectivity.
* `FurtherTheory.CylinderValues.exists_series_chiInverseSPhi_eq`: surjectivity.
* `FurtherTheory.CylinderValues.bijOn_chiInverseSPhi`: the bijection on a surface.
-/

noncomputable section

namespace FurtherTheory.CylinderValues

open FiniteTypeFoundations FiniteTypeFoundations.CylinderLie SymplecticJacobi

/-! ### The parts of the internal degrees -/

/-- The diagrams without struts with `k` trivalent vertices. -/
def yDegreeProj (C : Type) (k : ℕ) : DiagramSpace ℚ C →ₗ[ℚ] DiagramSpace ℚ C :=
  DiagramSpace.keep ℚ (DiagramSpace.vertexCount_stable k) ∘ₗ DiagramSpace.keepY C

open Classical in
theorem yDegreeProj_of {C : Type} (k : ℕ) {V L : Type} [Fintype V] [Fintype L]
    (G : Jacobi.Diagram V L) (col : L → C) : yDegreeProj C k (DiagramSpace.of ℚ G col) =
      if G.LegsOnVertices ∧ Fintype.card V = k then DiagramSpace.of ℚ G col else 0 := by
  rw [yDegreeProj, LinearMap.comp_apply, DiagramSpace.keep_of]
  by_cases hG : G.LegsOnVertices
  · rw [if_pos ((DiagramSpace.isSubstantial_univ_iff _ _).2 hG), DiagramSpace.keep_of,
      Nat.card_eq_fintype_card]
    simp [hG]
  · rw [if_neg (mt (DiagramSpace.isSubstantial_univ_iff _ _).1 hG), map_zero, if_neg fun h => hG h.1]

/-- The parts of the different internal degrees are independent. -/
theorem keep_degreeProj_yDegreeProj {C : Type} (k d j : ℕ) (x : DiagramSpace ℚ C) :
    DiagramSpace.keep ℚ (DiagramSpace.vertexCount_stable k)
      (DiagramSpace.degreeProj d (yDegreeProj C j x)) =
        if j = k then DiagramSpace.degreeProj d (yDegreeProj C k x) else 0 := by
  classical
  have key : (DiagramSpace.keep ℚ (DiagramSpace.vertexCount_stable k)).comp
      ((DiagramSpace.degreeProj d).comp (yDegreeProj C j)) =
        if j = k then (DiagramSpace.degreeProj d).comp (yDegreeProj C k) else 0 := by
    refine DiagramSpace.hom_ext fun n L _ _ G col => ?_
    simp only [LinearMap.comp_apply, yDegreeProj_of, Fintype.card_fin]
    by_cases h : G.LegsOnVertices ∧ n = j
    · obtain ⟨hG, rfl⟩ := h
      rw [if_pos ⟨hG, rfl⟩, DiagramSpace.degreeProj_of, Fintype.card_fin]
      split_ifs with hd hj hj
      · subst hj
        simp [DiagramSpace.keep_of, yDegreeProj_of, DiagramSpace.degreeProj_of, hG, hd]
      · simp [DiagramSpace.keep_of, hj]
      · subst hj
        simp [yDegreeProj_of, DiagramSpace.degreeProj_of, hG, hd]
      · simp
    · rw [if_neg h, map_zero, map_zero]
      split_ifs with hj
      · subst hj
        simp [yDegreeProj_of, h]
      · rfl
  have := LinearMap.congr_fun key x
  split_ifs at this ⊢ <;> exact this

/-- A diagram with `k` trivalent vertices has degree at least `k / 2`. -/
theorem degreeProj_yDegreeProj_eq_zero {C : Type} {k d : ℕ} (h : 2 * d < k)
    (x : DiagramSpace ℚ C) : DiagramSpace.degreeProj d (yDegreeProj C k x) = 0 := by
  refine LinearMap.congr_fun (f := (DiagramSpace.degreeProj d).comp (yDegreeProj C k)) (g := 0)
    (DiagramSpace.hom_ext fun n L _ _ G col => ?_) x
  rw [LinearMap.comp_apply, yDegreeProj_of, LinearMap.zero_apply]
  split_ifs with hG
  · rw [DiagramSpace.degreeProj_of, if_neg]
    have := hG.2
    omega
  · exact map_zero _

/-- A diagram without struts with `k` trivalent vertices has degree at most `2 k`. -/
theorem degreeTrunc_yDegreeProj {C : Type} {k N : ℕ} (h : 2 * k < N) (x : DiagramSpace ℚ C) :
    DiagramSpace.degreeTrunc ℚ C N (yDegreeProj C k x) = yDegreeProj C k x := by
  refine LinearMap.congr_fun (f := (DiagramSpace.degreeTrunc ℚ C N).comp (yDegreeProj C k))
    (g := yDegreeProj C k) (DiagramSpace.hom_ext fun n L _ _ G col => ?_) x
  rw [LinearMap.comp_apply, yDegreeProj_of]
  split_ifs with hG
  · rw [DiagramSpace.degreeTrunc_of, if_pos]
    have := hG.1.card_le
    have := hG.2
    omega
  · exact map_zero _

theorem keepY_degreeProj_yDegreeProj {C : Type} (k d : ℕ) (x : DiagramSpace ℚ C) :
    DiagramSpace.keepY C (DiagramSpace.degreeProj d (yDegreeProj C k x)) =
      DiagramSpace.degreeProj d (yDegreeProj C k x) := by
  refine LinearMap.congr_fun (f := (DiagramSpace.keepY C).comp
    ((DiagramSpace.degreeProj d).comp (yDegreeProj C k)))
    (g := (DiagramSpace.degreeProj d).comp (yDegreeProj C k))
    (DiagramSpace.hom_ext fun n L _ _ G col => ?_) x
  simp only [LinearMap.comp_apply, yDegreeProj_of]
  split_ifs with hG
  · rw [DiagramSpace.degreeProj_of]
    split_ifs
    · exact (DiagramSpace.keep_of _ _ _).trans
        (if_pos ((DiagramSpace.isSubstantial_univ_iff _ _).2 hG.1))
    · exact map_zero _
  · rw [map_zero, map_zero]

/-- The expansion in coordinates has no strut. -/
theorem keepY_coordMap {C H : Type} [Fintype C] [AddCommGroup H] [Module ℚ H]
    (coord : H →ₗ[ℚ] C → ℚ) (y : Space H) :
    DiagramSpace.keepY C (Space.coordMap coord y) = Space.coordMap coord y := by
  classical
  refine LinearMap.congr_fun (f := (DiagramSpace.keepY C).comp (Space.coordMap coord))
    (g := Space.coordMap coord) (Space.hom_ext fun n m D d => ?_) y
  rw [LinearMap.comp_apply, ← Space.ofSpace_of, Space.coordMap_ofSpace, DiagramSpace.mixAt_apply,
    map_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [map_smul, DiagramSpace.keepY_ofSpace, Space.strutFree_strutFree]

/-! ### Vectors in general -/

section

variable {g : ℕ} {H : Type} [AddCommGroup H] [Module ℚ H] (ω : H →ₗ[ℚ] H →ₗ[ℚ] ℚ) (α β : Fin g → H)
  (coord : H →ₗ[ℚ] Fin g ⊕ Fin g → ℚ)

/-- The transport of an element determines its part without struts, for independent vectors. -/
theorem keepY_eq_of_chiInverseSPhi_eq (hc : ∀ i, coord (Sum.elim β α i) = Pi.single i 1)
    {x y : DiagramSpace ℚ (Fin g ⊕ Fin g)}
    (h : Space.chiInverseSPhi ω α β x = Space.chiInverseSPhi ω α β y) :
    DiagramSpace.keepY _ x = DiagramSpace.keepY _ y := by
  have key (z : DiagramSpace ℚ (Fin g ⊕ Fin g)) : DiagramSpace.signed (DiagramSpace.glueExp 0
      (-Space.transportWeight ω α β) (Space.coordMap coord (Space.chiInverseSPhi ω α β z))) =
      DiagramSpace.keepY _ z := by
    rw [Space.chiInverseSPhi_eq_colourMap, Space.coordMap_colourMap coord _ hc,
      DiagramSpace.signed_keepY, DiagramSpace.keepY_glueExp, DiagramSpace.glueExp_glueExp,
      add_neg_cancel, DiagramSpace.glueExp_zero, DiagramSpace.signed_keepY,
      DiagramSpace.signed_signed]
  rw [← key x, ← key y, h]

/-- **The transport of a series determines its part without struts**, for independent vectors. -/
theorem yPart_eq_of_chiInverseSPhi_eq (hc : ∀ i, coord (Sum.elim β α i) = Pi.single i 1)
    {u v : JacobiSeries ℚ (Fin g ⊕ Fin g)}
    (h : Series.chiInverseSPhi ω α β u = Series.chiInverseSPhi ω α β v) :
    JacobiSeries.yPart ℚ _ u = JacobiSeries.yPart ℚ _ v := by
  refine sub_eq_zero.1 (JacobiSeries.eq_zero_of_forall_mem_iFilter fun n => ?_)
  simp only [JacobiSeries.iFilter, Submodule.mem_iInf, LinearMap.mem_ker]
  intro m _
  rw [map_sub, sub_eq_zero]
  refine GradedCompletion.ext fun d => ?_
  have hM : 2 * m < 2 * m + d + 1 := by omega
  have hk := congrArg (fun s : Series H => s.component m) h
  simp only [Series.component_chiInverseSPhi ω α β _ m hM, Space.degreeProj_chiInverseSPhi] at hk
  have key (w : JacobiSeries ℚ (Fin g ⊕ Fin g)) : DiagramSpace.degreeProj d (DiagramSpace.keepY _
      (DiagramSpace.keep ℚ (DiagramSpace.vertexCount_stable m)
        (JacobiSeries.truncation w (2 * m + d + 1)))) = GradedCompletion.component _ d
      (JacobiSeries.iDegreePart ℚ _ m (JacobiSeries.yPart ℚ _ w)) := by
    rw [← JacobiSeries.degreeProj_truncation _ (show d < 2 * m + d + 1 by omega)]
    simp only [JacobiSeries.truncation, JacobiSeries.iDegreePart, JacobiSeries.yPart,
      GradedCompletion.component_mapL, map_sum, JacobiStruts.keep_keep_comm]
  rw [← key u, ← key v, keepY_eq_of_chiInverseSPhi_eq ω α β coord hc hk]

/-- **Every symplectic Jacobi diagram is a transport**, for vectors that span. -/
theorem exists_chiInverseSPhi_eq (hv : ∀ v, ∑ i, coord v i • Sum.elim β α i = v) (y : Space H) :
    ∃ z, Space.chiInverseSPhi ω α β z = y := by
  refine ⟨DiagramSpace.signed (DiagramSpace.glueExp 0 (-Space.transportWeight ω α β)
    (Space.coordMap coord y)), ?_⟩
  have h : DiagramSpace.keepY _ (DiagramSpace.glueExp 0 (-Space.transportWeight ω α β)
      (Space.coordMap coord y)) = DiagramSpace.glueExp 0 (-Space.transportWeight ω α β)
        (Space.coordMap coord y) := by
    rw [← keepY_coordMap, DiagramSpace.keepY_glueExp]
  rw [Space.chiInverseSPhi_eq_colourMap, ← DiagramSpace.signed_keepY, h, DiagramSpace.signed_signed,
    DiagramSpace.glueExp_glueExp, neg_add_cancel, DiagramSpace.glueExp_zero,
    Space.colourMap_coordMap coord _ hv]

/-- **The transport is onto**: every series of symplectic Jacobi diagrams comes from a series without
struts, for vectors that span. -/
theorem exists_series_chiInverseSPhi_eq (hv : ∀ v, ∑ i, coord v i • Sum.elim β α i = v)
    (y : Series H) : ∃ u, JacobiSeries.yPart ℚ _ u = u ∧ Series.chiInverseSPhi ω α β u = y := by
  choose z hz using fun k => exists_chiInverseSPhi_eq ω α β coord hv (y.component k)
  let u : JacobiSeries ℚ (Fin g ⊕ Fin g) := GradedCompletion.mk _ fun d =>
    ⟨∑ k ∈ Finset.range (2 * d + 1), DiagramSpace.degreeProj d (yDegreeProj _ k (z k)),
      Submodule.sum_mem _ fun _ _ => DiagramSpace.degreeProj_mem d _⟩
  have hu (d : ℕ) : GradedCompletion.component _ d u =
      ∑ k ∈ Finset.range (2 * d + 1), DiagramSpace.degreeProj d (yDegreeProj _ k (z k)) :=
    GradedCompletion.component_mk _ d
  refine ⟨u, GradedCompletion.ext fun d => ?_, funext fun k => Subtype.ext ?_⟩
  · rw [JacobiSeries.yPart, GradedCompletion.component_mapL, hu, map_sum]
    exact Finset.sum_congr rfl fun k _ => keepY_degreeProj_yDegreeProj k d _
  have hk : DiagramSpace.keep ℚ (DiagramSpace.vertexCount_stable k)
      (JacobiSeries.truncation u (2 * k + 1)) = yDegreeProj _ k (z k) := by
    rw [← degreeTrunc_yDegreeProj (Nat.lt_succ_self (2 * k)), JacobiSeries.truncation, map_sum,
      DiagramSpace.degreeTrunc, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [hu, map_sum]
    simp only [keep_degreeProj_yDegreeProj, Finset.sum_ite_eq']
    split_ifs with hd
    · rfl
    · rw [degreeProj_yDegreeProj_eq_zero]
      rw [Finset.mem_range] at hd
      omega
  change (Series.chiInverseSPhi ω α β u).component k = y.component k
  rw [Series.component_chiInverseSPhi ω α β _ k (Nat.lt_succ_self _),
    Space.degreeProj_chiInverseSPhi, hk, yDegreeProj, LinearMap.comp_apply,
    ← Space.degreeProj_chiInverseSPhi, Space.chiInverseSPhi_keepY, hz]
  exact (Space.degreeProj_of_mem k (y k).2).trans (if_pos rfl)

end

/-! ### The surface -/

/-- **On a surface the transport is a bijection** from the series without struts on the colours `i⁺`,
`i⁻` to the series of diagrams coloured by the homology, whatever the form. -/
theorem bijOn_chiInverseSPhi {g : ℕ} (ω : RationalHomology g →ₗ[ℚ] RationalHomology g →ₗ[ℚ] ℚ) :
    Set.BijOn (Series.chiInverseSPhi ω rationalMeridian rationalParallel)
      {u | JacobiSeries.yPart ℚ _ u = u} Set.univ := by
  have hc : ∀ i : Fin g ⊕ Fin g, LinearMap.pi (Sum.elim parallelCoord meridianCoord)
      (Sum.elim rationalParallel rationalMeridian i) = (Pi.single i 1 : Fin g ⊕ Fin g → ℚ) :=
    fun i => funext fun j => by
      rcases i with i | i <;> rcases j with j | j <;>
        simp [Pi.single_apply, parallelCoord_parallel, parallelCoord_meridian,
          meridianCoord_parallel, meridianCoord_meridian]
  have hv : ∑ i : Fin g ⊕ Fin g, (Sum.elim parallelCoord meridianCoord i).smulRight
      (Sum.elim rationalParallel rationalMeridian i) = LinearMap.id := by
    refine hom_ext_rationalClasses (fun i => ?_) fun i => ?_ <;>
    simp [LinearMap.sum_apply, Fintype.sum_sum_type, parallelCoord_parallel,
      parallelCoord_meridian, meridianCoord_parallel, meridianCoord_meridian]
  refine ⟨fun _ _ => Set.mem_univ _, fun u hu v hv h => ?_, fun y _ => ?_⟩
  · rw [← hu.out, ← hv.out, yPart_eq_of_chiInverseSPhi_eq ω _ _ _ hc h]
  · obtain ⟨u, hu, rfl⟩ := exists_series_chiInverseSPhi_eq ω rationalMeridian rationalParallel
      (LinearMap.pi (Sum.elim parallelCoord meridianCoord)) (fun v => by
        simpa using LinearMap.congr_fun hv v) y
    exact ⟨u, hu, rfl⟩

end FurtherTheory.CylinderValues

end
