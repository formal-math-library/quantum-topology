import Canon.AlgebraicTopology.Spectrum.Orthogonal.Examples

/-!
# The cube collapsed to the sphere

The circle coordinate in each direction collapses the cube `Iⁿ` to the sphere, the one-point
compactification of `ℝⁿ`. A loop in the sense of cubes is therefore a map of the sphere, on which
the orthogonal group acts.

## Main results

* `FurtherTheory.StableConjugation.cubeToSphere`: the collapse.
* `FurtherTheory.StableConjugation.exists_eq_comp`: a loop factors through it.
* `FurtherTheory.StableConjugation.continuous_map_mulVec`: the action on the sphere is continuous.
-/

open OnePoint SymmetricSpectrum Filter Topology
open scoped unitInterval Matrix

noncomputable section

namespace FurtherTheory

namespace StableConjugation

/-- The point of the simplex above a point of the interval. -/
def simplexPoint (t : I) : stdSimplex ℝ (Fin 2) :=
  stdSimplexHomeomorphUnitInterval.symm (σ t)

/-- The cube collapsed to the sphere by the circle coordinate in each direction. -/
def cubeToSphere (d : ℕ) : C(Fin (d + 1) → I, sphere (d + 1)) where
  toFun t := sphereComparison d (Quotient.mk _ fun i => simplexPoint (t i))
  continuous_toFun := (sphereComparison d).continuous.comp (continuous_quotient_mk'.comp
    (continuous_pi fun i => stdSimplexHomeomorphUnitInterval.symm.continuous.comp
      (unitInterval.continuous_symm.comp (continuous_apply i))))

theorem circleCoord_eq_coe_iff (t : I) (a : ℝ) :
    circleCoord.1 t = ((fun _ => a : Fin 1 → ℝ) : sphere 1) ↔
      ∃ h : 0 < (simplexPoint t).1 0 ∧ 0 < (simplexPoint t).1 1,
        stdSimplex.openHomeomorphReal ⟨simplexPoint t, h⟩ = a := by
  have e : circleCoord.1 t = if h : 0 < (simplexPoint t).1 0 ∧ 0 < (simplexPoint t).1 1 then
      (((Homeomorph.funUnique (Fin 1) ℝ).symm
        (stdSimplex.openHomeomorphReal ⟨simplexPoint t, h⟩) : Fin 1 → ℝ) : sphere 1) else ∞ := rfl
  rw [e]
  split_ifs with h
  · rw [coe_injective.eq_iff]
    refine ⟨fun h' => ⟨h, congrFun h' 0⟩, fun ⟨_, h'⟩ => funext fun _ => h'⟩
  · exact iff_of_false (infty_ne_coe _) fun ⟨h', _⟩ => h h'

theorem cubeToSphere_eq_coe_iff (d : ℕ) (t : Fin (d + 1) → I) (a : Fin (d + 1) → ℝ) :
    cubeToSphere d t = (a : sphere (d + 1)) ↔
      ∀ i, circleCoord.1 (t i) = ((fun _ => a i : Fin 1 → ℝ) : sphere 1) := by
  have e : cubeToSphere d t =
      if h : ∀ i, 0 < (simplexPoint (t i)).1 0 ∧ 0 < (simplexPoint (t i)).1 1 then
        ((fun i => stdSimplex.openHomeomorphReal ⟨simplexPoint (t i), h i⟩ : Fin (d + 1) → ℝ) :
          sphere (d + 1)) else ∞ := rfl
  simp only [circleCoord_eq_coe_iff]
  rw [e]
  split_ifs with h
  · rw [coe_injective.eq_iff]
    exact ⟨fun h' i => ⟨h i, congrFun h' i⟩, fun h' => funext fun i => (h' i).2⟩
  · exact iff_of_false (infty_ne_coe _) fun h' => h fun i => (h' i).1

theorem mem_boundary_iff {d : ℕ} (t : Fin d → I) : t ∈ Cube.boundary (Fin d) ↔
    ¬∀ i, 0 < (simplexPoint (t i)).1 0 ∧ 0 < (simplexPoint (t i)).1 1 := by
  have e : ∀ s : I, (0 < (simplexPoint s).1 0 ∧ 0 < (simplexPoint s).1 1) ↔
      ¬(s = 0 ∨ s = 1) := fun s => by
    change (0 : ℝ) < 1 - (1 - (s : ℝ)) ∧ (0 : ℝ) < 1 - s ↔ _
    rw [sub_sub_cancel, sub_pos, not_or]
    exact and_congr unitInterval.pos_iff_ne_zero unitInterval.lt_one_iff_ne_one
  simp only [Cube.boundary, Set.mem_ofPred_eq, e, not_forall, not_not]

theorem cubeToSphere_eq_infty_iff (d : ℕ) (t : Fin (d + 1) → I) :
    cubeToSphere d t = ∞ ↔ t ∈ Cube.boundary (Fin (d + 1)) := by
  rw [mem_boundary_iff]
  exact dite_eq_right_iff.trans ⟨fun h h' => coe_ne_infty _ (h h'), fun h h' => absurd h' h⟩

theorem simplexPoint_injective : Function.Injective simplexPoint :=
  stdSimplexHomeomorphUnitInterval.symm.injective.comp unitInterval.symm_bijective.injective

theorem eq_or_mem_boundary {d : ℕ} {s t : Fin (d + 1) → I}
    (h : cubeToSphere d s = cubeToSphere d t) :
    s = t ∨ s ∈ Cube.boundary (Fin (d + 1)) ∧ t ∈ Cube.boundary (Fin (d + 1)) := by
  rcases Quotient.exact ((sphereComparison d).injective h) with h | ⟨h₁, h₂⟩
  · exact Or.inl (funext fun i => simplexPoint_injective (congrFun h i))
  · exact Or.inr ⟨(mem_boundary_iff s).2 h₁, (mem_boundary_iff t).2 h₂⟩

theorem isQuotientMap_cubeToSphere (d : ℕ) : IsQuotientMap (cubeToSphere d) := by
  have hc := (cubeToSphere d).continuous
  refine hc.isClosedMap.isQuotientMap hc fun w => ?_
  obtain ⟨z, rfl⟩ := (sphereComparison d).surjective w
  induction z using Quotient.inductionOn with | h x => ?_
  refine ⟨fun i => σ (stdSimplexHomeomorphUnitInterval (x i)), ?_⟩
  change sphereComparison d (Quotient.mk _ fun i => simplexPoint _) = _
  simp only [simplexPoint, unitInterval.symm_symm, Homeomorph.symm_apply_apply]

theorem circleCoord_surjective : Function.Surjective circleCoord.1 := by
  intro w
  obtain ⟨z, rfl⟩ := circleHomeomorph.surjective w
  induction z using Quotient.inductionOn with | h x => ?_
  refine ⟨σ (stdSimplexHomeomorphUnitInterval x), ?_⟩
  change circleToSphere _ = _
  rw [unitInterval.symm_symm, Homeomorph.symm_apply_apply]
  rfl

/-- Permuting the coordinates of the cube permutes those of the sphere. -/
theorem cubeToSphere_comp_perm {d : ℕ} (t : Fin (d + 1) → I) (s : Equiv.Perm (Fin (d + 1))) :
    cubeToSphere d (t ∘ s) = OnePoint.map (fun a => a ∘ s) (cubeToSphere d t) := by
  generalize hx : cubeToSphere d t = x
  induction x using OnePoint.rec with
  | infty =>
    obtain ⟨i, hi⟩ := (cubeToSphere_eq_infty_iff d t).1 hx
    exact (cubeToSphere_eq_infty_iff d _).2 ⟨s.symm i, by simpa using hi⟩
  | coe a =>
    exact (cubeToSphere_eq_coe_iff d _ _).2 fun i => (cubeToSphere_eq_coe_iff d _ _).1 hx (s i)

/-- A loop is a map of the sphere. -/
theorem exists_eq_comp {Z : Type*} [TopologicalSpace Z] {z : Z} {d : ℕ}
    (p : GenLoop (Fin (d + 1)) Z z) :
    ∃ f : C(sphere (d + 1), Z), f ∞ = z ∧ ∀ t, p t = f (cubeToSphere d t) := by
  have hfac : Function.FactorsThrough (p.1 : C(Fin (d + 1) → I, Z)) (cubeToSphere d) :=
    fun a b hab => by
      rcases eq_or_mem_boundary hab with rfl | ⟨ha, hb⟩
      · rfl
      · exact (p.2 a ha).trans (p.2 b hb).symm
  have hl : ∀ v, (isQuotientMap_cubeToSphere d).lift p.1 hfac (cubeToSphere d v) = p v :=
    fun v => DFunLike.congr_fun ((isQuotientMap_cubeToSphere d).lift_comp p.1 hfac) v
  refine ⟨(isQuotientMap_cubeToSphere d).lift p.1 hfac, ?_, fun t => (hl t).symm⟩
  have a0 : (fun _ => 0 : Fin (d + 1) → I) ∈ Cube.boundary (Fin (d + 1)) := ⟨0, Or.inl rfl⟩
  rw [← (cubeToSphere_eq_infty_iff d _).2 a0, hl]
  exact p.2 _ a0

/-- Orthogonal matrices act continuously on the sphere. -/
theorem continuous_map_mulVec (m : ℕ) :
    Continuous fun p : Matrix.orthogonalGroup (Fin m) ℝ × sphere m =>
      OnePoint.map (p.1.1 *ᵥ ·) p.2 := by
  refine continuous_iff_continuousAt.2 fun ⟨A, x⟩ => ?_
  induction x using OnePoint.rec with
  | infty =>
    refine hasBasis_nhds_infty.tendsto_right_iff.2 fun K hK => ?_
    have hc : Continuous fun v : Fin m → ℝ => v ⬝ᵥ v := continuous_id.dotProduct continuous_id
    obtain ⟨R, hR⟩ := (hK.2.image hc).bddAbove
    have hL : IsCompact {v : Fin m → ℝ | v ⬝ᵥ v ≤ R} := by
      refine Metric.isCompact_of_isClosed_isBounded (isClosed_le hc continuous_const)
        ((Metric.isBounded_closedBall (x := 0) (r := √R)).subset fun v hv => ?_)
      rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg R)]
      refine fun i => Real.abs_le_sqrt (le_trans ?_ hv)
      rw [pow_two]
      exact Finset.single_le_sum (f := fun i => v i * v i) (fun i _ => mul_self_nonneg _)
        (Finset.mem_univ i)
    have hU := (isOpen_compl_image_coe.2 ⟨hL.isClosed, hL⟩).mem_nhds
      (show (∞ : sphere m) ∈ _ from infty_notMem_image_coe)
    filter_upwards [continuous_snd.continuousAt hU] with ⟨B, y⟩ hy
    induction y using OnePoint.rec with
    | infty => exact Or.inr rfl
    | coe w =>
      refine Or.inl ⟨B.1 *ᵥ w, fun hw => hy ⟨w, ?_, rfl⟩, rfl⟩
      have h : B.1 *ᵥ w ⬝ᵥ B.1 *ᵥ w = w ⬝ᵥ w := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
          (Matrix.mem_orthogonalGroup_iff' (Fin m) ℝ).1 B.2, Matrix.one_mulVec]
      exact h.ge.trans (hR ⟨_, hw, rfl⟩)
  | coe v =>
    have h : IsOpenEmbedding (Prod.map id ((↑) : (Fin m → ℝ) → sphere m) :
        Matrix.orthogonalGroup (Fin m) ℝ × (Fin m → ℝ) → _) :=
      IsOpenEmbedding.id.prodMap isOpenEmbedding_coe
    refine (h.continuousAt_iff (x := (A, v))).1 (Continuous.continuousAt ?_)
    exact continuous_coe.comp ((continuous_subtype_val.comp continuous_fst).matrix_mulVec
      continuous_snd)

end StableConjugation

end FurtherTheory
