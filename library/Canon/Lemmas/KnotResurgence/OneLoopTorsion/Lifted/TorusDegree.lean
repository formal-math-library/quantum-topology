/-
The degree of the labelling by the cells on a cusp torus.
-/
import Canon.Lemmas.KnotResurgence.OneLoopTorsion.Lifted.FlagLabels
import Canon.Lemmas.KnotResurgence.OneLoopTorsion.Lifted.FlagSubdivisions
import Canon.Lemmas.KnotResurgence.OneLoopTorsion.Lifted.TorusEnds
import Canon.Lemmas.KnotResurgence.OneLoopTorsion.Lifted.TorusPoints
import Canon.Lemmas.Triangulation.UniversalChains.LiftedSubdivision
import Canon.Lemmas.Triangulation.UniversalChains.SubdividedLabels
import Canon.Lemmas.Triangulation.UniversalChains.Winding

/-!
# The degree on a cusp torus

Choose at every point the dimension whose weight is largest relative to given weights.  On the
chamber of one flag in a torus the three choices meet only at the point with those weights.  If it
lies inside a triangle of a triangulation, fine subdivisions of the triangles count in that
chamber `1` or `-1` for this triangle and nothing for the others, so the signed triangles of the
torus count a sign at one end of an edge.

* `TuraevViro.GluedTetrahedra.exists_forall_windingCount`: the count of one triangle.
* `TuraevViro.GluedTetrahedra.exists_pick_degree`: **the degree on the tori is a sign**.
-/

noncomputable section

open Equiv Set Finsupp TupleComplex SingularSubdivision Module
open scoped Classical

attribute [-simp] CategoryTheory.End.mul_def CategoryTheory.End.one_def

namespace TuraevViro.GluedTetrahedra

/-- The three weights given by the first two. -/
def chamberWeight (a : ℝ × ℝ) : Fin 3 → ℝ := ![a.1, a.2, (1 / 3 - a.1 - 2 * a.2) / 3]

/-- Whether the first two weights are those of an interior point of a chamber. -/
def IsInnerWeight (a : chamberTriangle) : Prop :=
  0 < a.1.1 ∧ 0 < a.1.2 ∧ a.1.1 + 2 * a.1.2 < 1 / 3

theorem IsInnerWeight.pos {a : chamberTriangle} (ha : IsInnerWeight a) (l : Fin 3) :
    0 < chamberWeight a l := by
  obtain ⟨h0, h1, h2⟩ := ha
  fin_cases l <;> simp [chamberWeight] <;> linarith

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}

/-- The weights relative to given ones. -/
def weightRatio (T : GluedTetrahedra M) (a : chamberTriangle) (y : M) (l : Fin 3) : ℝ :=
  T.cellWeight y l / chamberWeight a l

theorem continuous_weightRatio (a : chamberTriangle) : Continuous (T.weightRatio a) :=
  continuous_pi fun l => ((continuous_apply l).comp continuous_cellWeight).div_const _

variable (hI : ∀ t a, T.ideal t a) {a : chamberTriangle} (ha : IsInnerWeight a)
  {pick : M → Fin 3} (hpick : ∀ y l, T.weightRatio a y l ≤ T.weightRatio a y (pick y))
  {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (hlow : ∀ y, δ₀ ≤ T.cellWeight y (pick y))
  {σ : C(Splx 2, M)} {c : T.Cusp} (hσ : ∀ x, σ x ∈ T.cuspTorus c) (t : T.Tet)
  (π : Perm (Fin 4))

include hI ha in
/-- Where the three relative weights agree in a chamber of a torus is one point. -/
theorem eq_chamberPoint_of_ratio {y : M} (hy : y ∈ T.cuspTorus c) (hO : y ∈ T.openChamber t π)
    (hr : ∀ l, T.weightRatio a y l = T.weightRatio a y 0) : y = T.chamberPoint t π a := by
  obtain ⟨-, p, hπ, hp⟩ := id hO
  obtain ⟨-, -, hsum⟩ := sorted_eq_shapePoint hI hy hπ hp
  have hw : ∀ l, T.cellWeight y l = T.weightRatio a y 0 * chamberWeight a l := fun l => by
    rw [← hr l, weightRatio, div_mul_cancel₀ _ (ha.pos l).ne']
  set κ := T.weightRatio a y 0 with hκdef
  have hκ : κ = 1 := by
    rw [hw 0, hw 1, hw 2] at hsum
    simp [chamberWeight] at hsum
    linarith
  obtain ⟨b, hb, hby⟩ := chamberPoint_chamberCoord hI hy hO
  rw [← hby]
  refine congrArg _ (Subtype.ext (hb.trans (Prod.ext ?_ ?_)))
  · simpa [chamberCoord, hκ, chamberWeight] using hw 0
  · simpa [chamberCoord, hκ, chamberWeight] using hw 1

variable [T2Space M]

include hI ha hpick hδ₀ hlow hσ in
/-- Small triples counted in the chamber lie near the point with the given weights. -/
theorem exists_forall_near {r : ℝ} (hr : 0 < r) :
    ∃ η > 0, ∀ w : Fin 3 → Splx 2, (∀ i j, dist (w i) (w j) < η) →
      Function.Injective (pick ∘ σ ∘ w) → σ (w 0) ∈ T.openChamber t π →
        ∃ x, σ x = T.chamberPoint t π a ∧ ∀ i, dist (w i) x < r := by
  let W : Splx 2 → Fin 3 → ℝ := fun x => T.cellWeight (σ x)
  let R : Splx 2 → Fin 3 → ℝ := fun x => T.weightRatio a (σ x)
  have hW : Continuous W := continuous_cellWeight.comp σ.continuous
  have hR : Continuous R := (continuous_weightRatio a).comp σ.continuous
  -- the part of the chamber with substantial weights and far from the point
  let K : Set (Splx 2) := {x | ∀ j, δ₀ / 2 ≤ W x j} ∩
    ({x | (∀ j, 0 < T.cellWeight (σ x) j) ∧ σ x ∉ T.openChamber t π}ᶜ ∩
      {x | ∀ x', σ x' = T.chamberPoint t π a → r / 2 ≤ dist x x'})
  have hK : IsCompact K := by
    refine IsClosed.isCompact (IsClosed.inter ?_ (IsClosed.inter
      (isOpen_preimage_openChamber hI σ hσ t π).2.isClosed_compl ?_))
    · simp only [Set.ofPred_forall]
      exact isClosed_iInter fun j => isClosed_le continuous_const ((continuous_apply j).comp hW)
    · simp only [Set.ofPred_forall]
      exact isClosed_iInter fun x' => isClosed_iInter fun _ =>
        isClosed_le continuous_const (continuous_id.dist continuous_const)
  obtain ⟨m, hm, hmK⟩ : ∃ m > 0, ∀ x ∈ K, m ≤ |R x 1 - R x 0| + |R x 2 - R x 0| := by
    refine hK.exists_forall_le' (by fun_prop : Continuous fun x =>
      |R x 1 - R x 0| + |R x 2 - R x 0|).continuousOn fun x hx => ?_
    obtain ⟨hw, hO, hfar⟩ := hx
    have hO' : σ x ∈ T.openChamber t π := by
      by_contra h
      exact hO ⟨fun j => lt_of_lt_of_le (half_pos hδ₀) (hw j), h⟩
    by_contra hle
    push Not at hle
    have h1 := abs_nonneg (R x 1 - R x 0)
    have h2 := abs_nonneg (R x 2 - R x 0)
    have e1 : R x 1 = R x 0 := sub_eq_zero.1 (abs_nonpos_iff.1 (by linarith))
    have e2 : R x 2 = R x 0 := sub_eq_zero.1 (abs_nonpos_iff.1 (by linarith))
    have hP := eq_chamberPoint_of_ratio hI ha t π (hσ x) hO' fun l => by
      fin_cases l
      exacts [rfl, e1, e2]
    have := hfar x hP
    rw [dist_self] at this
    linarith
  obtain ⟨η₁, hη₁, hu₁⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous hW) (δ₀ / 2) (half_pos hδ₀)
  obtain ⟨η₂, hη₂, hu₂⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous hR) (m / 5) (by linarith)
  refine ⟨min (r / 2) (min η₁ η₂), lt_min (half_pos hr) (lt_min hη₁ hη₂), fun w hw hinj hO => ?_⟩
  have hsurj : ∀ l, ∃ k, pick (σ (w k)) = l := Finite.injective_iff_surjective.1 hinj
  have hWd : ∀ k j, |W (w k) j - W (w 0) j| < δ₀ / 2 := fun k j => by
    rw [← Real.dist_eq]
    exact lt_of_le_of_lt (dist_le_pi_dist _ _ j)
      (hu₁ ((hw k 0).trans_le ((min_le_right _ _).trans (min_le_left _ _))))
  have hRd : ∀ k j, |R (w k) j - R (w 0) j| < m / 5 := fun k j => by
    rw [← Real.dist_eq]
    exact lt_of_le_of_lt (dist_le_pi_dist _ _ j)
      (hu₂ ((hw k 0).trans_le ((min_le_right _ _).trans (min_le_right _ _))))
  have hbig : ∀ l, δ₀ / 2 ≤ W (w 0) l := fun l => by
    obtain ⟨k, hk⟩ := hsurj l
    have h1 : δ₀ ≤ W (w k) l := hk ▸ hlow (σ (w k))
    linarith [(abs_lt.1 (hWd k l)).2]
  have hdom : ∀ l j, R (w 0) j ≤ R (w 0) l + 2 * (m / 5) := fun l j => by
    obtain ⟨k, hk⟩ := hsurj l
    have h1 : R (w k) j ≤ R (w k) l := hk ▸ hpick (σ (w k)) j
    linarith [(abs_lt.1 (hRd k l)).2, (abs_lt.1 (hRd k j)).1]
  by_contra hno
  push Not at hno
  have hmem : w 0 ∈ K := ⟨hbig, fun h => h.2 hO, fun x' hx' => by
    obtain ⟨i, hi⟩ := hno x' hx'
    by_contra hlt
    push Not at hlt
    linarith [dist_triangle (w i) (w 0) x', (hw i 0).trans_le (min_le_left _ _)]⟩
  have := hmK _ hmem
  rcases abs_cases (R (w 0) 1 - R (w 0) 0) with ⟨e, -⟩ | ⟨e, -⟩ <;>
    rcases abs_cases (R (w 0) 2 - R (w 0) 0) with ⟨e', -⟩ | ⟨e', -⟩ <;>
      linarith [hdom 0 1, hdom 1 0, hdom 0 2, hdom 2 0]

include hI hδ₀ hlow hσ in
/-- Small quadruples with three labels do not leave the chamber. -/
theorem exists_forall_sameSide :
    ∃ η > 0, ∀ w : Fin 4 → Splx 2, (∀ i j, dist (w i) (w j) < η) →
      (∃ i : Fin 4, Function.Injective ((pick ∘ σ) ∘ w ∘ i.succAbove)) →
        (∀ i, w i ∈ σ ⁻¹' T.openChamber t π) ∨ ∀ i, w i ∉ σ ⁻¹' T.openChamber t π := by
  let W : Splx 2 → Fin 3 → ℝ := fun x => T.cellWeight (σ x)
  have hW : Continuous W := continuous_cellWeight.comp σ.continuous
  have hS : IsCompact {x | ∀ j, δ₀ / 2 ≤ W x j} := by
    refine IsClosed.isCompact ?_
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun j => isClosed_le continuous_const ((continuous_apply j).comp hW)
  obtain ⟨hO, hO'⟩ := isOpen_preimage_openChamber hI σ hσ t π
  obtain ⟨η₁, hη₁, hball⟩ := lebesgue_number_lemma_of_metric hS
    (c := fun b : Bool => bif b then σ ⁻¹' T.openChamber t π
      else {x | (∀ j, 0 < T.cellWeight (σ x) j) ∧ σ x ∉ T.openChamber t π})
    (fun b => by cases b; exacts [hO', hO]) fun x hx => by
      by_cases h : σ x ∈ T.openChamber t π
      · exact mem_iUnion.2 ⟨true, h⟩
      · exact mem_iUnion.2 ⟨false, fun j => lt_of_lt_of_le (half_pos hδ₀) (hx j), h⟩
  obtain ⟨η₂, hη₂, hu⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous hW) (δ₀ / 2) (half_pos hδ₀)
  refine ⟨min η₁ η₂, lt_min hη₁ hη₂, fun w hw ⟨i, hi⟩ => ?_⟩
  have hmem : w 0 ∈ {x | ∀ j, δ₀ / 2 ≤ W x j} := fun l => by
    obtain ⟨k, hk⟩ := Finite.injective_iff_surjective.1 hi l
    have h1 : δ₀ ≤ W (w (i.succAbove k)) l := by
      simp only [Function.comp_apply] at hk
      exact hk ▸ hlow (σ (w (i.succAbove k)))
    have h2 := lt_of_le_of_lt (dist_le_pi_dist (W (w (i.succAbove k))) (W (w 0)) l)
      (hu ((hw (i.succAbove k) 0).trans_le (min_le_right _ _)))
    rw [Real.dist_eq] at h2
    linarith [(abs_lt.1 h2).2]
  obtain ⟨b, hb⟩ := hball (w 0) hmem
  have hin := fun j => hb (Metric.mem_ball.2 ((hw j 0).trans_le (min_le_left _ _)))
  cases b
  · exact Or.inr fun j => (hin j).2
  · exact Or.inl hin

include hI ha hpick hσ in
/-- A small triangle in the weights round the point counts one. -/
theorem exists_small_chain (hinj : Function.Injective σ) {u₀ : Splx 2} (hu₀ : ∀ i, 0 < u₀ i)
    (hσu : σ u₀ = T.chamberPoint t π a) :
    ∃ r > 0, ∀ η > 0, ∃ C : Chain (Splx 2) 3,
      (∀ w ∈ C.support, ∀ i j, dist (w i) (w j) < η) ∧
        (∀ w ∈ (bdry (Splx 2) 2 C).support, ∀ i, w i ∉ Metric.ball u₀ r) ∧
        windingCount (pick ∘ σ) (σ ⁻¹' T.openChamber t π) C = 1 := by
  have hwa : T.cellWeight (σ u₀) = chamberWeight a := by
    rw [hσu, cellWeight_chamberPoint]
    rfl
  have hu₀O : σ u₀ ∈ T.openChamber t π :=
    ⟨fun j => by rw [hwa]; exact ha.pos j, _, isSorted_shapePoint a.2 π, hσu.symm⟩
  -- a plane piece round `u₀`
  let flat : ℝ × ℝ → Fin 3 → ℝ := fun z => ![z.1, z.2, 1 - z.1 - z.2]
  have hflat : Continuous flat := continuous_pi fun i => by
    fin_cases i <;> simp [flat] <;> fun_prop
  have hu3 : flat (u₀ 0, u₀ 1) = u₀ := by
    have h := stdSimplex.sum_eq_one u₀
    rw [Fin.sum_univ_three] at h
    funext i
    fin_cases i <;> simp [flat]
    linarith
  have hopen : IsOpen {z : ℝ × ℝ | ∀ i, 0 < flat z i} := by
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i =>
      isOpen_lt continuous_const ((continuous_apply i).comp hflat)
  have hsimp : ∀ z, (∀ i, 0 < flat z i) → flat z ∈ stdSimplex ℝ (Fin 3) := fun z hz =>
    ⟨fun i => (hz i).le, by simp [flat, Fin.sum_univ_three]⟩
  let plane : {z : ℝ × ℝ | ∀ i, 0 < flat z i} → Splx 2 := fun z => ⟨flat z, hsimp z z.2⟩
  have hplane : Continuous plane := (hflat.comp continuous_subtype_val).subtype_mk _
  have hz₀ : ((u₀ 0, u₀ 1) : ℝ × ℝ) ∈ {z : ℝ × ℝ | ∀ i, 0 < flat z i} := fun i => by
    rw [hu3]; exact hu₀ i
  have hp₀ : plane ⟨_, hz₀⟩ = u₀ := stdSimplex.ext hu3
  obtain ⟨ρ, hρ, hρsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    ((hopen.isOpenMap_subtype_val _ ((isOpen_preimage_openChamber hI σ hσ t π).1.preimage
      hplane)).mem_nhds ⟨⟨_, hz₀⟩, (show σ (plane ⟨_, hz₀⟩) ∈ T.openChamber t π by
      rw [hp₀]; exact hu₀O), rfl⟩)
  set B := Metric.closedBall ((u₀ 0, u₀ 1) : ℝ × ℝ) ρ
  have hmemB : ∀ z ∈ B, ∃ hz : ∀ i, 0 < flat z i, σ (plane ⟨z, hz⟩) ∈ T.openChamber t π :=
    fun z hz => by
      obtain ⟨z', hz', rfl⟩ := hρsub hz
      exact ⟨z'.2, hz'⟩
  let κ : B → Splx 2 := fun z => plane ⟨z.1, (hmemB z.1 z.2).choose⟩
  have hκc : Continuous κ := hplane.comp (continuous_subtype_val.subtype_mk _)
  have hκO : ∀ z, σ (κ z) ∈ T.openChamber t π := fun z => (hmemB z.1 z.2).choose_spec
  let ψ : B → ℝ × ℝ := fun z => T.chamberCoord (σ (κ z))
  have hψc : Continuous ψ := T.continuous_chamberCoord.comp (σ.continuous.comp hκc)
  have hψi : Function.Injective ψ := fun z z' e => by
    obtain ⟨b, hb, hby⟩ := chamberPoint_chamberCoord hI (hσ (κ z)) (hκO z)
    obtain ⟨b', hb', hby'⟩ := chamberPoint_chamberCoord hI (hσ (κ z')) (hκO z')
    obtain rfl : b = b' := Subtype.ext (hb.trans (e.trans hb'.symm))
    have h := congrArg Subtype.val (hinj (hby.symm.trans hby'))
    exact Subtype.ext (Prod.ext (congrFun h 0) (congrFun h 1))
  let F : ℝ × ℝ → ℝ × ℝ := fun z => if hz : z ∈ B then ψ ⟨z, hz⟩ else 0
  have hFc : ContinuousOn F B := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact hψc.congr fun z => by simp [F, z.2]
  have hFi : InjOn F B := fun z hz z' hz' e => by
    simp only [F, dif_pos hz, dif_pos hz'] at e
    exact congrArg Subtype.val (hψi e)
  have hnhds := Brouwer.mem_interior_image_of_injOn rfl hFc hFi
    (p := (u₀ 0, u₀ 1)) (Metric.ball_subset_interior_closedBall (Metric.mem_ball_self hρ))
  have hF₀ : F (u₀ 0, u₀ 1) = a.1 := by
    have hz : ((u₀ 0, u₀ 1) : ℝ × ℝ) ∈ B := Metric.mem_closedBall_self hρ.le
    simp only [F, dif_pos hz, ψ]
    rw [show κ ⟨_, hz⟩ = u₀ from stdSimplex.ext hu3, hσu, chamberCoord_chamberPoint]
  rw [hF₀, mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hnhds
  obtain ⟨ε₀, hε₀, hεsub⟩ := hnhds
  set ε := min (ε₀ / 4) (1 / 2) with hεdef
  have hε : 0 < ε := lt_min (by linarith) (by norm_num)
  have hε1 : ε ≤ ε₀ / 4 := min_le_left _ _
  have hε2 : ε ≤ 1 / 2 := min_le_right _ _
  obtain ⟨h0, h1, h2⟩ := id ha
  let mean : Splx 2 → ℝ := fun x => 3 * (chamberWeight a 0 * x 0 + 2 * chamberWeight a 1 * x 1 +
    3 * chamberWeight a 2 * x 2)
  have hmean : ∀ x, 0 ≤ mean x ∧ mean x ≤ 1 := fun x => by
    have hx := stdSimplex.sum_eq_one x
    rw [Fin.sum_univ_three] at hx
    have e : ∀ i, 0 ≤ x i := stdSimplex.zero_le x
    simp only [mean, chamberWeight, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have := mul_le_mul_of_nonneg_left (stdSimplex.le_one x 0) h0.le
    have := mul_le_mul_of_nonneg_left (stdSimplex.le_one x 1) h1.le
    have := mul_le_mul_of_nonneg_left (stdSimplex.le_one x 2)
      (show (0 : ℝ) ≤ 1 / 3 - a.1.1 - 2 * a.1.2 by linarith)
    have := mul_nonneg h0.le (e 0)
    have := mul_nonneg h1.le (e 1)
    have := mul_nonneg (show (0 : ℝ) ≤ 1 / 3 - a.1.1 - 2 * a.1.2 by linarith) (e 2)
    constructor <;> linarith
  have hdev : ∀ x l, |ε * (x l - mean x)| ≤ ε := fun x l => by
    rw [abs_mul, abs_of_pos hε]
    refine mul_le_of_le_one_right hε.le (abs_le.2 ⟨?_, ?_⟩) <;>
      linarith [hmean x, stdSimplex.le_one x l, stdSimplex.zero_le x l]
  let A : Splx 2 → ℝ × ℝ := fun x =>
    (chamberWeight a 0 * (1 + ε * (x 0 - mean x)), chamberWeight a 1 * (1 + ε * (x 1 - mean x)))
  have hA : ∀ x, A x ∈ range ψ := fun x => by
    have hd : A x ∈ Metric.ball a.1 ε₀ := by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      have b0 : |a.1.1 * (ε * (x 0 - mean x))| ≤ ε := by
        rw [abs_mul, abs_of_pos h0]
        exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith)).trans (hdev x 0)
      have b1 : |a.1.2 * (ε * (x 1 - mean x))| ≤ ε := by
        rw [abs_mul, abs_of_pos h1]
        exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith)).trans (hdev x 1)
      simp only [A, chamberWeight, Matrix.cons_val_zero, Matrix.cons_val_one, Real.dist_eq]
      constructor
      · rw [show a.1.1 * (1 + ε * (x 0 - mean x)) - a.1.1 = a.1.1 * (ε * (x 0 - mean x)) by ring]
        linarith
      · rw [show a.1.2 * (1 + ε * (x 1 - mean x)) - a.1.2 = a.1.2 * (ε * (x 1 - mean x)) by ring]
        linarith
    obtain ⟨z, hz, e⟩ := hεsub hd
    exact ⟨⟨z, hz⟩, by simpa [F, hz] using e⟩
  have hAc : Continuous A := by
    have hc : ∀ l, Continuous fun x : Splx 2 => x l := fun l =>
      (continuous_apply l).comp continuous_subtype_val
    have hm : Continuous mean :=
      continuous_const.mul (((continuous_const.mul (hc 0)).add (continuous_const.mul (hc 1))).add
        (continuous_const.mul (hc 2)))
    exact (continuous_const.mul
        (continuous_const.add (continuous_const.mul ((hc 0).sub hm)))).prodMk
      (continuous_const.mul (continuous_const.add (continuous_const.mul ((hc 1).sub hm))))
  have : CompactSpace B := isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  let e := (hψc.isClosedEmbedding hψi).isEmbedding.toHomeomorph
  let τ : C(Splx 2, Splx 2) :=
    ⟨fun x => κ (e.symm ⟨A x, hA x⟩), hκc.comp (e.symm.continuous.comp (hAc.subtype_mk _))⟩
  have hτ : ∀ x, T.chamberCoord (σ (τ x)) = A x := fun x =>
    congrArg Subtype.val (e.apply_symm_apply ⟨A x, hA x⟩)
  have hτO : ∀ x, σ (τ x) ∈ T.openChamber t π := fun x => hκO _
  have hratio : ∀ x l, T.weightRatio a (σ (τ x)) l = 1 + ε * (x l - mean x) := fun x l => by
    obtain ⟨-, p, hπ, hp⟩ := hτO x
    obtain ⟨-, -, hsum⟩ := sorted_eq_shapePoint hI (hσ _) hπ hp
    have e0 : T.cellWeight (σ (τ x)) 0 = _ := congrArg Prod.fst (hτ x)
    have e1 : T.cellWeight (σ (τ x)) 1 = _ := congrArg Prod.snd (hτ x)
    rw [weightRatio, div_eq_iff (ha.pos l).ne']
    rw [e0, e1] at hsum
    fin_cases l
    · exact e0.trans (mul_comm _ _)
    · exact e1.trans (mul_comm _ _)
    · simp only [A, chamberWeight, Matrix.cons_val_zero, Matrix.cons_val_one] at hsum
      simp only [mean, chamberWeight, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val] at hsum ⊢
      linear_combination hsum / 3
  have hK : RespectsFaces (id : Fin 3 → Fin 3) fun x => pick (σ (τ x)) := fun x => by
    refine ⟨pick (σ (τ x)), rfl, fun h0 => ?_⟩
    have hle : ∀ j, x j ≤ x (pick (σ (τ x))) := fun j => by
      have := hpick (σ (τ x)) j
      rw [hratio, hratio] at this
      nlinarith
    have hx := stdSimplex.sum_eq_one x
    rw [Fin.sum_univ_three] at hx
    linarith [hle 0, hle 1, hle 2]
  let Bd : Set (Splx 2) := {x | ∃ i, x i = 0}
  have hBd : IsCompact Bd := by
    refine IsClosed.isCompact ?_
    simp only [Bd, Set.ofPred_exists]
    exact isClosed_iUnion_of_finite fun i =>
      isClosed_eq ((continuous_apply i).comp continuous_subtype_val) continuous_const
  obtain ⟨r, hr, hrBd⟩ : ∃ r > 0, ∀ x ∈ Bd, r ≤ dist (τ x) u₀ := by
    refine hBd.exists_forall_le' (τ.continuous.dist continuous_const).continuousOn
      fun x ⟨i, hi⟩ => dist_pos.2 fun hx => ?_
    have h1 : ∀ l, x l = mean x := fun l => by
      have := hratio x l
      rw [hx, weightRatio, hwa, div_self (ha.pos l).ne'] at this
      nlinarith
    have hsum := stdSimplex.sum_eq_one x
    rw [Fin.sum_univ_three, h1 0, h1 1, h1 2] at hsum
    linarith [h1 i]
  refine ⟨r, hr, fun η hη => ?_⟩
  obtain ⟨δ, hδ, hτδ⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous τ.continuous) η hη
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hδ (shrink_lt_one 2)
  refine ⟨TupleComplex.map τ 3 (TriangulationB.vertexSubdiv N 2), fun w hw i j => ?_,
    fun w hw i => ?_, ?_⟩
  · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hw)
    exact hτδ (lt_of_le_of_lt (chainMeshLE_sd_iterate_vertices 2 N v hv i j) hN)
  · rw [← map_bdry, TriangulationB.bdry_vertexSubdiv, map_sum] at hw
    obtain ⟨k, -, hk⟩ := Finset.mem_biUnion.1 (support_finsetSum hw)
    rw [map_smul] at hk
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support (Finsupp.support_smul hk))
    obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hv)
    rw [Metric.mem_ball, not_lt]
    refine hrBd _ ⟨k, ?_⟩
    change (stdSimplex.map k.succAbove (u i) : Fin 3 → ℝ) k = 0
    rw [stdSimplex.map_coe]
    simp [FunOnFinite.linearMap_apply_apply, Fin.succAbove_ne]
  · rw [windingCount, TupleComplex.map, lmapDomain_apply, linearCombination_mapDomain]
    let o : Fin 3 → Fin 3 → ℤ := fun p q =>
      if p = 0 ∧ q = 1 then 1 else if p = 1 ∧ q = 0 then -1 else 0
    refine Eq.trans
      (LinearMap.congr_fun (congrArg (Finsupp.linearCombination ℤ) (funext fun v => ?_)) _)
      ((linearCombination_vertexSubdiv_two o (by decide) (by decide)
        (fun p => labelSign (p 0) (p 1) (p 2)) (by decide +kernel) hK N).trans (by decide))
    exact if_pos (hτO (v 0))

include hI ha hpick hδ₀ hlow hσ in
/-- **The count of a fine triangle in a chamber.** -/
theorem exists_forall_windingCount (hinj : Function.Injective σ) :
    ∃ N₀, ∃ k : ℤ,
      ((∃ u₀, (∀ i, 0 < u₀ i) ∧ σ u₀ = T.chamberPoint t π a) → k = 1 ∨ k = -1) ∧
        ((∀ x, σ x ≠ T.chamberPoint t π a) → k = 0) ∧
          ((∃ u₀, (∀ i, 0 < u₀ i) ∧ σ u₀ = T.chamberPoint t π a) ∨
            (∀ x, σ x ≠ T.chamberPoint t π a) → ∀ N ≥ N₀,
              windingCount (pick ∘ σ) (σ ⁻¹' T.openChamber t π)
                (TriangulationB.vertexSubdiv N 2) = k) := by
  by_cases hu : ∃ u₀, (∀ i, 0 < u₀ i) ∧ σ u₀ = T.chamberPoint t π a
  · obtain ⟨u₀, hu₀, hσu⟩ := hu
    obtain ⟨N₀, k, hk, hN⟩ := exists_windingCount_sd_iterate hu₀ (pick ∘ σ)
      (σ ⁻¹' T.openChamber t π) (fun r hr => by
        obtain ⟨η, hη, hnear⟩ := exists_forall_near hI ha hpick hδ₀ hlow hσ t π hr
        refine ⟨η, hη, fun w hw hi hO i => ?_⟩
        obtain ⟨x, hx, hd⟩ := hnear w hw hi hO
        rw [← hinj (hx.trans hσu.symm)]
        exact Metric.mem_ball.2 (hd i))
      (exists_forall_sameSide hI hδ₀ hlow hσ t π)
      (exists_small_chain hI ha hpick hσ t π hinj hu₀ hσu)
    exact ⟨N₀, k, fun _ => hk, fun h => absurd hσu (h u₀), fun _ => hN⟩
  obtain ⟨η, hη, hnear⟩ := exists_forall_near hI ha hpick hδ₀ hlow hσ t π zero_lt_one
  obtain ⟨N₀, hN₀⟩ := exists_pow_lt_of_lt_one hη (shrink_lt_one 2)
  refine ⟨N₀, 0, fun h => absurd h hu, fun _ => rfl, fun h N hN => ?_⟩
  refine apply_eq_zero_of_support _ fun w hw => ?_
  rw [windingCount_single]
  split_ifs with hO
  swap; · rfl
  refine labelSign_eq_zero _ _ _ fun hi => ?_
  obtain ⟨x, hx, -⟩ := hnear w (fun i j => lt_of_le_of_lt
    (chainMeshLE_sd_iterate_vertices 2 N w hw i j)
    (lt_of_le_of_lt (pow_le_pow_of_le_one (shrink_nonneg 2) (shrink_lt_one 2).le hN) hN₀))
    (by convert hi using 1; funext j; fin_cases j <;> rfl) hO
  exact (h.resolve_left hu) x hx

variable {x₀ : M} (γ : ∀ t, Path.Homotopic.Quotient x₀ (T.centre t)) (h : T.IsOrientedIdeal)
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {C : Set E} (f : C(C, M))
  (hC : Convex ℝ C) (c₀ : C) (hf : f c₀ = x₀)

include h in
/-- **The signed triangles of a cusp torus have degree `±1`**: for a triangulation in which the
tori are subcomplexes a choice of dimensions makes the fine subdivided lifted triangles of every
torus count a sign at an end of an edge in it. -/
theorem exists_pick_degree (K : TriangulationB M)
    (hK : ∀ c, ∀ y ∈ T.cuspTorus c, ∃ s ∈ K.faces, K.carrier s ⊆ T.cuspTorus c ∧ y ∈ K.carrier s) :
    ∃ pick : M → Fin 3, ∃ δ₀ > 0, (∀ y, δ₀ ≤ T.cellWeight y (pick y)) ∧
      ∀ (c : T.Cusp) (ε : K.Simplex 2 → ℤ), K.IsTriangleSigning (T.cuspTorus c) ε →
        ∀ Ls : K.Simplex 2 → C(Splx 2, C), (∀ s x, f (Ls s x) = s.toSingular x) →
          ∃ v : T.CuspVertex, CuspVertex.cusp T v = c ∧
            ∃ N₀, ∃ k : ℤ, (k = 1 ∨ k = -1) ∧ ∀ N ≥ N₀,
              ∑ s, ε s * linearCombination ℤ (fun w : Fin 3 → C =>
                tripleSign (pick ∘ f ∘ w) * endCoeff h v (pointFlag T γ f hC c₀ hf (w 0)))
                (TupleComplex.map (Ls s) 3 (TriangulationB.vertexSubdiv N 2)) = k := by
  have hI : ∀ t a, T.ideal t a := h.1
  choose x hx using fun c : T.Cusp => (Quot.mk_surjective c : ∃ x, Quot.mk _ x = c)
  let vc : T.Cusp → T.CuspVertex := fun c => T.vertexAt
    ⟨((x c).1, (x c).2, (x c).2 + 1), (by decide : ∀ i : Fin 4, i ≠ i + 1) _⟩
  choose t π coe hcoe hvert hend using fun c => exists_endFlag h (x₀ := x₀) (vc c)
  have hz : ∀ c, T.cuspAt (t c) (π c 0) = c := fun c => by
    have := congrArg (CuspVertex.cusp T) (hvert c)
    exact this.trans (hx c)
  obtain ⟨a, ha1, ha2, ha3, hgen⟩ :=
    T.exists_generic_weights hI K hK (fun c => (t c, π c)) hz
  have ha : IsInnerWeight a := ⟨ha1, ha2, ha3⟩
  choose pick hpick using fun y => Finset.exists_max_image Finset.univ (T.weightRatio a y)
    Finset.univ_nonempty
  obtain ⟨pick', hpick'⟩ := T.exists_pick hI
  obtain ⟨l₀, -, hl₀⟩ := Finset.exists_min_image Finset.univ (chamberWeight a) Finset.univ_nonempty
  have hlow : ∀ y, chamberWeight a l₀ / 27 ≤ T.cellWeight y (pick y) := fun y => by
    have h1 := (hpick y).2 (pick' y) (Finset.mem_univ _)
    rw [weightRatio, weightRatio, div_le_div_iff₀ (ha.pos _) (ha.pos _)] at h1
    have hw1 : chamberWeight a (pick' y) ≤ 1 := by
      generalize pick' y = l
      fin_cases l <;> simp [chamberWeight] <;> linarith
    have h2 := mul_le_mul (hpick' y) (hl₀ (pick y) (Finset.mem_univ _)) (ha.pos _).le
      (cellWeight_nonneg _ _)
    have h3 := mul_le_mul_of_nonneg_left hw1 (cellWeight_nonneg (T := T) y (pick y))
    linarith
  have hδ₀ : 0 < chamberWeight a l₀ / 27 := div_pos (ha.pos _) (by norm_num)
  refine ⟨pick, _, hδ₀, hlow, fun c ε hε Ls hLs => ?_⟩
  obtain ⟨s₀, u₀, hs₀, hu₀, hsu, honly⟩ := hgen c
  -- the count of each triangle
  have hcount : ∀ s : K.Simplex 2, ∃ N₀, ∀ N ≥ N₀, ∃ k : ℤ,
      (s = s₀ → k = 1 ∨ k = -1) ∧ (s ≠ s₀ → k = 0 ∨ ε s = 0) ∧
        ε s * linearCombination ℤ (fun w : Fin 3 → C =>
          tripleSign (pick ∘ f ∘ w) * endCoeff h (vc c) (pointFlag T γ f hC c₀ hf (w 0)))
          (TupleComplex.map (Ls s) 3 (TriangulationB.vertexSubdiv N 2)) = ε s * (coe c * k) ∧
        ∀ N' ≥ N₀, ε s * linearCombination ℤ (fun w : Fin 3 → C =>
          tripleSign (pick ∘ f ∘ w) * endCoeff h (vc c) (pointFlag T γ f hC c₀ hf (w 0)))
          (TupleComplex.map (Ls s) 3 (TriangulationB.vertexSubdiv N' 2)) = ε s * (coe c * k) := by
    intro s
    by_cases hsc : K.carrier s.1 ⊆ T.cuspTorus c
    swap
    · refine ⟨0, fun N _ => ⟨1, fun _ => Or.inl rfl, fun _ => Or.inr ((hε s).2 hsc), ?_, ?_⟩⟩
      · simp [(hε s).2 hsc]
      · exact fun _ _ => by simp [(hε s).2 hsc]
    have hσ : ∀ x, s.toSingular x ∈ T.cuspTorus c := fun x =>
      hsc (TriangulationB.Simplex.toSingular_mem_carrier K s x)
    obtain ⟨N₁, k, hk1, hk0, hkN⟩ := exists_forall_windingCount hI ha
      (fun y l => (hpick y).2 l (Finset.mem_univ _)) hδ₀ hlow (σ := s.toSingular) hσ (t c) (π c)
      (TriangulationB.Simplex.toSingular_injective K s)
    obtain ⟨N₂, hN₂⟩ := T.exists_forall_isFlagFine_vertexSubdiv f pick hδ₀ hlow (Ls s)
    have hcase : (∃ u₀, (∀ i, 0 < u₀ i) ∧ s.toSingular u₀ = T.chamberPoint (t c) (π c) a) ∨
        ∀ x, s.toSingular x ≠ T.chamberPoint (t c) (π c) a := by
      by_cases hs : s = s₀
      · subst hs
        exact Or.inl ⟨u₀, hu₀, hsu⟩
      · exact Or.inr fun x hx => hs (honly s x hx).1
    have key : ∀ N ≥ max N₁ N₂, linearCombination ℤ (fun w : Fin 3 → C =>
        tripleSign (pick ∘ f ∘ w) * endCoeff h (vc c) (pointFlag T γ f hC c₀ hf (w 0)))
        (TupleComplex.map (Ls s) 3 (TriangulationB.vertexSubdiv N 2)) = coe c * k := fun N hN => by
      rw [← hkN hcase N ((le_max_left _ _).trans hN), TupleComplex.map, lmapDomain_apply,
        linearCombination_mapDomain, windingCount, linearCombination_apply,
        linearCombination_apply, Finsupp.sum, Finsupp.sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun w hw => ?_
      have hfine : T.IsFlagFine f pick (Ls s ∘ w) := hN₂ N ((le_max_right _ _).trans hN) w hw
      have hval : ∀ i, f (Ls s (w i)) = s.toSingular (w i) := fun i => hLs s (w i)
      simp only [Function.comp_apply, smul_eq_mul]
      rw [show (pick ∘ f ∘ (Ls s ∘ w)) = fun i => pick (s.toSingular (w i)) from
        funext fun i => congrArg pick (hval i)]
      have hsign : tripleSign (fun i => pick (s.toSingular (w i))) =
          labelSign (pick (s.toSingular (w 0))) (pick (s.toSingular (w 1)))
            (pick (s.toSingular (w 2))) := rfl
      by_cases h0 : tripleSign (fun i => pick (s.toSingular (w i))) = 0
      · rw [h0, zero_mul, mul_zero]
        rw [← hsign, h0]
        simp
      have hpos : ∀ j, 0 < T.cellWeight (s.toSingular (w 0)) j := fun j => by
        obtain ⟨i, hi⟩ : ∃ i, pick (s.toSingular (w i)) = j := by
          by_contra hne
          push Not at hne
          exact h0 (tripleSign_eq_zero _ j hne)
        have := hfine (Ls s (w i)) (Ls s (w 0)) (subset_convexHull ℝ _ ⟨i, rfl⟩)
          (subset_convexHull ℝ _ ⟨0, rfl⟩)
        rwa [hval, hval, hi] at this
      rw [hend c]
      have hflag : (pointFlag T γ f hC c₀ hf (Ls s (w 0))).1 = t c ∧
          (pointFlag T γ f hC c₀ hf (Ls s (w 0))).2.1 = π c ↔
            s.toSingular (w 0) ∈ T.openChamber (t c) (π c) :=
        (flagAt_eq_iff hI γ (c := c) (y := f (Ls s (w 0))) (by rw [hval]; exact hσ _)
          (by rw [hval]; exact hpos) (TriangulationB.segmentClass f hC c₀ hf (Ls s (w 0)))
          (t c) (π c)).trans (by rw [hval])
      by_cases hO : s.toSingular (w 0) ∈ T.openChamber (t c) (π c)
      · rw [if_pos (hflag.2 hO),
          if_pos (show w 0 ∈ s.toSingular ⁻¹' T.openChamber (t c) (π c) from hO), hsign]
        ring
      · rw [if_neg (mt hflag.1 hO),
          if_neg (show w 0 ∉ s.toSingular ⁻¹' T.openChamber (t c) (π c) from hO)]
        ring
    refine ⟨max N₁ N₂, fun N hN => ⟨k, fun hs => ?_, fun hs => ?_, by rw [key N hN],
      fun N' hN' => by rw [key N' hN']⟩⟩
    · subst hs
      exact hk1 ⟨u₀, hu₀, hsu⟩
    · exact Or.inl (hk0 fun x hx => hs (honly s x hx).1)
  choose Ns hNs using hcount
  choose k hk1 hk0 hk hk' using fun s => hNs s (Ns s) le_rfl
  refine ⟨vc c, hx c, Finset.univ.sup Ns, ε s₀ * (coe c * k s₀), ?_, fun N hN => ?_⟩
  · rcases (hε s₀).1 hs₀ with e | e <;> rcases hcoe c with e' | e' <;>
      rcases hk1 s₀ rfl with e'' | e'' <;> simp [e, e', e'']
  · rw [Finset.sum_congr rfl fun s _ => hk' s N ((Finset.le_sup (Finset.mem_univ s)).trans hN),
      Finset.sum_eq_single s₀ (fun s _ hs => by rcases hk0 s hs with e | e <;> simp [e]) (by simp)]

end TuraevViro.GluedTetrahedra

end
