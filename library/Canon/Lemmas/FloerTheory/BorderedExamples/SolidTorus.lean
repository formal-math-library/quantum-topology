/-
The modules of the standard diagram of the solid torus.
-/
import Canon.Lemmas.BorderedFloer.CountModule.CurveClasses
import Canon.Lemmas.BorderedFloer.CountModule.Module
import Canon.Lemmas.BorderedFloer.EastInfinity
import Canon.Lemmas.BorderedFloer.EmbeddedCurve.Link
import Canon.Lemmas.BorderedFloer.RectangleCurve
import Canon.Lemmas.FloerTheory.BorderedExamples.GenericModules

/-!
# The modules of the solid torus

The standard diagram of the solid torus has genus one, one generator and two regions, both at the
puncture.  So it is provincially admissible, and a curve without chords has the empty domain, of
index zero: none is counted.  The coefficient of the generator in `δ¹` of itself then has no
horizontal part, and the only other section over the pair that the generator does not occupy is
the strand between its two points, whose square and differential vanish.  Hence the type D
structure exists for every admissible structure, and a type A module for some.

## Main results

* `FloerTheory.BorderedExamples.curveCount_nil`: no curve without chords is counted.
* `FloerTheory.BorderedExamples.exists_isTypeDStructure`: the type D structure.
* `FloerTheory.BorderedExamples.exists_isTypeAModule_solidTorus`: a type A module.
-/

open scoped Manifold Real Topology
open Set BorderedFloer HeegaardFloer

noncomputable section

namespace FloerTheory.BorderedExamples

open AnalyticDiagramTest RectangleCurve Canon.Models ConformalRectangle
open HeegaardFloer.AngleTorus (proj)
open SolidTorusCrossing (gen point)

/-! ### The diagram -/

/-- Each of the two regions of the solid torus has a point in the chart at the puncture. -/
theorem exists_mem_endChart_source {T : Set ℂ} (hT : T = openRect ∨ T = upperRect) :
    ∃ b ∈ proj '' T, b ∈ solidTorus.endChart.source := by
  have hπ := Real.pi_gt_three
  obtain ⟨z, hz, hn⟩ : ∃ z ∈ T, ‖z‖ < 1 := by
    rcases hT with rfl | rfl
    · exact ⟨⟨1 / 4, -(1 / 4)⟩, ⟨⟨by norm_num, by linarith⟩, by simp only; linarith, by norm_num⟩,
        (Complex.norm_le_abs_re_add_abs_im _).trans_lt (by norm_num)⟩
    · exact ⟨⟨1 / 4, 1 / 4⟩, ⟨⟨by norm_num, by linarith⟩, by norm_num, by simp only; linarith⟩,
        (Complex.norm_le_abs_re_add_abs_im _).trans_lt (by norm_num)⟩
  refine ⟨proj z, mem_image_of_mem _ hz, (mem_endChart_source (AngleTorus.mk 1 1) _).2 ?_⟩
  have ht := ball_subset_target (AngleTorus.mk 1 1) (mem_ball_zero_iff.2 hn)
  have e : proj z = (AngleTorus.chart (AngleTorus.mk 1 1)).symm z := by
    rw [AngleTorus.chart_symm_apply]
    exact Prod.ext (one_mul _).symm (one_mul _).symm
  rw [e, (AngleTorus.chart (AngleTorus.mk 1 1)).right_inv ht]
  exact ⟨(AngleTorus.chart (AngleTorus.mk 1 1)).map_target ht, hn⟩

/-- A function constant on the regions that vanishes near the puncture vanishes off the curves. -/
theorem eq_zero_of_near_puncture {n : solidTorus.Surface → ℤ}
    (hn : ∀ a ∉ solidTorus.alphaSet ∪ solidTorus.betaSet,
      ∀ b ∈ connectedComponentIn (solidTorus.alphaSet ∪ solidTorus.betaSet)ᶜ a, n b = n a)
    (h0 : ∀ b ∈ solidTorus.endChart.source \ solidTorus.alphaSet, n b = 0)
    {a : solidTorus.Surface} (ha : a ∉ solidTorus.alphaSet ∪ solidTorus.betaSet) : n a = 0 := by
  obtain ⟨T, hT, haT⟩ : ∃ T, (T = openRect ∨ T = upperRect) ∧ a ∈ proj '' T :=
    (exists_piece ha).elim (fun h => ⟨_, .inl rfl, h⟩) fun h => ⟨_, .inr rfl, h⟩
  obtain ⟨b, hb, hbs⟩ := exists_mem_endChart_source hT
  rw [← connectedComponentIn_piece hT haT] at hb
  rw [← hn a ha b hb]
  exact h0 b ⟨hbs, fun h => connectedComponentIn_subset _ _ hb (Or.inl h)⟩

/-- The solid torus is provincially admissible. -/
theorem isProvinciallyAdmissible_solidTorus : solidTorus.IsProvinciallyAdmissible := by
  refine fun n hn h0 _ a ha => eq_zero_of_near_puncture (fun a ha b hb => ?_) h0 ha
  exact hn.1 a ⟨mem_univ _, ha⟩ b (by simpa [compl_eq_univ_sdiff] using hb)

/-- Every generator of the solid torus is the crossing. -/
theorem generator_eq_gen (x : solidTorus.Generator) : x = gen := by
  have key : ∀ a ∈ x.1, a = point := fun a ha => by
    obtain ⟨⟨hα, -⟩, hβ⟩ := x.2.1 ha
    have h2 := (mem_alphaSet_iff a).2.1 hβ
    exact Prod.ext (((mem_alphaSet_iff a).1.1 hα).resolve_right
      fun h => exp_pi_ne_one (h2.symm.trans h)) h2
  obtain ⟨a, ⟨ha, -⟩, -⟩ := x.2.2.1 ⟨0, Nat.one_pos⟩
  exact Subtype.ext (eq_singleton_iff_unique_mem.2 ⟨key a ha ▸ ha, key⟩)

instance : Subsingleton solidTorus.Generator :=
  ⟨fun x y => (generator_eq_gen x).trans (generator_eq_gen y).symm⟩

/-- The generator occupies the second arc. -/
theorem occupied_gen : solidTorus.occupied gen = {1} := by
  ext i
  simp only [AnalyticBorderedDiagram.occupied, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_singleton]
  refine ⟨fun ⟨a, (ha : a = point), hi⟩ => ?_,
    fun h => h ▸ ⟨point, rfl, SolidTorusCrossing.point_mem.1⟩⟩
  subst ha
  have h := (SolidTorusCrossing.mem_arc_iff i _).1 hi
  split_ifs at h with h0
  · exact absurd h exp_pi_ne_one
  · fin_cases i <;> first | rfl | exact absurd rfl h0

/-! ### Curves without chords -/

/-- No curve without chords is counted. -/
theorem curveCount_nil {J : solidTorus.StructureFamily} (hJ : J ∈ solidTorus.admissibleStructures)
    (x y : solidTorus.Generator) : solidTorus.curveCount J x y [] = 0 := by
  rw [AnalyticBorderedDiagram.curveCount_eq_imageCount hJ]
  obtain ⟨V, hV, hJ⟩ := hJ
  rw [AnalyticBorderedDiagram.imageCount, Set.eq_empty_of_forall_notMem (s := {O | ∃ n,
    solidTorus.embeddedIndex x y n [] = 1 ∧ O ∈ solidTorus.imageModuliSpace J x y n []})
    fun O hO => ?_, ncard_empty, Nat.cast_zero]
  obtain ⟨n, hi, C, ⟨X, _, _, Pm, Pp, E, u, v, hc, hn, -⟩, -⟩ := hO
  have h0 : ∀ b ∈ solidTorus.endChart.source \ solidTorus.alphaSet, n b = 0 := fun b hb => by
    obtain ⟨s, t, hs, ht, rfl, hoff⟩ :=
      EastInfinity.exists_polar hb.1 fun h => hb.2 (h ▸ Or.inl (Or.inl rfl))
    simpa [EastInfinity.chordCount] using EastInfinity.domain_eq_chordCount hc hV
      (fun s hs a ha w => (hJ.2 s hs).2 a ha w) hn hs ht (hoff hb.2)
  rw [AnalyticBorderedDiagram.embeddedIndex_eq_of_eq_zero _
    (fun a ha => eq_zero_of_near_puncture hn.1 h0 ha) x y []] at hi
  simp [twiceIotaSequence] at hi

/-! ### The algebra -/

/-- A product whose first factor has no horizontal part has none. -/
theorem mul_apply_eq_zero_of_isHorizontal {k : ℕ} {Z : PointedMatchedCircle k}
    {a b : MatchedAlgebra Z} (ha : ∀ f : Strand (4 * k), f.IsHorizontal → a.toStrands f = 0)
    {h : Strand (4 * k)} (hh : h.IsHorizontal) : (a * b).toStrands h = 0 := by
  change (a.toStrands * b.toStrands) h = 0
  rw [StrandsAlgebra.mul_apply]
  refine Finset.sum_eq_zero fun f _ => Finset.sum_eq_zero fun g _ => ?_
  split_ifs with hc
  · obtain ⟨hc, rfl⟩ := hc
    rw [ha f fun i j hij => ?_, zero_mul]
    obtain ⟨l, hl⟩ := Strand.mem_source.1 (hc.1 ▸ Strand.mem_target.2 ⟨i, hij⟩)
    have hil : (f.comp g).1 i = some l := by simp [Strand.comp_apply, hij, hl]
    obtain rfl := hh i l hil
    exact Option.some.inj ((Strand.horizontal_of_comp hil).1.symm.trans hij)
  · rfl

/-- A non-empty product of reversed chords has no horizontal part. -/
theorem reversedChordProduct_apply {k : ℕ} {Z : PointedMatchedCircle k}
    {ρ : List (Fin (4 * k) × Fin (4 * k))} (hρ : ρ ≠ []) {f : Strand (4 * k)}
    (hf : f.IsHorizontal) :
    (AnalyticBorderedDiagram.reversedChordProduct Z ρ).toStrands f = 0 := by
  classical
  obtain ⟨c, cs, rfl⟩ := List.exists_cons_of_ne_nil hρ
  rw [AnalyticBorderedDiagram.reversedChordProduct, List.map_cons, List.prod_cons]
  refine mul_apply_eq_zero_of_isHorizontal (fun g hg => ?_) hf
  refine if_neg fun h => ?_
  rw [(Strand.moving_eq_empty g).2 hg] at h
  exact Finset.singleton_ne_empty _ h.2.symm

/-- On the reversed circle the sections over the first pair at both ends that are not horizontal
are one: from the second point to the fourth. -/
theorem section_eq (f : Strand (4 * 1)) (hf : torusCircle.reverse.IsSection f)
    (hs : f.source.image torusCircle.reverse.matching = ({0} : Finset (Fin 2)))
    (ht : f.target.image torusCircle.reverse.matching = ({0} : Finset (Fin 2)))
    (hh : ¬ f.IsHorizontal) : f.moving = {((1 : Fin 4), (3 : Fin 4))} ∧ f.source = {(1 : Fin 4)} ∧
      f.target = {(3 : Fin 4)} := by
  have hi : (∀ a ∈ f.source, ∀ b ∈ f.source,
        torusCircle.reverse.matching a = torusCircle.reverse.matching b → a = b) ∧
      ∀ a ∈ f.target, ∀ b ∈ f.target,
        torusCircle.reverse.matching a = torusCircle.reverse.matching b → a = b :=
    ⟨fun _ ha _ hb e => hf.1 ha hb e, fun _ ha _ hb e => hf.2 ha hb e⟩
  clear hf
  revert f
  decide +kernel

/-- An element between idempotents of the first pair without horizontal part has square and
differential zero. -/
theorem mul_self_eq_zero {a : MatchedAlgebra torusCircle.reverse}
    (ha : ∀ f, a.toStrands f ≠ 0 →
      f.moving = {((1 : Fin 4), (3 : Fin 4))} ∧ f.source = {(1 : Fin 4)} ∧
        f.target = {(3 : Fin 4)}) :
    a * a = 0 ∧ (borderedDGA torusCircle.reverse).d a = 0 := by
  refine ⟨MatchedAlgebra.toStrands_injective (funext fun h => ?_),
    MatchedAlgebra.toStrands_injective (funext fun h => ?_)⟩
  · change (a.toStrands * a.toStrands) h = 0
    rw [StrandsAlgebra.mul_apply]
    refine Finset.sum_eq_zero fun f _ => Finset.sum_eq_zero fun g _ => ?_
    split_ifs with hc
    · by_contra hne
      have := hc.1.1
      rw [(ha f (left_ne_zero_of_mul hne)).2.2, (ha g (right_ne_zero_of_mul hne)).2.1] at this
      exact absurd this (by decide)
    · rfl
  · change StrandsAlgebra.differential a.toStrands h = 0
    rw [StrandsAlgebra.differential_apply]
    refine Finset.sum_eq_zero fun f _ => Finset.sum_eq_zero fun σ hσ => ?_
    split_ifs with hc
    · by_contra hne
      obtain ⟨hlt, h0, h1⟩ := mem_inversions.1 hσ
      have hs := (ha f hne).2.1
      have hmem : ∀ m, 0 < f.value m → m ∈ f.source := fun m hm => by
        simp only [Strand.value] at hm
        rcases hfm : f.1 m with _ | j
        · simp [hfm] at hm
        · exact Strand.mem_source.2 ⟨j, hfm⟩
      have e1 := hmem σ.1 (by omega)
      have e2 := hmem σ.2 h0
      rw [hs, Finset.mem_singleton] at e1 e2
      exact hlt.ne (e1.trans e2.symm)
    · rfl

/-! ### The modules -/

/-- The coefficient of the generator in `δ¹` of itself lives on the one moving section. -/
theorem typeDCoefficient_support {J : solidTorus.StructureFamily}
    (hJ : J ∈ solidTorus.admissibleStructures) {f : Strand (4 * 1)}
    (hne : (solidTorus.typeDCoefficient J gen gen).toStrands f ≠ 0) :
    f.moving = {((1 : Fin 4), (3 : Fin 4))} ∧ f.source = {(1 : Fin 4)} ∧
      f.target = {(3 : Fin 4)} := by
  have hc : (solidTorus.occupied gen)ᶜ = ({0} : Finset (Fin 2)) := by rw [occupied_gen]; decide
  have hsec := ((solidTorus.typeDCoefficient J gen gen).isMatched).1 f hne
  rw [AnalyticBorderedDiagram.typeDCoefficient, hc, MatchedAlgebra.mul_idempotent_apply,
    MatchedAlgebra.idempotent_mul_apply] at hne
  split_ifs at hne with ht hs
  · refine section_eq f hsec hs ht fun hh => hne ?_
    refine finsum_induction
      (fun a : MatchedAlgebra torusCircle.reverse => a.toStrands f = 0) rfl
      (fun a b ha hb => ?_) fun ρ => ?_
    · change a.toStrands f + b.toStrands f = 0
      rw [ha, hb, add_zero]
    · change _ * (AnalyticBorderedDiagram.reversedChordProduct torusCircle ρ).toStrands f = 0
      rcases eq_or_ne ρ [] with rfl | hρ
      · rw [List.map_nil, curveCount_nil hJ, zero_mul]
      · rw [reversedChordProduct_apply hρ hh, mul_zero]
  all_goals exact absurd rfl hne

/-- **The type D structure of the solid torus.**  It exists for every admissible structure. -/
theorem exists_isTypeDStructure {J : solidTorus.StructureFamily}
    (hJ : J ∈ solidTorus.admissibleStructures) :
    ∃ N : TypeDStructure (borderedDGA torusCircle.reverse), solidTorus.IsTypeDStructure J N := by
  classical
  have := Fintype.ofFinite solidTorus.Generator
  obtain ⟨hmul, hd⟩ := mul_self_eq_zero fun f hf => typeDCoefficient_support hJ (f := f) hf
  refine BorderedFloer.exists_isTypeDStructure solidTorus J hJ (Matrix.ext fun x y => ?_)
  obtain rfl := generator_eq_gen x
  obtain rfl := generator_eq_gen y
  rw [Matrix.add_apply, Matrix.mul_apply, Finset.sum_eq_zero fun z _ => ?_, zero_add,
    Matrix.map_apply, Matrix.of_apply, hd, Matrix.zero_apply]
  obtain rfl := generator_eq_gen z
  exact hmul

/-- **A type A module of the solid torus.**  It has one generator, in the idempotent of the second
arc. -/
theorem exists_isTypeAModule_solidTorus :
    ∃ J M, solidTorus.IsTypeAModule J M ∧ Nat.card M.Gen = 1 ∧ ∀ a, M.idem a = {1} := by
  obtain ⟨J, M, hM⟩ := exists_isTypeAModule isProvinciallyAdmissible_solidTorus
  obtain ⟨e, he, -⟩ := hM.2
  have : Unique solidTorus.Generator := uniqueOfSubsingleton gen
  exact ⟨J, M, hM, (Nat.card_congr e).trans Nat.card_unique,
    fun a => by rw [he, generator_eq_gen (e a), occupied_gen]⟩

end FloerTheory.BorderedExamples
