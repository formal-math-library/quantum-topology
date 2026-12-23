/-
Two homology cylinders whose values differ by a tripod.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Homology
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.BorromeanValue
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.StrutValue
import Canon.Lemmas.FiniteTypeFoundations.JacobiCategory.Eval
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.ReadsLinking
import Canon.Lemmas.FiniteTypeFoundations.QTangle.GlueVertices
import Canon.Lemmas.FiniteTypeFoundations.SymplecticJacobi.StackSeries
import Canon.Lemmas.FurtherTheory.YTripod.Classes

/-!
# Two homology cylinders whose values differ by a tripod

Two choices of signs in the commutator above three clasps give homology cylinders over `F_3` whose
values of `Z̃^Y` differ in internal degree one by the tripod on the colours `1⁺`, `2⁺`, `3⁺`.

## Main definitions

* `FurtherTheory.YTripod.tripodSeries`: the tripod.

## Main results

* `FurtherTheory.YTripod.exists_sub_eq_tripodSeries`: the two cylinders.
-/

noncomputable section

namespace FurtherTheory.YTripod

open FiniteTypeFoundations Jacobi StrandChord
open BorromeanArcs (weight)

/-- The tripod on the colours `1⁺`, `2⁺`, `3⁺`, as a series. -/
def tripodSeries : JacobiSeries ℚ (Fin 3 ⊕ Fin 3) :=
  GradedCompletion.ofHomogeneous _ 2
    ⟨DiagramSpace.of ℚ Diagram.tripod Sum.inl, DiagramSpace.of_mem_degreePart _ _ rfl⟩

/-- The commutator of the chords between the top arcs gives their tripod, up to sign. -/
theorem openVertexPart_commutator :
    openVertexPart (ArcIndex 3 3 ⊕ Fin 0) 1 (ChordAlgebra.pull ℚ topOf chordCommutator) =
      -DiagramSpace.of ℚ Diagram.tripod fun i => Sum.inl (Sum.inl i) := by
  have h0 : ∀ x : ChordAlgebra ℚ (ArcIndex 3 0 ⊕ Fin 0), x ∈ chordVertexSpan _ 0 := fun x => by
    rw [chordVertexSpan, vertexSpan_zero]
    exact Submodule.mem_top
  have hc : chordCommutator ∈ chordVertexSpan (ArcIndex 3 0 ⊕ Fin 0) 1 := by
    have h := commutator_mem_chordVertexSpan
      (h0 (ChordAlgebra.of ℚ _ (StrandChord.Diagram.chord (tripleArc 0) (tripleArc 1))))
      (h0 (ChordAlgebra.of ℚ _ (StrandChord.Diagram.chord (tripleArc 1) (tripleArc 2))))
    rwa [← map_mul, ← map_mul] at h
  let e : ArcIndex 3 0 ⊕ Fin 0 → ArcIndex 3 3 ⊕ Fin 0 :=
    Sum.elim (Sum.elim (fun i => .inl (.inl i)) Fin.elim0) Fin.elim0
  rw [(openVertexPart_pull (e := e) (by decide) (by decide) hc).2, openVertexPart_chordCommutator,
    map_neg, DiagramSpace.recolour_of]
  rfl

/-- The number of minima does not know the signs of the crossings. -/
theorem numMinima_arcs (σ σ' : Fin 4 → Bool) : (arcs σ).numMinima = (arcs σ').numMinima := by
  have key : ∀ a b c d x, (arcs ![a, b, c, d]).numMinima x =
      (arcs ![true, true, true, true]).numMinima x := by
    decide +kernel
  funext x
  exact (key (σ 0) (σ 1) (σ 2) (σ 3) x).trans (key (σ' 0) (σ' 1) (σ' 2) (σ' 3) x).symm

variable {Φ : CompletedChordAlgebra ℚ (Fin 3)} {σ σ' : Fin 4 → Bool}

/-- **The surgery values** differ in degree two by a multiple of the tripod, as far as diagrams
with one vertex are concerned. -/
theorem keep_component_two_sub (hA : IsAssociator ℚ Φ) (hΦ : IsGroupLike Φ)
    {Lk Lk' : Matrix (Fin 0) (Fin 0) ℤ} {u u' : JacobiSeries ℚ (Fin 3 ⊕ Fin 3)}
    (hu : IsSurgeryValue Φ (arcs σ) Lk u) (hu' : IsSurgeryValue Φ (arcs σ') Lk' u') :
    DiagramSpace.keep ℚ (DiagramSpace.vertexCount_stable 1)
        (GradedCompletion.component _ 2 (u - u')) =
      (weight σ' - weight σ) • DiagramSpace.of ℚ Diagram.tripod Sum.inl := by
  have h0 := hΦ.component_zero
  have h1 := component_one_of_isAssociator hA
  rw [IsSurgeryValue.eq_openSeries rfl hu, IsSurgeryValue.eq_openSeries rfl hu', map_sub]
  simp only [JacobiSeries.recolour, GradedCompletion.component_map, component_ofOpenSeries,
    map_sub, keep_vertexCount_recolour]
  rw [← map_sub]
  have hkeep : ∀ a : CompletedChordAlgebra ℚ (ArcIndex 3 3 ⊕ Fin 0),
      DiagramSpace.keep ℚ (DiagramSpace.vertexCount_stable 1)
          (ofOpenSpace _ ((canonicalLift a).1 2)) =
        openVertexPart _ 1 (GradedCompletion.component (ChordAlgebra.degreePart ℚ _) 2 a) :=
      fun a => by
    rw [openVertexPart, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply]
    exact congrArg (fun w => DiagramSpace.keep ℚ _ (ofOpenSpace _ (intervalEquiv.symm w)))
      (completedChordsToJacobi_apply ℚ (fun _ => false) a 2)
  rw [hkeep, hkeep, ← map_sub, numMinima_arcs σ σ',
    QTangleDecomposition.component_two_withNu_sub _ _ h0 h1, component_two_compositeValue_sub h0 h1,
    map_smul, openVertexPart_commutator, map_smul, map_neg, DiagramSpace.recolour_of,
    show Sum.elim id Fin.elim0 ∘ (fun i => Sum.inl (Sum.inl i)) = (Sum.inl : Fin 3 → Fin 3 ⊕ Fin 3)
      from rfl]
  module

/-- The class of three clasps below a commutator has a value, computed from this diagram. -/
theorem exists_value (hA : IsAssociator ℚ Φ) (hΦ : IsGroupLike Φ) (σ : Fin 4 → Bool) :
    ∃ (c : LagrangianClass 3 3) (u t : TsA ℚ 3 3), c.HasLinking (Matrix.fromBlocks 0 1 1 0) ∧
      IsSurgeryValue Φ (arcs σ) 0 u.1 ∧ t.1 = tGenus Φ 3 ∧
      IsLMOValue Φ tripleWord tripleWord c.1 (TsA.comp u t) := by
  obtain ⟨c, S, hS, ⟨T, M, hST, hTM, hMc⟩, hc⟩ := exists_class σ
  obtain ⟨M', hM'c, hM'⟩ := c.2
  have hTM' := hTM.of_equivalent (Cobordism.equivalent_of_mk_eq (hMc.trans hM'c.symm))
  have hcube := hTM'.isHomologyCube hM'
  have hLk : IsCircleLinkingMatrix S 0 := ⟨1, one_pos, fun _ _ i => i.elim0⟩
  obtain ⟨u, hu⟩ := exists_value_presentation hΦ (readsLinking hA hΦ) hM' hcube hTM' hST hLk
    Matrix.isSymm_zero hS (by rw [Matrix.det_isEmpty]; exact one_ne_zero)
  let t : TsA ℚ 3 3 := ⟨_, TKernel.tGenus_mem_topSubstantial
    (TKernel.isGaussianAlong_claspSeries hA hΦ) 3⟩
  exact ⟨c, u, t, hc, hu, rfl, ⟨hA, hΦ, rfl, rfl, c.2⟩, M', u, t, hM'c, ⟨T, hTM', hcube, 0, S, 0,
    arcs σ, ⟨hcube, hST⟩, hLk, hS, rfl, rfl, hu⟩, rfl, rfl⟩

/-- Diagrams without struts and diagrams with a number of vertices are kept independently. -/
theorem keep_vertexCount_keep_substantial {C : Type} (m : ℕ) (x : DiagramSpace ℚ C) :
    DiagramSpace.keep ℚ (DiagramSpace.vertexCount_stable m)
        (DiagramSpace.keep ℚ (DiagramSpace.isSubstantial_stable Set.univ) x) =
      DiagramSpace.keep ℚ (DiagramSpace.isSubstantial_stable Set.univ)
        (DiagramSpace.keep ℚ (DiagramSpace.vertexCount_stable m) x) := by
  refine LinearMap.congr_fun
    (f := (DiagramSpace.keep ℚ (DiagramSpace.vertexCount_stable m)).comp
      (DiagramSpace.keep ℚ (DiagramSpace.isSubstantial_stable Set.univ)))
    (g := (DiagramSpace.keep ℚ (DiagramSpace.isSubstantial_stable Set.univ)).comp
      (DiagramSpace.keep ℚ (DiagramSpace.vertexCount_stable m)))
    (DiagramSpace.hom_ext fun n L _ _ G col => ?_) x
  classical
  simp only [LinearMap.comp_apply, DiagramSpace.keep_of]
  split_ifs <;> simp_all [DiagramSpace.keep_of]

/-- **The `Y`-parts of the values differ by the tripod** in internal degree one. -/
theorem iDegreePart_yPart_sub (hA : IsAssociator ℚ Φ) (hΦ : IsGroupLike Φ) {u u' t : TsA ℚ 3 3}
    (hu : IsSurgeryValue Φ (arcs σ) 0 u.1) (hu' : IsSurgeryValue Φ (arcs σ') 0 u'.1)
    (ht : t.1 = tGenus Φ 3)
    (hs : (TsA.comp u t).1 - (TsA.comp u' t).1 ∈ JacobiSeries.iFilter ℚ _ 1) :
    JacobiSeries.iDegreePart ℚ _ 1 (JacobiSeries.yPart ℚ _ (TsA.comp u t).1 -
        JacobiSeries.yPart ℚ _ (TsA.comp u' t).1) =
      (weight σ' - weight σ) • tripodSeries := by
  have hts : t.1 - (TsA.id ℚ 3).1 ∈ JacobiSeries.iFilter ℚ _ 1 := by
    refine sub_mem_iFilter_one ?_
    rw [ht, sPart_tGenus hA hΦ, ← expStruts_swapMatrix, sPart_expStruts]
  obtain ⟨q, rfl⟩ : ∃ q, t = TsA.id ℚ 3 + q := ⟨t - TsA.id ℚ 3, by abel⟩
  have hq : q.1 ∈ JacobiSeries.iFilter ℚ _ 1 := by simpa using hts
  obtain ⟨d, rfl⟩ : ∃ d, u = u' + d := ⟨u - u', by abel⟩
  have hsum : (TsA.comp (u' + d) (TsA.id ℚ 3 + q)).1 - (TsA.comp u' (TsA.id ℚ 3 + q)).1 =
      d.1 + (TsA.comp d q).1 := by
    rw [TsA.add_comp, Submodule.coe_add, add_sub_cancel_left, TsA.comp_add, TsA.comp_id,
      Submodule.coe_add]
  rw [hsum] at hs
  have hd : d.1 ∈ JacobiSeries.iFilter ℚ _ 1 := (add_mem_cancel_right (TsA.iFilter_comp (a := 0)
    (b := 1) (by simp [JacobiSeries.iFilter]) hq)).1 hs
  have hdq : JacobiSeries.iDegreePart ℚ (Fin 3 ⊕ Fin 3) 1 (TsA.comp d q).1 = 0 := by
    have h : (TsA.comp d q).1 ∈ JacobiSeries.iFilter ℚ (Fin 3 ⊕ Fin 3) 2 :=
      TsA.iFilter_comp (a := 1) (b := 1) hd hq
    simp only [JacobiSeries.iFilter, Submodule.mem_iInf, LinearMap.mem_ker, Finset.mem_range] at h
    exact h 1 (by norm_num)
  rw [← map_sub, hsum]
  refine GradedCompletion.ext fun n => ?_
  rw [JacobiSeries.iDegreePart, GradedCompletion.component_mapL, map_smul, tripodSeries,
    GradedCompletion.component_ofHomogeneous]
  rcases eq_or_ne n 2 with rfl | hn
  · have h := congrArg (GradedCompletion.component _ 2) hdq
    rw [JacobiSeries.iDegreePart, GradedCompletion.component_mapL, map_zero] at h
    have hk := keep_component_two_sub hA hΦ hu hu'
    rw [Submodule.coe_add, add_sub_cancel_left] at hk
    rw [if_pos rfl, JacobiSeries.yPart, GradedCompletion.component_mapL,
      keep_vertexCount_keep_substantial, map_add, map_add, h, add_zero, hk, map_smul,
      DiagramSpace.keep_of, if_pos (by intro l l' h; revert h; revert l l'; decide)]
  · rw [if_neg hn, smul_zero]
    exact keep_eq_zero_of_substantial le_rfl hn
      (JacobiSeries.mem_substantial.1 (JacobiSeries.yPart_mem_substantial _ _) n)
      (GradedCompletion.component_mem n _)

/-- The tripod is not zero. -/
theorem tripodSeries_ne_zero : tripodSeries ≠ 0 := fun h => by
  have e := congrArg (DiagramSpace.crossEval ℚ fun (z : Fin 3 ⊕ Fin 3) a =>
    if Sum.elim id id z = a then (1 : ℚ) else 0) (congrArg (GradedCompletion.component _ 2) h)
  rw [tripodSeries, GradedCompletion.component_ofHomogeneous, if_pos rfl, map_zero, map_zero,
    DiagramSpace.crossEval_tripod, Finset.sum_eq_single ![0, 1, 2]] at e
  · simp [Fin.prod_univ_three, epsilon, epsilonInt_zero_one_two] at e
  · intro a _ ha
    obtain ⟨l, hl⟩ := Function.ne_iff.1 ha
    refine mul_eq_zero.2 (Or.inl (Finset.prod_eq_zero (Finset.mem_univ l) (if_neg fun h => hl ?_)))
    fin_cases l <;> simpa using h.symm
  · simp

/-- **Two homology cylinders over `F_3` whose values differ by a tripod** in internal degree one:
both classes have the linking matrix `(0 1; 1 0)` of the product. -/
theorem exists_sub_eq_tripodSeries (hA : IsAssociator ℚ Φ) (hΦ : IsGroupLike Φ) :
    ∃ (c c' : LagrangianClass 3 3) (z z' : TsA ℚ 3 3),
      c.HasLinking (Matrix.fromBlocks 0 1 1 0) ∧ c'.HasLinking (Matrix.fromBlocks 0 1 1 0) ∧
      IsLMOValue Φ (CylinderLie.leftBracketedWord 3) (CylinderLie.leftBracketedWord 3) c.1 z ∧
      IsLMOValue Φ (CylinderLie.leftBracketedWord 3) (CylinderLie.leftBracketedWord 3) c'.1 z' ∧
      JacobiSeries.iDegreePart ℚ _ 1
        (JacobiSeries.yPart ℚ _ z.1 - JacobiSeries.yPart ℚ _ z'.1) = tripodSeries := by
  obtain ⟨c, u, t, hc, hu, ht, hz⟩ := exists_value hA hΦ ![true, false, true, false]
  obtain ⟨c', u', t', hc', hu', ht', hz'⟩ := exists_value hA hΦ fun _ => true
  obtain rfl : t = t' := Subtype.ext (ht.trans ht'.symm)
  refine ⟨c, c', _, _, hc, hc', hz, hz', (iDegreePart_yPart_sub hA hΦ hu hu' ht ?_).trans ?_⟩
  · simpa using sub_mem
      (sub_expStruts_mem_iFilter_of_isLMOValue hA hΦ (readsLinking hA hΦ) c _ _ hc hz)
      (sub_expStruts_mem_iFilter_of_isLMOValue hA hΦ (readsLinking hA hΦ) c' _ _ hc' hz')
  · norm_num [weight, BorromeanArcs.half]

end FurtherTheory.YTripod

end
