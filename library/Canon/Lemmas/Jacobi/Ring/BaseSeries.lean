/-
The first terms of the series of the diagrams of one line on the base curve.
-/
import Canon.Jacobi.KnotCorrectedSeries
import Canon.Lemmas.Jacobi.Convergence.Integrable
import Canon.Lemmas.Jacobi.Invariance.Renaming
import Canon.Lemmas.Jacobi.KnotSeriesLowDegree
import Canon.Lemmas.Jacobi.Ring.Sorted
import Canon.Lemmas.Jacobi.Ring.SumSeries
import Canon.Lemmas.Jacobi.Strands.Symmetry.HalfTurn
import Canon.Lemmas.Jacobi.Universality.Localisation

/-!
# The series of the base curve in degrees zero and one

The series of the diagrams of one line with their integrals over increasing parameters on the base
curve begins with one and half the Gauss integral times the chord of the strand with itself: in
degree one only the chord is left, and its integral over increasing parameters is half of that
over both orders.

## Main definitions

* `Jacobi.ThinRing.baseDensity`: the integrand, over `Jacobi.ThinRing.increasingSet`.

## Main results

* `Jacobi.ThinRing.setIntegral_increasingSet_singleChord`
* `Jacobi.ThinRing.component_zero_chordImage_baseSeries`
* `Jacobi.ThinRing.component_one_chordImage_baseSeries`

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Set GradedCompletion
open scoped ContDiff Manifold

noncomputable section

namespace StrandChord

/-- The chord of a strand with itself does not change when every strand is turned. -/
theorem Diagram.glue_turnAll_chord_self {ι : Type*} [DecidableEq ι] (i : ι) :
    (Diagram.chord i i).glue (fun x : ι => (x, 0)) (fun _ => true) = Diagram.chord i i := by
  have hv : Raw.IsValid ({s((i, 0), (i, 1))} : Finset (Sym2 (ι × ℕ))) :=
    Raw.isValid_singleton (by simp)
  unfold Diagram.chord
  rw [Diagram.glue_ofRaw hv (fun _ _ e => (Prod.mk.inj e).1) _ (φ := fun x => (x.1, 1 - x.2))
    (fun _ _ => rfl) (fun _ _ _ _ _ e => absurd e (lt_irrefl 0)) ?_]
  · simp [Sym2.eq_swap]
  intro x hx y hy hxy hlt
  rw [Raw.points_singleton, Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp_all

end StrandChord

namespace Jacobi.ThinRing

open TangleSpace Strands StrandResolution StrandChord FiniteTypeFoundations Invariance
open Convergence (Config)

/-- The chord of the strand with itself read downwards is the chord of the line. -/
theorem downEquiv_chord_self :
    downEquiv ℝ (Fin 1) (ChordAlgebra.of ℝ (Fin 1) (StrandChord.Diagram.chord 0 0)) =
      toStrand (lineClass Diagram.singleChord) := by
  have hl : Diagram.singleChord.IsLegLinked := fun v => v.elim0
  rw [downEquiv_apply, turnAll_of, StrandChord.Diagram.glue_turnAll_chord_self, chordsToJacobi_of,
    lineClass, dif_pos hl, toStrand, joinSpace_of]
  let key : Fin 2 → Fin 1 × ℕ := fun l => (0, l)
  have hkey : Function.Injective key := fun a b h => Fin.ext (Prod.ext_iff.1 h).2
  have hτ : Function.Involutive (Equiv.swap (0 : Fin 2) 1) := Equiv.swap_apply_self _ _
  have hτ' : ∀ l, Equiv.swap (0 : Fin 2) 1 l ≠ l := by decide
  have hval : Raw.IsValid ({s(((0 : Fin 1), 0), ((0 : Fin 1), 1))} : Finset (Sym2 (Fin 1 × ℕ))) :=
    Raw.isValid_singleton (by simp)
  have e := chordTangle_ofRaw_iso (key := key) hτ hτ' hkey hval
    (fun a => by fin_cases a <;> simp [key, Sym2.eq_swap])
    (fun z hz => by
      obtain ⟨c, hc, hzc⟩ := Raw.mem_points.mp hz
      rw [Finset.mem_singleton.mp hc, Sym2.mem_iff] at hzc
      rcases hzc with rfl | rfl
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩])
    (skeletonKinds fun _ : Fin 1 => false)
  refine ((TangleSpace.of_iso e).trans ?_)
  refine TangleSpace.of_iso (TangleDiagram.Iso.of_pair
    (D := (Diagram.singleChord.toTangleDiagram hl).join (fun _ => [()]) isJoining_line.toIsCutting)
    (E := placedTangle key _ hτ hτ') (Equiv.refl (Fin 0)) (Equiv.refl (Fin 2)) ?_ fun i => ?_)
  · rintro (⟨v, _⟩ | (l : Fin 2))
    · exact v.elim0
    · fin_cases l <;> rfl
  · refine SiteKind.SameLegs.of_eq _ ?_
    change sortByHeight key i = ([()].flatMap fun _ => List.finRange 2).map id
    rw [List.map_id, List.flatMap_singleton]
    refine eq_of_increasing (key := key) (pairwise_sortByHeight hkey i) ?_ fun a => ?_
    · exact (List.pairwise_lt_finRange 2).imp fun h => h
    · rw [mem_sortByHeight]
      simp [key, Subsingleton.elim i 0]

/-- The density of a diagram on a closed curve, on the configurations on the curve. -/
def baseDensity (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (t s : ℕ) (D : Diagram (Fin t) (Fin s)) :
    Config t s → ℝ :=
  (D.knotConfigurationDomain γ).indicator (D.knotConfigurationDensity D.edgeTails γ)

variable (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)

/-- The density vanishes where an edge has both ends at one vertex. -/
theorem knotConfigurationDensity_of_not_isLoopFree {t s : ℕ} {D : Diagram (Fin t) (Fin s)}
    (hD : ¬D.IsLoopFree) (γ : ℝ → EuclideanSpace ℝ (Fin 3)) :
    D.knotConfigurationDensity D.edgeTails γ = 0 := by
  obtain ⟨h, hh⟩ := not_forall.1 hD
  obtain ⟨h', hT, hv⟩ : ∃ h' ∈ D.edgeTails, Diagram.vertexOf (D.pair h') = Diagram.vertexOf h' := by
    by_cases hT : h ∈ D.edgeTails
    · exact ⟨h, hT, not_not.1 hh⟩
    · refine ⟨D.pair h, ?_, by rw [D.pair_pair]; exact (not_not.1 hh).symm⟩
      by_contra hT'
      exact hT ((Invariance.isEdgeDirection_edgeTails D h).2 hT')
  funext c
  rw [Pi.zero_apply, Diagram.knotConfigurationDensity, Diagram.directionFormValue]
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun σ _ => mul_eq_zero_of_right _
    (Finset.prod_eq_zero hT ?_))
  rw [hv, sub_self]
  simp [Manifold.solidAngleForm]

theorem integrable_baseDensity (t s : ℕ) (D : Diagram (Fin t) (Fin s)) :
    Integrable (baseDensity (K 0) t s D) := by
  by_cases hD : D.IsLoopFree
  swap
  · rw [baseDensity, knotConfigurationDensity_of_not_isLoopFree hD, Set.indicator_zero']
    exact integrable_zero _ _ _
  rw [baseDensity, integrable_indicator_iff
    (Universality.measurableSet_domain D (K.contDiff 0).continuous)]
  exact Convergence.integrableOn_density (K.contDiff 0) (K.periodic 0) (K.deriv_ne_zero 0)
    (fun _ _ h => (K.injective h).2) D hD (Invariance.isEdgeDirection_edgeTails D)

/-- **Increasing parameters give half of the integral of the chord.** -/
theorem setIntegral_increasingSet_singleChord :
    ∫ c in increasingSet 0 2, baseDensity (K 0) 0 2 Diagram.singleChord c =
      gaussSelfLinking K / 2 := by
  set D := Diagram.singleChord
  set S := increasingSet 0 2
  set dom := D.knotConfigurationDomain (K 0)
  have hS : MeasurableSet S := measurableSet_increasingSet 0 2
  have hdom : MeasurableSet dom := Universality.measurableSet_domain D (K.contDiff 0).continuous
  have hint := integrable_baseDensity K 0 2 D
  let g : Fin 2 ≃ Fin 2 := Equiv.swap 0 1
  have hg : ((List.finRange 2).map g).IsRotated (List.finRange 2) := ⟨1, by decide⟩
  have hD : D.map (TangleDiagram.halfEdgeEquiv (Equiv.refl (Fin 0)) g) = D :=
    Diagram.eq_singleChord _
  have hpre : Invariance.renameConfig (Equiv.refl (Fin 0)) g ⁻¹' dom = dom := by
    rw [Invariance.renameConfig_preimage_domain hg, hD]
  have hdens : ∀ c, baseDensity (K 0) 0 2 D (Invariance.renameConfig (Equiv.refl _) g c) =
      baseDensity (K 0) 0 2 D c := fun c => by
    have hmem : Invariance.renameConfig (Equiv.refl _) g c ∈ dom ↔ c ∈ dom := by
      rw [← Set.mem_preimage, hpre]
    by_cases hc : c ∈ dom
    · rw [baseDensity, indicator_of_mem (hmem.2 hc), indicator_of_mem hc,
        ← Invariance.knotConfigurationDensity_rename (Equiv.refl _) g D
          (Invariance.isEdgeDirection_edgeTails D) (K 0)
          (T' := D.edgeTails) (by rw [hD]; exact Invariance.isEdgeDirection_edgeTails D) c, hD]
    · rw [baseDensity, indicator_of_notMem (hmem.not.2 hc), indicator_of_notMem hc]
  have hswap : ∫ c in Sᶜ, baseDensity (K 0) 0 2 D c = ∫ c in S, baseDensity (K 0) 0 2 D c := by
    have hne : ∀ c ∈ dom, c.1 0 ≠ c.1 1 := fun c hc e => by
      have := hc.2.2 (show Diagram.knotPosition (K 0) c (Sum.inr 0) =
        Diagram.knotPosition (K 0) c (Sum.inr 1) from congrArg (K 0) e)
      simp at this
    have hmem : ∀ c : Config 0 2, c ∈ S ↔ c.1 0 < c.1 1 := fun c =>
      ⟨fun h => h (by decide), fun h => Fin.strictMono_iff_lt_succ.2 fun i => by
        fin_cases i; simpa using h⟩
    rw [← (Invariance.measurePreserving_renameConfig (Equiv.refl (Fin 0)) g
      ).setIntegral_preimage_emb (MeasurableEquiv.measurableEmbedding _)
      (baseDensity (K 0) 0 2 D) S]
    simp only [hdens]
    rw [← integral_indicator hS.compl, ← integral_indicator ((MeasurableEquiv.measurable _) hS)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun c => ?_)
    by_cases hc : c ∈ dom
    · simp only [indicator, mem_compl_iff, mem_preimage, hmem, Invariance.renameConfig_fst, g,
        Equiv.swap_apply_left, Equiv.swap_apply_right]
      rcases lt_or_gt_of_ne (hne c hc) with h | h <;> simp [h, h.not_gt]
    · simp [indicator, baseDensity, dom, hc] at *
  have htot : ∫ c, baseDensity (K 0) 0 2 D c = gaussSelfLinking K := by
    rw [baseDensity, integral_indicator hdom]
    rfl
  rw [← integral_add_compl hS hint, hswap] at htot
  linarith

/-- The term of degree zero of the image of the series. -/
theorem component_zero_chordImage_baseSeries :
    component (ChordAlgebra.degreePart ℂ (Fin 1)) 0
      (chordImage ℂ (Fin 1) (macroSeries (baseDensity (K 0)) increasingSet)) = 1 := by
  let E : Diagram (Fin 0) (Fin 0) :=
    { pair := 1
      pair_pair := fun x => rfl
      pair_ne := fun x => by rcases x with ⟨v, _⟩ | l; exacts [v.elim0, l.elim0] }
  have hset : loopFree 0 0 = {E} := by
    ext D
    simp only [mem_loopFree, Finset.mem_singleton]
    refine ⟨fun _ => Diagram.ext fun x => ?_, fun _ x => ?_⟩ <;>
      rcases x with ⟨v, _⟩ | l <;> first | exact v.elim0 | exact l.elim0
  have hI : ∫ y in increasingSet 0 0, baseDensity (K 0) 0 0 E y = 1 := by
    have hd : E.knotConfigurationDomain (K 0) = univ := by
      ext c
      simp only [mem_univ, iff_true]
      exact ⟨fun l => l.elim0, ⟨[], List.IsRotated.refl _, List.Pairwise.nil⟩,
        fun a => (a.elim (fun v => v.elim0) fun l => l.elim0 : _)⟩
    have hT : ∀ c, E.knotConfigurationDensity E.edgeTails (K 0) c = 1 := by
      intro c
      have : E.edgeTails = ∅ := Finset.eq_empty_of_forall_notMem fun x => by
        rcases x with ⟨v, _⟩ | l
        exacts [v.elim0, l.elim0]
      simp [Diagram.knotConfigurationDensity, Diagram.directionFormValue, this]
    have hs : increasingSet 0 0 = univ := eq_univ_of_forall fun c i => i.elim0
    simp [baseDensity, hd, hT, hs, measureReal_def, Measure.volume_eq_prod, volume_pi,
      ← Set.univ_prod_univ, Measure.prod_prod]
  have hterm : macroTerm (baseDensity (K 0)) increasingSet 0 = lineClass E := by
    simp [macroTerm, hset, hI]
  have hone : toStrand (lineClass E) = downEquiv ℝ (Fin 1) 1 := by
    have hl : E.IsLegLinked := fun v => v.elim0
    rw [lineClass, dif_pos hl, toStrand, joinSpace_of, downEquiv_one]
    exact (TangleSpace.of_iso ⟨Equiv.equivOfIsEmpty (Fin 0) Empty,
      Equiv.equivOfIsEmpty (Fin 0) Empty, Diagram.ext fun x => by
        rcases x with ⟨v, _⟩ | l
        exacts [v.elim, l.elim], fun _ => SiteKind.SameLegs.of_eq _ rfl⟩).symm
  rw [component_chordImage, component_macroSeries, hterm, hone, LinearEquiv.symm_apply_apply,
    map_one]

/-- **The term of degree one of the image of the series is half the Gauss integral times the
chord of the strand with itself.** -/
theorem component_one_chordImage_baseSeries :
    component (ChordAlgebra.degreePart ℂ (Fin 1)) 1
      (chordImage ℂ (Fin 1) (macroSeries (baseDensity (K 0)) increasingSet)) =
      ((gaussSelfLinking K : ℂ) / 2) •
        ChordAlgebra.of ℂ (Fin 1) (StrandChord.Diagram.chord 0 0) := by
  have h0 : ∀ M : Diagram (Fin 2) (Fin 0), lineClass M = 0 := fun M => by
    rw [lineClass, dif_neg M.not_isLegLinked_of_no_leg]
  have h1 : loopFree 1 1 = ∅ :=
    Finset.eq_empty_of_forall_notMem fun M hM =>
      Diagram.not_isLoopFree_one_one M (mem_loopFree.mp hM)
  have h2 : loopFree 0 2 = {Diagram.singleChord} := by
    ext M
    simp only [mem_loopFree, Finset.mem_singleton]
    exact ⟨fun _ => M.eq_singleChord, fun e => e ▸ Diagram.isLoopFree_singleChord⟩
  have hterm : macroTerm (baseDensity (K 0)) increasingSet 1 =
      (gaussSelfLinking K / 2) • lineClass Diagram.singleChord := by
    simp only [macroTerm, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, mul_one,
      Nat.sub_zero, Nat.reduceSub, h1, h2, h0, smul_zero, Finset.sum_const_zero, Finset.sum_empty,
      Finset.sum_singleton]
    simp
    rw [setIntegral_increasingSet_singleChord]
  rw [component_chordImage, component_macroSeries, hterm, map_smul, map_smul,
    ← downEquiv_chord_self, LinearEquiv.symm_apply_apply, ChordAlgebra.baseChange_smul_of,
    Complex.coe_algebraMap]
  push_cast
  rfl

end Jacobi.ThinRing

end
