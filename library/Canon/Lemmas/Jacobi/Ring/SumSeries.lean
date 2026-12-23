/-
The limit of the series as a braid closure.
-/
import Canon.Lemmas.Jacobi.ChordSubstitution.BraidClosure
import Canon.Lemmas.Jacobi.Ring.SumTerm
import Canon.Lemmas.Jacobi.Strands.ChordImage
import Mathlib.Analysis.Complex.Basic

/-!
# The limit of the series as a braid closure

With the terms of the pieces those of a series on the strands and the strands met by the circle in
the order of the closure along a permutation with one cycle, the limit of the series over `ℂ` is
the closure of the image of that series times the cabling of the series of the diagrams of one
line.

## Main definitions

* `Jacobi.ThinRing.toStrand`: diagrams of one line as diagrams on one strand.
* `Jacobi.ThinRing.macroSeries`: the series of the diagrams of one line.

## Main result

* `Jacobi.ThinRing.tendsto_component_knotConfigurationSeries`

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Set Filter GradedCompletion
open scoped Topology Manifold

noncomputable section

namespace Jacobi.ThinRing

open TangleSpace Strands StrandResolution StrandChord

/-- The line as the one strand. -/
theorem isJoining_line : IsJoining (fun _ : Unit => SiteKind.interval)
    (fun _ : Fin 1 => SiteKind.interval) (fun _ => [()]) :=
  ⟨⟨fun _ => List.nodup_singleton _, fun s t h => absurd (Subsingleton.elim s t) h,
    fun _ => ⟨0, List.mem_singleton.mpr rfl⟩⟩,
    fun _ => Or.inr ⟨fun _ _ => rfl, Or.inl rfl⟩⟩

/-- Diagrams of one line as diagrams on one strand. -/
def toStrand : TangleSpace ℝ (fun _ : Unit => SiteKind.interval) →ₗ[ℝ]
    TangleSpace ℝ (fun _ : Fin 1 => SiteKind.interval) :=
  FiniteTypeFoundations.joinSpace ℝ isJoining_line

/-- Cabling the strand gives the parallels of the line. -/
theorem strandPull_toStrand (n : ℕ) (x : TangleSpace ℝ (fun _ : Unit => SiteKind.interval)) :
    strandPull ℝ (fun _ : Fin n => some (0 : Fin 1)) (toStrand x) = parallelStrands ℝ n x := by
  classical
  induction x using TangleSpace.induction_on with
  | h0 => simp
  | hadd x y hx hy => simp only [map_add, hx, hy]
  | hsmul r x hx => simp only [map_smul, hx]
  | hof D =>
    have hpar : parallelStrands ℝ n (of ℝ (fun _ : Unit => SiteKind.interval) D) =
        ∑ f : D.L → Fin n, of ℝ _ (D.liftLegs f) := lift_of _ _ _ _ _ _ D
    rw [toStrand, FiniteTypeFoundations.joinSpace_of, strandPull_of, hpar]
    refine Finset.sum_congr rfl fun f _ => ?_
    have hf : IsLift (fun _ : Fin n => some (0 : Fin 1))
        (D.join (fun _ => [()]) isJoining_line.toIsCutting) f := fun i l _ =>
      congrArg some (Subsingleton.elim 0 i)
    rw [liftTerm_of hf]
    refine congrArg (of ℝ _) (TangleDiagram.mk_legs_congr _ (funext fun j => ?_) ..)
    change (([()] : List Unit).flatMap D.legs).filter _ = _
    rw [List.flatMap_singleton]
    exact List.filter_congr fun _ _ => decide_eq_decide.mpr Iff.rfl

/-- The class of a named diagram of one line has its degree. -/
theorem lineClass_mem {j s : ℕ} (hs : s ≤ 2 * j) (M : Diagram (Fin (2 * j - s)) (Fin s)) :
    lineClass M ∈ degreePart ℝ (fun _ : Unit => SiteKind.interval) j := by
  classical
  rw [lineClass]
  split_ifs with h
  · refine Submodule.subset_span ⟨M.toTangleDiagram h, ?_, rfl⟩
    change (Fintype.card (Fin (2 * j - s)) + Fintype.card (Fin s)) / 2 = j
    rw [Fintype.card_fin, Fintype.card_fin]
    omega
  · exact Submodule.zero_mem _

variable {Y : ℕ → ℕ → Type*} [∀ t s, MeasureSpace (Y t s)]
  (F : ∀ t s, Diagram (Fin t) (Fin s) → Y t s → ℝ) (R : ∀ t s, Set (Y t s))

theorem macroTerm_mem (j : ℕ) :
    macroTerm F R j ∈ degreePart ℝ (fun _ : Unit => SiteKind.interval) j :=
  Submodule.sum_mem _ fun _ hs => Submodule.smul_mem _ _ <| Submodule.sum_mem _ fun _ _ =>
    Submodule.smul_mem _ _ <| lineClass_mem (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)) _

theorem toStrand_mem {j : ℕ} {x : TangleSpace ℝ (fun _ : Unit => SiteKind.interval)}
    (hx : x ∈ degreePart ℝ (fun _ : Unit => SiteKind.interval) j) :
    toStrand x ∈ degreePart ℝ (fun _ : Fin 1 => SiteKind.interval) j := by
  refine Submodule.span_le (p := (degreePart ℝ (fun _ : Fin 1 => SiteKind.interval) j).comap
    toStrand) |>.mpr ?_ hx
  rintro _ ⟨D, hD, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap, toStrand, FiniteTypeFoundations.joinSpace_of]
  exact Submodule.subset_span ⟨_, hD, rfl⟩

/-- The series of the diagrams of one line, on one strand. -/
def macroSeries : GradedCompletion (degreePart ℝ (fun _ : Fin 1 => SiteKind.interval)) :=
  ⟨PowerSeries.mk fun j => toStrand (macroTerm F R j), fun j => by
    rw [PowerSeries.coeff_mk]
    exact toStrand_mem (macroTerm_mem F R j)⟩

theorem component_macroSeries (j : ℕ) :
    component _ j (macroSeries F R) = toStrand (macroTerm F R j) := by
  rw [component_apply, macroSeries, PowerSeries.coeff_mk]

variable {F R} {n : ℕ} [NeZero n] {X : Piece n → Type*} [∀ P, MeasureSpace (X P)]
  [∀ P, SigmaFinite (volume : Measure (X P))] [∀ t s, SigmaFinite (volume : Measure (Y t s))]
  {g π : ∀ P, X P → ℝ} {a b : ℝ} {key : ∀ t s, Y t s → Fin s → ℝ}

/-- **The limit of the series is a closure.** -/
theorem tendsto_component_knotConfigurationSeries {ι : Type*} (l : Filter ι)
    (K : ι → Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (h : IsDensityFamily g π) (hkey : ∀ t s l, Measurable fun y => key t s y l)
    (hR : ∀ t s, MeasurableSet (R t s)) (hF : ∀ t s M, Integrable (F t s M))
    (σ : Equiv.Perm (Fin n)) (x₀ : Fin n)
    (hσ : ∀ i, i ∈ List.iterate (⇑σ⁻¹) x₀ (Fintype.card (Fin n)))
    {H : GradedCompletion (degreePart ℝ (fun _ : Fin n => SiteKind.interval))}
    (hH : ∀ i, component _ i H = pieceTerm g π a b i) (d : ℕ)
    (hlim : ∀ s ∈ Finset.range (2 * d + 1), ∀ D : Diagram (Fin (2 * d - s)) (Fin s),
      D.IsLoopFree → D.IsLegLinked →
        Tendsto (fun x => D.knotConfigurationIntegral (K x 0)) l
          (𝓝 (circleSum g π a b key F R (List.iterate (⇑σ⁻¹) x₀ (Fintype.card (Fin n))) d D)))
    (ℓ : Module.Dual ℂ (ClosedSpace ℂ)) :
    Tendsto (fun x => ℓ (component _ d (knotConfigurationSeries ℂ (K x)))) l
      (𝓝 (ℓ (component _ d (braidClosure ℂ σ x₀ (chordImage ℂ (Fin n) H *
        CompletedChordAlgebra.pull ℂ (fun _ => some 0)
          (chordImage ℂ (Fin 1) (macroSeries F R))))))) := by
  have hnd := Equiv.Perm.nodup_iterate_of_mem hσ
  set T := ∑ p ∈ Finset.antidiagonal d, circleJoin ℝ hnd hσ
    (pieceTerm g π a b p.1 * parallelStrands ℝ n (macroTerm F R p.2))
  have hT : component _ d (braidClosure ℂ σ x₀ (chordImage ℂ (Fin n) H *
      CompletedChordAlgebra.pull ℂ (fun _ => some 0) (chordImage ℂ (Fin 1) (macroSeries F R)))) =
      closedOfReal ℂ T := by
    rw [component_braidClosure, pull_chordImage, ← map_mul,
      ofChordSpace_closurePerm_chordImage σ x₀ hσ, GradedCompletion.component_mul, map_sum]
    refine congrArg _ (Finset.sum_congr rfl fun p _ => ?_)
    rw [hH, GradedCompletion.component_map, component_macroSeries, strandPull_toStrand]
  have hL : ∀ c : ℂ →ₗ[ℝ] ℝ, Tendsto
      (fun x => c (ℓ (closedOfReal ℂ (knotConfigurationTerm ℝ (K x 0) d)))) l
      (𝓝 (c (ℓ (closedOfReal ℂ T)))) := by
    intro c
    let f : Module.Dual ℝ (ClosedSpace ℝ) :=
      { toFun := fun y => c (ℓ (closedOfReal ℂ y))
        map_add' := fun y z => by rw [map_add, map_add, map_add]
        map_smul' := fun r y => by
          rw [closedOfReal_smul, map_smul, smul_eq_mul, RingHom.id_apply, ← Algebra.smul_def,
            map_smul] }
    exact tendsto_knotConfigurationTerm a b l (fun x => K x 0) h hkey hR hF hnd hσ d hlim f
  rw [hT]
  have hcomp : ∀ x, component _ d (knotConfigurationSeries ℂ (K x)) =
      closedOfReal ℂ (knotConfigurationTerm ℝ (K x 0) d) := fun x => by
    rw [closedOfReal_knotConfigurationTerm, component_apply, knotConfigurationSeries,
      PowerSeries.coeff_mk]
  simp only [hcomp]
  have hre := hL Complex.reLm
  have him := hL Complex.imLm
  have hpair := (Complex.equivRealProdCLM.symm.continuous.tendsto _).comp (hre.prodMk_nhds him)
  simpa [Function.comp_def, Complex.equivRealProdCLM_symm_apply, Complex.re_add_im] using hpair

end Jacobi.ThinRing

end
