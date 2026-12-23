/-
Squares and products of the actions of loops on the complexes of a multi-diagram.
-/
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.MoveInputsOfTriangles
import Canon.Lemmas.FurtherProofs.FloerNaturality.OneHandles.Extension
import Canon.Lemmas.FurtherProofs.FloerNaturality.TopMaps.Proofs.LoopActions

/-!
# Squares and products of the actions of loops

Up to homotopy the action of a loop on the Floer complex has square zero, the actions of two loops
commute, and loops which every periodic domain meets with the same parity have one action.  The
homotopies count the discs weighted by the pairs in their multiplicity (Ozsváth and Szabó,
*Holomorphic disks and topological invariants for closed three-manifolds*, Proposition 4.17).

## Main results

* `FurtherProofs.FloerNaturality.IsDiscSetting.loopMap_comp_self`: the square.
* `FurtherProofs.FloerNaturality.IsDiscSetting.loopMap_comm`: two loops.
* `FurtherProofs.FloerNaturality.IsDiscSetting.loopMap_sumElim`: the action is additive.
* `FurtherProofs.FloerNaturality.IsDiscSetting.loopMap_congr`: homologous loops.
* `FurtherProofs.FloerNaturality.PairOff.loopMap_eq_zero`: loops that are not seen.
-/

open Set HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open FurtherTheory.RibbonMaps (loopDiscs loopPairs)
open FloerAnalysis.FlavourLevels (restrictCoeff)
open scoped ENNReal

noncomputable section

namespace FloerAnalysis

/-- Modulo two, chain maps with a null homotopic sum are homotopic. -/
theorem AreEquivariantlyHomotopic.of_add {M M' : Type*} [AddCommGroup M]
    [Module (ZMod 2) M] [AddCommGroup M'] [Module (ZMod 2) M'] {U δ : Module.End (ZMod 2) M}
    {U' δ' : Module.End (ZMod 2) M'} {φ ψ : M →ₗ[ZMod 2] M'}
    (h : AreEquivariantlyHomotopic U δ U' δ' (φ + ψ) 0) (hψ : IsEquivariantChainMap U δ U' δ' ψ) :
    AreEquivariantlyHomotopic U δ U' δ' φ ψ := by
  simpa only [add_assoc, ZModModule.add_self, add_zero, zero_add] using h.add hψ.homotopic

end FloerAnalysis

namespace FurtherProofs.FloerNaturality

/-- Coefficients zero give the map zero. -/
theorem levelMap_zero {R G G' : Type*} [CommRing R] (L : Set ℤ) :
    levelMap (0 : G → G' → ℤ → R) L = 0 :=
  Finsupp.lhom_ext fun p r => by simp [levelMap]

variable {N : ℕ} {D : MultiDiagram N} {a b : Fin N} {ι κ : Type*} [Fintype ι] [Fintype κ]
  {Δ : MultiAnalyticData D} {m : Fin D.k} {f : Flavour} {hab : a ≠ b} {S : Set (D.Generator a b)}
  {P : D.PathOn} {q : ι → D.Surface} {q' : κ → D.Surface}

/-- Loops that the regions of two families of circles do not see act by zero. -/
theorem PairOff.loopMap_eq_zero (h : PairOff D a b q) : loopMap m f S q P = 0 := by
  have e : restrictCoeff (loopDiscs (D.curve a) (D.curve b) (D.w m) q P) S S = 0 :=
    funext₃ fun x y n => h.loopDiscs_eq_zero P x.1 y.1 n
  exact (congrArg (levelMap · f.levels) e).trans (levelMap_zero _)

variable (h : IsDiscSetting (D.pair a b hab) f S) (hk : D.k = 1) (hP : Δ.IsRegularPath 3 a b hab P)
include h hk hP

/-- **The action is additive** in the points. -/
theorem IsDiscSetting.loopMap_sumElim :
    loopMap m f S (Sum.elim q q') P = loopMap m f S q P + loopMap m f S q' P := by
  have := (D.pair a b hab).finite_generator
  rw [← (h.hasFlavour_loopDiscs (m := m) (q := q) hk hP).levelMap_add
    (h.hasFlavour_loopDiscs (m := m) (q := q') hk hP)]
  exact congrArg (levelMap · f.levels) (funext₃ fun x y n => Fintype.sum_sum_type _)

variable [Fact (1 ≤ (3 : ℝ≥0∞))] (hq : ∀ c, q c ∉ ⋃ e, familySet D.curve e)
  (hq' : ∀ c, q' c ∉ ⋃ e, familySet D.curve e)
include hq

/-- **The square of the action of a loop** is null homotopic. -/
theorem IsDiscSetting.loopMap_comp_self :
    AreHomotopicAt m P P (loopMap m f S q P ∘ₗ loopMap m f S q P) 0 := by
  have := (D.pair a b hab).finite_generator
  have hd := h.hasFlavour_discs (m := m) (by norm_num) ENNReal.ofNat_ne_top hk hP
  have hl := h.hasFlavour_loopDiscs (m := m) (q := q) hk hP
  have hc := h.isEquivariantChainMap_loopMap (m := m) hk hP hq
  refine ⟨hc.comp hc, .zero, ?_⟩
  rw [hl.levelMap_comp hl, ← levelMap_zero]
  refine AreHomotopicCoefficients.exists_sub_eq
    ⟨restrictCoeff (loopPairs (D.curve a) (D.curve b) (D.w m) q P) S S, ⟨fun x y n hn => ?_,
      fun hm x y => ?_⟩, fun x v n => ?_⟩ ⟨fun _ _ _ _ => rfl, fun _ _ _ => by simp⟩ hd hd
  · exact FurtherTheory.RibbonMaps.loopPairs_of_neg
      (Δ.disc_nonneg_basepoint m hab hP.path x.1 y.1) hn
  · have := (Δ.pairData a b hab).finite_disc_of_strong (by norm_num) ENNReal.ofNat_ne_top hk
      (h.strong hm) hP.path hP.isMinusRegular x.2 y.2
    refine (DiscLevels.finite_setOf_exists_isClassMultiplicity
      (fun t : Degeneration.Disc (D.curve a) (D.curve b) P x.1 y.1 => t.1.1)
      ((D.pair a b hab).w_notMem m)).subset fun n hn => ?_
    by_contra hc
    have : IsEmpty (DiscLevels.LevelDisc (D.curve a) (D.curve b) (D.w m) P x.1 y.1 n) :=
      ⟨fun t => hc ⟨t.1, t.2⟩⟩
    exact hn (finsum_of_isEmpty _)
  · rw [Pi.zero_apply, Pi.zero_apply, Pi.zero_apply, add_zero]
    exact FurtherTheory.RibbonMaps.convolve_loopDiscs_self (h.inputs (m := m) hk hP)
      (D.isCurveFamily_curve a) (D.isCurveFamily_curve b) (D.transverse a b hab)
      (fun c => FloerTheory.mem_offCurves_of_notMem (D.notMem_circle (hq c) a)
        (D.notMem_circle (hq c) b)) x v n

include hq'

/-- **The actions of two loops commute** up to homotopy. -/
theorem IsDiscSetting.loopMap_comm :
    AreHomotopicAt m P P (loopMap m f S q P ∘ₗ loopMap m f S q' P)
      (loopMap m f S q' P ∘ₗ loopMap m f S q P) := by
  have e := h.loopMap_comp_self (m := m) hk hP (q := Sum.elim q q') (Sum.rec hq hq')
  rw [h.loopMap_sumElim hk hP] at e
  have e' := e.add ((h.loopMap_comp_self (m := m) hk hP hq).add (h.loopMap_comp_self hk hP hq'))
  rw [add_zero, add_zero] at e'
  refine .of_add ?_ ((h.isEquivariantChainMap_loopMap hk hP hq').comp
    (h.isEquivariantChainMap_loopMap hk hP hq))
  convert e' using 1
  refine Eq.trans ?_
    (ZModModule.sub_eq_add (G := Module.End (ZMod 2) (S × f.levels →₀ ZMod 2)) _ _)
  rw [LinearMap.comp_add, LinearMap.add_comp, LinearMap.add_comp]
  abel

/-- **Homologous loops** have one action up to homotopy. -/
theorem IsDiscSetting.loopMap_congr (hcard : Even (Fintype.card ι + Fintype.card κ))
    (heven : ∀ g : D.Surface → ℤ, Manifold3.IsPeriodicDomain univ (Manifold3.circleSet (D.curve a))
      (Manifold3.circleSet (D.curve b)) (range D.w) g →
        Even (∑ c, g (q c) + ∑ c, g (q' c))) :
    AreHomotopicAt m P P (loopMap m f S q P) (loopMap m f S q' P) := by
  refine .of_add ?_ (h.isEquivariantChainMap_loopMap hk hP hq')
  rw [← h.loopMap_sumElim hk hP]
  refine h.loopMap_null hk hP (Sum.rec hq hq') (by rwa [Fintype.card_sum]) fun g hg => ?_
  rw [Fintype.sum_sum_type]
  exact heven g hg

end FurtherProofs.FloerNaturality
