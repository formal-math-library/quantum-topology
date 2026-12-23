import Canon.Lemmas.FurtherNotions.RotationSymmetry.Tower
import Canon.Lemmas.StableHomotopy.ActMap
import Canon.Lemmas.StableHomotopy.HomotopyGroupCommGrpAdditive
import Canon.Lemmas.SymmetryType.StableSpanInclusion

/-!
# The span of a symmetry type of rotations in dimension one

In dimension one a symmetry type of rotations has a span whose two legs are equivalences. So the
spectrum `Σ MTH_1^β` is the twist of the spectrum `Σ⁰ MTH_0`, and its involution inverts all
homotopy classes. In every dimension a class of `Σ^{n-1} MTH_{n-1}` dies in `MTH` exactly if its
image in `Σⁿ MTH_n^β` dies in `MTH^β`.

## Main results

* `FurtherNotions.RotationSymmetry.mul_self_eq_one_of_fixed`: a fixed class has order at most two.
* `FurtherNotions.RotationSymmetry.lowerToStable_eq_one_iff`: classes that die stably.
-/

open Matrix CategoryTheory StiefelThom SymmetryType SymmetryType.Stabilization

namespace FurtherNotions.RotationSymmetry

/-- Read on an object with equivalences to two others, a class goes to the identity under both maps
or under none. -/
theorem eq_one_iff_of_legs {A B C D E : SequentialSpectrum.{0}} {s : A ⟶ B} {u : B ⟶ C} {v : B ⟶ D}
    {a : A ⟶ E} {e : E ⟶ C} {w : A ⟶ D} (hu : SequentialSpectrum.weakEquivalences u)
    (hv : SequentialSpectrum.weakEquivalences v) (he : SequentialSpectrum.weakEquivalences e)
    (h₁ : s ≫ u = a ≫ e) (h₂ : s ≫ v = w) (p : ℤ) (t : A.homotopyGroup p) :
    a.homotopyGroupMap p t = 1 ↔ w.homotopyGroupMap p t = 1 := by
  rw [← h₂, SequentialSpectrum.Hom.homotopyGroupMap_comp, (hv p).1.eq_iff' (map_one _),
    ← (hu p).1.eq_iff' (map_one _), ← SequentialSpectrum.Hom.homotopyGroupMap_comp, h₁,
    SequentialSpectrum.Hom.homotopyGroupMap_comp, (he p).1.eq_iff' (map_one _)]

/-- A class of `Σ^{n+k-1} MTH_{n+k-1}` dies in `MTH` exactly if its image in `Σ^{n+k} MTH_{n+k}^β`
dies in `MTH^β`. -/
theorem lowerToStable_eq_one_iff {m : ℕ} {H : Type} [Group H] [TopologicalSpace H]
    {S : SymmetryType (m + 1) H} {T : S.Stabilization} (L : T.ReflectionLift) (k : ℕ) (p : ℤ)
    (t : (T.lowerSpectrum k).homotopyGroup p) :
    (T.lowerToStable k).homotopyGroupMap p t = 1 ↔
      ((T.lowerToKernel k ≫ T.kernelSheet k) ≫
        (T.toEquivariantMadsenTillmann k).hom).homotopyGroupMap p t = 1 := by
  let c := (GSpectrum.colimitIncl (fun k => (L.span k).boundary)
    (fun k => (L.spanMap k).boundary) k).hom
  refine eq_one_iff_of_legs (s := L.sheet k ≫ c) L.borelWeakEquivalences_stableSpan_proj
    L.borelWeakEquivalences_stableSpan_incl
    (SequentialSpectrum.weakEquivalences.comp_mem _ _
      (SequentialSpectrum.weakEquivalences_loopUnit _)
      ((SequentialSpectrum.weakEquivalences_loopMap_iff (f := _)).2
        T.weakEquivalences_madsenTillmannShift))
    ((Category.assoc _ _ _).trans (L.sheet_stableSpan_proj k)) ?_ p t
  have h : c ≫ L.stableSpan.incl.hom =
      (L.splitToBulk k).hom ≫ (T.toEquivariantMadsenTillmann k).hom := rfl
  exact (Category.assoc _ _ _).trans ((congrArg (L.sheet k ≫ ·) h).trans
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (L.sheet_comp_splitToBulk k))))

section DimensionOne

variable {H : Type} [Group H] [TopologicalSpace H] {S : SymmetryType (0 + 1) H}
  {T : S.Stabilization} (L : T.ReflectionLift)
  (hS : ∀ h, (S.ρ h : Matrix (Fin (0 + 1)) (Fin (0 + 1)) ℝ).det = 1)
include L hS

/-- For rotations in dimension one the map from `Σ⁰ MTH_0` to the sheet of sign one of
`Σ MTH_1^β` is a weak equivalence. -/
theorem weakEquivalences_lowerToKernel_kernelSheet :
    SequentialSpectrum.weakEquivalences (T.lowerToKernel 0 ≫ T.kernelSheet 0) :=
  SequentialSpectrum.weakEquivalences.comp_mem _ _ (weakEquivalences_lowerToKernel T hS)
    (T.weakEquivalences_kernelSheet 0 (L.surjective_sign_extendedRep 0))

/-- For rotations in dimension one the left leg of the span is a weak equivalence. -/
theorem borelWeakEquivalences_span_incl :
    GSpectrum.borelWeakEquivalences ℤˣ (L.span 0).incl :=
  SequentialSpectrum.weakEquivalences.of_precomp (L.sheet 0) _ (L.weakEquivalences_sheet 0) (by
    have h := weakEquivalences_lowerToKernel_kernelSheet L hS
    rwa [← L.sheet_comp_splitToBulk 0] at h)

/-- For rotations in dimension one a homotopy class of `Σ MTH_1^β` that the involution fixes has
order at most two, as the involution inverts all classes. -/
theorem mul_self_eq_one_of_fixed (j : ℤ)
    (z : (T.equivariantMadsenTillmannSuspension 0).toSequentialSpectrum.homotopyGroup j)
    (hz : SequentialSpectrum.Hom.homotopyGroupMap
      ((T.equivariantMadsenTillmannSuspension 0).actMap (-1)) j z = z) : z * z = 1 := by
  let Y := (T.lowerSpectrum 0).shiftOne
  obtain ⟨b, rfl⟩ := (borelWeakEquivalences_span_incl L hS j).2 z
  have hcomm : ∀ {A B : GSpectrum.{0} ℤˣ} (f : A ⟶ B) (w : A.toSequentialSpectrum.homotopyGroup j),
      SequentialSpectrum.Hom.homotopyGroupMap (B.actMap (-1)) j (f.hom.homotopyGroupMap j w) =
        f.hom.homotopyGroupMap j (SequentialSpectrum.Hom.homotopyGroupMap (A.actMap (-1)) j w) :=
    fun {A B} f w => by
      rw [← SequentialSpectrum.Hom.homotopyGroupMap_comp,
        ← SequentialSpectrum.Hom.homotopyGroupMap_comp]
      exact congrArg (fun g => SequentialSpectrum.Hom.homotopyGroupMap g j w)
        (SequentialSpectrum.hom_ext fun q x => (f.hom_act q (-1) x).symm)
  have hb : SequentialSpectrum.Hom.homotopyGroupMap ((L.span 0).boundary.actMap (-1)) j b = b :=
    (borelWeakEquivalences_span_incl L hS j).1 ((hcomm (L.span 0).incl b).symm.trans hz)
  let p := (L.span 0).proj
  have hinv : p.hom.homotopyGroupMap j b = (p.hom.homotopyGroupMap j b)⁻¹ := by
    have h := hcomm p b
    rw [hb] at h
    refine h.symm.trans ?_
    refine (congrArg (fun f => SequentialSpectrum.Hom.homotopyGroupMap f j
      (p.hom.homotopyGroupMap j b))
      (show (GSpectrum.signLoopFunctor.obj Y).actMap (-1) = SequentialSpectrum.loopInv Y from
        SequentialSpectrum.hom_ext fun n l => Path.ext (funext fun t => ?_))).trans
      (SequentialSpectrum.homotopyGroupMap_loopInv _ j _)
    show (show Path _ _ from l) (GSpectrum.signReflection (-1) t) =
      (show Path _ _ from l) (unitInterval.symm t)
    rfl
  have hbb : b * b = 1 := (L.borelWeakEquivalences_span_proj 0 j).1 (by
    refine (map_mul _ b b).trans ((mul_eq_one_iff_eq_inv.2 hinv).trans (map_one _).symm))
  exact (map_mul _ b b).symm.trans ((congrArg _ hbb).trans (map_one _))

end DimensionOne

end FurtherNotions.RotationSymmetry
