/-
The linearised equation of instantons over closed bifolds.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.SobolevEquation
import Canon.Lemmas.FurtherProofs.Orbifold.Official.EndsField
import Canon.Lemmas.FurtherProofs.SingularSigns.NoEnds

/-!
# The linearised equation without ends

Over an orbifold of dimension four without ends the linearised equation of anti-self-duality is a
Fredholm operator which gains one derivative.  Terms of order zero are limits of operators of finite
rank, so the equation differs by such a limit from its complex linear part.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.comp_jetValue_mem`: **terms of order zero.**
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.isGaining_of_isEmpty`: **the equation.**
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.sub_complexPart_mem`: its complex linear part.
* `FarTopology.Excision.CobordismData.exists_isFormOf_noEnds`: the almost complex structure of a
  cobordism between empty manifolds.
-/

open scoped Manifold ContDiff NNReal
open MeasureTheory Set InstantonWeb
open FurtherProofs.InstantonKnot (ImaginaryForm core)
open FurtherProofs.Orbifold FurtherProofs.Orbifold.Official
open FurtherProofs.PropertyP (FormSpace approximable)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle.Ends

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*} [IsEmpty κ] {N : κ → SliceDatum J}
  {ε : κ → ℝ} (W : F.Ends N ε)

include W in
/-- **Terms of order zero** are limits of operators of finite rank. -/
theorem comp_jetValue_mem
    (B : Lp (ImaginaryForm 4) 2 T.volume →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume) :
    B ∘L F.imaginaryForms.jetValue ∈
      approximable F.imaginaryForms.jets (Lp (ImaginaryForm 4) 2 T.volume) := by
  have := Fintype.ofIsEmpty (α := κ)
  have h := W.isEndSystem.comp_core_mem (G := F.imaginaryForms)
    (F' := fun k => (N k).bundle.cylinder.imaginaryForms) (fun k => isEmptyElim k)
    (fun k => isEmptyElim k) B ⟨1, mem_Ioi.2 one_pos⟩
  rwa [core, Finset.univ_eq_empty, Finset.sum_empty, sub_zero, ContinuousLinearMap.comp_id] at h

include W in
omit [MeasurableSpace E] [BorelSpace E] [T2Space M] [MeasurableSpace M] [BorelSpace M] in
/-- Connections over an orbifold without ends are bounded. -/
theorem exists_norm_le_of_isEmpty {A : M → FormSpace} (hA : F.IsConnection A) :
    ∃ K, ∀ x, ‖A x‖ ≤ K := by
  obtain ⟨C, hC⟩ := exists_orderSize_le_of_sub_mem (W := W) (R := 0)
    (B := fun k => isEmptyElim k) hA (fun k => isEmptyElim k) (by rw [sub_self]; exact zero_mem _) 0
  refine ⟨C, fun x => ?_⟩
  have h := hC x
  rwa [MetricBundle.orderSize_zero, enorm_le_coe] at h

variable {A : M → FormSpace} (P : Perturbation F) (hA : F.IsConnection A)
  (hb : ∃ K, ∀ x, ‖A x‖ ≤ K) {C : ℝ≥0} (hC : F.imaginaryForms.IsEmbedded C)

/-- **The linearised equation** over an orbifold without ends gains one derivative. -/
theorem isGaining_of_isEmpty : IsGaining W.formJet W.valueClass W.formSize W.valueSize
    (P.sliceDeriv hA hb hC 0) :=
  isGaining (R := 0) (B := fun k => isEmptyElim k) (fun k => isEmptyElim k)
    (fun k => isEmptyElim k) (fun k => isEmptyElim k) hA (fun k => isEmptyElim k) hA
    (by rw [sub_self]; exact zero_mem _) hb hC

include W in
/-- **The linearised equation** over an orbifold without ends differs from its complex linear part
by a limit of operators of finite rank. -/
theorem sub_complexPart_mem (w : F.TwoForm) :
    P.sliceDeriv hA hb hC 0 - w.complexPart (P.sliceDeriv hA hb hC 0) ∈
      approximable F.imaginaryForms.jets (Lp (ImaginaryForm 4) 2 T.volume) := by
  obtain ⟨hm, h1⟩ := P.exists_sliceDeriv_apply hA hC hb
  set B := fieldMulL T.volume _ hm + P.valueDeriv hA hC
  refine PropertyP.sub_complexPart_mem w.lpStructure_comp_self ?_
  convert W.comp_jetValue_mem (w.commutator + B ∘L w.lpStructure - w.lpStructure ∘L B) using 1
  ext1 K
  have h2 := w.principalPart_jetStructure K
  rw [principalPart] at h2
  simp only [sub_apply, add_apply, ContinuousLinearMap.comp_apply, h1, h2, map_add,
    w.jetValue_jetStructure]
  abel

end FurtherProofs.Orbifold.QuaternionBundle.Ends

namespace FarTopology.Excision.CobordismData

variable {X X' : TwistedLink} {φ : AddSubgroup (signClasses X.Y)}
  {φ' : AddSubgroup (signClasses X'.Y)} {W : Type} [TopologicalSpace W]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] [T2Space W] [IsManifold (𝓡 4) ∞ W]
  {a : TwistedFloerData X φ} {b : TwistedFloerData X' φ'} {left : ℝ × X.Y → W}
  {right : ℝ × X'.Y → W} {S₄ w₄ : Set W} {φ₄ : AddSubgroup (signClasses W)}
  {E : CobordismData a b left right S₄ w₄ φ₄} [IsEmpty X.Y] [IsEmpty X'.Y]
  {P : BifoldBundle E.atlas} {S : ∀ e : Empty, SliceTerm (BifoldSlice.quaternions e.elim)} {δ : ℝ}
  [MeasurableSpace W] [BorelSpace W] [LindelofSpace W]
  (m : (E.noEnds P).Model E.isOriented E.isConvex S δ)

/-- **The almost complex structure** of a cobordism between empty manifolds is a two-form. -/
theorem exists_isFormOf_noEnds :
    ∃ w : m.bundle.TwoForm, m.IsFormOf E.complexField (fun e => e.elim) w :=
  m.exists_isFormOf fun e => e.elim

end FarTopology.Excision.CobordismData
