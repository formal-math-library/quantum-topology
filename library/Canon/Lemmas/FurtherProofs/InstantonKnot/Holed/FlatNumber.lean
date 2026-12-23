/-
The number of flat connections on a half.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holed.RegularFlat
import Canon.Lemmas.FurtherProofs.InstantonKnot.Breaks.ClassCharge
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.LimitEnergy
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.OddEnds
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.UniqueLimits
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holed.Dimensions
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holed.FlatHalves
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holed.FlatRegularity
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holed.RegularSolutions
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holed.Stretching
import Canon.Lemmas.FurtherProofs.InstantonKnot.OddTori.RegularSlice
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.ClosedSums
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wall.PlaneFactorUnion

/-!
# Flat connections on a half

Let a four-manifold with ends be locally the product of a surface and a flat plane, and let all its
anti-self-dual connections be regular.  Then those of dimension zero are the flat ones: translations
along the plane solve the linearised equation, so a connection of dimension zero is flat, and for a
flat connection the symbol of a vector of the plane maps the kernel to the cokernel.

## Main results

* `FurtherProofs.InstantonKnot.Half.hasFlatNumber`: **the number of a half** is the number of its
  flat connections.
-/

open scoped Manifold ContDiff
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [I.Boundaryless] {E' : Type*} [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*}
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]

namespace QuaternionBundle.Ends

variable {κ : Type*} {A : M → FormSpace}

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [Finite κ]

variable [SigmaCompactSpace M]

end QuaternionBundle.Ends

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [SigmaCompactSpace M] [PreconnectedSpace M] {K : SliceDatum J} [ConnectedSpace K.Slice] {σ : ℝ}
  {L : Half I M K σ} {a : {a // K.term.IsCritical a}} {ι : Type*} {A : ι → M → FormSpace}

/-- Without a perturbation the solutions are regular if the bundle is odd over tori of the end. -/
private theorem Half.isRegularUpTo (L : Half I M K σ) (h0 : K.term = 0) {ℓ ℓ' : ℝ}
    {θ : ℝ × ℝ → K.Slice → K.Slice} (hK : K.bundle.HasOddOrbits 1 2 ℓ ℓ' θ) (d : ℤ) :
    L.ends.IsRegularUpTo 0 d := by
  obtain ⟨κ, hT⟩ := L.exists_hasPlaneFactor
  have h1 (k : Unit ⊕ Empty) :
      ConnectedSpace (Sum.elim (fun _ => K) Empty.elim k : SliceDatum J).Slice := by
    rcases k with _ | ⟨⟨⟩⟩; assumption
  refine L.ends.isRegularUpTo_of_hasOddOrbits hT (fun _ _ => rfl) (L.ends.isCylindrical_zero ?_)
    ?_ ?_ (ℓ := fun _ => ℓ) (ℓ' := fun _ => ℓ') (θ := Sum.rec (fun _ => θ) Empty.rec) ?_ d
  · rintro (_ | ⟨⟨⟩⟩); exact h0
  · rintro (_ | ⟨⟨⟩⟩); exact h0 ▸ hK.isRegular
  · rintro (_ | ⟨⟨⟩⟩) B -; exact congrArg (fun S : SliceTerm K.bundle => S.toFun B) h0
  · rintro (_ | ⟨⟨⟩⟩); exact hK

/-- **The number of a half** is the number of its flat connections up to gauge equivalence, if they
have the same limit and the bundle is odd over tori of the end. -/
theorem Half.hasFlatNumber (h0 : K.term = 0) {ℓ ℓ' : ℝ} {θ : ℝ × ℝ → K.Slice → K.Slice}
    (hK : K.bundle.HasOddOrbits 1 2 ℓ ℓ' θ) [Fintype ι] [Nonempty ι]
    (hA : (L.ends.endAt (.inl ())).IsFlatSystem a.1 A) :
    L.HasFlatNumber ⟦a⟧ (Fintype.card ι) := by
  have hL := L.isRegularUpTo h0 hK
  obtain ⟨κ, hT⟩ := L.exists_hasPlaneFactor
  have hN (k : Unit ⊕ Empty) :
      (Sum.elim (fun _ => K) Empty.elim k : SliceDatum J).frame.IsParallel := by
    rcases k with _ | ⟨⟨⟩⟩; exact hK.isParallel
  have hN0 (k : Unit ⊕ Empty) : (Sum.elim (fun _ => K) Empty.elim k : SliceDatum J).term = 0 := by
    rcases k with _ | ⟨⟨⟩⟩; exact h0
  have hc (i : ι) (k : Unit ⊕ Empty) :
      (L.ends.toEnd k).IsConstantAfter (A i) (singleLimit ⟦a⟧ k) 0 := by
    rcases k with _ | ⟨⟨⟩⟩; exact ⟨a, rfl, hA.apply_map i⟩
  have hx (i : ι) : A i ∈ L.ends.withLimits (singleLimit ⟦a⟧) :=
    ⟨A i, 0, hA.isConnection i, .of_isNear (.refl _ _), hc i⟩
  have hreg (i : ι) := L.ends.isRegular_of_curvature_eq_zero hT hN hL
    ⟨hA.isConnection i, L.ends.exists_norm_le (hA.isConnection i) (hc i)⟩ (hx i)
      (hA.curvature_eq_zero i)
  have hflat {y : K.CriticalClass} {B : M → FormSpace} (hB : ((), B) ∈
      (0 : Perturbation L.bundle).problem.solutions
        (L.ends.ofDimension (0 : Perturbation L.bundle).problem (singleLimit y) 0)) :
      ∃ i, L.bundle.IsGaugeEquivalent B (A i) :=
    hA.exists_isGaugeEquivalent hB.1.isField.1
      (L.ends.curvature_eq_zero (hT.isParallelVector le_rfl) (hL 0) hB)
  refine ⟨hL, fun hB hd => ?_, fun hy => ?_, ?_⟩
  · obtain ⟨i⟩ := ‹Nonempty ι›
    have h1 := L.ends.four_dvd_sub (hL 0).isCylindrical.isAdapted
      (fun k => ((hL 0).isMorse k).isRegular) hN0 hN hB ⟨_, (hreg i).1, hx i⟩ hd
        (hreg i).2.hasDimension
    rwa [sub_zero] at h1
  · refine eq_empty_iff_forall_notMem.2 fun ⟨⟨⟩, B⟩ hB => hy ?_
    obtain ⟨i, hi⟩ := hflat hB
    obtain ⟨A₀, R, hA₀, hn, h⟩ := hx i
    exact congrFun (L.ends.eq_of_mem_withLimits hB.2.1
      ⟨A₀, R, hA₀, hn.of_isGaugeEquivalent hi.symm, h⟩) (.inl ())
  · have h1 {z : Unit × (M → FormSpace)} (hz : z ∈ (0 : Perturbation L.bundle).problem.solutions
        (L.ends.ofDimension (0 : Perturbation L.bundle).problem (singleLimit ⟦a⟧) 0)) :
        (0 : Perturbation L.bundle).problem.IsRegular z :=
      ((hL 0).isRegularTo _).isRegular ⟨hz.1, hz.2.1⟩ hz.2.2 le_rfl
    let f : ι ↪ Unit × (M → FormSpace) := ⟨fun i => ((), A i), fun i j h =>
      hA.eq_of_isGaugeEquivalent ((Prod.mk.inj h).2 ▸ .refl _)⟩
    refine (Problem.count_eq_sum _ (fun z hz z' hz' _ _ _ => ⟨h1 hz', rfl⟩)
      (R := Finset.univ.map f) (fun z hz => ?_) fun z hz _ => ?_).trans (by simp)
    · obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hz
      exact ⟨⟨(hreg i).1, hx i, (hreg i).2.hasDimension⟩, (hreg i).2⟩
    · obtain ⟨i, hi⟩ := hflat hz
      refine ⟨f i, ⟨Finset.mem_map_of_mem f (Finset.mem_univ i), rfl, hi.symm⟩, ?_⟩
      rintro _ ⟨hj, -, h⟩
      obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 hj
      exact congrArg f (hA.eq_of_isGaugeEquivalent (.trans h hi))

end FurtherProofs.InstantonKnot
