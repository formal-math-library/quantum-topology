/-
Auxiliary data for the twisted product of genus two whose complex has exactly eight generators.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Existence.FloerData
import Canon.Lemmas.FurtherProofs.InstantonKnot.Existence.Geometry
import Canon.Lemmas.FurtherProofs.InstantonKnot.Good.Official.GoodPerturbations
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.FrameMetric
import Canon.Lemmas.FurtherProofs.InstantonKnot.Parity.SliceFlow
import Canon.Lemmas.FurtherProofs.InstantonKnot.Twisted.NeckPerturbation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Twisted.Product
import Canon.Lemmas.FurtherProofs.InstantonKnot.Twisted.RootCover
import Canon.Lemmas.FurtherProofs.InstantonKnot.Twisted.SignGrading
import Canon.Lemmas.FurtherProofs.PropertyP.End.LayerFrame
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.Connected
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.Profile
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.Regular

/-!
# The generators for the twisted product of genus two

Let two functions with values in the circle have square roots on a covering with a framed neck.  For
the bundle of the curve on which both are one there is a small perturbation for which the instanton
complex has exactly eight generators: they are numbered by three signs, and these determine the
degrees modulo eight.

## Main results

* `FurtherProofs.InstantonKnot.Marked.exists_isTwistedProduct_isDegree`: the data.
* `FurtherProofs.InstantonKnot.Marked.exists_isTwistedProduct_finrank_le`: the homology has
  dimension at most eight, and there are as many even as odd generators.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Function Manifold Filter Module Real InstantonWeb InstantonFloer.Admissible
open InstantonFloer.Closed (OrientedFrame)
open FurtherProofs.PropertyP

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {w : Set M} {θ : M → ℂ} {d d' : Fin 3 → Fin 2 → ℤˣ}

section Data

variable [MeasurableSpace M] [BorelSpace M] {A : BifoldAtlas 3 (𝓡 3) M (∅ : Set M)}
  {g : BifoldMetric A} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [CompactSpace N] [MeasurableSpace N] [BorelSpace N] [T2Space N]
  [MulAction (Fin 2 → ℤˣ) N] {o' : Manifold.Orientation (𝓡 3) N} {f : OrientedFrame o'}
  {up low : ℝ × ℂ → N} {κ : Fin 2 → ℝ → ℝ → ℝ} {hκ : IsLoopProfile κ}

/-- The data for a perturbation which is that of a neck. -/
theorem exists_isDegree_of_eval_eq (e : OrientedFrame o) (hp : IsPositiveAtlas o A)
    (ho : A.IsOriented) (hw : IsTransverseCurve (𝓡 3) θ w)
    (hadm : ∃ R : FibreSurface (𝓡 3) M, MeetsOddly R w) (c : MarkedConnection A univ w)
    {C : TwistedCover (Official.quaternionBundle (I := 𝓡 3) g ho (fun i => (hp i).1) c.isConnection)
      f.isFrame pairTwist} (hN : IsFramedNeck (𝓡 3) f.toFun pairTwist d d' up low)
    (hκ' : IsSmallProfile κ) (hκ0 : ∀ k t r, κ k t r ≤ 0)
    {P : InstantonWeb.Perturbation A univ w} {r : ℝ}
    (hP : ∀ b, (Official.quaternionBundle (I := 𝓡 3) g ho (fun i => (hp i).1)
      c.isConnection).IsConnection b → P.eval c.spin (c.form + Official.ofForm (I := 𝓡 3) g ho
        (fun i => (hp i).1) c.bundle b) = r + (hN.term f.isFrame hκ).function (C.pullForm b)) :
    ∃ (D : FloerData o w) (s : D.CriticalClass → Fin 3 → ℤˣ), Bijective s ∧
      Official.IsDegree D.toWebData fun x => -signDegree (s x) := by
  have : ConnectedSpace N := { toPreconnectedSpace := hN.preconnectedSpace, toNonempty := ⟨up 0⟩ }
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M
  obtain ⟨S, ⟨hS, -⟩, hS'⟩ := Official.exists_sliceTerm_eval (I := 𝓡 3) g ho (fun i => (hp i).1)
    c.isConnection c.spin P
  have hC : C.Carries ((1 / 4 : ℝ) • S) (hN.term f.isFrame hκ) :=
    TwistedCover.carries_smul_of_function (by simp) fun b hb => (hS' b hb).trans (hP b hb)
  have hT := Official.isTermOf_smul g ho _ P c.spin c.isConnection hS'
  obtain ⟨P', S', -, hR, -, hgood, hT', -⟩ := Official.exists_isTermOf_isGoodUpTo_append (K := ∅) e
    ho _ hw (by rwa [union_empty]) (List.forall_iff_forall_mem.2 fun _ _ _ _ _ _ => notMem_empty _)
    c ((Official.isRegular_iff g ho _ c.isConnection hT).1
      (hC.isRegular fun B hB => hN.isRegular mul_comm hκ' hB))
    (SliceTerm.isSmoothTerm_ofField (hS.smul _)) hT (p := fun _ => True) trivial
    (fun _ _ _ _ => trivial) (fun _ _ _ _ => .of_forall fun _ => trivial) 5
  obtain ⟨s, hs, hflow⟩ := hC.exists_sign hN hκ' hκ0 hR
  let D : FloerData o w :=
    { t2Space := inferInstance
      compactSpace := inferInstance
      boundarylessManifold := inferInstance
      connectedSpace := inferInstance
      isAdmissible := hadm
      atlas := A
      isPositive := hp
      isOriented := ho
      metric := g
      perturbation := List.append P P'
      isGood := hgood }
  exact ⟨D, fun x => s ((Official.classEquiv D.toWebData _ hw c hT').symm x),
    hs.comp (Equiv.bijective _), Official.isDegree_of_isSliceFlow D.toWebData _ hw c hT'
      (δ := fun x => -signDegree (s x)) fun X Y m hm =>
        (hflow X Y m hm).trans (neg_sub_neg _ _).symm⟩

end Data

variable {e : OrientedFrame o} {a : RootData (Fin 2) M} {up low : ℝ × ℂ → a.Cover}

/-- **Data with exactly eight generators**, whose degrees are those of three signs. -/
theorem exists_floerData_isDegree (hw : IsTransverseCurve (𝓡 3) θ w)
    (hadm : ∃ R : FibreSurface (𝓡 3) M, MeetsOddly R w) (ha : ∀ k m, ‖a.toFun k m‖ = 1)
    (haw : w = {m | ∀ k, a.toFun k m = 1})
    (hs : ∀ m ∈ w, ∃ s : (Fin 2 → ℝ) → M, s 0 = m ∧ ∀ᶠ v in 𝓝 0, ContinuousAt s v ∧
      ∀ k, a.toFun k (s v) = Circle.exp (2 * π * v k))
    (hN : IsFramedNeck (𝓡 3) (a.liftFrame e.toFun) pairTwist d d' up low)
    (h0 : ∀ x ∈ sheet, a.toFun 0 (a.proj (up x)) = Circle.exp (2 * π * x.1))
    (h1 : ∀ x : ℝ × ℂ, x.2 ∈ widePlane → a.toFun 1 (a.proj (up x)) = -1) :
    ∃ (D : FloerData o w) (s : D.CriticalClass → Fin 3 → ℤˣ), Bijective s ∧
      Official.IsDegree D.toWebData fun x => -signDegree (s x) := by
  subst haw
  let : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  let : MeasurableSpace a.Cover := borel a.Cover
  have : BorelSpace a.Cover := ⟨rfl⟩
  have : CompactSpace a.Cover := ⟨RootData.isCompact_preimage_proj isCompact_univ⟩
  obtain ⟨A, -, hp, ho⟩ := exists_geometry e
  have hA i := (hp i).1
  obtain ⟨Θ, hΘ⟩ := TorusMap.exists_isPhase hA a
  obtain ⟨o', ⟨f, hf, hfo⟩, rfl⟩ := exists_orientedFrame (a.isLocalFrameOn_liftFrame e.isFrame)
  obtain ⟨κ, hκ, hκ', hκ0⟩ := exists_isLoopProfile
  let C := hΘ.twistedCover (Official.frameMetric e.isFrame hA) ho hA e.isFrame
    (Official.exists_turn_frameMetric e hp ho hA)
  obtain ⟨P, r, hP⟩ := C.exists_perturbation_eq hN (hκ := hκ) hΘ (hΘ.mem_iff ha) h0 h1
  exact exists_isDegree_of_eval_eq (f := ⟨_, hf, hfo⟩) e hp ho hw hadm
    ⟨Θ.bundle, 0, Θ.isConnection_zero, Θ.cornerLift (hΘ.mem_iff ha),
      hΘ.isMarking_cornerLift ha hA (fun m hm =>
        (Official.isLocallyStraight_of_isTransverseCurve hw).2.isCodimTwoAt hm (by simp)) hs⟩
    hN hκ' (fun k t r => (hκ0 k t r).2) (C := C) hP

/-- **The twisted product of genus two** has data with exactly eight generators. -/
theorem Marked.exists_isTwistedProduct_isDegree :
    ∃ (A : Marked) (D : FloerData A.orientation A.curve) (s : D.CriticalClass → Fin 3 → ℤˣ),
      A.IsTwistedProduct 2 ∧ Bijective s ∧
        Official.IsDegree D.toWebData fun x => -signDegree (s x) := by
  obtain ⟨A, e, a, d, d', up, low, hA, ha, hw, hs, hN, h0, h1⟩ :=
    exists_isTwistedProduct_isFramedNeck
  obtain ⟨D, s, h⟩ := exists_floerData_isDegree A.isTransverseCurve A.exists_meetsOddly
    (fun k => (ha k).norm_eq_one) hw hs hN h0 h1
  exact ⟨A, D, s, hA, h⟩

/-- **The homology of the twisted product of genus two** has dimension at most eight, and if the
dimension is eight, then no operator of a surface is injective.  There are as many even as odd
generators. -/
theorem Marked.exists_isTwistedProduct_finrank_le :
    ∃ (A : Marked) (a : FloerData A.orientation A.curve), A.IsTwistedProduct 2 ∧
      ∀ d : OrientationData a, finrank ℂ d.homology ≤ 8 ∧
        (finrank ℂ d.homology = 8 → ∀ η, LinearMap.ker (d.muOfMap η) ≠ ⊥) ∧
          ∀ ε, d.IsParity ε → Nat.card {x // ε x = 0} = Nat.card {x // ε x = 1} := by
  obtain ⟨A, a, s, hA, hs, hδ⟩ := exists_isTwistedProduct_isDegree
  exact ⟨A, a, hA, fun d => ⟨d.finrank_homology_le hs, d.ker_mu_ne_bot hs hδ, fun ε hε =>
    (OrientationData.card_eq_four hs hδ A.isTransverseCurve hε 0).trans
      (OrientationData.card_eq_four hs hδ A.isTransverseCurve hε 1).symm⟩⟩

end FurtherProofs.InstantonKnot
