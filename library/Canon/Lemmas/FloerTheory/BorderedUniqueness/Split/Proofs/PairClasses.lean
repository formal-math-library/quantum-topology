/-
The classes of discs made of a disc of one capped piece and a generator of the other.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.HasUnitCycle
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Cap.LeftGenerators
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Avoided
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.PairEquations
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.PairIndex
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.PairSplit
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Supply.NeckRegions
import Canon.Lemmas.FloerApplications.Based.CONT.JoiningFamily
import Canon.Lemmas.FloerAnalysis.CLS.MaslovSplice
import Canon.Lemmas.FloerAnalysis.Stab.DiscAvoidance
import Canon.Lemmas.HeegaardFloer.StandardPath

/-!
# Pairs of a disc and a generator

At a scaled split path a disc of the capped left piece and a generator of the capped piece are a
disc of the glued diagram, and so are a generator at which the cut-off is one and a disc of the
capped piece.  A disc whose class vanishes at the basepoint stays in the core of its piece, so
these discs have the index of their disc and multiplicity zero at the neck marks.

## Main results

* `FloerTheory.BorderedUniqueness.exists_class_left_pair`: a disc of the capped left piece.
* `FloerTheory.BorderedUniqueness.exists_class_right_pair`: a disc of the capped piece.
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis BorderedFloer
open BorderedFloer.Gluing FarFloer.Based FloerTheory.BorderedUniqueness.Cap
open SymmetricProductSpace (points)

noncomputable section

namespace FloerTheory.BorderedUniqueness

/-- The points of a generator lie in every set that holds the upper circles. -/
private theorem points_mem_of_generator {B : BasedDiagram} {C : Set B.Surface}
    (hup : ∀ k, range (B.upper k) ⊆ C) (x : B.Generator) : ∀ r ∈ points x.1, r ∈ C :=
  fun r hr => by
    obtain ⟨p, hp, hpx⟩ := x.2.2
    obtain ⟨k, rfl⟩ := SymmetricProductSpace.mem_points_mk.1 (hpx ▸ hr)
    exact hup k (hp k)

/-- A disc whose class vanishes at the one basepoint of a diagram stays in a compact set that
holds the upper circles, outside which the structures are standard and the only region is that of
the basepoint. -/
private theorem points_mem_of_baseRegion {B : BasedDiagram} [Nonempty B.Surface] (hk : B.k = 1)
    {C : Set B.Surface} (hC : IsCompact C) (hup : ∀ k, range (B.upper k) ⊆ C)
    (hbase : ∀ q ∈ offCurves (range ∘ B.lower) (range ∘ B.upper),
      q ∉ interior C → q ∈ B.baseRegion)
    {J : EndomorphismPath 𝓘(ℝ, Fin B.d → ℂ) (SymmetricProductSpace B.Surface B.d)}
    (hJ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, (∃ r ∈ points t, r ∉ C) →
      ∀ v : Fin B.d → ℂ, J s t v = Complex.I • v)
    {x y : B.Generator} {ψ : WhitneyClass (torus (range ∘ B.lower)) (torus (range ∘ B.upper))
      x.1 y.1}
    {v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace B.Surface B.d)}
    (hv : v ∈ moduliSpace 𝓘(ℝ, Fin B.d → ℂ) J (torus (range ∘ B.lower)) (torus (range ∘ B.upper))
      x.1 y.1 ψ)
    (hfree : IsWFree (range ∘ B.lower) (range ∘ B.upper) B.w ψ)
    (z : closedBall (0 : ℂ) 1) : ∀ r ∈ points (v z), r ∈ C := by
  intro r hr
  by_contra hrC
  refine notMem_points_of_standard (V := Cᶜ) ?_ hv hC.isClosed.isOpen_compl hJ ?_ hrC
    (fun hy => ?_) z hr
  · simp only [Function.comp_apply, iUnion_union_distrib, compl_union]
    exact (dense_compl_iUnion_range B.isCurveFamily_lower).inter_of_isOpen_right
      (dense_compl_iUnion_range B.isCurveFamily_upper)
      (isClosed_iUnion_of_finite fun k => (B.isClosed_circles k).2).isOpen_compl
  · intro q hq hqa hqb
    have hoff : offCurves (range ∘ B.lower) (range ∘ B.upper) =
        (⋃ k, range (B.lower k) ∪ range (B.upper k))ᶜ := by
      simp [offCurves, curveUnion, iUnion_union_distrib]
    have hq' : q ∈ offCurves (range ∘ B.lower) (range ∘ B.upper) := hoff ▸ fun h => by
      obtain ⟨k, hk⟩ := mem_iUnion.1 h
      exact hk.elim (hqa k) (hqb k)
    set m : Fin B.k := ⟨0, hk ▸ zero_lt_one⟩
    have hb := hbase q hq' fun h => hq (interior_subset h)
    rw [B.baseRegion_eq hk m, hoff] at hb
    exact CLS.hasClassMultiplicity_of_mem_connectedComponentIn
      (fun k => (B.isClosed_circles k).1) (fun k => (B.isClosed_circles k).2)
      (fun h => B.w_notMem m (by rwa [← iUnion_union_distrib])) hb ((hfree m 0).2 rfl)
  · exact hrC (points_mem_of_generator hup y r hy)

variable {W : PointedMatchedCircle 1} {L : AnalyticBorderedDiagram W.reverse}
  {H : AnalyticBorderedDiagram W}

local instance : Nonempty (GluedSurface L H) := ⟨gluedBasepoint L H⟩

/-- The pair of two discs in the cores, its class and its index. -/
private theorem exists_class_pair {i : Fin 2} {x y : (gluedBased L H).Generator}
    {a a' : (leftBased L H i).Generator} {b b' : (cappedBased L H i).Generator}
    {v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace (gluedBased L H).Surface L.genus)}
    {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace (gluedBased L H).Surface H.genus)}
    (hvW : IsWhitneyDisk (torus (range ∘ (leftBased L H i).lower))
      (torus (range ∘ (leftBased L H i).upper)) a.1 a'.1 v)
    (hwW : IsWhitneyDisk (torus (range ∘ (cappedBased L H i).lower))
      (torus (range ∘ (cappedBased L H i).upper)) b.1 b'.1 w)
    (hvC : ∀ z, ∀ r ∈ points (v z), r ∈ leftCore L H)
    (hwC : ∀ z, ∀ r ∈ points (w z), r ∈ rightCore L H)
    (hx : x.1 = Stab.appendTuple (a.1, b.1)) (hy : y.1 = Stab.appendTuple (a'.1, b'.1))
    {u : C(closedBall (0 : ℂ) 1,
      SymmetricProductSpace (gluedBased L H).Surface (gluedBased L H).d)}
    (hu : ∀ z, u z = Stab.appendTuple (v z, w z)) {μ ν : ℤ}
    (hμ : IsMaslovIndex (range ∘ (leftBased L H i).lower) (range ∘ (leftBased L H i).upper)
      (Quot.mk _ ⟨v, hvW⟩ : WhitneyClass (torus (range ∘ (leftBased L H i).lower))
        (torus (range ∘ (leftBased L H i).upper)) a.1 a'.1) μ)
    (hν : IsMaslovIndex (range ∘ (cappedBased L H i).lower) (range ∘ (cappedBased L H i).upper)
      (Quot.mk _ ⟨w, hwW⟩ : WhitneyClass (torus (range ∘ (cappedBased L H i).lower))
        (torus (range ∘ (cappedBased L H i).upper)) b.1 b'.1) ν) :
    ∃ huW : IsWhitneyDisk (torus (range ∘ (gluedBased L H).lower))
        (torus (range ∘ (gluedBased L H).upper)) x.1 y.1 u,
      IsMaslovIndex (range ∘ (gluedBased L H).lower) (range ∘ (gluedBased L H).upper)
        (Quot.mk _ ⟨u, huW⟩ : WhitneyClass (torus (range ∘ (gluedBased L H).lower))
          (torus (range ∘ (gluedBased L H).upper)) x.1 y.1) (μ + ν) ∧
      ∀ m ∈ neckMarks L H, IsClassMultiplicity (range ∘ (gluedBased L H).lower)
        (range ∘ (gluedBased L H).upper) m
        (Quot.mk _ ⟨u, huW⟩ : WhitneyClass (torus (range ∘ (gluedBased L H).lower))
          (torus (range ∘ (gluedBased L H).upper)) x.1 y.1) 0 := by
  obtain ⟨hA, hB⟩ := torus_gluedBased L H i
  have happ : ∀ {n k : ℕ} (c : Fin n → Circle → GluedSurface L H)
      (γ : Fin k → Circle → GluedSurface L H),
      range ∘ Fin.append c γ = Fin.append (range ∘ c) (range ∘ γ) := fun c γ =>
    funext fun j => Fin.addCases (fun l => by simp) (fun l => by simp) j
  have huW : IsWhitneyDisk (torus (range ∘ (gluedBased L H).lower))
      (torus (range ∘ (gluedBased L H).upper)) x.1 y.1 u := by
    refine ⟨fun z hz => ?_, fun z hz => ?_, fun z h₁ h₂ => ?_, fun z h₁ h₂ => ?_⟩
    · exact (hu z).trans
        ((congrArg Stab.appendTuple (Prod.ext (hvW.1 z hz) (hwW.1 z hz))).trans hx.symm)
    · exact (hu z).trans
        ((congrArg Stab.appendTuple (Prod.ext (hvW.2.1 z hz) (hwW.2.1 z hz))).trans hy.symm)
    · rw [hA, happ, torus_append, hu]
      exact ⟨(v z, w z), ⟨hvW.2.2.1 z h₁ h₂, hwW.2.2.1 z h₁ h₂⟩, rfl⟩
    · rw [hB, happ, torus_append, hu]
      exact ⟨(v z, w z), ⟨hvW.2.2.2 z h₁ h₂, hwW.2.2.2 z h₁ h₂⟩, rfl⟩
  obtain ⟨hCU, hKW⟩ := cores_subset_parts L H
  refine ⟨huW, ?_, fun m hm => ?_⟩
  · obtain ⟨p, hp⟩ := x
    obtain ⟨q, hq⟩ := y
    dsimp only at hx hy
    subst hx hy
    exact isMaslovIndex_appendTuple (isOpen_leftPart L H) (isOpen_rightPart L H)
      (disjoint_leftPart_rightPart L H) (leftBased L H i).isCurveFamily_lower
      (leftBased L H i).isCurveFamily_upper (leftBased L H i).crosses
      (cappedBased L H i).isCurveFamily_lower (cappedBased L H i).isCurveFamily_upper
      (cappedBased L H i).crosses _ _ (range_append_lower L H i) (range_append_upper L H i) hu
      (fun z r hr => hCU (hvC z r hr)) (fun z r hr => hKW (hwC z r hr)) hvW hwW huW hμ hν
  · refine Stab.hasClassMultiplicity_zero_of_notMem_points huW fun z hz => ?_
    rw [hu] at hz
    have hz' := Multiset.mem_add.1
      ((Stab.points_appendTuple (v z, w z)).subst (motive := (m ∈ ·)) hz)
    obtain ⟨θ, rfl, -⟩ := exists_of_mem_neckMarks L H hm
    obtain ⟨hC, hK⟩ := neckAt_notMem_cores L H (r := 1 / 4) ⟨by norm_num, by norm_num⟩ θ
    exact hz'.elim (fun h => hC (hvC z _ h)) fun h => hK (hwC z _ h)

/-- The class of a constant disc has index zero. -/
private theorem exists_const_disc {B : BasedDiagram} [Nonempty B.Surface] (x : B.Generator) :
    ∃ h : IsWhitneyDisk (torus (range ∘ B.lower)) (torus (range ∘ B.upper)) x.1 x.1
        (ContinuousMap.const _ x.1),
      IsMaslovIndex (range ∘ B.lower) (range ∘ B.upper)
        (Quot.mk _ ⟨_, h⟩ : WhitneyClass (torus (range ∘ B.lower)) (torus (range ∘ B.upper))
          x.1 x.1) 0 := by
  have h : IsWhitneyDisk (torus (range ∘ B.lower)) (torus (range ∘ B.upper)) x.1 x.1
      (ContinuousMap.const _ x.1) :=
    ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => x.2.1, fun _ _ _ => x.2.2⟩
  refine ⟨h, ?_⟩
  rw [show (Quot.mk _ ⟨_, h⟩ :
      WhitneyClass (torus (range ∘ B.lower)) (torus (range ∘ B.upper)) x.1 x.1) =
    (WhitneyPath.classEquiv x.2 x.2).symm (Path.Homotopic.Quotient.refl _) from
      ((Equiv.symm_apply_eq _).2 rfl).symm]
  exact MaslovSplice.maslovIndex_refl B.isCurveFamily_lower B.isCurveFamily_upper B.crosses x.2

section Pieces

variable {D₁ : (i : Fin 2) → AnalyticData (cappedBased L H i)}
  {J₁ : EndomorphismPath 𝓘(ℝ, Fin H.genus → ℂ)
    (SymmetricProductSpace (gluedBased L H).Surface H.genus)}
  (hJ₁ : IsGoodRight L H D₁ J₁)
  {U : Set (SymmetricProductSpace (gluedBased L H).Surface L.genus)}
  {P : EndomorphismPath 𝓘(ℝ, Fin (gluedBased L H).d → ℂ)
    (SymmetricProductSpace (gluedBased L H).Surface (gluedBased L H).d)}
  {D : AnalyticData (gluedBased L H)} (hP : D.IsPath P)
  (hS : IsScaledSplit (S := (gluedBased L H).Surface) (leftCore L H) (rightCore L H) J₁ U P)
  {i : Fin 2} {x y : (gluedBased L H).Generator}

include hJ₁ hP hS

/-- A disc of the capped left piece with a constant right generator. -/
theorem exists_class_left_pair {a a' : (leftBased L H i).Generator}
    {b : (cappedBased L H i).Generator}
    {ψ : WhitneyClass (torus (range ∘ (leftBased L H i).lower))
      (torus (range ∘ (leftBased L H i).upper)) a.1 a'.1}
    {v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace (gluedBased L H).Surface L.genus)}
    (hv : v ∈ moduliSpace 𝓘(ℝ, Fin L.genus → ℂ)
      (complexStructurePath (SymmetricProductSpace (gluedBased L H).Surface L.genus))
      (torus (range ∘ (leftBased L H i).lower)) (torus (range ∘ (leftBased L H i).upper))
      a.1 a'.1 ψ)
    (hfree : IsWFree (range ∘ (leftBased L H i).lower) (range ∘ (leftBased L H i).upper)
      (leftBased L H i).w ψ)
    {μ : ℤ} (hμ : IsMaslovIndex (range ∘ (leftBased L H i).lower)
      (range ∘ (leftBased L H i).upper) ψ μ)
    (hx : x.1 = Stab.appendTuple (a.1, b.1)) (hy : y.1 = Stab.appendTuple (a'.1, b.1))
    {u : C(closedBall (0 : ℂ) 1,
      SymmetricProductSpace (gluedBased L H).Surface (gluedBased L H).d)}
    (hu : ∀ z, u z = Stab.appendTuple (v z, b.1)) :
    ∃ φ : WhitneyClass (torus (range ∘ (gluedBased L H).lower))
        (torus (range ∘ (gluedBased L H).upper)) x.1 y.1,
      u ∈ moduliSpace 𝓘(ℝ, Fin (gluedBased L H).d → ℂ) P
        (torus (range ∘ (gluedBased L H).lower)) (torus (range ∘ (gluedBased L H).upper))
        x.1 y.1 φ ∧
      IsMaslovIndex (range ∘ (gluedBased L H).lower) (range ∘ (gluedBased L H).upper) φ μ ∧
      ∀ m ∈ neckMarks L H, IsClassMultiplicity (range ∘ (gluedBased L H).lower)
        (range ∘ (gluedBased L H).upper) m φ 0 := by
  have hvC := points_mem_of_baseRegion (B := leftBased L H i) rfl (isCompact_cores L H).1
    (upper_subset_cores L H i).2 (fun q => mem_baseRegion_leftBased L H i)
    (fun _ _ _ _ _ => rfl) hv hfree
  have hbC := points_mem_of_generator (upper_subset_cores L H i).1 b
  obtain ⟨-, hvW, hψ, hhol⟩ := hv
  obtain ⟨hwW, hν⟩ := exists_const_disc (B := cappedBased L H i) b
  subst hψ
  obtain ⟨huW, hi, h0⟩ := exists_class_pair hvW hwW hvC (fun _ => hbC) hx hy hu hμ hν
  rw [add_zero] at hi
  obtain ⟨hCU, hKW⟩ := cores_subset_parts L H
  have hO₁ : IsOpen (X := (gluedBased L H).Surface) (leftPart L H) := isOpen_leftPart L H
  have hO₂ : IsOpen (X := (gluedBased L H).Surface) (rightPart L H) := isOpen_rightPart L H
  obtain ⟨χ, -, -, -, -, hprod⟩ := hS.exists_cutoff hO₁ hO₂
    (disjoint_leftPart_rightPart L H) hCU hKW hJ₁.1
  have hc := fun J : EndomorphismPath 𝓘(ℝ, Fin H.genus → ℂ)
      (SymmetricProductSpace (gluedBased L H).Surface H.genus) =>
    PlaneModel.isHolomorphicDisk_constDisk J b.1
  refine ⟨_, ⟨hP.1, huW, rfl, (isHolomorphicDisk_appendTuple_iff
    hO₁ hO₂ (disjoint_leftPart_rightPart L H) hprod
    (w := ContinuousMap.const _ b.1) hu (fun z r hr => hCU (hvC z r hr))
    (fun _ r hr => hKW (hbC r hr))).2 ⟨hhol, (hc J₁).1, fun z hz => ?_⟩⟩, hi, h0⟩
  exact (hc (Scaling.scaledPath (fun _ _ => χ (diskExtension v z)) J₁)).2 z hz

/-- A disc of the capped piece with a constant left generator. -/
theorem exists_class_right_pair {a : (leftBased L H i).Generator}
    {b b' : (cappedBased L H i).Generator} (ha : a.1 ∉ U)
    {ψ : WhitneyClass (torus (range ∘ (cappedBased L H i).lower))
      (torus (range ∘ (cappedBased L H i).upper)) b.1 b'.1}
    {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace (gluedBased L H).Surface H.genus)}
    (hw : w ∈ moduliSpace 𝓘(ℝ, Fin H.genus → ℂ) J₁
      (torus (range ∘ (cappedBased L H i).lower)) (torus (range ∘ (cappedBased L H i).upper))
      b.1 b'.1 ψ)
    (hfree : IsWFree (range ∘ (cappedBased L H i).lower) (range ∘ (cappedBased L H i).upper)
      (cappedBased L H i).w ψ)
    {μ : ℤ} (hμ : IsMaslovIndex (range ∘ (cappedBased L H i).lower)
      (range ∘ (cappedBased L H i).upper) ψ μ)
    (hx : x.1 = Stab.appendTuple (a.1, b.1)) (hy : y.1 = Stab.appendTuple (a.1, b'.1))
    {u : C(closedBall (0 : ℂ) 1,
      SymmetricProductSpace (gluedBased L H).Surface (gluedBased L H).d)}
    (hu : ∀ z, u z = Stab.appendTuple (a.1, w z)) :
    ∃ φ : WhitneyClass (torus (range ∘ (gluedBased L H).lower))
        (torus (range ∘ (gluedBased L H).upper)) x.1 y.1,
      u ∈ moduliSpace 𝓘(ℝ, Fin (gluedBased L H).d → ℂ) P
        (torus (range ∘ (gluedBased L H).lower)) (torus (range ∘ (gluedBased L H).upper))
        x.1 y.1 φ ∧
      IsMaslovIndex (range ∘ (gluedBased L H).lower) (range ∘ (gluedBased L H).upper) φ μ ∧
      ∀ m ∈ neckMarks L H, IsClassMultiplicity (range ∘ (gluedBased L H).lower)
        (range ∘ (gluedBased L H).upper) m φ 0 := by
  have hwC := points_mem_of_baseRegion (B := cappedBased L H i) rfl (isCompact_cores L H).2
    (upper_subset_cores L H i).1 (fun q => mem_baseRegion_cappedBased L H i) hJ₁.1 hw hfree
  have haC := points_mem_of_generator (upper_subset_cores L H i).2 a
  obtain ⟨-, hwW, hψ, hhol⟩ := hw
  obtain ⟨hvW, hν⟩ := exists_const_disc (B := leftBased L H i) a
  subst hψ
  obtain ⟨huW, hi, h0⟩ := exists_class_pair hvW hwW (fun _ => haC) hwC hx hy hu hν hμ
  rw [zero_add] at hi
  obtain ⟨hCU, hKW⟩ := cores_subset_parts L H
  have hO₁ : IsOpen (X := (gluedBased L H).Surface) (leftPart L H) := isOpen_leftPart L H
  have hO₂ : IsOpen (X := (gluedBased L H).Surface) (rightPart L H) := isOpen_rightPart L H
  obtain ⟨χ, -, -, h1, -, hprod⟩ := hS.exists_cutoff hO₁ hO₂
    (disjoint_leftPart_rightPart L H) hCU hKW hJ₁.1
  refine ⟨_, ⟨hP.1, huW, rfl, (isHolomorphicDisk_appendTuple_iff
    hO₁ hO₂ (disjoint_leftPart_rightPart L H) hprod
    (v := ContinuousMap.const _ a.1) hu (fun _ r hr => hCU (haC r hr))
    (fun z r hr => hKW (hwC z r hr))).2 ⟨PlaneModel.isHolomorphicDisk_constDisk _ _, hhol.1, fun z hz => ?_⟩⟩, hi, h0⟩
  · have hs := MultiplicityPositive.stripCoordinate_mem_Icc hz
    have hA := (hJ₁.2 i).1
    refine (hhol.2 z hz).trans (Eq.symm ?_)
    have hχ : χ (diskExtension (ContinuousMap.const (closedBall (0 : ℂ) 1)
        (a.1 : SymmetricProductSpace (gluedBased L H).Surface L.genus)) z) = 1 := by
      simp only [diskExtension]
      split_ifs <;> exact h1 _ ha
    exact (congrArg (fun t => Scaling.scaleToI (E := Fin H.genus → ℂ) t
        (Scaling.modelMap (J₁ (stripCoordinate z) (diskExtension w z)))
        (planeDeriv (diskExtension w) z 1)) hχ).trans
      (DFunLike.congr_fun (Scaling.scaleToI_one (E := Fin H.genus → ℂ)
        (ContinuousLinearMap.ext fun v => hA.1.1 _ hs (diskExtension w z) v)
        ((D₁ i).toNearlySymmetricData.isUnit_scaling hA hs (diskExtension w z)
          (t := 0) (left_mem_Icc.2 zero_le_one)).1) _)

end Pieces

end FloerTheory.BorderedUniqueness

end
