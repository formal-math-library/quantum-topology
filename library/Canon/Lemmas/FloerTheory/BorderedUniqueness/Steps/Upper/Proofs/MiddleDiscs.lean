/-
Lemmas only: discs of two pushed families at split paths with small switches.
-/
import Canon.Lemmas.FloerApplications.Based.Isotopy.HatGroups
import Canon.Lemmas.FloerApplications.Based.Stab.Proofs.AvoidingClasses
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Cap.LeftBased
import Canon.Lemmas.FloerTheory.BorderedUniqueness.HasUnitCycle
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Avoided
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Exclusion.AppendWinding
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.PairIndex
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Proofs.SwitchedPairs
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Supply.NeckRegions
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Supply.Swap
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.SwitchSet
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Upper.Proofs.PushedSplit
import Canon.Lemmas.FloerAnalysis.CLS.Representative
import Canon.Lemmas.FloerAnalysis.GLUA.EndsReduction
import Canon.Lemmas.FloerAnalysis.ISO.BandPair

/-!
# Discs of two pushed families

A disc of two pushed families at a split path, with multiplicity zero at the neck marks, has its
points in the cores: so it is a holomorphic disc of the two waves of left circles and a disc of
the right families scaled at it.  The waves form a band pair, so their discs stay near the bands.
If the switch is small, the right disc is then constant unless its index is positive.  So the
index of the pair is positive and at least that of its left part, whose multiplicities it has on
the left.

## Main results

* `FloerTheory.BorderedUniqueness.exists_switch_middleDiscs`: the two parts and their indices.
-/

open scoped Manifold ContDiff Topology
open Set hiding inclusion
open Function Metric HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis BorderedFloer
open BorderedFloer.Gluing
open Manifold3 (circleSet)
open FarFloer.Based hiding MultiDiagram
open FloerAnalysis.Isotopy (IsBandFamily bandCurve)
open FarFloer.Based.Isotopy (IsDiagramFamily withCircles)
open FloerTheory.BorderedUniqueness.Cap FloerTheory.BorderedUniqueness.Glue
open SymmetricProductSpace (points)

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {W : PointedMatchedCircle 1} {L : AnalyticBorderedDiagram W.reverse}
  {H : AnalyticBorderedDiagram W}

local instance : Nonempty (GluedSurface L H) := ⟨gluedBasepoint L H⟩

/-- The basepoint is outside the cores. -/
private theorem basepoint_notMem_cores : gluedBasepoint L H ∉ leftCore L H ∪ rightCore L H :=
  fun h => h.elim (neckAt_notMem_cores L H ⟨by norm_num, by norm_num⟩ 0).1
    (neckAt_notMem_cores L H ⟨by norm_num, by norm_num⟩ 0).2

variable {GB : Fin L.genus → ℝ × ℝ → GluedSurface L H} {Qw : Set (GluedSurface L H)}
  {a a' : Fin H.genus → Circle → GluedSurface L H} {v v' : ℝ}

/-- The circles of a pushed family lie in the cores. -/
private theorem circleSet_pushedWith_subset_cores (hGL : IsLeftBands L H GB)
    (h : IsRightNode L H Qw a) (hv : |v| < 1 / 2) :
    circleSet (pushedWith L H GB v a) ⊆ leftCore L H ∪ rightCore L H := by
  rw [circleSet_pushedWith]
  exact union_subset_union
    (iUnion_subset fun l => (range_bandCurve_subset_interior hGL hv l).trans interior_subset)
    (iUnion_subset fun j => range_subset_rightCore h j)

/-- A pair in the two parts on the torus of a pushed family is a pair of its two tori. -/
private theorem mem_tori_of_pair (hGL : IsLeftBands L H GB) (h : IsRightNode L H Qw a)
    (hv : |v| < 1 / 2) {q : SymmetricProductSpace (GluedSurface L H) L.genus}
    {p : SymmetricProductSpace (GluedSurface L H) H.genus}
    (hq : ∀ r ∈ points q, r ∈ leftPart L H) (hp : ∀ r ∈ points p, r ∈ rightPart L H)
    (hz : Stab.appendTuple (q, p) ∈ torus (range ∘ pushedWith L H GB v a)) :
    q ∈ torus (range ∘ bandCurve GB (v, 0)) ∧ p ∈ torus (range ∘ a) := by
  obtain ⟨hCU, hKW⟩ := cores_subset_parts L H
  obtain ⟨q', hq', p', hp', he, hqC, hpK⟩ := exists_eq_appendTuple_of_mem_pushed hGL h hv hz
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (Stab.injOn_appendTuple
    (disjoint_leftPart_rightPart L H) (x₁ := (q, p)) ⟨hq, hp⟩ (x₂ := (q', p'))
    ⟨fun r hr => hCU (hqC r hr), fun r hr => hKW (hpK r hr)⟩ he)
  exact ⟨hq', hp'⟩

/-- A disc of circles in the cores, for structures standard outside them, that vanishes at the
neck marks stays in the cores. -/
private theorem points_subset_cores {n : ℕ} {A B : Fin n → Circle → GluedSurface L H}
    (hA : IsCurveFamily A) (hB : IsCurveFamily B)
    (hsub : circleSet A ∪ circleSet B ⊆ leftCore L H ∪ rightCore L H)
    {J : EndomorphismPath 𝓘(ℝ, Fin n → ℂ) (SymmetricProductSpace (GluedSurface L H) n)}
    (hJ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t : SymmetricProductSpace (GluedSurface L H) n,
      (∃ r ∈ points t, r ∈ (leftCore L H ∪ rightCore L H)ᶜ) →
        ∀ w : Fin n → ℂ, J s t w = Complex.I • w)
    {x y : SymmetricProductSpace (GluedSurface L H) n} (hy : y ∈ torus (range ∘ B))
    {φ : WhitneyClass (torus (range ∘ A)) (torus (range ∘ B)) x y}
    (h0 : ∀ m ∈ neckMarks L H,
      HasClassMultiplicity SymmetricProductSpace.mk (range ∘ A) (range ∘ B) m φ 0)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace (GluedSurface L H) n)}
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin n → ℂ) J (torus (range ∘ A)) (torus (range ∘ B)) x y φ)
    (z : closedBall (0 : ℂ) 1) : ∀ r ∈ points (u z), r ∈ leftCore L H ∪ rightCore L H := by
  intro r hr
  by_contra hrV
  have hAc : ∀ k, IsClosed (range (A k)) := fun k => (isCompact_range (hA.continuous k)).isClosed
  have hBc : ∀ k, IsClosed (range (B k)) := fun k => (isCompact_range (hB.continuous k)).isClosed
  have hVo : IsOpen (leftCore L H ∪ rightCore L H)ᶜ :=
    ((isCompact_cores L H).1.union (isCompact_cores L H).2).isClosed.isOpen_compl
  have : LocallyConnectedSpace (GluedSurface L H) := ChartedSpace.locallyConnectedSpace ℂ _
  have hXo : IsOpen (⋃ k, range (A k) ∪ range (B k))ᶜ :=
    (isClosed_iUnion_of_finite fun k => (hAc k).union (hBc k)).isOpen_compl
  have hX : (⋃ k, range (A k) ∪ range (B k)) ⊆ leftCore L H ∪ rightCore L H :=
    (iUnion_union_distrib _ _).trans_subset hsub
  refine notMem_points_of_standard (V := (leftCore L H ∪ rightCore L H)ᶜ) ?_ hu hVo hJ ?_ hrV
    (fun hry => ?_) z hr
  · simp only [Function.comp_apply, iUnion_union_distrib, compl_union]
    exact (dense_compl_iUnion_range hA).inter_of_isOpen_right (dense_compl_iUnion_range hB)
      (isClosed_iUnion_of_finite hBc).isOpen_compl
  · intro q hq _ _
    have hqX : q ∈ (⋃ k, range (A k) ∪ range (B k))ᶜ := fun h => hq (hX h)
    -- a nearby point is off the glued lower circles
    obtain ⟨q', ⟨hq'C, hq'V⟩, hq'l⟩ := (dense_compl_lower L H).inter_open_nonempty _
      (hXo.connectedComponentIn.inter hVo) ⟨q, mem_connectedComponentIn hqX, hq⟩
    obtain ⟨m, hm, hmc⟩ := exists_mark_of_notMem_cores L H hX (fun h => hq'V (Or.inl h))
      (fun h => hq'V (Or.inr h)) hq'l
    have hmc' : m ∈ connectedComponentIn (⋃ k, range (A k) ∪ range (B k))ᶜ q := by
      rw [connectedComponentIn_eq hq'C]
      exact connectedComponentIn_mono _ (compl_subset_compl.2 subset_union_right) hmc
    refine CLS.hasClassMultiplicity_of_mem_connectedComponentIn (a := range ∘ A) (b := range ∘ B)
      hAc hBc (connectedComponentIn_subset _ _ hmc') ?_ (h0 m hm)
    exact connectedComponentIn_eq hmc' ▸ mem_connectedComponentIn hqX
  · obtain ⟨p, hp, rfl⟩ := hy
    obtain ⟨k, rfl⟩ := SymmetricProductSpace.mem_points_mk.1 hry
    exact hrV (hsub (Or.inr (mem_iUnion.2 ⟨k, hp k⟩)))

/-- **The parts of a disc of two pushed families at a split path** that vanishes at the neck: a
holomorphic disc of the waves and a disc of the right circles, scaled at it, both in the cores. -/
private theorem exists_parts (hGL : IsLeftBands L H GB) (h : IsRightNode L H Qw a)
    (h' : IsRightNode L H Qw a') (hv : |v| < 1 / 2) (hv' : |v'| < 1 / 2)
    (hA : IsCurveFamily (pushedWith L H GB v a)) (hB : IsCurveFamily (pushedWith L H GB v' a'))
    {χ : SymmetricProductSpace (GluedSurface L H) L.genus → ℝ}
    (hχC : ∀ x, (∃ p ∈ points x, p ∉ leftCore L H) → χ x = 0)
    {J : EndomorphismPath 𝓘(ℝ, Fin H.genus → ℂ)
      (SymmetricProductSpace (GluedSurface L H) H.genus)}
    (hJK : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x, (∃ p ∈ points x, p ∉ rightCore L H) →
      ∀ w : Fin H.genus → ℂ, J s x w = Complex.I • w)
    {x y : SymmetricProductSpace (GluedSurface L H) (L.genus + H.genus)}
    (hx : x ∈ torus (range ∘ pushedWith L H GB v a) ∩ torus (range ∘ pushedWith L H GB v' a'))
    (hy : y ∈ torus (range ∘ pushedWith L H GB v a) ∩ torus (range ∘ pushedWith L H GB v' a'))
    {φ : WhitneyClass (torus (range ∘ pushedWith L H GB v a))
      (torus (range ∘ pushedWith L H GB v' a')) x y}
    (h0 : ∀ m ∈ neckMarks L H, HasClassMultiplicity SymmetricProductSpace.mk
      (range ∘ pushedWith L H GB v a) (range ∘ pushedWith L H GB v' a') m φ 0)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace (GluedSurface L H) (L.genus + H.genus))}
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin (L.genus + H.genus) → ℂ)
      (blockPath (isOpen_leftPart L H) (isOpen_rightPart L H) (disjoint_leftPart_rightPart L H) χ J)
      (torus (range ∘ pushedWith L H GB v a)) (torus (range ∘ pushedWith L H GB v' a')) x y φ) :
    ∃ (gL g'L : SymmetricProductSpace (GluedSurface L H) L.genus)
      (gR g'R : SymmetricProductSpace (GluedSurface L H) H.genus)
      (uL : C(closedBall (0 : ℂ) 1, SymmetricProductSpace (GluedSurface L H) L.genus))
      (uR : C(closedBall (0 : ℂ) 1, SymmetricProductSpace (GluedSurface L H) H.genus)),
      (gL ∈ torus (range ∘ bandCurve GB (v, 0)) ∩ torus (range ∘ bandCurve GB (v', 0)) ∧
        g'L ∈ torus (range ∘ bandCurve GB (v, 0)) ∩ torus (range ∘ bandCurve GB (v', 0)) ∧
        gR ∈ torus (range ∘ a) ∩ torus (range ∘ a') ∧
        g'R ∈ torus (range ∘ a) ∩ torus (range ∘ a')) ∧
      (x = Stab.appendTuple (gL, gR) ∧ y = Stab.appendTuple (g'L, g'R) ∧
        ∀ z, u z = Stab.appendTuple (uL z, uR z)) ∧
      IsWhitneyDisk (torus (range ∘ bandCurve GB (v, 0))) (torus (range ∘ bandCurve GB (v', 0)))
        gL g'L uL ∧
      IsWhitneyDisk (torus (range ∘ a)) (torus (range ∘ a')) gR g'R uR ∧
      (∀ z, (∀ r ∈ points (uL z), r ∈ leftCore L H) ∧ ∀ r ∈ points (uR z), r ∈ rightCore L H) ∧
      IsHolomorphicDisk 𝓘(ℝ, Fin L.genus → ℂ)
        (complexStructurePath (SymmetricProductSpace (GluedSurface L H) L.genus)) uL ∧
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin H.genus → ℂ) ∞ (diskExtension uR) (ball 0 1) ∧
      ∀ z ∈ ball (0 : ℂ) 1, planeDeriv (diskExtension uR) z Complex.I =
        Scaling.scaledPath (fun _ _ => χ (diskExtension uL z)) J (stripCoordinate z)
          (diskExtension uR z) (planeDeriv (diskExtension uR) z 1) := by
  obtain ⟨hCU, hKW⟩ := cores_subset_parts L H
  have hd := disjoint_leftPart_rightPart L H
  have hin := points_subset_cores (n := L.genus + H.genus) hA hB (union_subset
      (circleSet_pushedWith_subset_cores hGL h hv) (circleSet_pushedWith_subset_cores hGL h' hv'))
    (fun s hs t ⟨r, hr, hrV⟩ w => blockPath_apply_of_notMem (isOpen_leftPart L H)
      (isOpen_rightPart L H) hd hJK hχC hs (fun ⟨q, hq, he⟩ => by
        rw [← he, Stab.points_appendTuple] at hr
        exact hrV ((Multiset.mem_add.1 hr).imp (hq.1 r) (hq.2 r))) w) hy.2 h0 hu
  obtain ⟨-, hW, -, hhol⟩ := hu
  obtain ⟨gL, hgLα, gR, hgRa, rfl, hgLC, hgRK⟩ := exists_eq_appendTuple_of_mem_pushed hGL h hv hx.1
  obtain ⟨g'L, hg'Lα, g'R, hg'Ra, rfl, hg'LC, hg'RK⟩ :=
    exists_eq_appendTuple_of_mem_pushed hGL h hv hy.1
  have hgLR := mem_tori_of_pair hGL h' hv' (fun r hr => hCU (hgLC r hr))
    (fun r hr => hKW (hgRK r hr)) hx.2
  have hg'LR := mem_tori_of_pair hGL h' hv' (fun r hr => hCU (hg'LC r hr))
    (fun r hr => hKW (hg'RK r hr)) hy.2
  have : PreconnectedSpace (closedBall (0 : ℂ) 1) :=
    Subtype.preconnectedSpace (convex_closedBall (0 : ℂ) 1).isPreconnected
  set zb : closedBall (0 : ℂ) 1 := ⟨-Complex.I, by simp⟩
  obtain ⟨uL, uR, huv⟩ := exists_pairSplit
    (e := OpenPartialHomeomorph.ofSet (leftPart L H) (isOpen_leftPart L H)) (q := (gL, gR))
    (isOpen_rightPart L H) hd u
    (fun z r hr => (hin z r hr).imp (fun h => hCU h) fun h => hKW h) (z₀ := zb)
    ⟨fun r hr => hCU (hgLC r hr), fun r hr => hKW (hgRK r hr)⟩
    ((hW.1 zb rfl).trans (gluePair_parts L H _).symm)
  have huL : ∀ z, ∀ r ∈ points (uL z), r ∈ leftPart L H := fun z => (huv z).1.1
  have huR : ∀ z, ∀ r ∈ points (uR z), r ∈ rightPart L H := fun z => (huv z).1.2
  have heq : ∀ z, u z = Stab.appendTuple (uL z, uR z) := fun z =>
    (huv z).2.symm.trans (gluePair_parts L H _)
  have hend : ∀ {z : closedBall (0 : ℂ) 1} {p : SymmetricProductSpace (GluedSurface L H) H.genus}
      {q : SymmetricProductSpace (GluedSurface L H) L.genus},
      (∀ r ∈ points q, r ∈ leftCore L H) → (∀ r ∈ points p, r ∈ rightCore L H) →
      u z = Stab.appendTuple (q, p) → uL z = q ∧ uR z = p := fun {z p q} hq hp h =>
    Prod.ext_iff.1 (Stab.injOn_appendTuple hd (x₁ := (uL z, uR z)) ⟨huL z, huR z⟩
      (x₂ := (q, p)) ⟨fun r hr => hCU (hq r hr), fun r hr => hKW (hp r hr)⟩
      ((heq z).symm.trans h))
  have hlo : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → 0 ≤ (z : ℂ).re →
      uL z ∈ torus (range ∘ bandCurve GB (v, 0)) ∧ uR z ∈ torus (range ∘ a) := fun z h₁ h₂ =>
    mem_tori_of_pair hGL h hv (huL z) (huR z) (heq z ▸ hW.2.2.1 z h₁ h₂)
  have hup : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → (z : ℂ).re ≤ 0 →
      uL z ∈ torus (range ∘ bandCurve GB (v', 0)) ∧ uR z ∈ torus (range ∘ a') := fun z h₁ h₂ =>
    mem_tori_of_pair hGL h' hv' (huL z) (huR z) (heq z ▸ hW.2.2.2 z h₁ h₂)
  obtain ⟨hholL, hsmR, heqR⟩ := isHolomorphicDisk_parts_of_blockPath (isOpen_leftPart L H)
    (isOpen_rightPart L H) hd hhol heq huL huR
  refine ⟨gL, g'L, gR, g'R, uL, uR,
    ⟨⟨hgLα, hgLR.1⟩, ⟨hg'Lα, hg'LR.1⟩, ⟨hgRa, hgLR.2⟩, hg'Ra, hg'LR.2⟩, ⟨rfl, rfl, heq⟩,
    ⟨fun z hz => (hend hgLC hgRK (hW.1 z hz)).1, fun z hz => (hend hg'LC hg'RK (hW.2.1 z hz)).1,
      fun z h₁ h₂ => (hlo z h₁ h₂).1, fun z h₁ h₂ => (hup z h₁ h₂).1⟩,
    ⟨fun z hz => (hend hgLC hgRK (hW.1 z hz)).2, fun z hz => (hend hg'LC hg'RK (hW.2.1 z hz)).2,
      fun z h₁ h₂ => (hlo z h₁ h₂).2, fun z h₁ h₂ => (hup z h₁ h₂).2⟩,
    fun z => ⟨fun r hr => ?_, fun r hr => ?_⟩, hholL, hsmR, heqR⟩
  · refine (hin z r ?_).resolve_right fun h => disjoint_left.1 hd (huL z r hr) (hKW h)
    rw [heq z, Stab.points_appendTuple]
    exact Multiset.mem_add.2 (Or.inl hr)
  · refine (hin z r ?_).resolve_left fun h => disjoint_left.1 hd (hCU h) (huR z r hr)
    rw [heq z, Stab.points_appendTuple]
    exact Multiset.mem_add.2 (Or.inr hr)

/-- A disc that avoids the basepoint is free there. -/
private theorem isWFree_of_avoids {d : ℕ} {a b : Fin d → Circle → GluedSurface L H}
    (ha : ∀ k, gluedBasepoint L H ∉ range (a k)) (hb : ∀ k, gluedBasepoint L H ∉ range (b k))
    {x y : SymmetricProductSpace (GluedSurface L H) d}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace (GluedSurface L H) d)}
    (hu : IsWhitneyDisk (torus (range ∘ a)) (torus (range ∘ b)) x y u)
    (h : ∀ z, gluedBasepoint L H ∉ points (u z)) :
    IsWFree (range ∘ a) (range ∘ b) (fun _ : Fin 1 => gluedBasepoint L H)
      (Quot.mk _ ⟨u, hu⟩ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x y) := by
  have h0 : IsClassMultiplicity (range ∘ a) (range ∘ b) (gluedBasepoint L H)
      (Quot.mk _ ⟨u, hu⟩ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x y) 0 :=
    ⟨u, hu, rfl, OneCircle.hasMultiplicity_zero_of_avoids h⟩
  exact fun _ n => ⟨fun hn => DiagramClasses.hasClassMultiplicity_unique ha hb hn h0,
    fun e => e ▸ h0⟩

/-- The winding of a union about a point that the first part avoids, for any number of places. -/
private theorem hasWindingAt_of_points {a b n : ℕ} (hn : a + b = n)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace (GluedSurface L H) n)}
    {v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace (GluedSurface L H) a)}
    {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace (GluedSurface L H) b)}
    (hu : ∀ z, points (u z) = points (v z) + points (w z)) {p : GluedSurface L H}
    (hv : ∀ z, p ∉ points (v z))
    (hw : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → p ∉ points (w z)) {k : ℤ}
    (hk : HasWindingAt p w k) : HasWindingAt p u k := by
  subst hn
  exact hasWindingAt_appendTuple (fun z => SymmetricProductSpace.ext
    ((hu z).trans (Stab.points_appendTuple (v z, w z)).symm)) hv hw hk

/-- [MIDDLE-DISCS] **Discs of two pushed families at split paths with small switches.**  Those
that vanish at the neck split; the index is positive and at least that of the left part, and the
multiplicities on the left are those of the left part. -/
theorem exists_switch_middleDiscs {GB : Fin L.genus → ℝ × ℝ → GluedSurface L H}
    (hGL : IsLeftBands L H GB) {Qw : Set (GluedSurface L H)}
    {a a' : Fin H.genus → Circle → GluedSurface L H} (h : IsRightNode L H Qw a)
    (h' : IsRightNode L H Qw a') {v v' : ℝ} (hv : |v| < 1 / 2) (hv' : |v'| < 1 / 2)
    (hd : IsDiagramFamily (gluedBased L H) (pushedWith L H GB v a))
    (hd' : IsDiagramFamily (gluedBased L H) (pushedWith L H GB v' a'))
    (hxx : CurveFamily.Crosses (pushedWith L H GB v a) (pushedWith L H GB v' a'))
    (hca : IsDiagramFamily (cappedBased L H 0) a) (hca' : IsDiagramFamily (cappedBased L H 0) a')
    (hcxx : CurveFamily.Crosses (S := (gluedBased L H).Surface) a a')
    (hadm : (withCircles hca hca' hcxx).IsAdmissible)
    (hn : H.genus + L.genus = (gluedBased L H).d)
    (hleft : ∀ (g g' : SymmetricProductSpace (gluedBased L H).Surface L.genus)
      (φ : WhitneyClass (torus (range ∘ bandCurve GB (v, 0))) (torus (range ∘ bandCurve GB (v', 0)))
        g g'),
      g ∈ torus (range ∘ bandCurve GB (v, 0)) ∩ torus (range ∘ bandCurve GB (v', 0)) →
      g' ∈ torus (range ∘ bandCurve GB (v, 0)) ∩ torus (range ∘ bandCurve GB (v', 0)) →
      IsWFree (range ∘ bandCurve GB (v, 0)) (range ∘ bandCurve GB (v', 0))
        (fun _ : Fin 1 => gluedBasepoint L H) φ →
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin L.genus → ℂ)
        (complexStructurePath (SymmetricProductSpace (gluedBased L H).Surface L.genus))
        (torus (range ∘ bandCurve GB (v, 0))) (torus (range ∘ bandCurve GB (v', 0))) g g' φ,
        (∃ z z', u z ≠ u z') →
        ∃ ν, 1 ≤ ν ∧ IsMaslovIndex (range ∘ bandCurve GB (v, 0)) (range ∘ bandCurve GB (v', 0)) φ ν)
    {M : Set (GluedSurface L H)} (hM : M.Finite)
    (hMoff : Disjoint M (circleSet (pushedWith L H GB v a) ∪ circleSet (pushedWith L H GB v' a')))
    (A : AnalyticData (withCircles hca hca' hcxx)) (_hAM : A.marked = M)
    {Jm : EndomorphismPath 𝓘(ℝ, Fin H.genus → ℂ)
      (SymmetricProductSpace (gluedBased L H).Surface H.genus)} (hJm : A.IsPath Jm)
    (hJmK : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x, (∃ p ∈ points x, p ∉ rightCore L H) →
      ∀ w : Fin H.genus → ℂ, Jm s x w = Complex.I • w)
    (hright : ∀ (g g' : (withCircles hca hca' hcxx).Generator)
      (φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ a')) g.1 g'.1),
      IsWFree (range ∘ a) (range ∘ a') (cappedBased L H 0).w φ →
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin H.genus → ℂ) Jm (torus (range ∘ a)) (torus (range ∘ a'))
        g.1 g'.1 φ, (∃ z z', u z ≠ u z') →
      ∃ ν, 1 ≤ ν ∧ IsMaslovIndex (range ∘ a) (range ∘ a') φ ν) :
    ∃ Vs, IsOpen Vs ∧ switchSet L H M ⊆ Vs ∧
    ∀ χ : SymmetricProductSpace (gluedBased L H).Surface L.genus → ℝ,
      ContMDiff 𝓘(ℝ, Fin L.genus → ℂ) 𝓘(ℝ, ℝ) ∞ χ → (∀ x, χ x ∈ Icc (0 : ℝ) 1) →
      (∀ x, (∃ p ∈ points x, p ∉ leftCore L H) → χ x = 0) → (∀ x ∉ Vs, χ x = 1) →
    let P : EndomorphismPath 𝓘(ℝ, Fin (gluedBased L H).d → ℂ)
        (SymmetricProductSpace (gluedBased L H).Surface (gluedBased L H).d) :=
      blockPath (S := GluedSurface L H) (isOpen_leftPart L H) (isOpen_rightPart L H)
        (disjoint_leftPart_rightPart L H) χ Jm
    ∀ (g g' : (withCircles hd hd' hxx).Generator)
      (φ : WhitneyClass (torus (range ∘ pushedWith L H GB v a))
        (torus (range ∘ pushedWith L H GB v' a')) g.1 g'.1),
      (∀ q ∈ neckMarks L H, HasClassMultiplicity SymmetricProductSpace.mk
        (range ∘ pushedWith L H GB v a) (range ∘ pushedWith L H GB v' a') q φ 0) →
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin (gluedBased L H).d → ℂ) P
        (torus (range ∘ pushedWith L H GB v a)) (torus (range ∘ pushedWith L H GB v' a'))
        g.1 g'.1 φ, (∃ z z', u z ≠ u z') →
      ∃ (gR g'R : SymmetricProductSpace (gluedBased L H).Surface H.genus)
        (gL g'L : SymmetricProductSpace (gluedBased L H).Surface L.genus)
        (φL : WhitneyClass (torus (range ∘ bandCurve GB (v, 0)))
          (torus (range ∘ bandCurve GB (v', 0))) gL g'L) (ν μ : ℤ),
        gR ∈ torus (range ∘ a) ∩ torus (range ∘ a') ∧
        g'R ∈ torus (range ∘ a) ∩ torus (range ∘ a') ∧
        gL ∈ torus (range ∘ bandCurve GB (v, 0)) ∩ torus (range ∘ bandCurve GB (v', 0)) ∧
        g'L ∈ torus (range ∘ bandCurve GB (v, 0)) ∩ torus (range ∘ bandCurve GB (v', 0)) ∧
        g.1 = castTuple hn (gluePair (inclusion L H) (gR, gL)) ∧
        g'.1 = castTuple hn (gluePair (inclusion L H) (g'R, g'L)) ∧
        (∃ uL, uL ∈ moduliSpace 𝓘(ℝ, Fin L.genus → ℂ)
          (complexStructurePath (SymmetricProductSpace (gluedBased L H).Surface L.genus))
          (torus (range ∘ bandCurve GB (v, 0))) (torus (range ∘ bandCurve GB (v', 0)))
          gL g'L φL) ∧
        IsMaslovIndex (range ∘ pushedWith L H GB v a) (range ∘ pushedWith L H GB v' a') φ μ ∧
        IsMaslovIndex (range ∘ bandCurve GB (v, 0)) (range ∘ bandCurve GB (v', 0)) φL ν ∧
        ν ≤ μ ∧ 1 ≤ μ ∧
        ∀ q ∈ leftPart L H ∪ {gluedBasepoint L H},
          q ∉ circleSet (pushedWith L H GB v a) ∪ circleSet (pushedWith L H GB v' a') → ∀ k,
          HasClassMultiplicity SymmetricProductSpace.mk (range ∘ pushedWith L H GB v a)
            (range ∘ pushedWith L H GB v' a') q φ k →
          HasClassMultiplicity SymmetricProductSpace.mk (range ∘ bandCurve GB (v, 0))
            (range ∘ bandCurve GB (v', 0)) q φL k := by
  classical
  have hK : range (leftBased L H 0).w ⊆ (interior (leftCore L H))ᶜ := by
    rintro _ ⟨m, rfl⟩ hm
    exact basepoint_notMem_cores (Or.inl (interior_subset hm))
  have hσ : ∀ {c : Fin H.genus → Circle → GluedSurface L H} {t : ℝ} (l : Fin L.genus),
      pushedWith L H GB t c ((upperIndex L H).symm (Sum.inl l)) = bandCurve GB (t, 0) l :=
    fun {c t} l => congrArg (Sum.elim (bandCurve GB (t, 0)) c)
      (Equiv.apply_symm_apply (upperIndex L H) (Sum.inl l))
  have hne : v ≠ v' := by
    rintro rfl
    refine hxx ((upperIndex L H).symm (Sum.inl ⟨0, (leftBased L H 0).d_pos⟩))
      ((upperIndex L H).symm (Sum.inl ⟨0, (leftBased L H 0).d_pos⟩)) 1 1 (by rw [hσ, hσ]) ?_
    rw [hσ, hσ]
    simp [Complex.mul_im]
    ring
  -- the band pair of the two waves
  have h1 : ∀ {t : ℝ}, |t| < 1 / 2 → |(t, (0 : ℝ)).1| + |(t, (0 : ℝ)).2| < 1 := fun ht => by
    simp only [abs_zero, add_zero]; linarith
  have hbxx : Crosses (S := (gluedBased L H).Surface) (bandCurve GB (v, 0))
      (bandCurve GB (v', 0)) := fun k l s t hst => by
    have := hxx ((upperIndex L H).symm (Sum.inl k)) ((upperIndex L H).symm (Sum.inl l)) s t
    rw [hσ, hσ] at this
    exact this hst
  obtain ⟨Gl, hGl, hlp, hl0, hl1, -, -⟩ :=
    hGL.bands.exists_waveBands (h1 hv) (h1 hv') fun e => hne (congrArg Prod.fst e)
  set Dl := withCircles (isDiagramFamily_leftPushed hd 0) (isDiagramFamily_leftPushed hd' 0) hbxx
  have hpair : FarFloer.Based.Isotopy.IsBandPair Dl Gl :=
    ⟨⟨hGl.isBand, hGl.eq_of_apply_eq, fun l p hp hm => hGl.notMem l p hp (hK hm)⟩, hlp,
      fun l => (hl0 l).symm, fun l => (hl1 l).symm⟩
  obtain ⟨AD⟩ := FarFloer.Based.nonempty_analyticData Dl
  have : LocallyConnectedSpace (GluedSurface L H) := ChartedSpace.locallyConnectedSpace ℂ _
  -- off the interior of the left core one is in the region of the basepoint
  set V := connectedComponentIn (offCurves (range ∘ Dl.lower) (range ∘ Dl.upper))
    (gluedBasepoint L H)
  have hVo : IsOpen V := (isOpen_offCurves (fun k => (Dl.isClosed_circles k).1)
    fun k => (Dl.isClosed_circles k).2).connectedComponentIn
  have hVmem : ∀ p ∉ interior (leftCore L H), p ∈ V := fun p hp => by
    obtain ⟨hoff, m, hm⟩ := hpair.exists_w_mem_component (x := p) fun l q hq he =>
      hGl.notMem l q (hq.trans (by norm_num)) ((show Gl l q = p from he).symm ▸ hp)
    show p ∈ connectedComponentIn _ (Dl.w m)
    exact connectedComponentIn_eq hm ▸ mem_connectedComponentIn hoff
  -- the switch set
  have hQ : IsClosed (switchSet L H M) := isClosed_switchSet hM
  have hC₀ : IsClosed {x : SymmetricProductSpace (GluedSurface L H) L.genus |
      ∀ p ∈ points x, p ∉ V} := by
    rw [← isOpen_compl_iff]
    convert Bubble.isOpen_setOf_exists_mem (d := L.genus) hVo using 1
    ext x
    simp only [mem_compl_iff, mem_ofPred_eq, not_forall, not_not, exists_prop]
    rfl
  have hcircle : ∀ {c : Fin H.genus → Circle → GluedSurface L H} {t : ℝ} (l : Fin L.genus),
      range (bandCurve GB (t, 0) l) ⊆ circleSet (pushedWith L H GB t c) := fun {c t} l =>
    (hσ (c := c) (t := t) l) ▸ subset_iUnion (fun k => range (pushedWith L H GB t c k)) _
  have hMl : M ⊆ offCurves (range ∘ Dl.lower) (range ∘ Dl.upper) := by
    rintro q hq (hc | hc) <;> obtain ⟨l, hl⟩ := mem_iUnion.1 hc
    exacts [disjoint_left.1 hMoff hq (Or.inl (hcircle l hl)),
      disjoint_left.1 hMoff hq (Or.inr (hcircle l hl))]
  have hQT : ∀ x : Dl.Generator, x.1 ∉ switchSet L H M := by
    intro x hx
    obtain ⟨p, hp, hpx⟩ := x.2.1
    have hpl : ∀ l, p l ∈ range (bandCurve GB (v, 0) l) := hp
    have hinj : Injective p := fun k l hkl => by_contra fun hne =>
      disjoint_left.1 (Dl.lower_disjoint hne) (hpl k) (hkl ▸ hpl l)
    rcases hx with ⟨q, hq, hcase⟩ | hdup
    · obtain ⟨l, rfl⟩ := SymmetricProductSpace.mem_points_mk.1 (hpx.symm ▸ hq)
      rcases hcase with hqM | hqC
      exacts [disjoint_left.1 hMoff hqM (Or.inl (hcircle l (hpl l))),
        hqC (range_bandCurve_subset_interior hGL hv l (hpl l))]
    · refine hdup ((congrArg points hpx) ▸ ?_)
      exact (SymmetricProductSpace.points_mk p).symm ▸ Multiset.coe_nodup.2
        (List.nodup_ofFn.2 hinj)
  obtain ⟨Vs, hVs, hQVs, hswitch⟩ := exists_isOpen_forall_eq_of_switched AD
    (isAdmissible_of_isBandPair hpair) hC₀ hQ hQT hM hMl
    (fun q ⟨hqC, hqQ⟩ => hqQ.symm.imp id fun ⟨p, hp, hcase⟩ =>
      hcase.elim (fun h => ⟨p, h, hp⟩) fun h => absurd (hVmem p h) (hqC p hp))
    A hadm hJm hright
  refine ⟨Vs, hVs, hQVs, ?_⟩
  intro χ hχ hχI hχC hχ1 P g g' φ h0 u hu hu0
  have hcast : ∀ (p : SymmetricProductSpace (GluedSurface L H) H.genus)
      (q : SymmetricProductSpace (GluedSurface L H) L.genus),
      castTuple hn (gluePair (inclusion L H) (p, q)) = Stab.appendTuple (q, p) := fun p q => by
    refine SymmetricProductSpace.ext ?_
    rw [points_castTuple, points_gluePair, inclusion, OpenPartialHomeomorph.ofSet_apply,
      Multiset.map_id, add_comm]
    exact (Stab.points_appendTuple (q, p)).symm
  have hfA := (withCircles hd hd' hxx).isCurveFamily_lower
  have hfB := (withCircles hd hd' hxx).isCurveFamily_upper
  obtain ⟨gL, g'L, gR, g'R, uL, uR, ⟨hgL, hg'L, hgR, hg'R⟩, ⟨hxe, hye, heq⟩, hWL, hWR, hcore,
    hholL, hsmR, heqR⟩ := exists_parts hGL h h' hv hv' hfA hfB hχC hJmK g.2 g'.2 h0 hu
  obtain ⟨g, hgT⟩ := g
  obtain ⟨g', hg'T⟩ := g'
  subst hxe hye
  obtain ⟨-, hW, rfl, -⟩ := hu
  have hbase : ∀ z, gluedBasepoint L H ∉ points (uL z) ∧ gluedBasepoint L H ∉ points (uR z) :=
    fun z => ⟨fun hm => basepoint_notMem_cores (Or.inl ((hcore z).1 _ hm)),
      fun hm => basepoint_notMem_cores (Or.inr ((hcore z).2 _ hm))⟩
  have hfreeL := isWFree_of_avoids
    (fun k hm => basepoint_notMem_cores
      (Or.inl (interior_subset (range_bandCurve_subset_interior hGL hv k hm))))
    (fun k hm => basepoint_notMem_cores
      (Or.inl (interior_subset (range_bandCurve_subset_interior hGL hv' k hm))))
    hWL fun z => (hbase z).1
  have hfreeR := isWFree_of_avoids
    (fun k hm => basepoint_notMem_cores (Or.inr (range_subset_rightCore h k hm)))
    (fun k hm => basepoint_notMem_cores (Or.inr (range_subset_rightCore h' k hm)))
    hWR fun z => (hbase z).2
  have huL : uL ∈ moduliSpace 𝓘(ℝ, Fin L.genus → ℂ)
      (complexStructurePath (SymmetricProductSpace (GluedSurface L H) L.genus))
      (torus (range ∘ bandCurve GB (v, 0))) (torus (range ∘ bandCurve GB (v', 0))) gL g'L
      (Quot.mk _ ⟨uL, hWL⟩) :=
    ⟨ComplexStructurePath.isAlmostComplexPath_smul_I, hWL, rfl, hholL⟩
  -- the left disc misses the region of the basepoint
  have hVavoid : ∀ z, ∀ p ∈ points (uL z), p ∉ V := fun z p hp hpV => by
    refine notMem_points_of_standard (V := V) ?_ huL hVo (fun _ _ _ _ _ => rfl) ?_ hpV ?_ z hp
    · simp only [Function.comp_apply, iUnion_union_distrib, compl_union]
      exact (dense_compl_iUnion_range Dl.isCurveFamily_lower).inter_of_isOpen_right
        (dense_compl_iUnion_range Dl.isCurveFamily_upper)
        (isClosed_iUnion_of_finite fun k => (Dl.isClosed_circles k).2).isOpen_compl
    · intro q hqV _ _
      refine CLS.hasClassMultiplicity_of_mem_connectedComponentIn
        (fun k => (Dl.isClosed_circles k).1) (fun k => (Dl.isClosed_circles k).2)
        ?_ ?_ ((hfreeL 0 0).2 rfl)
      · simpa only [offCurves, curveUnion, iUnion_union_distrib] using Dl.w_notMem 0
      · simpa only [offCurves, curveUnion, iUnion_union_distrib, V, Function.comp_apply]
          using hqV
    · intro hpy
      obtain ⟨r, hr, he⟩ := hg'L.2
      obtain ⟨k, rfl⟩ := SymmetricProductSpace.mem_points_mk.1 (he.symm ▸ hpy)
      exact connectedComponentIn_subset _ _ hpV (Or.inr (mem_iUnion.2 ⟨k, hr k⟩))
  -- the indices
  obtain ⟨νL, hνL, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex Dl.isCurveFamily_lower
    Dl.isCurveFamily_upper hbxx (Quot.mk _ ⟨uL, hWL⟩ :
      WhitneyClass (torus (range ∘ bandCurve GB (v, 0))) (torus (range ∘ bandCurve GB (v', 0)))
        gL g'L)
  set B := withCircles hca hca' hcxx
  obtain ⟨νR, hνR, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex B.isCurveFamily_lower
    B.isCurveFamily_upper hcxx (Quot.mk _ ⟨uR, hWR⟩ :
      WhitneyClass (torus (range ∘ a)) (torus (range ∘ a')) gR g'R)
  set π := (finSumFinEquiv (m := L.genus) (n := H.genus)).symm.trans (upperIndex L H).symm
  have hμ := isMaslovIndex_appendTuple (isOpen_leftPart L H) (isOpen_rightPart L H)
    (disjoint_leftPart_rightPart L H) Dl.isCurveFamily_lower Dl.isCurveFamily_upper hbxx
    B.isCurveFamily_lower B.isCurveFamily_upper hcxx π π
    (fun k => congrArg range (pushedWith_append k)) (fun k => congrArg range (pushedWith_append k))
    heq (fun z r hr => (cores_subset_parts L H).1 ((hcore z).1 r hr))
    (fun z r hr => (cores_subset_parts L H).2 ((hcore z).2 r hr)) hWL hWR hW hνL hνR
  have hconst : ∀ {d : ℕ} {c c' : Fin d → Circle → GluedSurface L H}, IsCurveFamily c →
      IsCurveFamily c' → Crosses c c' → ∀ {p p' : SymmetricProductSpace (GluedSurface L H) d},
      p ∈ torus (range ∘ c) ∩ torus (range ∘ c') →
      ∀ {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace (GluedSurface L H) d)}
        (hw : IsWhitneyDisk (torus (range ∘ c)) (torus (range ∘ c')) p p' w) {m : ℤ},
        IsMaslovIndex (range ∘ c) (range ∘ c')
          (Quot.mk _ ⟨w, hw⟩ : WhitneyClass (torus (range ∘ c)) (torus (range ∘ c')) p p') m →
        (∀ z z', w z = w z') → m = 0 := fun hc hc' hcc _ _ hp _ hw _ hm hwc => by
    by_contra h0
    obtain ⟨z, z', hne⟩ := GLUA.exists_ne_of_isMaslovIndex hc hc' hcc hp hm h0 hw rfl
    exact hne (hwc z z')
  have hL : (∀ z z', uL z = uL z') ∧ νL = 0 ∨ 1 ≤ νL := by
    by_cases hc : ∀ z z', uL z = uL z'
    · exact Or.inl ⟨hc, hconst Dl.isCurveFamily_lower Dl.isCurveFamily_upper hbxx hgL hWL hνL hc⟩
    · push Not at hc
      obtain ⟨ν, hν, hind⟩ := hleft gL g'L _ hgL hg'L hfreeL uL huL hc
      exact Or.inr ((DiagramClasses.existsUnique_hasClassMaslovIndex Dl.isCurveFamily_lower
        Dl.isCurveFamily_upper hbxx _).unique hνL hind ▸ hν)
  have hR : (∀ z z', uR z = uR z') ∧ νR = 0 ∨ 1 ≤ νR := by
    rcases le_or_gt 1 νR with h1R | h1R
    · exact Or.inr h1R
    have hall := hswitch χ hχ hχI hχ1 ⟨gL, hgL⟩ ⟨g'L, hg'L⟩ _ uL hfreeL huL hVavoid
      ⟨gR, hgR⟩ ⟨g'R, hg'R⟩ _ uR ⟨hWR, rfl⟩ hfreeR ⟨fun z _ => hχI _, hsmR, heqR⟩ fun m hm => by
        have := (DiagramClasses.existsUnique_hasClassMaslovIndex B.isCurveFamily_lower
          B.isCurveFamily_upper hcxx _).unique hνR hm
        omega
    exact Or.inl ⟨fun z z' => (hall z).trans (hall z').symm, hconst B.isCurveFamily_lower
      B.isCurveFamily_upper hcxx hgR hWR hνR fun z z' => (hall z).trans (hall z').symm⟩
  have hν1 : 1 ≤ νL + νR ∧ 0 ≤ νR := by
    rcases hL with ⟨hLc, hL0⟩ | hL1 <;> rcases hR with ⟨hRc, hR0⟩ | hR1
    · obtain ⟨z, z', hz⟩ := hu0
      exact absurd ((heq z).trans ((congrArg₂ (fun p q => Stab.appendTuple (p, q)) (hLc z z')
        (hRc z z')).trans (heq z').symm)) hz
    all_goals exact ⟨by omega, by omega⟩
  refine ⟨gR, g'R, gL, g'L, Quot.mk _ ⟨uL, hWL⟩, νL, νL + νR, hgR, hg'R, hgL, hg'L,
    (hcast gR gL).symm, (hcast g'R g'L).symm, ⟨uL, huL⟩, hμ, hνL,
    by linarith [hν1.2], hν1.1, fun q hq hqc k hk => ?_⟩
  -- the multiplicities on the left
  have hqA : ∀ k, q ∉ range (pushedWith L H GB v a k) ∧ q ∉ range (pushedWith L H GB v' a' k) :=
    fun k => ⟨fun hm => hqc (Or.inl (mem_iUnion.2 ⟨k, hm⟩)),
      fun hm => hqc (Or.inr (mem_iUnion.2 ⟨k, hm⟩))⟩
  have hqa : ∀ l, q ∉ range (bandCurve GB (v, 0) l) := fun l hl =>
    hqc (Or.inl (hcircle l hl))
  have hqb : ∀ l, q ∉ range (bandCurve GB (v', 0) l) := fun l hl =>
    hqc (Or.inr (hcircle l hl))
  have hqR : ∀ z, q ∉ points (uR z) := fun z hm => hq.elim
    (fun hl => disjoint_left.1 (disjoint_leftPart_rightPart L H) hl
      ((cores_subset_parts L H).2 ((hcore z).2 q hm)))
    fun hw => (hbase z).2 (hw ▸ hm)
  obtain ⟨k', hk'⟩ := CLS.exists_hasClassMultiplicity hqa hqb (Quot.mk _ ⟨uL, hWL⟩ :
    WhitneyClass (torus (range ∘ bandCurve GB (v, 0))) (torus (range ∘ bandCurve GB (v', 0)))
      gL g'L)
  have hwind := hasWindingAt_of_points (Nat.add_comm H.genus L.genus) (u := u) (v := uR) (w := uL)
    (fun z => by rw [heq z, Stab.points_appendTuple, add_comm]) hqR (fun z hz hm => ?_)
    ((CLS.hasClassMultiplicity_iff_hasWindingAt hqa hqb hWL).1 hk')
  · have e : k = k' := ((CLS.hasClassMultiplicity_iff_hasWindingAt (S := (gluedBased L H).Surface)
      (fun j => (hqA j).1) (fun j => (hqA j).2) hW).1 hk).unique hwind
    exact e ▸ hk'
  · rcases le_total 0 (z : ℂ).re with hre | hre
    · obtain ⟨r, hr, he⟩ := hWL.2.2.1 z hz hre
      obtain ⟨l, rfl⟩ := SymmetricProductSpace.mem_points_mk.1 (he.symm ▸ hm)
      exact hqa l (hr l)
    · obtain ⟨r, hr, he⟩ := hWL.2.2.2 z hz hre
      obtain ⟨l, rfl⟩ := SymmetricProductSpace.mem_points_mk.1 (he.symm ▸ hm)
      exact hqb l (hr l)

end FloerTheory.BorderedUniqueness

end
