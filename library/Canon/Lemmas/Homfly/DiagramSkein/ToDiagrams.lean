/-
The map from the skein of framed links over a plane region to the skein of diagrams.
-/
import Canon.Lemmas.Homfly.DiagramSkein.HasDiagram
import Canon.Lemmas.Homfly.DiagramSkein.StandardPosition
import Canon.Lemmas.Homfly.DiagramSkein.ToLinks

/-!
# From framed links to diagrams

A framed link over a plane surface `F` goes to a diagram of its curves, times the power of `x v⁻¹`
by which its writhe differs from that of the diagram.  The relations between framed links hold
between these elements of the skein of diagrams.

## Main results

* `Homfly.eq_of_corePoints_eq`: the class of a link in the skein of diagrams depends only on the
  points and the directions of its curves.
* `Homfly.exists_toDiagrams`: the linear map of skeins.
-/

open Diagram Set
open Homfly.DiagramSkein (IsClassOf)
open scoped ContDiff Manifold

noncomputable section

namespace Homfly

/-- The plane. -/
private abbrev R2 : Type := EuclideanSpace ℝ (Fin 2)

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

variable {F : Set ℂ}

/-- A diagram of a framed link over `F` lies in the interior of `F`. -/
theorem HasDiagram.mem {L : ClosedLink F} {D : PlaneDiagram L.1.2.1} (h : HasDiagram L D)
    (i : Fin L.1.2.1) (t : ℝ) : D i t ∈ planeInterior F := by
  obtain ⟨G, -, hin, -, hD⟩ := h
  exact (hD.1 i t).symm ▸ hin 1 i t

/-- The points of the curves of a framed link, each with the positive multiples of the velocity. -/
def corePoints (L : FramedCurves) : Set (R3 × R3) :=
  (fun q => (q.1, q.2.1)) '' L.points

variable {R : Type*} [CommRing R] {x v : Rˣ} {z : R}

/-- Framed links with the same core have the same class in the skein of diagrams. -/
theorem eq_of_corePoints_eq {L L' : ClosedLink F} (e : corePoints L.1 = corePoints L'.1)
    {a a' : DiagramSkein (planeInterior F) x v z} (h : IsClassOf a L.2.link)
    (h' : IsClassOf a' L'.2.link) : a = a' := by
  have hπ := Real.two_pi_pos
  obtain ⟨⟨m, n, A, C⟩, hL⟩ := L
  obtain ⟨⟨m', n', A', C'⟩, hL'⟩ := L'
  have hsub : ∀ {L L' : FramedCurves} (hL : IsSurfaceTangle F ∅ ∅ L)
      (hL' : IsSurfaceTangle F ∅ ∅ L'), corePoints L = corePoints L' → ∀ i t, ∃ j s,
        (L.2.2.2 i).1 t = (L'.2.2.2 j).1 s ∧
          ∃ p > (0 : ℝ), deriv (L.2.2.2 i).1 t = p • deriv (L'.2.2.2 j).1 s :=
    fun {L L'} hL hL' e i t => by
      have h1 : ((L.2.2.2 i).1 t, deriv (L.2.2.2 i).1 t) ∈ corePoints L' := e ▸
        ⟨_, hL.mem_points_iff.2 ⟨i, t, 1, 1, 0, one_pos, one_pos, rfl⟩, by simp⟩
      obtain ⟨q, hq, e1⟩ := h1
      obtain ⟨j, s, p, b, c, hp, -, rfl⟩ := hL'.mem_points_iff.1 hq
      exact ⟨j, s, (congrArg Prod.fst e1).symm, p, hp, (congrArg Prod.snd e1).symm⟩
  obtain ⟨σ, θ, hθ, hpos, h1, hlift⟩ := hL.isFramed.exists_reparam hL'.isFramed
    (hsub hL hL' e) fun j s => by
      obtain ⟨i, t, e, -⟩ := hsub hL' hL e.symm j s
      exact ⟨i, t, e⟩
  obtain rfl : n = n' := by simpa using Fintype.card_congr σ
  refine h.eq (isOpen_planeInterior F) (h'.reindex σ) (JoinedOver.symm (JoinedOver.reparam
    (φ := fun i s => 2 * Real.pi * θ i (s / (2 * Real.pi))) (fun i t => hL'.link_mem (σ i) t)
    (fun i => contDiff_const.mul ((hθ i).comp (contDiff_id.div_const _))) (fun i t => ?_)
    (fun i t => ?_) fun i t => ?_))
  · have h2 := ((((hθ i).differentiable (by simp) (t / (2 * Real.pi))).hasDerivAt.comp t
      ((hasDerivAt_id t).div_const (2 * Real.pi))).const_mul (2 * Real.pi)).deriv
    refine lt_of_lt_of_eq ?_ h2.symm
    have := hpos i (t / (2 * Real.pi))
    positivity
  · rw [add_div, div_self hπ.ne', h1]
    ring
  · show (C i).1 (t / (2 * Real.pi)) = (C' (σ i)).1 (2 * Real.pi * θ i (t / (2 * Real.pi)) /
      (2 * Real.pi))
    rw [mul_div_cancel_left₀ _ hπ.ne']
    exact hlift i _

/-- Framed links that show twisted strands and agree outside the cube have the same core. -/
theorem corePoints_eq_of_twistedStrand {φ : R3 → R3} {k k' : ℤ} {L L' : FramedCurves}
    (h : ShowsPicture φ (twistedStrand k) L) (h' : ShowsPicture φ (twistedStrand k') L')
    (ha : AgreeOff φ L L') : corePoints L = corePoints L' := by
  have key : ∀ {k k' : ℤ} {L L' : FramedCurves}, ShowsPicture φ (twistedStrand k) L →
      ShowsPicture φ (twistedStrand k') L' → AgreeOff φ L L' → corePoints L ⊆ corePoints L' := by
    rintro k k' L L' h h' ha _ ⟨q, hq, rfl⟩
    by_cases hb : q.1 ∈ φ '' Skein.standardBall
    · obtain ⟨_, ⟨⟨t, -, a, e, b, hp, he, rfl⟩, hin⟩, rfl⟩ := h.le ⟨hq, hb⟩
      rw [mem_preimage] at hin
      refine ⟨_, (h'.ge ⟨_, ⟨⟨t, mem_univ t, a, 1, 0, hp, one_pos, rfl⟩, hin⟩, rfl⟩).1, rfl⟩
    · exact ⟨q, (ha.le ⟨hq, hb⟩).1, rfl⟩
  exact (key h h' ha).antisymm (key h' h ha.symm)

variable (F x v z)

/-- **From framed links to diagrams**: the linear map of skeins that takes a framed link to its
diagrams, with the power of `x v⁻¹` by which the writhes differ. -/
theorem exists_toDiagrams :
    ∃ f : CrossingCurlSkein F x v z →ₗ[R] DiagramSkein (planeInterior F) x v z,
      ∀ (L : ClosedLink F) (D : PlaneDiagram L.1.2.1) (h : HasDiagram L D),
        f (CrossingCurlSkein.mk x v z L) = (x * v⁻¹) ^ (L.1.writhe - D.writhe) •
          DiagramSkein.mk x v z ⟨⟨_, D⟩, h.mem⟩ := by
  have hclass : ∀ (L : ClosedLink F) (D : PlaneDiagram L.1.2.1) (h : HasDiagram L D),
      IsClassOf ((x * v⁻¹) ^ (-D.writhe) • DiagramSkein.mk x v z ⟨⟨_, D⟩, h.mem⟩) L.2.link :=
    fun L D h => by
      obtain ⟨G, hG, hin, h0, hD⟩ := h
      exact ⟨D, _, G 1, hD, ⟨G, hG, hin, h0, rfl⟩, rfl⟩
  have hex : ∀ L : ClosedLink F, ∃ a : DiagramSkein (planeInterior F) x v z,
      IsClassOf a L.2.link := fun L => by
    obtain ⟨D, hD⟩ := exists_hasDiagram L
    exact ⟨_, hclass L D hD⟩
  choose a ha using hex
  let e : Quot (FramedCurves.Isotopic (IsSurfaceTangle F ∅ ∅)) →
      DiagramSkein (planeInterior F) x v z :=
    Quot.lift (fun L => (x * v⁻¹) ^ L.1.writhe • a L) fun L L' h => by
      rw [writhe_eq_of_isotopic h]
      obtain ⟨m, n, A, Af, C, Cf, -, hC, hadm, h0, h1⟩ := h
      have hu : ∀ u : ℝ, Real.smoothTransition u ∈ Icc (0 : ℝ) 1 := fun u =>
        ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
      let T : ℝ → ClosedLink F := fun u => ⟨_, hadm _ (hu u)⟩
      have e0 : a L = a (T 0) := eq_of_corePoints_eq (congrArg (image _) (by
        simp only [T, Real.smoothTransition.zero]
        exact h0.symm)) (ha L) (ha (T 0))
      have e1 : a (T 1) = a L' := eq_of_corePoints_eq (congrArg (image _) (by
        simp only [T, Real.smoothTransition.one]
        exact h1)) (ha (T 1)) (ha L')
      rw [e0, ← e1]
      congr 1
      refine (ha (T 0)).eq (isOpen_planeInterior F) (ha (T 1)) ⟨fun u => (T u).2.link, fun i => ?_,
        fun u i t => (T u).2.link_mem i t, rfl, rfl⟩
      exact (hC i).1.comp ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk
        (contDiff_snd.div_const _))
  let l := Finsupp.linearCombination R e
  have hl' : ∀ (L : ClosedLink F) (c : R), l (Finsupp.single (Quot.mk _ L) c) =
      c • (x * v⁻¹) ^ L.1.writhe • a L := fun L c => Finsupp.linearCombination_single ..
  have hl : ∀ (L : ClosedLink F) (D : PlaneDiagram L.1.2.1) (h : HasDiagram L D) (c : R) (k : ℤ),
      L.1.writhe - D.writhe = k → l (Finsupp.single (Quot.mk _ L) c) =
        (x * v⁻¹) ^ k • c • DiagramSkein.mk x v z ⟨⟨_, D⟩, h.mem⟩ := fun L D h c k hk => by
    rw [hl', eq_of_corePoints_eq rfl (ha L) (hclass L D h), smul_smul ((x * v⁻¹) ^ _), ← zpow_add,
      ← sub_eq_add_neg, hk, smul_comm]
  have hle : Submodule.span R (skeinRelators (thickening F) (IsSurfaceTangle F ∅ ∅) x v z) ≤
      LinearMap.ker l := by
    refine Submodule.span_le.2 ?_
    rintro w (⟨φ, Tp, Tm, T₀, hφ, hp, hm, h₀, ham, ha₀, rfl⟩ | ⟨φ, T, T', hφ, h, h', hag, rfl⟩) <;>
      simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub]
    · obtain ⟨g, D, hg, hD, hP, hoff⟩ := exists_hasDiagram_of_showsPicture hφ
        (P := ![positiveCrossing, negativeCrossing, orientedSmoothing]) (L := ![Tp, Tm, T₀])
        (Or.inl fun k => by fin_cases k <;> simp) (fun k => by fin_cases k <;> assumption) (by
          have h : ∀ k, AgreeOff φ Tp.1 ((![Tp, Tm, T₀] : Fin 3 → _) k).1 := fun k => by
            fin_cases k
            exacts [rfl, ham, ha₀]
          exact fun k l => (h k).symm.trans (h l))
      obtain ⟨φ', L, hφ', hL, hP', hoff'⟩ := exists_liesOver_of_showsFromAbove hg
        (P := ![positiveCrossing, negativeCrossing, orientedSmoothing])
        (D := fun k => ⟨⟨_, D k⟩, (hD k).mem⟩) (fun k => by fin_cases k <;> simp) hP hoff
      have key := DiagramSkein.proj_relator (x := x) (v := v) (z := z) (Or.inr
        ⟨g, ⟨⟨_, D 0⟩, (hD 0).mem⟩, ⟨⟨_, D 1⟩, (hD 1).mem⟩, ⟨⟨_, D 2⟩, (hD 2).mem⟩, hg, hP 0, hP 1,
          hP 2, hoff 0 1, hoff 0 2, rfl⟩)
      simp only [map_sub, DiagramSkein.proj_single] at key
      have w1 := writhe_sub_of_positiveCrossing hφ.1 Tp.2 T₀.2 hp h₀ ha₀
      have w2 := writhe_sub_of_negativeCrossing hφ.1 Tm.2 T₀.2 hm h₀ (ham.symm.trans ha₀)
      have w3 := writhe_sub_of_positiveCrossing hφ'.1 (L 0).2 (L 2).2 (hP' 0) (hP' 2) (hoff' 0 2)
      have w4 := writhe_sub_of_negativeCrossing hφ'.1 (L 1).2 (L 2).2 (hP' 1) (hP' 2) (hoff' 1 2)
      rw [(hL 0).writhe_eq, (hL 2).writhe_eq] at w3
      rw [(hL 1).writhe_eq, (hL 2).writhe_eq] at w4
      obtain ⟨k, hk⟩ : ∃ k, T₀.1.writhe - (D 2).writhe = k := ⟨_, rfl⟩
      rw [hl Tp (D 0) (hD 0) _ k ((sub_eq_sub_iff_sub_eq_sub.2 (w1.trans w3.symm)).trans hk),
        hl Tm (D 1) (hD 1) _ k ((sub_eq_sub_iff_sub_eq_sub.2 (w2.trans w4.symm)).trans hk),
        hl T₀ (D 2) (hD 2) _ k hk, ← smul_sub, ← smul_sub]
      exact (congrArg _ key).trans (smul_zero _)
    · rw [hl', hl', eq_of_corePoints_eq (corePoints_eq_of_twistedStrand h h' hag) (ha T) (ha T'),
        eq_add_of_sub_eq (writhe_sub_of_twistedStrand hφ.1 T.2 T'.2 h h' hag)]
      rw [zpow_add, zpow_one, mul_smul, one_smul, Units.smul_def (x * v⁻¹), Units.val_mul, sub_self]
  exact ⟨Submodule.liftQ _ l hle, fun L D h => (Submodule.liftQ_apply _ _ _).trans
    ((hl L D h 1 _ rfl).trans (by rw [one_smul]))⟩

end Homfly
