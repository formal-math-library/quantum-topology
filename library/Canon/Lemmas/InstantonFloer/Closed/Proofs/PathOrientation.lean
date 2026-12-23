/-
The framing which orients a critical point orients every path from the trivial connection to it.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.CurveTransport
import Canon.Lemmas.GaugeAnalysis.ClosedDegenerateFraming

/-!
# Orientations of paths from the trivial connection

In the literature Floer's complex is oriented by paths of connections from the trivial connection
to the critical points: an orientation of the determinant line of the linearised operator of one
such path orients those of all others, and the trajectories compare these orientations.  The
framings which orientation data choose are the same as these orientations, and give the same signs.

## Main definitions

* `InstantonFloer.Closed.OrientsPath`: the orientations of the linearised operator of a path.
* `InstantonFloer.Closed.IsSegmentSign`: their transport along the segment to another path.

## Main results

* `InstantonFloer.Closed.OrientationData.exists_orientsPath`: the framings orient the paths.
-/

open Set Filter Topology FarTopology.InstantonClosed FarTopology.InstantonClosed.Cylinder
open SingularInstanton (Border TransportSign relSign relSign_comm)
open scoped Manifold ContDiff Quaternion

noncomputable section

set_option maxSynthPendingDepth 3

namespace InstantonFloer.Closed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}

/-- The border `b` frames the linearised operator of the path `A` with an even number of vectors.
So it gives an orientation of the determinant line of this operator, by
`Supplements.DeterminantLine.exists_equiv_ray_exteriorPower`. -/
def OrientsPath (P : PerturbationFamily e) (π : P.Element) (A : ℝ → Form M)
    (b : Border (PairPath M) (PairPath M)) : Prop :=
  Even b.m ∧ b.IsFraming (linearizedOperator P π A) (orientationSections e) (orientationSections e)
    (evalForms M)

/-- Along the segment from the path `A` to the path `A'` the orientation `b` of the linearised
operator of `A` is carried to `σ` times the orientation `b'` of that of `A'`. -/
def IsSegmentSign (P : PerturbationFamily e) (π : P.Element) (A A' : ℝ → Form M)
    (b b' : Border (PairPath M) (PairPath M)) (σ : ℤ) : Prop :=
  TransportSign (fun r => linearizedOperator P π fun t => (1 - r) • A t + r • A' t)
    (orientationSections e) (orientationSections e) (evalForms M) b b' σ

variable [CompactSpace M] [T2Space M] [ConnectedSpace M] {P : PerturbationFamily e} {π : P.Element}

/-- **The framing of a class orients the paths from the trivial connection to it.**  Let the
perturbation be generic.  A framing `f` of the operator of an irreducible critical point `α` gives
an orientation `w f A` of the linearised operator of every path `A` from the trivial connection to
`α`.  Along the segment between two such paths the one is carried to the other, and two framings
give the same orientation of `A` exactly if they give the same one of `α`.

For orientation data let `B` be a trajectory of index one from the representative of the class `a`
to a connection `β` of the class `b`.  A path `A` from the trivial connection to the representative,
spliced with `B`, is oriented by the velocity of `B` followed by the orientation of `A`.  The sign
of `B` is the one by which this orientation, carried to any path `A'` from the trivial connection to
`β`, differs from that which the framing of `b` gives. -/
theorem OrientationData.exists_orientsPath (hπ : IsGeneric P π) :
    ∃ w : Border (PairPath M) (PairPath M) → (ℝ → Form M) → Border (PairPath M) (PairPath M),
      (∀ α f A, IsEndFraming P π α f → IsEndPath e 0 α A → OrientsPath P π A (w f A) ∧
        (∀ A', IsEndPath e 0 α A' → IsSegmentSign P π A A' (w f A) (w f A') 1) ∧
        ∀ f', IsEndFraming P π α f' →
          relSign (linearizedOperator P π A) (orientationSections e) (orientationSections e)
              (evalForms M) (w f A) (w f' A) =
            relSign (endOperator P π α) (orientationSections e) (orientationSections e)
              (evalForms M) f f') ∧
      ∀ (d : OrientationData P π) (a b : IrreducibleCriticalClass P π),
        ∀ p ∈ indexOneTrajectories d a b, ∀ A A' v σ, IsEndPath e 0 (d.rep a) A →
          IsEndPath e 0 (gaugeTransform e p.2 (d.rep b)) A' → OrientsPath P π p.1 v →
          v.m = 0 → v.n = 1 → IsPositiveOn v (velocity p.1) →
          (IsTrajectorySign P π (d.framing a)
              ((d.framing b).transport (gaugeConj p.2) (gaugeConj p.2⁻¹)) p.1 σ ↔
            ∀ᶠ T : ℝ in atTop, IsSegmentSign P π (preglue (d.rep a) A p.1 T) A'
              ((v.transport (shift T) (shift (-T))).append
                ((w (d.framing a) A).transport (shift (-T)) (shift T)))
              (w ((d.framing b).transport (gaugeConj p.2) (gaugeConj p.2⁻¹)) A') σ) := by
  have hθ : IsConnection (0 : Form M) := isConnection_trivial
  have hinj : ∀ {α f}, ∀ h : IsEndFraming P π α f, Function.Injective (hessianEnd P π h.1.1) :=
    fun h => injective_hessianEnd_of_isNondegenerate h.1.1 h.2.1 (hπ.1 _ h.1)
  obtain ⟨fθ, hfθ⟩ := GaugeAnalysis.exists_isFraming_endOperator_of_isConnection P π hθ
  rw [← coe_orientationSubmodule] at hfθ
  have hsw : ∀ {α f A}, IsEndFraming P π α f → IsEndPath e 0 α A →
      IsSwitchable e (fun t => hessian P π (A t)) fθ f := fun hf hA =>
    isSwitchable_hessian hθ hf.1.1 (hinj hf) hA hfθ hf.2.2
  have hex : ∀ f A, ∃ b, (∃ α, IsEndFraming P π α f ∧ IsEndPath e 0 α A) →
      IsPathFraming e (fun t => hessian P π (A t)) b ∧
        IsPathSign e (fun t => hessian P π (A t)) b fθ f 1 := fun f A => by
    by_cases h : ∃ α, IsEndFraming P π α f ∧ IsEndPath e 0 α A
    · obtain ⟨α, hf, hA⟩ := h
      obtain ⟨b, hb⟩ := (hsw hf hA).exists_isPathSign_one
      exact ⟨b, fun _ => hb⟩
    · exact ⟨f, fun h' => absurd h' h⟩
  choose w hw using hex
  have hlin : ∀ A : ℝ → Form M, pathOperator (fun t => hessian P π (A t)) (fun _ => 0) =
    linearizedOperator P π A := pathOperator_hessian_zero
  have hseg : ∀ {α f A A' b b' s s'}, IsEndFraming P π α f → IsEndPath e 0 α A →
      IsEndPath e 0 α A' → IsPathFraming e (fun t => hessian P π (A t)) b →
      IsPathFraming e (fun t => hessian P π (A' t)) b' →
      IsPathSign e (fun t => hessian P π (A t)) b fθ f s →
      IsPathSign e (fun t => hessian P π (A' t)) b' fθ f s' →
      IsSegmentSign P π A A' b b' (s * s') := fun {α f A A' b b' s s'} hf hA hA' hb hb' hs hs' => by
    have h := transportSign_linearized (b := b) (b' := b') (s := s) (s' := s') hθ hf.1.1 (hinj hf)
      (isEndCurve_segment hA hA' hθ hf.1.1) hfθ hf.2.2 (by simpa using hb) (by simpa using hb')
      (by simpa using hs) (by simpa using hs')
    simp only [hlin, coe_orientationSubmodule] at h
    exact h
  refine ⟨w, fun α f A hf hA => ?_, fun d a b p hp A A' v σ hA hA' hv hm hn hpos => ?_⟩
  · obtain ⟨hb, hs⟩ := hw f A ⟨α, hf, hA⟩
    refine ⟨⟨hb.1, ?_⟩, fun A' hA' => ?_, fun f' hf' => ?_⟩
    · rw [← hlin, ← coe_orientationSubmodule]
      exact hb.2
    · obtain ⟨hb', hs'⟩ := hw f A' ⟨α, hf, hA'⟩
      exact hseg hf hA hA' hb hb' hs hs'
    · obtain ⟨hb', hs'⟩ := hw f' A ⟨α, hf', hA⟩
      have h1 := (hsw hf' hA).isPathSign_mul_relSign_late (hsw hf hA)
        (hasSwitchModels_hessian hθ hf.1.1 hA) hf'.2.2 hf.2.2 hb' hs'
      have h2 := (hsw hf hA).eq_relSign_mul hb' hb h1 hs
      have h3 := GaugeAnalysis.isUnit_relSign_end hf hf'
      rw [← coe_orientationSubmodule] at h3 ⊢
      rw [one_mul, h3.2, hlin] at h2
      rw [← mul_one (relSign (linearizedOperator P π A) _ _ _ _ _), ← Int.isUnit_mul_self h3.1,
        ← mul_assoc, ← h2, one_mul]
  · have hf := GaugeAnalysis.isEndFraming_framing d a
    have hf' := GaugeAnalysis.isEndFraming_gaugeTransform hp.1 (GaugeAnalysis.isEndFraming_framing d b)
    set β := gaugeTransform e p.2 (d.rep b)
    set f' := (d.framing b).transport (gaugeConj p.2) (gaugeConj p.2⁻¹)
    have hB := isEndPath_of_isFlowLine hp.2.1
    have hS := isSwitchable_hessian hf.1.1 hf'.1.1 (hinj hf') hB hf.2.2 hf'.2.2
    have hv' : IsPathFraming e (fun t => hessian P π (p.1 t)) v := ⟨hv.1, by
      rw [hlin, coe_orientationSubmodule]
      exact hv.2⟩
    obtain ⟨s, hs, hsv⟩ := hS.exists_isPathSign hv'
    obtain ⟨σ₀, hσ₀⟩ := GaugeAnalysis.exists_forall_isTrajectorySign hf hf' (hπ.1 _ hf.1)
      (hπ.1 _ hf'.1) hp.2.1 (hπ.2 _ hf.1 _ hf'.1 _ hp.2.1) hp.2.2
    have hσ₀ := hσ₀ 0
    simp only [add_zero] at hσ₀
    have huniq : ∀ {τ}, IsTrajectorySign P π (d.framing a) f' p.1 τ → s = τ := fun hτ =>
      hS.eq_of_isTrajectorySign hτ hm hn hv' hpos hsv
    obtain rfl := huniq hσ₀
    obtain ⟨hb, hb1⟩ := hw (d.framing a) A ⟨_, hf, hA⟩
    obtain ⟨hb', hb1'⟩ := hw f' A' ⟨_, hf', hA'⟩
    have key : ∀ᶠ T : ℝ in atTop, IsSegmentSign P π (preglue (d.rep a) A p.1 T) A'
        ((v.transport (shift T) (shift (-T))).append
          ((w (d.framing a) A).transport (shift (-T)) (shift T))) (w f' A') s := by
      filter_upwards [(isGluedPath_hessian hθ hf.1.1 hf'.1.1 (hinj hf') hA hB hfθ hf.2.2
        hf'.2.2).eventually_isPathSign hb hv' hb1 hsv isUnit_one hs] with T hT
      have h := hseg hf' (isEndPath_preglue hθ hf'.1.1 hf.1.1 hA.1 hA.2.1 hB.1 hB.2.1 hA.2.2.1
        hB.2.2.2 T) hA' hT.1 hb' hT.2 hb1'
      simpa [gluedBorder] using h
    refine ⟨fun h => huniq h ▸ key, fun h => ?_⟩
    obtain ⟨T, h1, h2⟩ := (key.and h).exists
    exact h1.eq_sign h2 ▸ hσ₀

end InstantonFloer.Closed
