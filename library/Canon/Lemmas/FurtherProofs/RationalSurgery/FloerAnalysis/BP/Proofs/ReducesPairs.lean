/-
A pair of basepoints splits off an arc placed diagram of a knot.
-/
import Canon.Lemmas.FloerAnalysis.BP.Assembly
import Canon.Lemmas.FloerAnalysis.BP.Proofs.ArcPieces
import Canon.Lemmas.FloerAnalysis.BP.Proofs.ArcPlacedMoves
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.BP.Proofs.ArcPlacedStabilisation
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.BP.Proofs.PairDescent

/-!
# Fewer basepoints for arc placed diagrams

An arc placed diagram with several basepoints is stabilised and moved to a free stabilisation;
the moves keep it arc placed, so by descent the smaller diagram is arc placed for the same knot.

## Main results

* `FloerAnalysis.BP.IsArcPlaced.of_plainSteps`: arc placed diagrams follow plain steps.
* `FloerAnalysis.BP.reducesPairs_isArcPlaced`: the reduction.
-/

noncomputable section

open Set Relation Metric Topology
open scoped Manifold ContDiff Real

namespace FurtherProofs.RationalSurgery.FloerAnalysis.BP

open _root_.FloerAnalysis _root_.FloerAnalysis.BP
open FurtherProofs.RationalSurgery
open Canon MOV

variable {M : Canon.ClosedOrientedManifold 3}

/-- Arc placed diagrams follow plain steps. -/
theorem IsArcPlaced.of_plainSteps {K : Circle → M.carrier} (hK : Continuous K)
    {P Q : Σ E : PointedDiagram, Set E.Surface} {U : Set M.carrier} {e : P.1.Surface → M.carrier}
    (h : IsArcPlaced P.1 P.2 K U e) (hPQ : ReflTransGen PlainStep P Q) :
    ∃ e', IsArcPlaced Q.1 Q.2 K U e' := by
  induction hPQ with
  | refl => exact ⟨e, h⟩
  | tail _ hstep ih =>
    obtain ⟨e', he'⟩ := ih
    rcases hstep with hd | hd | hd
    · exact he'.of_areDiffeomorphic hd
    · exact he'.of_isIsotopic hK hd
    · exact he'.of_isHandleslide hK hd

/-- With several basepoints some basepoint has different partners in its two pieces, as the knot
has one component. -/
theorem IsArcPlaced.exists_two_partners {D : PointedDiagram} {z : Set D.Surface}
    {K : Circle → M.carrier} {U : Set M.carrier} {e : D.Surface → M.carrier}
    (h : IsArcPlaced D z K U e) (hK : IsEmbedding K) (hz : z.Finite) (hk : 2 ≤ D.k) :
    ∃ (m : Fin D.k) (u v : D.Surface), u ∈ z ∧ v ∈ z ∧ u ≠ v ∧
      u ∈ connectedComponentIn (⋃ l, range (D.lower l))ᶜ (D.w m) ∧
      v ∈ connectedComponentIn (⋃ l, range (D.upper l))ᶜ (D.w m) := by
  set m : Fin D.k := ⟨0, by omega⟩
  obtain ⟨θ, θ', hlt, ⟨u, hu, hu0⟩, h1, hopen, hsh⟩ := h.lower_arc m
  obtain ⟨φ, φ', hlt', ⟨v, hv, hv1⟩, h0', hopen', hsh'⟩ := h.upper_arc m
  refine ⟨m, u, v, hu, hv, fun huv => ?_,
    (hsh.mem_component h.isEmbedding.injective hu0.symm h1).1,
    (hsh'.mem_component h.isEmbedding.injective h0' hv1.symm).2⟩
  obtain ⟨a, ha⟩ := Circle.exp_eq_exp.1 (hK.injective (h0'.trans h1.symm))
  obtain ⟨b, hb⟩ := Circle.exp_eq_exp.1
    (hK.injective (show K (Circle.exp φ') = K (Circle.exp θ) by rw [← hv1, ← hu0, huv]))
  have hb1 : (a : ℝ) + 1 ≤ b := by
    have h' : (a : ℝ) < b := by nlinarith [Real.two_pi_pos]
    exact_mod_cast (show a < b by exact_mod_cast h')
  -- every basepoint lies on the two arcs
  obtain ⟨i, hi⟩ : ∃ i : Fin D.k, i ≠ m := ⟨⟨1, by omega⟩, by simp [m, Fin.ext_iff]⟩
  obtain ⟨c, hc⟩ := h.mark_mem_range (x := D.w i) (Or.inl (mem_range_self i))
  obtain ⟨s₀, rfl⟩ := Circle.exp_surjective c
  obtain ⟨s, hs, hse⟩ := Circle.periodic_exp.exists_mem_Ico Real.two_pi_pos s₀ θ
  rw [hse] at hc
  rcases eq_or_lt_of_le hs.1 with rfl | hθs
  · exact disjoint_left.1 (h.isFurtherPoints hK.injective hz).disjoint hu
      (Or.inr ⟨i, (h.isEmbedding.injective (hu0.trans hc)).symm⟩)
  · rcases lt_trichotomy s θ' with hs' | rfl | hs'
    · exact (h.mem_closure_diff (D.w i)).2 (hc ▸ hopen s ⟨hθs, hs'⟩)
    · exact hi (D.w_injective (h.isEmbedding.injective (hc.symm.trans h1)))
    · have hs2 : s + a * (2 * π) ∈ Ioo φ φ' :=
        ⟨by linarith, by nlinarith [hs.2, Real.two_pi_pos]⟩
      refine hopen' _ hs2 ?_
      rw [IsArcIn.apply_add_turn K, hc]
      exact (h.mem_closure_diff _).1

/-- **Reduction of pairs.**  The arc placed diagrams of a knot form a class in which every rigid
diagram with several basepoints is joined to a free stabilisation of a smaller one. -/
theorem reducesPairs_isArcPlaced [ConnectedSpace M.carrier]
    (hchart : ∀ {D : PointedDiagram} {z : Set D.Surface} {U : Set M.carrier}
      {e : D.Surface → M.carrier} {L : Knot.Link (𝓡 3) M.carrier 1},
      IsArcPlaced D z (L.toCircle 0) U e → z.Finite → ∀ {χ : ℂ → D.Surface} {O : Set ℂ},
      IsDisc χ O → closedBall (0 : ℂ) 5 ⊆ O → ∀ {t t' : ℝ}, t < t' →
      L.toCircle 0 (Circle.exp t) = e (χ (-1)) → L.toCircle 0 (Circle.exp t') = e (χ 0) →
      (∀ s ∈ Ioo t t', L.toCircle 0 (Circle.exp s) ∈ U) →
      IsAvoidingHomotopic (closure U) (range (L.toCircle 0)) (fun s => e (χ (-1 + s)))
        (fun s => L.toCircle 0 (Circle.exp ((1 - s) * t + s * t'))) →
      ∃ (L' : Knot.Link (𝓡 3) M.carrier 1) (r : ℝ) (ψ : EuclideanSpace ℝ (Fin 3) → M.carrier),
        IsArcPlaced D z (L'.toCircle 0) U e ∧ IsFingerChart (L'.toCircle 0) U e χ t t' r ψ ∧
        ∀ (D' : PointedDiagram) (z' : Set D'.Surface) U' e',
          IsArcPlaced D' z' (L'.toCircle 0) U' e' →
            ∃ U'' e'', IsArcPlaced D' z' (L.toCircle 0) U'' e'')
    (hsplit : ∀ (D : PointedDiagram) (Z : Set D.Surface), IsFurtherPoints D Z →
      HasPointEach D.lower Z → HasPointEach D.upper Z → 2 ≤ D.k →
      ∀ (m : Fin D.k) {u v : D.Surface}, u ∈ Z → v ∈ Z → u ≠ v →
      u ∈ connectedComponentIn (⋃ l, range (D.lower l))ᶜ (D.w m) →
      v ∈ connectedComponentIn (⋃ l, range (D.upper l))ᶜ (D.w m) →
      ∃ (D₁ : PointedDiagram) (Z₁ : Set D₁.Surface),
        PointedDiagram.IsStabilisation D Z D₁ Z₁ ∧
          ∃ (E : PointedDiagram) (Z' : Set E.Surface) (q : E.Surface) (χ : ℂ → E.Surface)
            (O : Set ℂ) (h : IsFreeDisc E Z' q χ O),
            q ∈ Z' ∧ IsFurtherPoints E Z' ∧ E.k + 1 = D.k ∧
              ReflTransGen PlainStep ⟨D₁, Z₁⟩ ⟨h.stabilised, newPoints χ Z' q⟩)
    (L : Knot.Link (𝓡 3) M.carrier 1) :
    ReducesPairs fun D z => ∃ U e, IsArcPlaced D z (L.toCircle 0) U e := by
  intro D z ⟨U, e, h⟩ _ hk
  have hK := (L.isSmoothEmbedding_toCircle 0).isEmbedding
  have hz : (z : Set D.Surface).Finite := z.finite_toSet
  obtain ⟨m, u, v, hu, hv, huv, hum, hvm⟩ := h.exists_two_partners hK hz hk
  obtain ⟨D₁, Z₁, hst, E, Z', q, χ, O, hf, hq, hE, hkE, hchain⟩ :=
    hsplit D z (h.isFurtherPoints hK.injective hz) (h.hasPointEach_lower hK hz)
      (h.hasPointEach_upper hK hz) hk m hu hv huv hum hvm
  obtain ⟨y, rfl⟩ : ∃ y : Finset E.Surface, (y : Set E.Surface) = Z' :=
    ⟨hE.finite.toFinset, hE.finite.coe_toFinset⟩
  obtain ⟨V, e₁, h₁⟩ := h.of_isStabilisation hK.continuous hz hst
  obtain ⟨e₂, h₂⟩ := h₁.of_plainSteps (P := ⟨D₁, Z₁⟩) hK.continuous hchain
  exact ⟨E, y, q, χ, O, hf, hq, hE, hf.exists_isArcPlaced_of_stabilised hchart hq h₂, hkE,
    .head (Or.inr (Or.inr (Or.inr (Or.inl hst))))
      (ReflTransGen.mono (fun _ _ hs => PlainStep.moveStep hs) _ _ hchain)⟩

end FurtherProofs.RationalSurgery.FloerAnalysis.BP

end
