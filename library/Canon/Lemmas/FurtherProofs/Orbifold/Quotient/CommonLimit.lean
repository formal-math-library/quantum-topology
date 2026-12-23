/-
Solutions over a quotient which have one limit in common.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.IrreducibleLimits
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.Asymptotic
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.QuotientEquivalence
import Canon.Lemmas.FurtherProofs.Orbifold.Quotient.MovedEnds
import Canon.Lemmas.FurtherProofs.Orbifold.Sobolev.GlobalQuotient

/-!
# Solutions over a quotient which have one limit in common

Let a four-dimensional orbifold with cylindrical ends be the quotient of a connected manifold by
finitely many moves.  Two solutions over it can be gauge equivalent over the manifold and not over
the orbifold: the moves may change the sign of the gauge transformation.  They do not if the
solutions have the same limit at one end, for then the gauge transformation comes from the orbifold
there.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.IsBelow.isAsymptotic`: limits over the manifold.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.IsBelow.isGaugeEquivalent`: gauge equivalence over
  the orbifold.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle.Ends

open OrbifoldSpace

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T} {κ : Type*} {N : κ → SliceDatum J}
  [∀ k, CompactSpace (Cover J (N k).Slice)] {ε : κ → ℝ} {W : F.Ends N ε}
  {W' : F.onCover.Ends (fun k => (N k).onCover) ε} {s : Finset (Move I M)} {k : κ}

/-- The moves do not change the sign of a gauge transformation which has a limit at one end, if this
limit is constant on the fibres. -/
private theorem IsBelow.exists_ne_neg (h : W.IsBelow W')
    (hs : IsUniformized (univ : Set (Cover I M)) s) [Nonempty (Cover J (N k).Slice)]
    {u : Cover I M → ℍ[ℝ]} (hu : ∀ y, ‖u y‖ = 1) {v : Cover J (N k).Slice → ℍ[ℝ]}
    (hv : ∀ z z', proj z = proj z' → v z = v z') {c : ℝ}
    (hc : ∀ t y, c < ε k * t → ‖u ((W'.endAt k).map (t, y)) - v y‖ ≤ 1 / 2) {m : Move I M}
    (hm : m ∈ s) : ∃ y ∈ regular, u (move m y) ≠ -u y := by
  -- a regular point far out
  have hO : IsOpen {p : ℝ × Cover J (N k).Slice | max c 0 < ε k * p.1} :=
    isOpen_lt continuous_const (continuous_const.mul continuous_fst)
  have hO' : {p : ℝ × Cover J (N k).Slice | max c 0 < ε k * p.1} ⊆ (W'.endAt k).map.source :=
    fun p hp => ((W'.endAt k).mem_source_map p).2 ((le_max_right _ _).trans_lt hp)
  obtain ⟨_, ⟨p, hp, rfl⟩, hy⟩ := (dense_regular (I := I) (X := M)).inter_open_nonempty _
    ((W'.endAt k).map.isOpen_image_of_subset_source hO hO') <| Nonempty.image _
      ⟨(ε k * (max c 0 + 1), Classical.arbitrary (Cover J (N k).Slice)),
        show max c 0 < ε k * (ε k * (max c 0 + 1)) by
          rw [← mul_assoc, W.sign_mul_self, one_mul]
          exact lt_add_one _⟩
  set y := (W'.endAt k).map p
  have hp0 : 0 < ε k * p.1 := (le_max_right _ _).trans_lt hp
  -- its image under the move has the same place on the end of the quotient
  obtain ⟨z, hz, hzy⟩ := h.exists_move_map hp0 (hs.subset_source hm (mem_univ y))
  refine ⟨y, hy, fun h5 => ?_⟩
  have h6 : ‖-u y - v p.2‖ ≤ 1 / 2 := by
    rw [← h5, hzy, ← hv _ _ hz]
    exact hc p.1 z ((le_max_left _ _).trans_lt hp)
  have h7 := (norm_sub_le _ _).trans (add_le_add (hc p.1 p.2 ((le_max_left _ _).trans_lt hp)) h6)
  rw [sub_sub_sub_cancel_right, sub_neg_eq_add, ← two_smul ℝ, norm_smul, hu] at h7
  norm_num at h7

variable [T2Space M] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  {A A' : M → FormSpace}

/-- **Limits over the manifold**: those over the quotient. -/
theorem IsBelow.isAsymptotic (h : W.IsBelow W') (hs : IsUniformized (univ : Set (Cover I M)) s)
    {B : ∀ k, (N k).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hA : W.IsAsymptotic A B) :
    W'.IsAsymptotic (A ∘ proj) fun k => B k ∘ proj := by
  obtain ⟨A₀, c, hA₀, ⟨K, u, c', hK, hu⟩, hn⟩ := hA
  have h1 {c : ℝ} {y : Cover I M} (hy : c ≤ W'.time y) : c ≤ W.time (proj y) :=
    hy.trans_eq (h.time_proj y).symm
  refine ⟨A₀ ∘ proj, max c 0, fun k t y ht => ?_, ⟨?_, ?_⟩⟩
  · obtain ⟨h2, h3⟩ := max_lt_iff.1 ht
    exact (congrArg A₀ (h.proj_map k (p := (t, y)) h3)).trans (hA₀ k t (proj y) h2)
  · exact ⟨hs.pullJets F.imaginaryForms K, u ∘ proj, c',
      hs.isJet_pullJets (F := F.imaginaryForms) hK, fun y hy => hu (proj y) (h1 hy)⟩
  · exact fun hη => (hn hη).imp fun c hc y hy => hc (proj y) (h1 hy)

variable [J.Boundaryless] [PreconnectedSpace (Cover I M)] [Finite κ]
  [∀ k, ConnectedSpace (Cover J (N k).Slice)] {x x' : ∀ k, (N k).CriticalClass}

/-- **Solutions over a quotient** are gauge equivalent if they are so over the manifold and have the
same limit at one end. -/
theorem IsBelow.isGaugeEquivalent (h : W.IsBelow W')
    (hs : IsUniformized (univ : Set (Cover I M)) s) (hN : ∀ k, (N k).term.IsRegular)
    (hA : F.IsConnection A) (hx : A ∈ W.withLimits x)
    (hAs : ∀ k, ∃ R, (W.toEnd k).IsSolutionAfter A R) (hA' : F.IsConnection A')
    (hx' : A' ∈ W.withLimits x') (hAs' : ∀ k, ∃ R, (W.toEnd k).IsSolutionAfter A' R)
    (hk : x k = x' k)
    (hi : ∀ B, (N k).term.IsCritical B → (N k).bundle.onCover.IsIrreducible (B ∘ proj))
    (hAA' : F.onCover.IsGaugeEquivalent (A ∘ proj) (A' ∘ proj)) : F.IsGaugeEquivalent A A' := by
  have hc (k : κ) : ConnectedSpace (N k).Slice :=
    (isOpenQuotientMap_proj J (N k).Slice).surjective.connectedSpace continuous_proj
  have hck : ConnectedSpace (N k).onCover.Slice :=
    inferInstanceAs (ConnectedSpace (Cover J (N k).Slice))
  obtain ⟨g, hg, B, hB, hgA⟩ := exists_isAsymptotic hN hA hx hAs
  obtain ⟨g', hg', B', hB', hgA'⟩ := exists_isAsymptotic hN hA' hx' hAs'
  have hA₁ : F.onCover.IsConnection (F.gaugeTransform g A ∘ proj) :=
    isConnection_comp_proj_iff.2 (hA.gaugeTransform hg)
  have h1 := h.isAsymptotic hs hgA
  have h1' := h.isAsymptotic hs hgA'
  -- the limits at the end
  have hBk : (N k).onCover.bundle.IsConnection ((B k).1 ∘ proj) :=
    isConnection_comp_proj_iff.2 (B k).2.1
  obtain ⟨C, hC⟩ := InstantonKnot.QuaternionBundle.IsConnection.exists_hasGap hBk fun φ hφ h =>
    hi _ (B k).2 φ hφ.isSmooth hφ.re_eq_zero h
  obtain ⟨w, hw, hwB⟩ : (N k).bundle.IsGaugeEquivalent (B k).1 (B' k).1 :=
    Quotient.exact ((hB k).trans (hk.trans (hB' k).symm))
  -- the first solution is irreducible over the manifold
  have hirr : F.onCover.IsIrreducible (F.gaugeTransform g A ∘ proj) := h1.isIrreducible hA₁ hC
  -- the gauge transformation over the manifold and its limit
  obtain ⟨u, hu, huA⟩ : F.onCover.IsGaugeEquivalent (F.gaugeTransform g A ∘ proj)
      (F.gaugeTransform g' A' ∘ proj) := by
    rw [gaugeTransform_comp_proj hg.1, gaugeTransform_comp_proj hg'.1]
    exact (InstantonKnot.QuaternionBundle.IsGaugeEquivalent.symm (F := F.onCover) (A := A ∘ proj)
      ⟨g ∘ proj, ⟨hg.1, fun y => hg.2 (proj y)⟩, rfl⟩).trans
        (hAA'.trans ⟨g' ∘ proj, ⟨hg'.1, fun y => hg'.2 (proj y)⟩, rfl⟩)
  obtain ⟨v, hv, hvB, hlim⟩ := h1.exists_gaugeLimit (k := k) hA₁ hu (huA.symm ▸ h1') hC
  obtain ⟨c, hc⟩ := hlim (1 / 2) one_half_pos
  have h2 : v = w ∘ proj ∨ v = -(w ∘ proj) :=
    hC.eq_or_eq_neg hBk hv ⟨hw.1, fun y => hw.2 (proj y)⟩
      (hvB.trans ((congrArg (· ∘ proj) hwB.symm).trans (gaugeTransform_comp_proj hw.1 _)))
  have h3 : F.IsGaugeEquivalent (F.gaugeTransform g A) (F.gaugeTransform g' A') := by
    refine isGaugeEquivalent_of_onCover hs (hA.gaugeTransform hg) hirr hu huA
      fun m hm => h.exists_ne_neg hs hu.2 (fun z z' hz => ?_) hc hm
    rcases h2 with rfl | rfl
    · exact congrArg w hz
    · exact congrArg (fun z => -w z) hz
  exact .trans ⟨g, hg, rfl⟩ (h3.trans (.symm ⟨g', hg', rfl⟩))

end FurtherProofs.Orbifold.QuaternionBundle.Ends
