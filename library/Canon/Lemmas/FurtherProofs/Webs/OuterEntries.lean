/-
Instantons on marked bundles which are the same without the tetrahedral points.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.ModTwo.RegularDatum
import Canon.Lemmas.FurtherProofs.Orbifold.Puncture.FiniteSolutions
import Canon.Lemmas.FurtherProofs.Orbifold.Puncture.SumOfNumbers
import Canon.Lemmas.FurtherProofs.Webs.ClassTotals
import Canon.Lemmas.FurtherProofs.Webs.ConicalPoints
import Canon.Lemmas.FurtherProofs.Webs.Fillings

/-!
# Instantons without the tetrahedral points

A bundle over a cobordism of foams without its tetrahedral points is that of several marked bundles.
The solutions without the points are the instantons on all of these together.

## Main result

* `InstantonWeb.CylinderCobordism.IsConical.hasEntries_outerNumber`
-/

open scoped Manifold ContDiff
open Set TopologicalSpace FurtherProofs.Orbifold FurtherProofs.Orbifold.Official

noncomputable section

namespace InstantonWeb.CylinderCobordism

open QuaternionBundle.Ends

attribute [local instance] borel

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [ConnectedSpace M] {S U w S' U' w' : Set M}
  {a : FloerData (𝓡 3) S U w} {b : FloerData (𝓡 3) S' U' w'} {S₄ U₄ w₄ : Set (ℝ × M)} {ι : Type}
  [Fintype ι]
  {X : CylinderCobordism a.metric a.perturbation b.metric b.perturbation S₄ U₄ w₄}
  {hX : ∀ i, Convex ℝ (X.atlas.domain i)} {N₀ : ModTwoSlice} {q : ι → Bifold X.atlas}
  {e : ι → OpenPartialHomeomorph (ℝ × N₀.datum.Slice) (Bifold X.atlas)} {r : ι → ℝ}
  {O : Opens (Bifold X.atlas)} {C : Set (Bifold X.atlas)} {ν : ℕ}
  {ha : ∀ i, Convex ℝ (a.atlas.domain i)} {hb : ∀ i, Convex ℝ (b.atlas.domain i)}
  {α : MarkedConnection a.atlas U w} {β : MarkedConnection b.atlas U' w'}
  {c : MarkedConnection X.atlas U₄ w₄} {hα : X.left.IsAsymptotic c α (Iic (-1))}
  {hβ : X.right.IsAsymptotic c β (Ici 2)}

local instance : BorelSpace M := ⟨rfl⟩

variable {T : SliceTerm (markedSlice a.metric a.isOriented ha α).quaternions}
  {T' : SliceTerm (markedSlice b.metric b.isOriented hb β).quaternions} {δ : ℝ}

/-- **The instantons on all marked bundles which are the same without the tetrahedral points** are
counted by the number of solutions without these points. -/
theorem IsConical.hasEntries_outerNumber (h : X.IsConical hX N₀ q e r O C ν) (hν : 0 < ν)
    (haf : Official.IsFree a) (hbf : Official.IsFree b) (hg : X.IsGoodUpTo 0)
    (hT : IsTermOf a.metric a.isOriented ha a.perturbation α.spin α.isConnection T)
    (hT' : IsTermOf b.metric b.isOriented hb b.perturbation β.spin β.isConnection T')
    (hN : ∀ e, ((X.slices ha hb α β e).datum (X.sliceTerm ha hb T T' e)).IsRegularModTwo)
    (hδ : 0 < δ) (h0 : ∀ s ≤ δ, X.leftEnd.cutoff s = 0 ∧ X.leftEnd.bump s = 0 ∧
      X.rightEnd.cutoff s = 0 ∧ X.rightEnd.bump s = 0)
    {m : (X.bifoldEnds ha hb hα hβ).Model X.isOriented hX (X.sliceTerm ha hb T T') δ}
    (hm : ∀ x, 0 < m.ends.time x → x ∈ C) {Q : Family m.bundle Unit} (hQ1 : Q.metric () = 1)
    (hQ : Q.IsCylindrical m.ends) (hQt : m.IsTermOf (Q.term ()) (X.endTerm ha hb α β))
    (hQC : Q.IsWithin C)
    -- without the points
    {D : Set (Bifold X.atlas)} {j : OpenPartialHomeomorph O (Bifold X.atlas)}
    {T₀ : MetricFrame 𝓘(ℝ, Coord 4) O 4} {F₀ : QuaternionBundle T₀}
    {W₀ : F₀.Ends (Sum.elim (fun e => (hN e).slice.datum) fun _ : ι => N₀.datum)
      (Sum.elim (Sum.elim (fun _ => -1) fun _ => 1) fun _ => 1)}
    {p : Puncture W₀ m.ends j q D} (hj : ∀ y, j y = y) (hCD : Disjoint C D)
    {Q₀ : Family F₀ Unit} (hQ₀ : p.IsPulled Q₀ Q)
    -- all marked bundles
    {κ : Type} [Fintype κ] {d : κ → MarkedConnection X.atlas U₄ w₄}
    {hdα : ∀ k, X.left.IsAsymptotic (d k) α (Iic (-1))}
    {hdβ : ∀ k, X.right.IsAsymptotic (d k) β (Ici 2)}
    {n : ∀ k, (X.bifoldEnds ha hb (hdα k) (hdβ k)).Model X.isOriented hX (X.sliceTerm ha hb T T') δ}
    (hn : ∀ k, IsFilling q D m.ends j W₀ (n k) hm hm)
    (hd : ∀ k l, (d k).SameBundle (d l) → k = l)
    (hI : ∀ {c₁} {hα₁ : X.left.IsAsymptotic c₁ α (Iic (-1))}
      {hβ₁ : X.right.IsAsymptotic c₁ β (Ici 2)}
      {m₁ : (X.bifoldEnds ha hb hα₁ hβ₁).Model X.isOriented hX (X.sliceTerm ha hb T T') δ},
        IsFilling q D m.ends j W₀ m₁ hm hm → ∀ {I}, X.IsInstanton I → X.HasIndex I 0 →
          X.IsOn c₁ I → ∃ k, (d k).SameBundle c₁) (t) :
    HasEntries (toClass hT) (toClass hT') (∑ k, X.chainMapOn (d k)) fun x y =>
      (W₀.outerNumber (X.endGroup ha hb α β) Q₀ (X.endOrbits ha hb x y) t : ZMod 2) := by
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M
  have : SigmaCompactSpace (Bifold X.atlas) := inferInstanceAs (SigmaCompactSpace (ℝ × M))
  have hC := h.isMarkedRegion
  have hc := h.isConical_bundle haf hbf hT hT' hN hδ.le m
  have hr : Q.IsRegularBelow m.ends C univ 0 := X.isRegularBelow ha hb hX hg hα hβ hT hT'
    (hN (.inl 0)).isRegular (hN (.inr 0)).isRegular hδ h0 m hQ1 hQt hC.isClosed
      (fun _ => hC.mem_of_lt) hC.subset hQC
  have hi (k) : ((hn k).isRelative.ends m.ends hm).AreIsomorphic (n k).ends
      (X.endGroup ha hb α β) := (hn k).ends_eq ▸ areIsomorphic_refl
  obtain ⟨Q₁, hQ₁, hQ₁C, hQ₁c⟩ := p.exists_isPulled_of_isOpen (fun _ => h.isLink.term_eq_zero)
    hC.isClosed hCD hQC isOpen_univ (subset_univ D) fun l x _ => by rw [hQ1]; rfl
  replace hQ₁c := hQ₁c hQ
  have h1 (s) : W₀.outerNumber (X.endGroup ha hb α β) Q₀ s t =
      ModTwoSlice.totalNumber (N := fun e => (hN e).slice) m.ends (X.endGroup ha hb α β) Q
        hC.isClosed hm hQC (fun k => (hn k).isRelative) s := by
    refine (ModTwoSlice.orbitNumber_eq_of_forall_isConnection (P := Q₁)
      (MetricFrame.Stretch.ext (funext fun y => (hQ₀.metric_eq () y).trans
        (hQ₁.metric_eq () y).symm)) (fun A' hA' => funext fun y => ?_) _ _).trans
      (hc.outerNumber_eq_sum_of_nonempty hQ (X.isSlicewise_of_isTermOf haf hbf hδ.le hQt) hQC hCD
        hQ₁ hQ₁c (fun k => (hn k).nonempty_puncture) (fun k l => eq_of_areIsomorphic hC haf hbf m hm
          n hi hd) (fun {T₂ F₂} h₂ hp {x z} hz => ?_)
            (hc.finite_quotient_outer hν hj hCD hQ hr hQ₁ hQ₁c hQ₁C) s t)
    · obtain ⟨A, hA, hAA'⟩ := p.exists_isConnection_eq hA'
      rw [hQ₀.term_eq () hA hA' hAA', hQ₁.term_eq () hA hA' hAA']
    · refine exists_areIsomorphic hC haf hbf hT hT' hN hδ h0 m hQ1 hQt hQC hm n hi h₂
        (fun {c₁} hα₁ hβ₁ m₁ h3 => hI (m₁ := m₁) ?_) hz
      obtain ⟨rfl, h3⟩ := Sigma.mk.inj_iff.1 h3
      obtain ⟨rfl, h3⟩ := Sigma.mk.inj_iff.1 (eq_of_heq h3)
      exact ⟨h₂, eq_of_heq h3, hp⟩
  have h2 := hasEntries_totalNumber hC haf hbf hT hT' hN hδ h0 m hQ1 hQ hQt hQC hm n hi hg
  exact ⟨fun x y => (h2.apply_apply x y).trans (congrArg Int.cast (h1 _)).symm, h2.apply_eq_zero,
    h2.apply_apply_eq_zero⟩

end InstantonWeb.CylinderCobordism
