/-
The homotopy law for the instantons on all marked bundles with given limits.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.CoveredRelatives
import Canon.Lemmas.FurtherProofs.Orbifold.Official.SameEnds
import Canon.Lemmas.FurtherProofs.Orbifold.Puncture.ChangedCones
import Canon.Lemmas.FurtherProofs.Webs.ClassTotals
import Canon.Lemmas.FurtherProofs.Webs.ConicalPoints
import Canon.Lemmas.FurtherProofs.Webs.CornerPairs
import Canon.Lemmas.FurtherProofs.Webs.HomotopyOn

/-!
# The homotopy law for the marked bundles with given limits

Two cobordisms have the same foam and the same ends, but other metrics, perturbations and charts.
Off the tetrahedral points of the foam their bifolds are isomorphic.  The marked bundles with given
limits which carry instantons of index zero are finite in number.  The sums of their maps of chains
are homotopic: the bundles fall into classes of bundles which are the same near the marked region,
and for each class the total numbers of solutions are homotopic.

## Main result

* `InstantonWeb.CylinderCobordism.exists_homotopy_sum`: **the homotopy law** for given limits.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set TopologicalSpace FurtherProofs.Orbifold FurtherProofs.Orbifold.Official
open FurtherProofs.Orbifold.OrbifoldSpace (Cover Move IsUniformized regular)

noncomputable section

namespace InstantonWeb.CylinderCobordism

attribute [local instance] borel

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [ConnectedSpace M]
  {S U w S' U' w' : Set M} {a : FloerData (𝓡 3) S U w} {b : FloerData (𝓡 3) S' U' w'}
  {S₄ U₄ w₄ : Set (ℝ × M)}
  {X Y : CylinderCobordism a.metric a.perturbation b.metric b.perturbation S₄ U₄ w₄}
  {ha : ∀ i, Convex ℝ (a.atlas.domain i)} {hb : ∀ i, Convex ℝ (b.atlas.domain i)}
  {hX : ∀ i, Convex ℝ (X.atlas.domain i)} {hY : ∀ i, Convex ℝ (Y.atlas.domain i)}
  {α : MarkedConnection a.atlas U w} {β : MarkedConnection b.atlas U' w'}

local instance : BorelSpace M := ⟨rfl⟩

section Class

variable {ι : Type} [Fintype ι] {N₀ : ModTwoSlice}
  [SimplyConnectedSpace (Cover (𝓡 3) N₀.datum.Slice)]
  {s₀ : Finset (Move (𝓡 3) N₀.datum.Slice)} {q : ι → Bifold X.atlas}
  {e : ι → OpenPartialHomeomorph (ℝ × N₀.datum.Slice) (Bifold X.atlas)} {r : ι → ℝ}
  {O : Opens (Bifold X.atlas)} {C : Set (Bifold X.atlas)} {q' : ι → Bifold Y.atlas}
  {e' : ι → OpenPartialHomeomorph (ℝ × N₀.datum.Slice) (Bifold Y.atlas)} {r' : ι → ℝ}
  {O' : Opens (Bifold Y.atlas)} {ν : ℕ}
  {T : SliceTerm (markedSlice a.metric a.isOriented ha α).quaternions}
  {T' : SliceTerm (markedSlice b.metric b.isOriented hb β).quaternions} {δ : ℝ}

omit [Fintype ι] [SimplyConnectedSpace (Cover (𝓡 3) N₀.datum.Slice)] in
/-- Bundles which are the same near the marked region are cones near the points. -/
private theorem IsConical.isConeAt_of_isRelative (h : X.IsConical hX N₀ q e r O C ν) (hδ : 0 ≤ δ)
    {c : MarkedConnection X.atlas U₄ w₄}
    {hα : X.left.IsAsymptotic c α (Iic (-1))} {hβ : X.right.IsAsymptotic c β (Ici 2)}
    (m : (X.bifoldEnds ha hb hα hβ).Model X.isOriented hX (X.sliceTerm ha hb T T') δ)
    {T₁ : MetricFrame 𝓘(ℝ, Coord 4) (Bifold X.atlas) 4} {F₁ : QuaternionBundle T₁}
    (hF : F₁.IsRelative m.bundle C) (i : ι) : F₁.IsConeAt N₀.datum (q i) (e i) (r i) := by
  have hC := h.isMarkedRegion
  obtain ⟨c₁, hα₁, hβ₁, m₁, h1⟩ := X.exists_model_eq ha hb hX hα hβ m hδ
    (fun _ => hC.mem_of_lt) hC.subset (fun _ => hC.mem_of_time_pos hδ m) hF
  have h2 := h.isConeAt m₁.isConnection m₁.isIsometry m₁.isBundleMap i
  obtain ⟨rfl, h1⟩ := Sigma.mk.inj_iff.1 h1
  obtain ⟨rfl, -⟩ := Sigma.mk.inj_iff.1 (eq_of_heq h1)
  exact h2

/-- The homotopy law for a class of related marked bundles. -/
private theorem exists_homotopy_of_areRelated
    (hs₀ : IsUniformized (univ : Set (Cover (𝓡 3) N₀.datum.Slice)) s₀)
    (haf : Official.IsFree a) (hbf : Official.IsFree b) (hXc : X.IsConical hX N₀ q e r O C 2)
    (hYc : Y.IsConical hY N₀ q' e' r' O' (identity Y.atlas X.atlas ⁻¹' C) 2)
    (hN₀ : IsSlight (𝓡 3) (regular : Set (Cover (𝓡 3) N₀.datum.Slice))ᶜ)
    (hq : ∀ i, identity Y.atlas X.atlas (q' i) = q i) (hg : X.IsGoodUpTo 0) (hg' : Y.IsGoodUpTo 0)
    (hT : IsTermOf a.metric a.isOriented ha a.perturbation α.spin α.isConnection T)
    (hT' : IsTermOf b.metric b.isOriented hb b.perturbation β.spin β.isConnection T')
    (hN : ∀ e, ((X.slices ha hb α β e).datum (X.sliceTerm ha hb T T' e)).IsRegularModTwo)
    (hδ : 0 < δ) (h0 : ∀ s ≤ δ + δ, X.leftEnd.cutoff s = 0 ∧
      X.leftEnd.bump s = 0 ∧ X.rightEnd.cutoff s = 0 ∧
        X.rightEnd.bump s = 0)
    (h0' : ∀ s ≤ δ + δ, Y.leftEnd.cutoff s = 0 ∧ Y.leftEnd.bump s = 0 ∧
      Y.rightEnd.cutoff s = 0 ∧ Y.rightEnd.bump s = 0)
    {c₀ : MarkedConnection X.atlas U₄ w₄} {d₀ : MarkedConnection Y.atlas U₄ w₄}
    (h₀ : ArePartners ha hb hX hY O' α β c₀ d₀)
    (m : (X.bifoldEnds ha hb h₀.left h₀.right).Model X.isOriented hX (X.sliceTerm ha hb T T') δ)
    (m' : (Y.bifoldEnds ha hb h₀.left' h₀.right').Model Y.isOriented hY (Y.sliceTerm ha hb T T') δ)
    {κ κ' : Type} [Fintype κ] [Fintype κ'] {c : κ → MarkedConnection X.atlas U₄ w₄}
    {d : κ' → MarkedConnection Y.atlas U₄ w₄}
    {hcα : ∀ i, X.left.IsAsymptotic (c i) α (Iic (-1))}
    {hcβ : ∀ i, X.right.IsAsymptotic (c i) β (Ici 2)}
    {hdα : ∀ i, Y.left.IsAsymptotic (d i) α (Iic (-1))}
    {hdβ : ∀ i, Y.right.IsAsymptotic (d i) β (Ici 2)}
    (m₁ : ∀ i, (X.bifoldEnds ha hb (hcα i) (hcβ i)).Model X.isOriented hX
      (X.sliceTerm ha hb T T') δ)
    (m₁' : ∀ i, (Y.bifoldEnds ha hb (hdα i) (hdβ i)).Model Y.isOriented hY
      (Y.sliceTerm ha hb T T') δ)
    (hr : ∀ i, (m₁ i).ends.AreRelated m.ends (X.endGroup ha hb α β) C)
    (hr' : ∀ i, (m₁' i).ends.AreRelated m'.ends (X.endGroup ha hb α β)
      (identity Y.atlas X.atlas ⁻¹' C))
    (hc : ∀ i k, (c i).SameBundle (c k) → i = k) (hd : ∀ i k, (d i).SameBundle (d k) → i = k)
    (hI : ∀ {c₁} (hα₁ : X.left.IsAsymptotic c₁ α (Iic (-1)))
      (hβ₁ : X.right.IsAsymptotic c₁ β (Ici 2))
      (m₁ : (X.bifoldEnds ha hb hα₁ hβ₁).Model X.isOriented hX (X.sliceTerm ha hb T T') δ),
        m₁.ends.AreRelated m.ends (X.endGroup ha hb α β) C →
          ∀ {I}, X.IsInstanton I → X.HasIndex I 0 → X.IsOn c₁ I → ∃ i, (c i).SameBundle c₁)
    (hI' : ∀ {d₁} (hα₁ : Y.left.IsAsymptotic d₁ α (Iic (-1)))
      (hβ₁ : Y.right.IsAsymptotic d₁ β (Ici 2))
      (m₁ : (Y.bifoldEnds ha hb hα₁ hβ₁).Model Y.isOriented hY (Y.sliceTerm ha hb T T') δ),
        m₁.ends.AreRelated m'.ends (X.endGroup ha hb α β) (identity Y.atlas X.atlas ⁻¹' C) →
          ∀ {I}, Y.IsInstanton I → Y.HasIndex I 0 → Y.IsOn d₁ I → ∃ i, (d i).SameBundle d₁) :
    ∃ H, ∑ i, X.chainMapOn (c i) + ∑ i, Y.chainMapOn (d i) =
      H ∘ₗ a.differential + b.differential ∘ₗ H := by
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M
  have : SigmaCompactSpace (Bifold X.atlas) := inferInstanceAs (SigmaCompactSpace (ℝ × M))
  have : SigmaCompactSpace (Bifold Y.atlas) := inferInstanceAs (SigmaCompactSpace (ℝ × M))
  have h1 (s : ℝ) (hs : s ≤ δ) := h0 s (hs.trans (le_add_of_nonneg_left hδ.le))
  have h1' (s : ℝ) (hs : s ≤ δ) := h0' s (hs.trans (le_add_of_nonneg_left hδ.le))
  have hC := hXc.isMarkedRegion
  have hC' := hYc.isMarkedRegion
  have hcone := hXc.isConical_bundle haf hbf hT hT' hN hδ.le m
  have hcone' := hYc.isConical_bundle haf hbf hT hT' hN hδ.le m'
  choose hW T₂ F₂ hF₂ hm₂ using hr
  choose hW' T₃ F₃ hF₃ hm₃ using hr'
  -- regular data
  obtain ⟨Q, hQ1, hQt, hQw, hQl, hQ⟩ := X.exists_isRegularDatum haf hbf hg h₀.left h₀.right hT hT'
    hN hδ hδ h0 m hC
  obtain ⟨Q', hQ1', hQt', hQw', hQl', hQ'⟩ := Y.exists_isRegularDatum haf hbf hg' h₀.left' h₀.right'
    hT hT' hN hδ hδ h0' m' hC'
  have h2 := areAllBundles hC haf hbf hT hT' hN hδ h1 m hQ1 hQt hQ.isRegularBelow.isWithin
    hcone.mem m₁ hm₂ hc hI
  have h2' := areAllBundles hC' haf hbf hT hT' hN hδ h1' m' hQ1' hQt' hQ'.isRegularBelow.isWithin
    hcone'.mem m₁' hm₃ hd hI'
  have h3 := hasEntries_totalNumber hC haf hbf hT hT' hN hδ h1 m hQ1 hQ.isCylindrical hQt
    hQ.isRegularBelow.isWithin hcone.mem m₁ hm₂ hg
  have h3' := hasEntries_totalNumber hC' haf hbf hT hT' hN hδ h1' m' hQ1' hQ'.isCylindrical hQt'
    hQ'.isRegularBelow.isWithin hcone'.mem m₁' hm₃ hg'
  refine X.exists_homotopy_of_hasEntries haf hbf hT hT' hN
    (n := fun s => ModTwoSlice.totalNumber (N := fun e => (hN e).slice) m.ends
      (X.endGroup ha hb α β) Q hC.isClosed hcone.mem hQ.isRegularBelow.isWithin hF₂ s)
    (n' := fun s => ModTwoSlice.totalNumber (N := fun e => (hN e).slice) m'.ends
      (Y.endGroup ha hb α β) Q' hC'.isClosed hcone'.mem hQ'.isRegularBelow.isWithin hF₃ s) h3 h3' ?_
  by_cases hne : ∀ e, Nonempty ((hN e).slice.datum.CriticalClass)
  swap
  · obtain ⟨e, he⟩ := not_forall.1 hne
    exact ⟨0, fun s => (he (s e).exists_rep.nonempty).elim⟩
  have hG := X.isSymmetryGroup_endGroup haf hbf hT hT'
  have hGd (e) : ((hN e).slice.datum).IsDetected (X.endGroup ha hb α β e) := by
    have h1 : ConnectedSpace (hN e).slice.datum.Slice := by
      rcases e with e | e <;> exact inferInstanceAs (ConnectedSpace M)
    have h2 : Finite (hN e).slice.datum.CriticalClass :=
      inferInstanceAs (Finite (hN e).slice.Generator)
    have h3 := hne e
    exact SliceDatum.IsSymmetryGroup.isDetected (N := (hN e).slice.datum)
      (isSlight_compl_regular (X.slices ha hb α β e).atlas) (hG e) le_rfl
  obtain ⟨hp, V, hV, hmul, hVe⟩ := h₀.exists_isCovered hδ.le m m'
  exact hcone.exists_orbitBoundary_eq_of_isCovered (N := fun e => (hN e).slice) hs₀ hcone'
    one_lt_two (fun e => isSlight_compl_regular (X.slices ha hb α β e).atlas) hN₀ hGd
    (fun i => hXc.isConeAt_of_isRelative hδ.le m (hF₂ i))
    (fun i => hYc.isConeAt_of_isRelative hδ.le m' (hF₃ i)) hδ hQ hQ1
    (X.isSlicewise_of_isTermOf haf hbf hδ.le hQt) hQw hQl hQ' hQ1'
    (Y.isSlicewise_of_isTermOf haf hbf hδ.le hQt') hQw' hQl' h2 h2' rfl rfl hq hp hV hmul hVe

end Class

/-- Finitely many marked connections with the same limits have models with the same frames, whose
bundles are isomorphic near each point. -/
private theorem exists_isRelative_models {κ : Type} [Nonempty κ]
    {c : κ → MarkedConnection X.atlas U₄ w₄}
    {T : SliceTerm (markedSlice a.metric a.isOriented ha α).quaternions}
    {T' : SliceTerm (markedSlice b.metric b.isOriented hb β).quaternions} {δ : ℝ}
    (hα : ∀ i, X.left.IsAsymptotic (c i) α (Iic (-1)))
    (hβ : ∀ i, X.right.IsAsymptotic (c i) β (Ici 2)) (hδ : 0 < δ) :
    ∃ m : ∀ i, (X.bifoldEnds ha hb (hα i) (hβ i)).Model X.isOriented hX (X.sliceTerm ha hb T T') δ,
      ∀ i k, (m i).bundle.IsRelative (m k).bundle ∅ := by
  obtain ⟨i₀⟩ := ‹Nonempty κ›
  obtain ⟨m₀, hm₀⟩ := (X.bifoldEnds ha hb (hα i₀) (hβ i₀)).exists_model_isRelative X.isOriented hX
    (X.sliceTerm ha hb T T') hδ (c i₀).isConnection
  choose m hm _ using fun i => hm₀ _ (X.bifoldEnds ha hb (hα i) (hβ i)).isPullBack _
    (c i).isConnection
  exact ⟨m, fun i k => ((hm i).trans (hm k).symm subset_rfl).mono (empty_subset _)⟩

/-- Marked connections on one marked bundle are related to the same ones. -/
private theorem areRelated_of_sameBundle {C : Set (Bifold X.atlas)} (hC : X.IsMarkedRegion C)
    (haf : Official.IsFree a) (hbf : Official.IsFree b) {c₁ c₂ c₃ : MarkedConnection X.atlas U₄ w₄}
    {T : SliceTerm (markedSlice a.metric a.isOriented ha α).quaternions}
    {T' : SliceTerm (markedSlice b.metric b.isOriented hb β).quaternions} {δ : ℝ}
    {hα₁ : X.left.IsAsymptotic c₁ α (Iic (-1))} {hβ₁ : X.right.IsAsymptotic c₁ β (Ici 2)}
    {hα₂ : X.left.IsAsymptotic c₂ α (Iic (-1))} {hβ₂ : X.right.IsAsymptotic c₂ β (Ici 2)}
    {hα₃ : X.left.IsAsymptotic c₃ α (Iic (-1))} {hβ₃ : X.right.IsAsymptotic c₃ β (Ici 2)}
    {m₁ : (X.bifoldEnds ha hb hα₁ hβ₁).Model X.isOriented hX (X.sliceTerm ha hb T T') δ}
    {m₂ : (X.bifoldEnds ha hb hα₂ hβ₂).Model X.isOriented hX (X.sliceTerm ha hb T T') δ}
    {m₃ : (X.bifoldEnds ha hb hα₃ hβ₃).Model X.isOriented hX (X.sliceTerm ha hb T T') δ}
    (hm : m₁.frame.IsIdentification m₃.frame (.refl _))
    (h : m₂.ends.AreRelated m₃.ends (X.endGroup ha hb α β) C) (hc : c₁.SameBundle c₂) :
    m₁.ends.AreRelated m₃.ends (X.endGroup ha hb α β) C := by
  obtain ⟨hW, T₁, F₁, h1, h2⟩ := h
  have h3 := (sameBundle_iff_areIsomorphic hC haf hbf m₁ m₂ ?_).1 hc
  · exact ⟨hW, T₁, F₁, h1, h2.trans h3.symm⟩
  · obtain ⟨U, b, hU, -⟩ := h2
    simpa using (hm.trans h1.isIdentification_frame.symm).trans
      (hU.isIdentification_frame fun _ _ => rfl)

section Points

variable {ι : Type} [Fintype ι] {N₀ : ModTwoSlice}
  [SimplyConnectedSpace (Cover (𝓡 3) N₀.datum.Slice)]
  {s₀ : Finset (Move (𝓡 3) N₀.datum.Slice)} {q : ι → Bifold X.atlas}
  {e : ι → OpenPartialHomeomorph (ℝ × N₀.datum.Slice) (Bifold X.atlas)} {r : ι → ℝ}
  {O : Opens (Bifold X.atlas)} {C : Set (Bifold X.atlas)} {q' : ι → Bifold Y.atlas}
  {e' : ι → OpenPartialHomeomorph (ℝ × N₀.datum.Slice) (Bifold Y.atlas)} {r' : ι → ℝ}
  {O' : Opens (Bifold Y.atlas)}

/-- **The homotopy law** for the marked bundles with given limits, over foams which are the same off
their tetrahedral points. -/
theorem exists_homotopy_sum
    (hs₀ : IsUniformized (univ : Set (Cover (𝓡 3) N₀.datum.Slice)) s₀)
    (haf : Official.IsFree a) (hbf : Official.IsFree b) (hXc : X.IsConical hX N₀ q e r O C 2)
    (hYc : Y.IsConical hY N₀ q' e' r' O' (identity Y.atlas X.atlas ⁻¹' C) 2)
    (hN₀ : IsSlight (𝓡 3) (regular : Set (Cover (𝓡 3) N₀.datum.Slice))ᶜ)
    (hq : ∀ i, identity Y.atlas X.atlas (q' i) = q i) (hg : X.IsGoodUpTo 0) (hg' : Y.IsGoodUpTo 0)
    {κ κ' : Type} [Fintype κ] [Fintype κ'] {c : κ ⊕ κ' → MarkedConnection X.atlas U₄ w₄}
    {d : κ ⊕ κ' → MarkedConnection Y.atlas U₄ w₄}
    (hcd : ∀ i, ArePartners ha hb hX hY O' α β (c i) (d i))
    (hc : ∀ i k, (c (.inl i)).SameBundle (c (.inl k)) → i = k)
    (hd : ∀ i k, (d (.inr i)).SameBundle (d (.inr k)) → i = k)
    (hI : ∀ {c₁}, X.left.IsAsymptotic c₁ α (Iic (-1)) → X.right.IsAsymptotic c₁ β (Ici 2) →
      ∀ {I}, X.IsInstanton I → X.HasIndex I 0 → X.IsOn c₁ I → ∃ i, (c (.inl i)).SameBundle c₁)
    (hI' : ∀ {d₁}, Y.left.IsAsymptotic d₁ α (Iic (-1)) → Y.right.IsAsymptotic d₁ β (Ici 2) →
      ∀ {I}, Y.IsInstanton I → Y.HasIndex I 0 → Y.IsOn d₁ I → ∃ i, (d (.inr i)).SameBundle d₁) :
    ∃ H, ∑ i, X.chainMapOn (c (.inl i)) + ∑ i, Y.chainMapOn (d (.inr i)) =
      H ∘ₗ a.differential + b.differential ∘ₗ H := by
  classical
  obtain hκ | _ := isEmpty_or_nonempty (κ ⊕ κ')
  · obtain ⟨_, _⟩ := isEmpty_sum.1 hκ
    exact ⟨0, by simp⟩
  obtain ⟨T, T', hT, hT', hN, δ₁, hδ₁, h1⟩ := X.exists_isTermOf ha hb α β
  obtain ⟨δ₂, hδ₂, h2⟩ := Y.exists_cutoff_eq_zero
  obtain ⟨δ, hδ, h3, h4⟩ : ∃ δ > 0, δ + δ ≤ δ₁ + δ₁ ∧ δ + δ ≤ δ₂ :=
    ⟨min δ₁ (δ₂ / 2), by positivity, add_le_add (min_le_left _ _) (min_le_left _ _),
      (add_le_add (min_le_right _ _) (min_le_right _ _)).trans_eq (add_halves _)⟩
  have hC := hXc.isMarkedRegion
  have hC' := hYc.isMarkedRegion
  obtain ⟨m, hm⟩ := exists_isRelative_models (ha := ha) (hb := hb) (hX := hX) (T := T)
    (T' := T') (fun i => (hcd i).left) (fun i => (hcd i).right) hδ
  obtain ⟨m', hm'⟩ := exists_isRelative_models (ha := ha) (hb := hb) (hX := hY) (T := T)
    (T' := T') (fun i => (hcd i).left') (fun i => (hcd i).right') hδ
  have hW (i) (x) (hx : 0 < (m i).ends.time x) : x ∈ C := hC.mem_of_time_pos hδ.le (m i) hx
  have hW' (i) (x) (hx : 0 < (m' i).ends.time x) : x ∈ identity Y.atlas X.atlas ⁻¹' C :=
    hC'.mem_of_time_pos hδ.le (m' i) hx
  -- the classes
  have hR (i k) : (m' i).ends.AreRelated (m' k).ends (X.endGroup ha hb α β)
      (identity Y.atlas X.atlas ⁻¹' C) ↔
        (m i).ends.AreRelated (m k).ends (X.endGroup ha hb α β) C := by
    obtain ⟨-, V, hV, hmul, hVe⟩ := (hcd k).exists_isCovered hδ.le (m k) (m' k)
    obtain ⟨-, V', hV', hmul', hVe'⟩ := (hcd i).exists_isCovered hδ.le (m i) (m' i)
    exact QuaternionBundle.Ends.areRelated_iff_of_isCovered (R := 0) rfl rfl O'.isOpen hV hV' hmul
      hmul' hVe hVe' (hm i k).isIdentification_frame (hm' i k).isIdentification_frame
      (fun x _ => (hm i k).exists_isBundleMap x) (fun x _ => (hm' i k).exists_isBundleMap x)
      hC.isClosed
      (fun x hx => (hYc.mem_iff x).2 fun i h => hYc.notMem i (h ▸ hx)) (hW k) (hW' k)
  let R : Setoid (κ ⊕ κ') := ⟨fun i k => (m i).ends.AreRelated (m k).ends (X.endGroup ha hb α β) C,
    fun i => QuaternionBundle.Ends.areRelated_refl (hW i),
    fun {i _} h => h.symm hC.isClosed (hW i), fun h h' => h.trans h' hC.isClosed⟩
  have key (x : Quotient R) : ∃ H, ∑ i with ⟦.inl i⟧ = x, X.chainMapOn (c (.inl i)) +
      ∑ i with ⟦.inr i⟧ = x, Y.chainMapOn (d (.inr i)) =
        H ∘ₗ a.differential + b.differential ∘ₗ H := by
    obtain ⟨l, rfl⟩ := Quotient.exists_rep x
    rw [Finset.sum_subtype (p := fun i => R (.inl i) l) _ fun i => by simp [Quotient.eq],
      Finset.sum_subtype (p := fun i => R (.inr i) l) _ fun i => by simp [Quotient.eq]]
    refine exists_homotopy_of_areRelated hs₀ haf hbf hXc hYc hN₀ hq hg hg' hT hT' hN hδ
      (fun s hs => h1 s (hs.trans h3)) (fun s hs => h2 s (hs.trans h4)) (hcd l) (m l) (m' l)
      (fun i : {i // R (.inl i) l} => m (.inl i)) (fun i : {i // R (.inr i) l} => m' (.inr i))
      (fun i => i.2) (fun i => (hR _ l).2 i.2) (fun i k h => Subtype.ext (hc i k h))
      (fun i k h => Subtype.ext (hd i k h))
      (fun {c₁} hα₁ hβ₁ m₁ h5 I h6 h7 h8 => ?_) fun {d₁} hα₁ hβ₁ m₁ h5 I h6 h7 h8 => ?_
    · obtain ⟨i, hi⟩ := hI hα₁ hβ₁ h6 h7 h8
      exact ⟨⟨i, areRelated_of_sameBundle hC haf hbf (hm _ l).isIdentification_frame h5 hi⟩, hi⟩
    · obtain ⟨i, hi⟩ := hI' hα₁ hβ₁ h6 h7 h8
      exact ⟨⟨i, (hR _ l).1
        (areRelated_of_sameBundle hC' haf hbf (hm' _ l).isIdentification_frame h5 hi)⟩, hi⟩
  choose H hH using key
  have := Fintype.ofFinite (Quotient R)
  refine ⟨∑ x, H x, ?_⟩
  rw [← Finset.sum_fiberwise _ fun i => (⟦.inl i⟧ : Quotient R),
    ← Finset.sum_fiberwise _ fun i => (⟦.inr i⟧ : Quotient R), ← Finset.sum_add_distrib,
    Finset.sum_congr rfl fun x _ => hH x, Finset.sum_add_distrib]
  exact LinearMap.ext fun x => by simp

end Points

end InstantonWeb.CylinderCobordism
