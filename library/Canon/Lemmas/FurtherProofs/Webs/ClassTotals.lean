/-
Instantons on classes of marked bundles over a cobordism of foams.
-/
import Canon.Lemmas.FurtherProofs.FoamMaps.JoinOn
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.Cylindrical
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.RelatedEnds
import Canon.Lemmas.FurtherProofs.Webs.ChainMapOn
import Canon.Lemmas.FurtherProofs.Webs.SameBundles

/-!
# Classes of marked bundles over a cobordism of foams

The marked bundles over a cobordism of foams which are the same near the marked region form a class.
If finitely many of them carry all instantons of index zero, then these are all bundles over the
orbifold with solutions of dimension zero, and the parts of the map of chains which belong to them
add up to the total number of solutions modulo automorphisms.

## Main results

* `InstantonWeb.CylinderCobordism.areAllBundles`: all bundles with solutions.
* `InstantonWeb.CylinderCobordism.hasEntries_totalNumber`: the numbers of instantons.
-/

open scoped Manifold ContDiff
open Set GaugeAnalysis FurtherProofs.Orbifold FurtherProofs.Orbifold.Official

noncomputable section

namespace InstantonWeb.CylinderCobordism

attribute [local instance] borel

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [ConnectedSpace M] {S U w S' U' w' : Set M}
  {a : FloerData (𝓡 3) S U w} {b : FloerData (𝓡 3) S' U' w'} {S₄ U₄ w₄ : Set (ℝ × M)}
  {X : CylinderCobordism a.metric a.perturbation b.metric b.perturbation S₄ U₄ w₄}
  {hX : ∀ i, Convex ℝ (X.atlas.domain i)}
  {ha : ∀ i, Convex ℝ (a.atlas.domain i)} {hb : ∀ i, Convex ℝ (b.atlas.domain i)}
  {α : MarkedConnection a.atlas U w} {β : MarkedConnection b.atlas U' w'}
  {c : MarkedConnection X.atlas U₄ w₄} {hα : X.left.IsAsymptotic c α (Iic (-1))}
  {hβ : X.right.IsAsymptotic c β (Ici 2)} {C : Set (Bifold X.atlas)}

local instance : BorelSpace M := ⟨rfl⟩

variable {T : SliceTerm (markedSlice a.metric a.isOriented ha α).quaternions}
  {T' : SliceTerm (markedSlice b.metric b.isOriented hb β).quaternions} {δ : ℝ}
  (hC : X.IsMarkedRegion C) (haf : Official.IsFree a) (hbf : Official.IsFree b)
  (hT : IsTermOf a.metric a.isOriented ha a.perturbation α.spin α.isConnection T)
  (hT' : IsTermOf b.metric b.isOriented hb b.perturbation β.spin β.isConnection T')
  (hN : ∀ e, ((X.slices ha hb α β e).datum (X.sliceTerm ha hb T T' e)).IsRegularModTwo)
  (hδ : 0 < δ) (h0 : ∀ s ≤ δ, X.leftEnd.cutoff s = 0 ∧ X.leftEnd.bump s = 0 ∧
    X.rightEnd.cutoff s = 0 ∧ X.rightEnd.bump s = 0)
  (m : (X.bifoldEnds ha hb hα hβ).Model X.isOriented hX (X.sliceTerm ha hb T T') δ)
  {Q : Family m.bundle Unit} (hQ1 : Q.metric () = 1) (hQ : Q.IsCylindrical m.ends)
  (hQt : m.IsTermOf (Q.term ()) (X.endTerm ha hb α β)) (hQC : Q.IsWithin C)
  (hCm : ∀ x, 0 < m.ends.time x → x ∈ C)
  {κ : Type} {d : κ → MarkedConnection X.atlas U₄ w₄}
  {hdα : ∀ i, X.left.IsAsymptotic (d i) α (Iic (-1))}
  {hdβ : ∀ i, X.right.IsAsymptotic (d i) β (Ici 2)}
  (m' : ∀ i, (X.bifoldEnds ha hb (hdα i) (hdβ i)).Model X.isOriented hX (X.sliceTerm ha hb T T') δ)
  {T₁ : κ → MetricFrame 𝓘(ℝ, Coord 4) (Bifold X.atlas) 4} {F₁ : ∀ i, QuaternionBundle (T₁ i)}
  {hF : ∀ i, (F₁ i).IsRelative m.bundle C}
  (hm : ∀ i, ((hF i).ends m.ends hCm).AreIsomorphic (m' i).ends (X.endGroup ha hb α β))

include hC haf hbf hm in
/-- Different marked bundles are not isomorphic over the orbifold. -/
theorem eq_of_areIsomorphic (hd : ∀ i j, (d i).SameBundle (d j) → i = j) {i j : κ}
    (h : ((hF i).ends m.ends hCm).AreIsomorphic ((hF j).ends m.ends hCm)
      (X.endGroup ha hb α β)) : i = j := by
  have h1 := (hm i).symm.trans (h.trans (hm j))
  have ⟨_, _, h2, _⟩ := id h1
  exact hd i j ((sameBundle_iff_areIsomorphic hC haf hbf (m' i) (m' j)
    (h2.isIdentification_frame fun _ _ => rfl)).2 h1)

include haf hbf hT hT' hN hδ h0 hQ1 hQt hm in
/-- **Bundles over the orbifold with solutions of dimension zero** are those of marked bundles with
instantons of index zero. -/
theorem exists_areIsomorphic {T₂ : MetricFrame 𝓘(ℝ, Coord 4) (Bifold X.atlas) 4}
    {F₂ : QuaternionBundle T₂} (h : F₂.IsRelative m.bundle C)
    (hI : ∀ {c₁} (hα₁ : X.left.IsAsymptotic c₁ α (Iic (-1)))
      (hβ₁ : X.right.IsAsymptotic c₁ β (Ici 2))
      (m₁ : (X.bifoldEnds ha hb hα₁ hβ₁).Model X.isOriented hX (X.sliceTerm ha hb T T') δ),
        (⟨m₁.frame, m₁.bundle, m₁.ends⟩ : (T₁ : MetricFrame 𝓘(ℝ, Coord 4) (Bifold X.atlas) 4) ×
          (F : QuaternionBundle T₁) × F.Ends (fun e => (X.slices ha hb α β e).datum
            (X.sliceTerm ha hb T T' e)) (Sum.elim (fun _ => -1) fun _ => 1)) =
              ⟨T₂, F₂, h.ends m.ends hCm⟩ →
          ∀ {I}, X.IsInstanton I → X.HasIndex I 0 → X.IsOn c₁ I → ∃ i, (d i).SameBundle c₁)
    {x z} (hz : z ∈ ((h.carryFamily hC.isClosed hQC).problem fun _ _ => ()).solutions
      ((h.ends m.ends hCm).ofDimension
        ((h.carryFamily hC.isClosed hQC).problem fun _ _ => ()) x 0)) :
    ∃ i, (h.ends m.ends hCm).AreIsomorphic ((hF i).ends m.ends hCm) (X.endGroup ha hb α β) := by
  obtain ⟨⟨⟩, A⟩ := z
  obtain ⟨hz, hx, hd⟩ := hz
  obtain ⟨c₁, hα₁, hβ₁, m₁, h1⟩ := X.exists_model_eq ha hb hX hα hβ m hδ.le
    (fun _ => hC.mem_of_lt) hC.subset hCm h
  obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.1 (id h1)
  obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.1 (eq_of_heq h2)
  have h2 := eq_of_heq h2
  have hTr := (hN (.inl 0)).isRegular
  have hTr' := (hN (.inr 0)).isRegular
  have hQ1' : (h.carryFamily hC.isClosed hQC).metric () = 1 :=
    congrArg h.isIdentification_frame.carryMetric hQ1
  have hQt' := hQt.carryFamily hδ.le hC.isClosed hQC hCm h h2
  have hC' := m₁.bundle.theory.isCondition_of_subsingleton fun (_ : Unit) _ => ()
  have hP := (h.carryFamily hC.isClosed hQC).isGaugeInvariant_problem hC'
  have hx : A ∈ m₁.ends.withLimits x := by
    rw [h2]
    exact hx
  obtain ⟨B, α₁, β₁, h3, hAB, -⟩ := X.exists_hasLimits ha hb hT hT' hTr hTr' hδ.le m₁ hQt'
    ((Family.isSolution_problem_iff _ fun x => by rw [hQ1']; rfl).1 hz).1 hx
  have h4 : m₁.bundle.theory.IsField (m₁.read (B.1 - m₁.form)) :=
    ⟨m₁.isConnection_read (isOneForm_sub B.2 m₁.isConnection),
      (X.exists_read_mem_withLimits ha hb hX hα₁ hβ₁ hT hT' m₁ h3).1⟩
  have h5 := (X.isSolution_read_iff ha hb hX hα₁ hβ₁ hT hT' hδ h0 m₁ h3 hQ1' hQt').1
    (Family.isSolution_of_isGaugeEquivalent hC' hz h4 hAB)
  have h6 := (X.hasIndex_withForm_iff ha hb hX hα₁ hβ₁ hT hT' hTr hTr' hδ h0 m₁ hQ1' hQt' h3).2
    (.of_isGaugeEquivalent hP hz.isField h4 hAB hd)
  obtain ⟨i, hi⟩ := hI hα₁ hβ₁ m₁ h1 h5 h6 (MarkedConnection.SameBundle.refl c₁)
  have ⟨_, _, h7, _⟩ := hm i
  have h8 := (h7.isIdentification_frame fun _ _ => rfl).symm.trans
    ((hF i).isIdentification_frame.trans h.isIdentification_frame.symm)
  have h9 := (sameBundle_iff_areIsomorphic hC haf hbf (m' i) m₁ (by simpa using h8)).1 hi
  have h10 := h9.symm.trans (hm i).symm
  rw [h2] at h10
  exact ⟨i, h10⟩

include haf hbf hT hT' hδ h0 hQ1 hQt hm in
/-- **Marked bundles which carry all instantons** of index zero are all bundles over the orbifold
with solutions of dimension zero. -/
theorem areAllBundles (hd : ∀ i j, (d i).SameBundle (d j) → i = j)
    (hI : ∀ {c₁} (hα₁ : X.left.IsAsymptotic c₁ α (Iic (-1)))
      (hβ₁ : X.right.IsAsymptotic c₁ β (Ici 2))
      (m₁ : (X.bifoldEnds ha hb hα₁ hβ₁).Model X.isOriented hX (X.sliceTerm ha hb T T') δ),
        m₁.ends.AreRelated m.ends (X.endGroup ha hb α β) C →
          ∀ {I}, X.IsInstanton I → X.HasIndex I 0 → X.IsOn c₁ I → ∃ i, (d i).SameBundle c₁) :
    ModTwoSlice.AreAllBundles (N := fun e => (hN e).slice) m.ends (X.endGroup ha hb α β) Q
      hC.isClosed hCm hQC hF where
  eq_of_areIsomorphic := eq_of_areIsomorphic hC haf hbf m hCm m' hm hd
  exists_areIsomorphic h _ _ := exists_areIsomorphic hC haf hbf hT hT' hN hδ h0 m hQ1 hQt hQC hCm m'
    hm h fun hα₁ hβ₁ m₁ h2 => hI hα₁ hβ₁ m₁ <| by
      obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.1 h2
      obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.1 (eq_of_heq h2)
      exact ⟨hCm, _, _, h, eq_of_heq h2 ▸ QuaternionBundle.Ends.areIsomorphic_refl⟩

include haf hbf hN hδ h0 hQ1 hQ hQt in
/-- The instantons on one bundle. -/
private theorem hasEntries_of_isRelative (hg : X.IsGoodUpTo 0) {e : MarkedConnection X.atlas U₄ w₄}
    {heα : X.left.IsAsymptotic e α (Iic (-1))} {heβ : X.right.IsAsymptotic e β (Ici 2)}
    (m₀ : (X.bifoldEnds ha hb heα heβ).Model X.isOriented hX (X.sliceTerm ha hb T T') δ)
    {T₀ : MetricFrame 𝓘(ℝ, Coord 4) (Bifold X.atlas) 4} {F₀ : QuaternionBundle T₀}
    (hF₀ : F₀.IsRelative m.bundle C)
    (hm₀ : (hF₀.ends m.ends hCm).AreIsomorphic m₀.ends (X.endGroup ha hb α β)) :
    HasEntries (toClass hT) (toClass hT') (X.chainMapOn e) fun x y =>
      (F₀.orbitNumber ((hF₀.ends m.ends hCm).symmetries (X.endGroup ha hb α β))
        ((hF₀.carryFamily hC.isClosed hQC).problem fun _ _ => ())
          {z | z.2 ∈ (hF₀.ends m.ends hCm).withOrbits (X.endGroup ha hb α β)
            (X.endOrbits ha hb x y)} 1 : ZMod 2) := by
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M
  obtain ⟨c₁, hα₁, hβ₁, m₁, h2⟩ := X.exists_model_eq ha hb hX hα hβ m hδ.le
    (fun _ => hC.mem_of_lt) hC.subset hCm hF₀
  obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.1 h2
  obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.1 (eq_of_heq h2)
  have h2 := eq_of_heq h2
  rw [← h2] at hm₀ ⊢
  have ⟨_, _, h3, _⟩ := hm₀
  have h4 := (sameBundle_iff_areIsomorphic hC haf hbf m₁ m₀
    (h3.isIdentification_frame fun _ _ => rfl)).2 hm₀
  have h5 (I : X.Triple) : X.IsOn e I ↔ X.IsOn c₁ I := ⟨h4.trans, h4.symm.trans⟩
  have h6 : X.chainMapOn e = X.chainMapOn c₁ := by simp only [chainMapOn, h5]
  rw [h6]
  exact X.hasEntries_chainMapOn hα₁ hβ₁ hC.exists_motion hT hT' hN hδ h0 m₁
    (congrArg hF₀.isIdentification_frame.carryMetric hQ1)
      (h2 ▸ hQ.carry_of_isRelative hF₀ hC.isClosed hQC hCm)
        (hQt.carryFamily hδ.le hC.isClosed hQC hCm hF₀ h2) haf hbf hg

include haf hbf hδ h0 hQ1 hQ hQt hm in
/-- **The instantons on a class of marked bundles** are counted by the total number of solutions
modulo automorphisms. -/
theorem hasEntries_totalNumber [Fintype κ] (hg : X.IsGoodUpTo 0) :
    HasEntries (toClass hT) (toClass hT') (∑ i, X.chainMapOn (d i)) fun x y =>
      (ModTwoSlice.totalNumber (N := fun e => (hN e).slice) m.ends (X.endGroup ha hb α β) Q
        hC.isClosed hCm hQC hF (X.endOrbits ha hb x y) : ZMod 2) := by
  have h1 (i : κ) := hasEntries_of_isRelative hC haf hbf hT hT' hN hδ h0 m hQ1 hQ hQt hQC hCm hg
    (m' i) (hF i) (hm i)
  simp only [ModTwoSlice.totalNumber, Int.cast_sum]
  refine ⟨fun x y => ?_, fun hx => ?_, fun a y hy => ?_⟩
  · rw [LinearMap.sum_apply, Finsupp.finsetSum_apply]
    exact Finset.sum_congr rfl fun i _ => (h1 i).apply_apply x y
  · rw [LinearMap.sum_apply]
    exact Finset.sum_eq_zero fun i _ => (h1 i).apply_eq_zero hx
  · rw [LinearMap.sum_apply, Finsupp.finsetSum_apply]
    exact Finset.sum_eq_zero fun i _ => (h1 i).apply_apply_eq_zero a hy

end InstantonWeb.CylinderCobordism
