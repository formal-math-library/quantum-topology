/-
Regular solutions over an orbifold with given limits are instantons with these limits.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.ClassCharge
import Canon.Lemmas.FurtherProofs.Orbifold.Official.ExactLimits
import Canon.Lemmas.FurtherProofs.Webs.InstantonSolutions

/-!
# Instantons over foams with given limits

Over a cobordism with data of the instanton homology of webs let a regular solution over the
orbifold be close to given critical connections on the ends.  After a gauge transformation it is an
instanton of index zero which tends to these connections.

## Main results

* `InstantonWeb.CylinderCobordism.isRegular_read`: instantons as solutions with limits.
* `InstantonWeb.CylinderCobordism.exists_isInstanton_of_mem_near`: solutions as instantons.
-/

open scoped Manifold ContDiff
open Set GaugeAnalysis GaugeAnalysis.BifoldConnection FurtherProofs.Orbifold
open FurtherProofs.Orbifold.Official
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace InstantonWeb.CylinderCobordism

attribute [local instance] borel

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [ConnectedSpace M] {S U w S' U' w' : Set M}
  {a : FloerData (𝓡 3) S U w} {b : FloerData (𝓡 3) S' U' w'} {S₄ U₄ w₄ : Set (ℝ × M)}
  (X : CylinderCobordism a.metric a.perturbation b.metric b.perturbation S₄ U₄ w₄)
  {ha : ∀ i, Convex ℝ (a.atlas.domain i)} {hb : ∀ i, Convex ℝ (b.atlas.domain i)}
  {α : MarkedConnection a.atlas U w} {β : MarkedConnection b.atlas U' w'}
  {c : MarkedConnection X.atlas U₄ w₄}

local instance : BorelSpace M := ⟨rfl⟩

variable {hX : ∀ i, Convex ℝ (X.atlas.domain i)} {hα : X.left.IsAsymptotic c α (Iic (-1))}
  {hβ : X.right.IsAsymptotic c β (Ici 2)}
  {T : SliceTerm (markedSlice a.metric a.isOriented ha α).quaternions}
  {T' : SliceTerm (markedSlice b.metric b.isOriented hb β).quaternions} {δ : ℝ}

variable (hT : IsTermOf a.metric a.isOriented ha a.perturbation α.spin α.isConnection T)
  (hT' : IsTermOf b.metric b.isOriented hb b.perturbation β.spin β.isConnection T')
  (hTr : T.IsRegular) (hTr' : T'.IsRegular) (hδ : 0 < δ)
  (h0 : ∀ s ≤ δ, X.leftEnd.cutoff s = 0 ∧ X.leftEnd.bump s = 0 ∧
    X.rightEnd.cutoff s = 0 ∧ X.rightEnd.bump s = 0)
  (m : (X.bifoldEnds ha hb hα hβ).Model X.isOriented hX (X.sliceTerm ha hb T T') δ)
  {Q : Family m.bundle Unit} (hQ1 : Q.metric () = 1) (hQ : Q.IsCylindrical m.ends)
  (hQt : m.IsTermOf (Q.term ()) (X.endTerm ha hb α β)) {B : {B // c.bundle.IsConnection B}}
  {α₁ : {A // α.bundle.IsConnection A}} {β₁ : {A // β.bundle.IsConnection A}}
  {Y : ∀ e, {Y // (X.sliceTerm ha hb T T' e).IsCritical Y}}
  (hY : ∀ e, (Y e).1 = toForm (X.slices ha hb α β e).metric (X.slices ha hb α β e).convex_domain
    (X.endForm ha hb α β α₁.1 β₁.1 e - (X.slices ha hb α β e).form))
include hT hT' hTr hTr' hδ h0 hQ1 hQt hY

/-- **Instantons of index zero** are regular solutions over the orbifold with the same limits. -/
theorem isRegular_read (hg : X.IsGoodUpTo 0)
    (h : X.IsInstanton (c.withForm B, α.withForm α₁, β.withForm β₁))
    (hi : X.HasIndex (c.withForm B, α.withForm α₁, β.withForm β₁) 0) :
    ((Q.problem fun _ _ => ()).IsSolution ((), m.read (B.1 - m.form)) ∧
      (Q.problem fun _ _ => ()).IsRegular ((), m.read (B.1 - m.form))) ∧
      (m.ends.IsAsymptotic (m.read (B.1 - m.form)) fun e => (Y e).1) ∧
        m.read (B.1 - m.form) ∈ m.ends.withLimits fun e => ⟦Y e⟧ := by
  have h1 (e) : (X.slices ha hb α β e).bundle.IsConnection (X.endForm ha hb α β α₁.1 β₁.1 e) :=
    match e with | .inl _ => α₁.2 | .inr _ => β₁.2
  have h2 : (X.bifoldEnds ha hb hα hβ).TendsTo B.1 (X.endForm ha hb α β α₁.1 β₁.1) 1 :=
    (X.forall_isExpSmall_iff ha hb).2 ⟨h.2.2.1.2.2.2, h.2.2.2.1.2.2.2⟩
  refine ⟨⟨(X.isSolution_read_iff ha hb hX hα hβ hT hT' hδ h0 m hi.1 hQ1 hQt).2 h,
    (X.isRegular_read_iff ha hb hX hα hβ hT hT' hδ h0 m hi.1 hQ1 hQt hTr hTr').2
      ⟨hi, hg _ h 0 le_rfl hi⟩⟩, ?_, (m.read_mem_withLimits B.2 h1 hY one_pos h2).2⟩
  simp only [hY]
  exact m.isAsymptotic_read B.2 h1 one_pos h2

include hQ in
/-- **Regular solutions near given critical connections** over the orbifold are instantons of index
zero which tend to them, after a gauge transformation. -/
theorem exists_isInstanton_of_mem_near {A : Bifold X.atlas → FormSpace}
    (hA : (Q.problem fun _ _ => ()).IsSolution ((), A))
    (hr : (Q.problem fun _ _ => ()).IsRegular ((), A)) (hAY : A ∈ m.ends.near Y) : ∃ B,
      X.IsInstanton (c.withForm B, α.withForm α₁, β.withForm β₁) ∧
        X.HasIndex (c.withForm B, α.withForm α₁, β.withForm β₁) 0 ∧
          m.bundle.IsGaugeEquivalent A (m.read (B.1 - m.form)) := by
  have (e : Fin 1 ⊕ Fin 1) : ConnectedSpace (X.slices ha hb α β e).Space := match e with
    | .inl _ | .inr _ => inferInstanceAs (ConnectedSpace M)
  have h1 (e) : (X.slices ha hb α β e).bundle.IsConnection (X.endForm ha hb α β α₁.1 β₁.1 e) :=
    match e with | .inl _ => α₁.2 | .inr _ => β₁.2
  obtain ⟨u, hu, B, hB, hBA, h2⟩ := m.exists_tendsTo_of_mem_near (r := 1)
    (fun | .inl _ => hTr | .inr _ => hTr') hA.1.1 h1 hY hAY
      (hQ.isAdapted.exists_isSolutionAfter hA.1.1 hA.2) one_pos
  have h3 := (X.forall_isExpSmall_iff ha hb).1 h2
  have h4 : X.HasLimits (c.withForm ⟨B, hB⟩, α.withForm α₁, β.withForm β₁) :=
    ⟨(isCritical_toForm_iff _ _ _ α.isConnection hT α₁.2).1 (hY (.inl 0) ▸ (Y (.inl 0)).2),
      (isCritical_toForm_iff _ _ _ β.isConnection hT' β₁.2).1 (hY (.inr 0) ▸ (Y (.inr 0)).2),
      ⟨hα.1, hα.2.1, hα.2.2.1, h3.1⟩, hβ.1, hβ.2.1, hβ.2.2.1, h3.2⟩
  have h5 : m.bundle.theory.IsField (m.read (B - m.form)) :=
    ⟨m.isConnection_read (isOneForm_sub hB m.isConnection),
      (X.exists_read_mem_withLimits ha hb hX hα hβ hT hT' m h4).1⟩
  have h6 : m.bundle.IsGaugeEquivalent A (m.read (B - m.form)) := ⟨u, hu, hBA.symm⟩
  have hc := Theory.isCondition_of_subsingleton m.bundle.theory fun (_ : Unit) _ => ()
  exact ⟨⟨B, hB⟩, (X.isSolution_read_iff ha hb hX hα hβ hT hT' hδ h0 m h4 hQ1 hQt).1
    (Family.isSolution_of_isGaugeEquivalent hc hA h5 h6),
    ((X.isRegular_read_iff ha hb hX hα hβ hT hT' hδ h0 m h4 hQ1 hQt hTr hTr').1
      (hr.of_isGaugeEquivalent (Q.isGaugeInvariant_problem hc) hA.1 h5 h6)).1, h6⟩

end InstantonWeb.CylinderCobordism
