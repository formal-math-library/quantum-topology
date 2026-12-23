/-
Lemmas only: stabilisations with long necks join the windows.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.JoinedWindows
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.Proofs.SignedStabilisation
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.Windows
import Canon.Lemmas.FurtherProofs.ContactClass.Subpage.AppendedMiddles

/-!
# Stabilisations join the windows

At a disc with long necks to vertices of some kind, where the windows absorb, a stabilisation is a
move over the integers to one of them that joins the windows at the two vertices.

## Main results

* `FurtherProofs.ContactClass.exists_joinsWindows_of_hasLongNecks`: the vertex at the other end.
* `FurtherProofs.ContactClass.HasPage.isAbsorbing`: the middles of the strips of a page absorb.
* `FurtherProofs.ContactClass.HasPage.exists_joinsWindows`: stabilisations off a page.
-/

open FarFloer.ContactIndependence Set FloerAnalysis HeegaardFloer OrderDual StatementNotions
open FloerAnalysis.AnalyticBridge (pointed)
open FloerAnalysis.Contact (closedStrip)
open FurtherProofs.FloerNaturality (HasLongNecks)
open scoped Polynomial

noncomputable section

namespace FurtherProofs.ContactClass

variable {X : BasedThreeManifold} {s : X.SpinClass} {κ : Type*}

/-- **Stabilisations join the windows.**  Windows on the circles of a vertex `m` are joined to those
at one of the vertices that long necks lead to, if they absorb at all of them. -/
theorem exists_joinsWindows_of_hasLongNecks {m : FloerVertex X Flavour.hat s}
    {z : OpenPartialHomeomorph m.diagram.Surface ℂ} {P : FloerVertex X Flavour.hat s → Prop}
    (hg : 0 < m.diagram.genus) (h : HasLongNecks m z P) {W : κ → Set X.carrier}
    (hW : ∀ j, W j ⊆ m.diagram.inclusion ''
      ((⋃ i, range (m.diagram.lower i)) ∪ ⋃ i, range (m.diagram.upper i)))
    (habs : ∀ m', P m' → ∀ J : Set κ,
      IsAbsorbing m'.diagram (meeting m'.diagram fun j : J => W j)) :
    ∃ m', P m' ∧ JoinsWindows (windows W m) (windows W m') := by
  obtain ⟨m', K, ε, J', hP, hK, hlong, hl, hr⟩ := exists_isSignedStabilisationMap hg h
  obtain ⟨-, -, -, -, hadm, -⟩ := h
  have hmono : ∀ n : FloerVertex X Flavour.hat s, Monotone fun J : (Set κ)ᵒᵈ =>
      meeting n.diagram fun j : (ofDual J : Set κ) => W j := fun n _ _ h _ hx j => hx ⟨j, h j.2⟩
  have hTT : ∀ (J : (Set κ)ᵒᵈ) (x : m.diagram.Generator) (y : m'.diagram.Generator),
      (∀ q ∈ (⋃ i, range (m.diagram.lower i)) ∪ ⋃ i, range (m.diagram.upper i),
        q ∈ SymmetricProductSpace.points x.1 ↔ ∃ q' ∈ SymmetricProductSpace.points y.1,
          m'.diagram.inclusion q' = m.diagram.inclusion q) →
      (x ∈ meeting m.diagram (fun j : (ofDual J : Set κ) => W j) ↔
        y ∈ meeting m'.diagram fun j : (ofDual J : Set κ) => W j) := by
    refine fun J x y hxy => forall_congr' fun j => ⟨?_, ?_⟩
    · rintro ⟨q, hq, hqW⟩
      obtain ⟨p, hp, hpq⟩ := hW j hqW
      obtain rfl := m.diagram.isDiagram.complexStructure.isEmbedding.injective hpq
      obtain ⟨q', hq', h'⟩ := (hxy p hp).1 hq
      exact ⟨q', hq', h' ▸ hqW⟩
    · rintro ⟨q', hq', hqW⟩
      obtain ⟨q, hq, hqq⟩ := hW j hqW
      exact ⟨q, (hxy q hq).2 ⟨q', hq', hqq.symm⟩, hqq ▸ hqW⟩
  have step : ∀ {o o'} {σ : integralGroup m o ≃ₗ[ℤ[X]] m'.diagram.integralHomology o' J' .hat
      (m'.diagram.spinGenerators s)} {c : m'.diagram.integralHomology o' J' .hat
        (m'.diagram.spinGenerators s) ≃ₗ[ℤ[X]] integralGroup m' o'},
      IsSignedStabilisationMap K ε J' o o' σ.toLinearMap →
      IsSignedStripCount o' J' m'.path c.toLinearMap → IsSignedStepMap m m' o o' (σ.trans c) :=
    fun hσ hc => .stabilisation K hadm hK ε J' (let ⟨hg, hε, h, hp, _⟩ := hσ; ⟨hg, hε, h, hp⟩) hlong
      _ hσ _ hc _ rfl
  refine ⟨m', hP, fun o => ?_, fun o' => ?_⟩
  · obtain ⟨o', σ, c, hσ, hc, hT⟩ := hl o
    exact ⟨o', σ.trans c, .single (step hσ hc),
      hT (hmono m) (hmono m') (fun J => habs m' hP _) hTT⟩
  · obtain ⟨o, σ, c, hσ, hc, hT⟩ := hr o'
    exact ⟨o, (σ.trans c).symm, .single (.symm _ (step hσ hc)),
      (hT (hmono m) (hmono m') (fun J => habs m' hP _) hTT).symm⟩

section Page

variable {D : AnalyticDiagram X.orientation} {Q : Set X.carrier} {G : κ → ℂ → X.carrier}

/-- **The middles absorb**: no domain leaves the generators through the middles of given strips of a
page. -/
theorem HasPage.isAbsorbing (h : HasPage D Q G) (J : Set κ) :
    IsAbsorbing D (meeting D fun k : J => {G k (1 / 2)}) := by
  classical
  intro x y φ f hf hf0 hfz hx k
  obtain ⟨a, b, j, F, ha, hb, -, hF, hP⟩ := h.exists_isPage
  have hd := Fin.pos (j k)
  have hA : ⋃ k, range (D.lower k) = ⋃ k, a k := by
    rw [← sUnion_range a, ha, sUnion_range]
    rfl
  have hB : ⋃ k, range (D.upper k) = ⋃ k, b k := by
    rw [← sUnion_range b, hb, sUnion_range]
    rfl
  have hcor : DomainBoundary.HasCorners (⋃ k, range (D.lower k)) (⋃ k, range (D.upper k)) f
      x.1 y.1 := hf.hasCorners (pointed D hd).isCurveFamily_lower
    (pointed D hd).isCurveFamily_upper (pointed D hd).crosses
  have hreg : ∀ p ∉ (⋃ k, range (D.lower k)) ∪ ⋃ k, range (D.upper k),
      ∀ q ∈ connectedComponentIn ((⋃ k, range (D.lower k)) ∪ ⋃ k, range (D.upper k))ᶜ p,
        f q = f p := fun p hp q hq => hf.eq_of_mem_connectedComponentIn
    (fun i => ((pointed D hd).isClosed_circles i).1)
    (fun i => ((pointed D hd).isClosed_circles i).2) hp hq
  have h0 : ∀ p ∉ (⋃ k, range (D.lower k)) ∪ ⋃ k, range (D.upper k), 0 ≤ f p := hf0
  rw [hA, hB] at hcor hreg h0
  obtain ⟨p, hp, hpk⟩ := hx k
  have hhalf : (1 / 2 : ℂ) ∈ closedStrip := by norm_num [closedStrip]
  obtain rfl : p = F (j k) (1 / 2) :=
    D.isDiagram.complexStructure.isEmbedding.injective (Eq.trans hpk (hF k _ hhalf).symm)
  exact ⟨_, Multiset.count_pos.1 ((Multiset.count_pos.2 hp).trans_le
    (hP.count_le hreg hcor h0 hfz (mem_range_self (k : κ)))), hF k _ hhalf⟩

/-- **Stabilisations off a page join the middles** of its strips. -/
theorem HasPage.exists_joinsWindows {m : FloerVertex X Flavour.hat s}
    {z : OpenPartialHomeomorph m.diagram.Surface ℂ} {P : FloerVertex X Flavour.hat s → Prop}
    (hm : HasPage m.diagram Q G) (hg : 0 < m.diagram.genus) (h : HasLongNecks m z P)
    (hP : ∀ m', P m' → HasPage m'.diagram Q G) :
    ∃ m', P m' ∧ JoinsWindows (windows (fun k => {G k (1 / 2)}) m)
      (windows (fun k => {G k (1 / 2)}) m') :=
  exists_joinsWindows_of_hasLongNecks hg h
    (fun j => singleton_subset_iff.2 (hm.exists_middle j)) fun m' hm' => (hP m' hm').isAbsorbing

end Page

end FurtherProofs.ContactClass

end
