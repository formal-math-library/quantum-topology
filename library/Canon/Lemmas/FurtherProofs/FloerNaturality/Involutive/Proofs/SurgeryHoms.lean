/-
Chain maps along surgeries that keep the absolute degrees and commute with conjugation.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.FacedTowers.Proofs.FlippedRetracts
import Canon.Lemmas.FurtherProofs.FloerNaturality.Involutive.Proofs.CommonFaces
import Canon.Lemmas.FurtherProofs.FloerNaturality.Involutive.Proofs.SummandHoms
import Canon.Lemmas.FurtherProofs.FloerNaturality.Involutive.SpinC.Proofs.SelfConjugate
import Canon.Lemmas.FurtherProofs.FloerNaturality.Surgeries.Proofs.PairLoopModel
import Canon.Lemmas.FurtherProofs.InvolutiveCobordism.Proofs.HomologyCobordismCut

/-!
# Chain maps along surgeries

Surgeries on framed zero-spheres of an integral homology sphere, followed by as many surgeries on
framed knots, lead to a manifold without classes of degree one modulo two. Then the minus complex of
the homology sphere is a retract of that of the manifold, by morphisms that keep the absolute
degrees and commute with the conjugation involutions.

## Main results

* `FurtherProofs.FloerNaturality.exists_homs_of_surgeries`: the chain maps at self-conjugate
  structures.
-/

noncomputable section

open CategoryTheory Set Filter FloerAnalysis FurtherTheory.FloerNaturality
open AlgebraicTopology FurtherProofs.InvolutiveCobordism FurtherProofs.RibbonDiagrams
open FloerTheory.InvolutiveCobordism (conj_eq_self)
open FurtherProofs.DInvariant.FloerTheory.InvolutiveCobordism (isRationalHomologySphere)
open scoped Manifold ContDiff Topology

namespace FurtherProofs.FloerNaturality

variable {X M : BasedThreeManifold} {F : BasedSurface} {k : ℕ} {P Q R : BodyPair F}

/-- Morphisms of complexes over the field with two elements have order two. -/
theorem add_self_eq_zero {C C' : VariableComplex.{0, 0} (ZMod 2)} (χ : C ⟶ C') : χ + χ = 0 := by
  induction χ using Quotient.inductionOn
  exact congrArg (Quotient.mk _) (Subtype.ext (ZModModule.add_self _))

/-- An automorphism of the complex of a pair that is the conjugation involution if all vertices have
positive genus is the conjugation involution in any case. -/
theorem CommonDiagram.isConjugation_of_genus_pos (E : CommonDiagram X .minus P)
    {κ : (pairModel .minus).objAll P ⟶ (pairModel .minus).objAll P} (hκ : IsIso κ)
    (h : (∀ {s : X.SpinClass} (n : FloerVertex X .minus s), 0 < n.diagram.genus) →
      E.IsConjugation κ) : E.IsConjugation κ := by
  by_cases h0 : ∃ (s : X.SpinClass) (n : FloerVertex X .minus s), n.diagram.genus = 0
  · obtain ⟨s, n, hn⟩ := h0
    exact E.isConjugation_of_isIso hn κ
  · exact h fun n => Nat.pos_of_ne_zero fun hn => h0 ⟨_, n, hn⟩

section Chains

variable {deg : DegreeFamily} (hdeg : IsAbsoluteGrading deg)
  (hF : ∃ g, 2 ≤ g ∧ Surface.IsOfType F g 0 0) (h : BodyPair.IsNeckChain k P Q)
  (h' : BodyPair.IsChain k P R) (hQ : Q.IsTorsion) (hR : R.IsTorsion)
  (hw : ∀ L, ∃ L₁ ∈ R.lower.windings, ∃ L₂ ∈ R.upper.windings, ∃ N, L₁ + L₂ + (N + N) = L)
  (hX : Manifold3.IsIntegralHomologySphere (𝓡 3) X.carrier)
  (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier) (E : CommonDiagram X .minus Q)
  (E' : CommonDiagram M .minus R) (s : X.SpinClass) {t : M.SpinClass}
  (ht : ∀ t', SmoothEulerStructure.conj t' = t' ↔ t' = t)
include hdeg hF h h' hQ hR hw hX hM ht

/-- **Chain maps along chains of surgeries** when some manifold with a diagram on the surface is not
the three-sphere. -/
theorem exists_homs_of_genus_pos {Y : BasedThreeManifold} {P₀ : BodyPair F}
    (hY : Manifold3.IsRationalHomologySphere (𝓡 3) Y.carrier) (E₀ : CommonDiagram Y .minus P₀)
    {r : Y.SpinClass} (hr : SmoothEulerStructure.conj r = r)
    (hpos : ¬ ∃ n : FloerVertex Y .minus r, n.diagram.genus = 0) :
    ∃ (φ : vertexComplex (E.vertex s) ⟶ vertexComplex (E'.vertex t))
      (ψ : vertexComplex (E'.vertex t) ⟶ vertexComplex (E.vertex s)),
      IsLocalHom deg φ ∧ IsLocalHom deg ψ := by
  obtain ⟨Ms, hMs⟩ := DInvariant.FloerTheory.AbsoluteGrading.exists_isGradingFamily
  let N := pairSurgeryModel .minus
  obtain ⟨W, hW, hW'⟩ := eventually_smallSets.1 ((h.eventually N hF).and ((h'.eventually N hF).and
    (((Body.eventually_isIn Q.exists_lower).and (Body.eventually_isIn Q.exists_upper)).and
      ((Body.eventually_isIn R.exists_lower).and (Body.eventually_isIn R.exists_upper)))))
  obtain ⟨F', D, σ, O, u, v, p, q, p', q', U, s₀, hO, hf, hσ, hU, key⟩ :=
    E₀.exists_hasFaces hY hr (fun n => Nat.pos_of_ne_zero fun hn => hpos ⟨n, hn⟩)
      (K := (interior W)ᶜ) isOpen_interior.isClosed_compl
      fun hp => hp (mem_interior_iff_mem_nhds.2 hW)
  obtain ⟨h₁, h₂, ⟨h₃, h₄⟩, h₅, h₆⟩ := hW' Oᶜ ((compl_subset_comm.1 hO).trans interior_subset)
  rw [compl_compl] at h₁ h₂ h₃ h₄ h₅ h₆
  obtain ⟨hT, hB⟩ := (pairModel .minus).toBendTheory.commutes_and_birthsAgree fun P =>
    residuallyFinite_pairObj .minus _
  obtain ⟨G, G', κ, κ', hG, hq, hi, hi', hκ, hκ', h₇, h₈⟩ := hf.exists_retract hσ
    (towersAgree_pairModel .minus) hT hB hU
    (pairLoopModel (N := pairSurgeryModel .minus) fun _ => rfl).toLoopAction
    (ϑ := fun P => (pairMirrors .minus).all s₀ rfl)
    (fun h => upperHom_mirror s₀ rfl rfl h (h.turn.move s₀)) h₁ h₂ hQ hR add_self_eq_zero hw
  exact E.exists_homs_of_retract hdeg hMs hX hM E' hQ hR (κ := κ) (κ' := κ') hi
    (E.isConjugation_of_genus_pos hi fun h => key E (isRationalHomologySphere hX) h h₃ h₄ hκ)
    (E'.isConjugation_of_genus_pos hi' fun h => key E' hM h h₅ h₆ hκ') hG
    (hasShift_zero_of_isQuotient hMs hq hG hQ hR) h₇ h₈ s ht

/-- **Chain maps along chains of surgeries.** -/
theorem exists_homs_of_isChain :
    ∃ (φ : vertexComplex (E.vertex s) ⟶ vertexComplex (E'.vertex t))
      (ψ : vertexComplex (E'.vertex t) ⟶ vertexComplex (E.vertex s)),
      IsLocalHom deg φ ∧ IsLocalHom deg ψ := by
  by_cases h0 : ∃ n : FloerVertex X .minus s, n.diagram.genus = 0
  · by_cases h0' : ∃ n : FloerVertex M .minus t, n.diagram.genus = 0
    · obtain ⟨Ms, hMs⟩ := DInvariant.FloerTheory.AbsoluteGrading.exists_isGradingFamily
      let N := pairSurgeryModel .minus
      obtain ⟨U, h₁, h₂⟩ := ((h.eventually N hF).and (h'.eventually N hF)).exists
      obtain ⟨G, G', hG, hq⟩ := (pairLoopModel (N := N) fun _ => rfl).toLoopAction.exists_retract
        h₁ h₂ add_self_eq_zero hw
      obtain ⟨n, hn⟩ := h0
      obtain ⟨n', hn'⟩ := h0'
      exact E.exists_homs_of_retract hdeg hMs hX hM E' hQ hR inferInstance
        (E.isConjugation_of_isIso hn (𝟙 _)) (E'.isConjugation_of_isIso hn' (𝟙 _)) hG
        (hasShift_zero_of_isQuotient hMs hq hG hQ hR)
        ((Category.id_comp _).trans (Category.comp_id _).symm)
        ((Category.id_comp _).trans (Category.comp_id _).symm) s ht
    · exact exists_homs_of_genus_pos hdeg hF h h' hQ hR hw hX hM E E' s ht hM E' ((ht t).2 rfl) h0'
  · exact exists_homs_of_genus_pos hdeg hF h h' hQ hR hw hX hM E E' s ht
      (isRationalHomologySphere hX) E (conj_eq_self X hX s) h0

end Chains

/-- **Chain maps along surgeries** at self-conjugate structures. -/
theorem exists_homs_of_surgeries {deg : DegreeFamily} (hdeg : IsAbsoluteGrading deg)
    (hX : Manifold3.IsIntegralHomologySphere (𝓡 3) X.carrier)
    (hM : Subsingleton (singularCohomologyB (ZMod 2) M.carrier (ZMod 2) 1))
    {Z : BordismB.ClosedOrientedManifold 3}
    (h : IsSurgerySequence IsOneHandleSurgery k ⟨X.carrier, X.orientation⟩ Z)
    (h' : IsSurgerySequence IsTwoHandleSurgery k Z ⟨M.carrier, M.orientation⟩) (s : X.SpinClass)
    {t : M.SpinClass} (ht : SmoothEulerStructure.conj t = t) :
    ∃ (n : FloerVertex X .minus s) (m : FloerVertex M .minus t)
      (φ : vertexComplex n ⟶ vertexComplex m) (ψ : vertexComplex m ⟶ vertexComplex n),
      0 < n.diagram.genus ∧ 0 < m.diagram.genus ∧ IsLocalHom deg φ ∧ IsLocalHom deg ψ := by
  have hX' := isRationalHomologySphere hX
  have hM' := isRationalHomologySphere_of_modTwo ⟨M.carrier, M.orientation⟩ hM
  obtain ⟨D, hg, -⟩ := RationalGrading.exists_diagram X.orientation hX'
  obtain ⟨F, P, Q, R, S, E, hF, h, h', hS, hQ, hE, hR⟩ := exists_pairChains h h' hM
    (D := AnalyticBridge.pointed D hg) ⟨inferInstance, rfl, PointedDiagram.isDiagramOf_ofComplex
      D.isDiagram hg (fun _ _ => ⟨rfl, rfl⟩) fun _ => rfl⟩
  obtain ⟨m, d, hd, hl, hu⟩ := hQ.exists_isReadOn
  obtain ⟨E₁⟩ := nonempty_commonDiagram hX' hS.2.1 hS.2.2 hd hQ.isTorsion hl hu .minus
  obtain ⟨m', d', hd', hl', hu'⟩ := hR.exists_isReadOn
  obtain ⟨E₂⟩ := nonempty_commonDiagram hM' hE.2.1 hE.2.2 hd' hR.isTorsion hl' hu' .minus
  obtain ⟨φ, ψ, h₁⟩ := exists_homs_of_isChain hdeg hF h h' hQ.isTorsion hR.isTorsion
    (exists_add_add_eq hM hE hl' hu') hX hM' E₁ E₂ s fun t' =>
      ⟨fun h => (existsUnique_conj_eq_self M hM).unique h ht, fun h => h ▸ ht⟩
  exact ⟨E₁.vertex s, E₂.vertex t, φ, ψ, (E₁.isDiagramPair s).genus_pos,
    (E₂.isDiagramPair t).genus_pos, h₁⟩

end FurtherProofs.FloerNaturality

end
