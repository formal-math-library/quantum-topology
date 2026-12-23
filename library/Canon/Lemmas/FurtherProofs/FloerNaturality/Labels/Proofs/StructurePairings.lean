/-
The pairings with a structure and with the label of its generators.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Labels.Proofs.SpinLabels

/-!
# Pairings with structures and with labels

The pairing with a `Spin^c` structure and the pairing with a class that labels a generator of the
structure agree on the maps to the circle that vanish along the circles of both handlebodies.  So
for related families of circles, guards for the one pairing are guards for the other one.

## Main results

* `FurtherProofs.FloerNaturality.IsChernFunction.eq_of_hasLabel`: the values agree.
* `FurtherProofs.FloerNaturality.AreGuarded.congr`: guards for two pairings.
-/

open Set Function HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis Bruschlinsky Manifold3
open Module
open FloerTheory.AbsoluteGrading FloerTheory.GradingAgreement FloerAnalysis.Isotopy
open FloerTheory.TriangleEdges (windingSpan_eq_of_areEquivalentFamilies)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.FloerNaturality

/-- The winding that is dual to a class, along circles `a` and dual ones `b`. -/
theorem exists_dualValue_eq {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    {d : ℕ} (a b : Fin d → C(Circle, S)) (u : H1 S) :
    ∃ L : H1 S →ₗ[ℤ] ℤ, ∀ κ, L κ = dualValue a b κ u :=
  ⟨∑ i, algebraicIntersection (a i) (b i) •
    (degree (b i) u • degree (a i) - degree (a i) u • degree (b i)), fun κ => by
      simp [dualValue, LinearMap.sum_apply]⟩

variable {X : BasedThreeManifold} {s : X.SpinClass} {B : AnalyticDiagram X.orientation}
  {χ χ' : C(B.Surface, AddCircle (1 : ℝ)) →+ ℝ}

/-- **The pairing with a structure** is that with a label of one of its generators, at maps that
vanish along the circles of the diagram. -/
theorem IsChernFunction.eq_of_hasLabel (hχ : IsChernFunction B.inclusion X.orientation s χ)
    (hd : 0 < B.genus + 1 - 1) {x : B.Generator} (hx : x ∈ B.spinGenerators s) {κ : H1 B.Surface}
    (hκ : HasLabel κ B.lower B.upper B.basepoint x.1) (hχ' : IsClassPairing χ' κ)
    {u : C(B.Surface, AddCircle (1 : ℝ))}
    (hl : ∀ L ∈ windingSpan (range (range ∘ B.lower)), L (angleClass u) = 0)
    (hu : ∀ L ∈ windingSpan (range (range ∘ B.upper)), L (angleClass u) = 0) : χ u = χ' u := by
  have hS : Surface.IsOfType B.Surface (B.genus + 1 - 1) 0 0 :=
    (AnalyticBridge.pointed B hd).isOfType
  have := hS.compactSpace
  have := hS.pathConnectedSpace
  have := hS.locallyPathConnectedSpace
  have ha : IsAttachingFamily B.lower B.basepoint := isAttachingFamily_of_isDiagramFamily
    (D := AnalyticBridge.pointed B hd) rfl (isDiagramFamily_lower _) (0 : Fin 1)
  have hb : IsAttachingFamily B.upper B.basepoint := isAttachingFamily_of_isDiagramFamily
    (D := AnalyticBridge.pointed B hd) rfl (isDiagramFamily_upper _) (0 : Fin 1)
  have hab : Crosses B.lower B.upper := (AnalyticBridge.pointed B hd).crosses
  obtain ⟨δ, hδ, hdual⟩ := GradingAgreement.exists_dual_system hS ha
  obtain ⟨Q, hQ, -, hn, hfin, hdim⟩ := exists_intersectionForm ℚ hS hdual ha hδ
  -- the winding dual to the map is a common one of the two handlebodies
  obtain ⟨L, hL⟩ := exists_dualValue_eq (fun i => circleMap (ha.1 i)) (fun i => circleMap (hδ.1 i))
    (angleClass u)
  have hQL : evalClass (angleClass u) = Q ((Int.castAddHom ℚ).toIntLinearMap ∘ₗ L) := by
    refine ((Q.toDual hn).symm_apply_eq.1 (LinearMap.ext fun κ => ?_))
    exact (toDual_symm_evalClass hdual ha hδ hQ hn hdim κ _).trans (congrArg Int.cast (hL κ).symm)
  have hdeg : ∀ {c : Fin (B.genus + 1 - 1) → Circle → B.Surface} (hc : IsAttachingFamily c
      B.basepoint), (∀ L ∈ windingSpan (range (range ∘ c)), L (angleClass u) = 0) →
        L ∈ windingSpan (range (range ∘ c)) := fun {c} hc h =>
    mem_windingSpan_of_dual hS hc hQ hn hdim hQL fun k => h _ (degree_mem_windingSpan
      (γ := circleMap (hc.1 k)) (hc.1 k).isEmbedding ⟨k, rfl⟩)
  obtain ⟨p, hp⟩ := exists_circleSum_eq (fun k => (ha.1 k).isEmbedding) (hdeg ha hl)
  obtain ⟨q, hq⟩ := exists_circleSum_eq (fun k => (hb.1 k).isEmbedding) (neg_mem (hdeg hb hu))
  -- a loop of discs with these turns
  obtain ⟨φ, hφ⟩ := FloerTheory.TriangleEdges.exists_loop_of_combination hS (by omega)
    ha.isCurveFamily hb.isCurveFamily x.2 (p := p) (q := q) fun u => by
      have h := LinearMap.congr_fun (hp.trans (neg_eq_iff_eq_neg.1 hq.symm)) (cls u)
      simpa [circleSum_cls, ← eq_neg_iff_add_eq_zero] using h
  obtain ⟨μ, hμ, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex ha.isCurveFamily
    hb.isCurveFamily hab φ
  obtain ⟨f, hf⟩ := exists_isDomain φ
  obtain ⟨w, h₁, h₂, -⟩ := hχ.exists_dual B.isDiagram.isPointed hS ha hb hab hQ hdim x.2 hx hμ hf
    (hφ f hf).1
  have e : χ u = χ w := eq_of_evalClass_eq hχ.eq_zero (by rw [hQL, h₂, hp])
  have e' := hκ φ μ f p ha.isCurveFamily.continuous hμ hf (hφ f hf).1
  rw [hp, hL] at e'
  rw [e, ← neg_neg (χ w), ← h₁, e', hχ'.apply hS hdual ha hδ u]

/-- The class of a combination of cuts vanishes along the circles of the cuts. -/
theorem apply_comboClass_eq_zero {S : Type} [TopologicalSpace S] {d : ℕ} {c : Fin d → Circle → S}
    {F : CutFamily S (Fin d)} (hF : F.union = circleSet c) (v : Fin d → ℤ) {L : H1 S →ₗ[ℤ] ℤ}
    (hL : L ∈ windingSpan (range (range ∘ c))) : L (angleClass (comboClass F v)) = 0 := by
  induction hL using Submodule.span_induction with
  | mem L hL =>
    obtain ⟨γ, -, ⟨k, hk⟩, rfl⟩ := hL
    exact degree_comboClass_self fun r => hF ▸ mem_iUnion.2 ⟨k, hk.ge (mem_range_self r)⟩
  | zero => rfl
  | add L L' _ _ h h' => rw [LinearMap.add_apply, h, h', add_zero]
  | smul n L _ h => rw [LinearMap.smul_apply, h, smul_zero]

section Guards

variable {E : PointedDiagram} {N : ℕ} {χ χ' : C(E.Surface, AddCircle (1 : ℝ)) →+ ℝ} {m : Fin E.k}
  {a₀ b₀ : CircleFamily E} {f : Flavour} {c : Fin N → CircleFamily E} {T T' : Set (Fin N)}

/-- **Guards for one pairing are guards for another one** that agrees with it at maps that vanish
along the circles of both sides. -/
theorem AreGuarded.congr (h : AreGuarded χ m f c T T')
    (ha : ∀ i ∈ T, AreEquivalentFamilies (E.w m) a₀ (c i))
    (hb : ∀ i ∈ T', AreEquivalentFamilies (E.w m) b₀ (c i))
    (hχ : ∀ u : C(E.Surface, AddCircle (1 : ℝ)),
      (∀ L ∈ windingSpan (range (range ∘ a₀)), L (angleClass u) = 0) →
      (∀ L ∈ windingSpan (range (range ∘ b₀)), L (angleClass u) = 0) → χ u = χ' u) :
    AreGuarded χ' m f c T T' := by
  obtain ⟨F, hF, hg⟩ := h
  have key : ∀ (n : Fin N → Fin E.d → ℤ) (e₀ : CircleFamily E),
      (∀ i, n i ≠ 0 → AreEquivalentFamilies (E.w m) e₀ (c i)) →
      ∀ L ∈ windingSpan (range (range ∘ e₀)), L (angleClass (cutClass F n)) = 0 :=
    fun n e₀ hn L hL => by
      rw [cutClass, AddMonoidHom.finsetSum_apply, map_sum, map_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [AddMonoidHom.comp_apply, Pi.evalAddMonoidHom_apply]
      by_cases h0 : n i = 0
      · rw [h0, map_zero, map_zero, map_zero]
      · exact apply_comboClass_eq_zero (hF i) _
          (windingSpan_eq_of_areEquivalentFamilies (hn i h0) ▸ hL)
  refine ⟨F, hF, fun q hq hU k hk hP hle => hg q hq hU k (hk.trans ?_) hP hle⟩
  refine congrArg (-·) (hχ _ (key _ a₀ fun i hi => ha i (mem_of_indicator_ne_zero hi))
    fun L hL => ?_).symm
  have h := key (Tᶜ.indicator q.1) b₀ (fun i hi => ?_) L hL
  · rwa [indicator_compl, map_sub, map_sub, map_sub, ← (mem_cutLifts.1 hq).1, angleClass_realClass,
      map_zero, zero_sub, neg_eq_zero] at h
  · have hi' : i ∉ T := mem_of_indicator_ne_zero hi
    rw [indicator_of_mem hi'] at hi
    exact hb i ((not_imp_comm.1 (hU i) hi).resolve_left hi')

end Guards

end FurtherProofs.FloerNaturality
