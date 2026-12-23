/-
The generators of one structure have one label.
-/
import Canon.Lemmas.FloerAnalysis.LINK.SpannedPotentials
import Canon.Lemmas.FurtherProofs.FloerNaturality.Labels.Proofs.CommonWindings
import Canon.Lemmas.FurtherProofs.FloerNaturality.Labels.Proofs.MovedLabels
import Canon.Lemmas.FurtherProofs.FloerNaturality.Readings.Proofs.Marking
import Canon.Lemmas.FurtherProofs.FloerNaturality.SpinReferences.Proofs.SpinSettings
import Canon.Lemmas.Topology.Bruschlinsky

/-!
# Labels of structures

On the diagrams with one embedded surface the generators of a `Spin^c` structure have one label.
The index of a loop of discs at a generator, less twice the multiplicity at the basepoint, is the
pairing of the structure with the class dual to the turns of the loop.  This class extends to the
manifold, so it vanishes along the circles of each diagram on the surface, and the turns lie in the
common windings of each of them.

## Main results

* `FurtherProofs.FloerNaturality.IsChernFunction.exists_dual`: the class dual to a loop.
* `FurtherProofs.FloerNaturality.exists_forall_hasLabel`: families of circles on one surface.
* `FurtherProofs.FloerNaturality.exists_spinLabel`: diagrams with one embedded surface.
-/

open Set Function HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis Bruschlinsky Manifold3
open Module
open FloerTheory.AbsoluteGrading FloerTheory.GradingAgreement FloerAnalysis.Isotopy
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.FloerNaturality

/-- A map to the circle has degree zero round the boundary of a disc in its domain. -/
private theorem degree_comp_eq_zero_of_disc {S : Type*} [TopologicalSpace S] (u : C(S, Circle))
    {c : C(Circle, S)} {D : C(Metric.closedBall (0 : ℂ) 1, S)}
    (h : ∀ (x : Metric.closedBall (0 : ℂ) 1) (v : Circle), (x : ℂ) = v → D x = c v) :
    Circle.degree (u.comp c) = 0 := by
  have : ContractibleSpace (Metric.closedBall (0 : ℂ) 1) :=
    (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, by simp⟩
  let e : C(Circle, Metric.closedBall (0 : ℂ) 1) :=
    ⟨fun v => ⟨v, mem_closedBall_zero_iff.2 (Circle.norm_coe v).le⟩,
      continuous_subtype_val.subtype_mk _⟩
  rw [show c = D.comp e from ContinuousMap.ext fun v => (h (e v) v rfl).symm]
  exact isNull_iff_degree_eq_zero.1 ((isNull_of_contractibleSpace (u.comp D)).comp e)

variable {X : BasedThreeManifold} {s : X.SpinClass} {B : AnalyticDiagram X.orientation}
  {χ : C(B.Surface, AddCircle (1 : ℝ)) →+ ℝ}

/-- **The class dual to a loop** of discs at a generator has the pairing of the loop as value, and
vanishes along circles that bound discs in the manifold. -/
theorem IsChernFunction.exists_dual (hχ : IsChernFunction B.inclusion X.orientation s χ) {n : ℕ}
    {a b : Fin (n + 1 - 1) → Circle → B.Surface} {z : B.Surface}
    (hD : IsPointedHeegaardDiagram n 1 B.lowerBody B.upperBody (fun i => B.inclusion ∘ a i)
      (fun i => B.inclusion ∘ b i) fun _ => B.inclusion z)
    (hS : Surface.IsOfType B.Surface (n + 1 - 1) 0 0) (ha : IsAttachingFamily a z)
    (hb : IsAttachingFamily b z) (hab : Crosses a b)
    {Q : LinearMap.BilinForm ℚ (H1 B.Surface →ₗ[ℤ] ℚ)} (hQ : IsIntersectionForm ℚ Q)
    [FiniteDimensional ℚ (H1 B.Surface →ₗ[ℤ] ℚ)]
    (hdim : finrank ℚ (H1 B.Surface →ₗ[ℤ] ℚ) = 2 * (n + 1 - 1))
    {x : SymmetricProductSpace B.Surface (n + 1 - 1)}
    (hx : x ∈ torus (range ∘ a) ∩ torus (range ∘ b))
    (hs : ∃ p, SymmetricProductSpace.mk p = x ∧ IsGeneratorSpinClass B.lowerBody B.upperBody
      (fun i => B.inclusion ∘ a i) (fun i => B.inclusion ∘ b i) (B.inclusion z)
      (B.inclusion ∘ p) s)
    {φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x x} {μ : ℤ} {f : B.Surface → ℤ}
    (hμ : IsMaslovIndex (range ∘ a) (range ∘ b) φ μ) (hf : IsDomain (range ∘ a) (range ∘ b) φ f)
    {p : Fin (n + 1 - 1) → ℤ} (hp : HasTurns a b f p) :
    ∃ u : C(B.Surface, AddCircle (1 : ℝ)), ((μ - 2 * f z : ℤ) : ℝ) = -χ u ∧
      evalClass (angleClass u) =
        Q ((Int.castAddHom ℚ).toIntLinearMap ∘ₗ circleSum a ha.isCurveFamily.continuous p) ∧
      ∀ c : C(Circle, B.Surface), (∃ F : C(Metric.closedBall (0 : ℂ) 1, X.carrier),
        ∀ (x : Metric.closedBall (0 : ℂ) 1) (v : Circle), (x : ℂ) = v → F x = B.inclusion (c v)) →
          degree c (angleClass u) = 0 := by
  have hC := B.isDiagram.complexStructure
  have := hS.compactSpace
  have := hS.connectedSpace
  have : LocallyConnectedSpace B.Surface := ChartedSpace.locallyConnectedSpace ℂ _
  have ha' := ha.isCurveFamily
  have hb' := hb.isCurveFamily
  obtain ⟨F, hF⟩ := exists_cutFamily_of_circles ha.1 ha.2.1
  obtain ⟨G, hG⟩ := exists_cutFamily_of_circles hb.1 hb.2.1
  have hFu : F.union = circleSet a := iUnion_congr hF
  have hGu : G.union = circleSet b := iUnion_congr hG
  obtain ⟨hP, hk⟩ := FloerTheory.TriangleEdges.hasChernPairing_loop hD X.orientation
    hC.contMDiff hC.isEmbedding hC.injective_mfderiv hC.range_eq ha' hb' hab
    (fun i => (ha.1 i).contMDiff.comp contMDiff_circleExp)
    (fun i => (hb.1 i).contMDiff.comp contMDiff_circleExp) hx hs hμ hf
  rw [← circleSet, ← circleSet, ← hFu, ← hGu] at hP
  have hX := exists_crossingCharts ha' hb' hab hFu hGu
  obtain ⟨v, u, L, hL, hv⟩ := exists_periodicLift_of_isPeriodicDomain (singleton_subset_iff.2
    fun h => h.elim (fun h => ha.2.2.2 (hFu ▸ h)) fun h => hb.2.2.2 (hGu ▸ h)) hP hX
  have hmem : ∀ {c : Fin (n + 1 - 1) → Circle → B.Surface}
      {U : CutFamily B.Surface (Fin (n + 1 - 1))}, U.union = circleSet c → ∀ q,
        B.inclusion q ∈ circleSet (fun i => B.inclusion ∘ c i) ↔ q ∈ U.union := fun e q => by
    rw [circleSet_comp, hC.isEmbedding.injective.mem_set_image, e]
  have hv' : ∀ q ∉ F.union ∪ G.union, liftValue F G v u L q =
      (extend B.inclusion (fun p => f p - f z) 0 (B.inclusion q) : ℤ) := fun q hq => by
    rw [hC.isEmbedding.injective.extend_apply, hv q hq]
  refine ⟨comboClass F v, (hχ.eq_of_lift hC.isEmbedding.continuous hC.range_eq (hmem hFu)
    (hmem hGu) hX hk hL hv').1, ?_, ?_⟩
  · refine (eval_comboClass hS ha hb' hab hFu hGu (fun w hw => hf.eventually_eq ha' hb' hw)
      (k := f z) (fun q hq => by rw [hv q hq]; push_cast; rfl) hp hQ hdim).trans
        (congrArg Q (LinearMap.ext fun y => ?_))
    simp [circleSum, LinearMap.sum_apply]
  · rintro c ⟨D, hD⟩
    obtain ⟨-, -, -, -, θ, -, -, -, hθ, hθ1, hd, -⟩ := hk
    obtain ⟨g, hg⟩ := hasSurfaceClass_of_hasCoefficient (SpinAdmissible.hasCoefficient_of_isDual
      hC.isEmbedding.continuous (fun x => hC.range_eq ▸ mem_range_self x) (hmem hFu) (hmem hGu) hX
      hθ.continuous hθ1 hd hL hv').1
    let Θ : C(X.carrier, Circle) := ⟨fun x => ⟨θ x, mem_sphere_zero_iff_norm.2 (hθ1 x)⟩,
      hθ.continuous.subtype_mk _⟩
    have h0 := degree_comp_eq_zero_of_disc Θ (D := D)
      (c := ⟨fun v => B.inclusion (c v), hC.isEmbedding.continuous.comp c.continuous⟩) hD
    have e : degree c (angleClass (realClass g + comboClass F (-v))) = 0 :=
      (degree_cls _ _).trans ((congrArg Circle.degree (ContinuousMap.ext fun w =>
        Subtype.ext (hg (c w)).symm)).trans h0)
    rwa [map_add, angleClass_realClass, zero_add, map_neg, map_neg, map_neg, neg_eq_zero] at e

/-- A function that vanishes at maps with a lift depends on the class of a map only. -/
theorem eq_of_evalClass_eq {S : Type} [TopologicalSpace S] [PathConnectedSpace S]
    [LocallyPathConnectedSpace S] {χ : C(S, AddCircle (1 : ℝ)) →+ ℝ} (hχ : ∀ g, χ (realClass g) = 0)
    {u u' : C(S, AddCircle (1 : ℝ))} (h : evalClass (angleClass u) = evalClass (angleClass u')) :
    χ u = χ u' := by
  have h0 : ∀ c : C(Circle, S), degree c (angleClass (u - u')) = 0 := fun c => by
    have := LinearMap.congr_fun h (circleClass ℚ c)
    rw [map_sub, map_sub, sub_eq_zero]
    exact Int.cast_injective (α := ℚ) this
  obtain ⟨F, hF⟩ := Link.isNull_of_forall_degree fun c => (degree_cls c _).symm.trans (h0 c)
  have e : u - u' = realClass ((2 * Real.pi)⁻¹ • F) := ContinuousMap.ext fun x =>
    AddCircle.injective_toCircle one_ne_zero ((hF x).trans (by
      rw [realClass_apply, AddCircle.toCircle_apply_mk, div_one]
      exact congrArg Circle.exp (mul_inv_cancel_left₀ Real.two_pi_pos.ne' (F x)).symm))
  rw [← sub_eq_zero, ← map_sub, e, hχ]

/-- **The generators of one structure have one label**, for all families of circles on the surface
of a diagram that give diagrams of the same splitting. -/
theorem exists_forall_hasLabel (hg : 0 < B.genus) (hne : (B.spinGenerators s).Nonempty) :
    ∃ κ : H1 B.Surface, ∀ {n : ℕ} {a b : Fin (n + 1 - 1) → Circle → B.Surface} {z : B.Surface},
      IsPointedHeegaardDiagram n 1 B.lowerBody B.upperBody (fun i => B.inclusion ∘ a i)
        (fun i => B.inclusion ∘ b i) (fun _ => B.inclusion z) →
      Surface.IsOfType B.Surface (n + 1 - 1) 0 0 → IsAttachingFamily a z → IsAttachingFamily b z →
      Crosses a b → ∀ x ∈ torus (range ∘ a) ∩ torus (range ∘ b),
        (∃ p, SymmetricProductSpace.mk p = x ∧ IsGeneratorSpinClass B.lowerBody B.upperBody
          (fun i => B.inclusion ∘ a i) (fun i => B.inclusion ∘ b i) (B.inclusion z)
          (B.inclusion ∘ p) s) → HasLabel κ a b z x := by
  obtain ⟨x₀, hx₀⟩ := hne
  have hd : 0 < B.genus + 1 - 1 := by omega
  obtain ⟨χ, hχ⟩ := exists_isChernFunction_inclusion B s
  have hS : Surface.IsOfType B.Surface (B.genus + 1 - 1) 0 0 :=
    (AnalyticBridge.pointed B hd).isOfType
  have := hS.compactSpace
  have := hS.pathConnectedSpace
  have := hS.locallyPathConnectedSpace
  have ha₀ : IsAttachingFamily B.lower B.basepoint := isAttachingFamily_of_isDiagramFamily
    (D := AnalyticBridge.pointed B hd) rfl (isDiagramFamily_lower _) (0 : Fin 1)
  have hb₀ : IsAttachingFamily B.upper B.basepoint := isAttachingFamily_of_isDiagramFamily
    (D := AnalyticBridge.pointed B hd) rfl (isDiagramFamily_upper _) (0 : Fin 1)
  have hab₀ : Crosses B.lower B.upper := (AnalyticBridge.pointed B hd).crosses
  obtain ⟨δ, hδ, hdual⟩ := GradingAgreement.exists_dual_system hS ha₀
  obtain ⟨Q, hQ, -, hn, hfin, hdim⟩ := exists_intersectionForm ℚ hS hdual ha₀ hδ
  have hD := B.isDiagram.isPointed
  set C := circleSum B.lower ha₀.isCurveFamily.continuous with hC
  have hadd : ∀ p q, C (p + q) = C p + C q := fun p q =>
    map_add (Fintype.linearCombination ℤ fun k =>
      degree ⟨B.lower k, ha₀.isCurveFamily.continuous k⟩) p q
  have key : ∀ p, C p ∈ windingSpan (range (range ∘ B.upper)) → ∃ (k : ℤ)
      (u : C(B.Surface, AddCircle (1 : ℝ))), (k : ℝ) = -χ u ∧
        evalClass (angleClass u) = Q ((Int.castAddHom ℚ).toIntLinearMap ∘ₗ C p) := fun p hp => by
    obtain ⟨q, hq⟩ := exists_circleSum_eq (fun k => (hb₀.1 k).isEmbedding) (neg_mem hp)
    obtain ⟨φ, hφ⟩ := FloerTheory.TriangleEdges.exists_loop_of_combination hS (by omega)
      ha₀.isCurveFamily hb₀.isCurveFamily x₀.2 (p := p) (q := q) fun u => by
        simpa [circleSum_cls, hC] using
          LinearMap.congr_fun ((add_comm _ _).trans (eq_neg_iff_add_eq_zero.1 hq)) (cls u)
    obtain ⟨μ, hμ, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex ha₀.isCurveFamily
      hb₀.isCurveFamily hab₀ φ
    obtain ⟨f, hf⟩ := exists_isDomain φ
    obtain ⟨u, h₁, h₂, -⟩ := hχ.exists_dual hD hS ha₀ hb₀ hab₀ hQ hdim x₀.2 hx₀ hμ hf (hφ f hf).1
    exact ⟨_, u, h₁, h₂⟩
  choose! k u hk hu using key
  obtain ⟨κ, hκ⟩ := exists_forall_circleSum_eq hS ha₀ hb₀ (c := k) fun p q hp hq => by
    have hpq : C (p + q) ∈ windingSpan (range (range ∘ B.upper)) := hadd p q ▸ add_mem hp hq
    have e : χ (u (p + q)) = χ (u p + u q) := eq_of_evalClass_eq hχ.eq_zero <| by
      rw [hu _ hpq, hadd, LinearMap.comp_add, map_add, map_add, ← hu _ hp, ← hu _ hq]
      exact LinearMap.ext fun φ => (map_add φ _ _).symm
    have := hk _ hpq
    rw [e, map_add, neg_add, ← hk _ hp, ← hk _ hq] at this
    exact_mod_cast this
  refine ⟨κ, fun {n a b z} hD hS' ha hb hab x hx hs φ μ f p hac hμ hf hp => ?_⟩
  obtain ⟨w, h₁, h₂, h₃⟩ := hχ.exists_dual hD hS' ha hb hab hQ
    (hdim.trans (by rw [hS.genus_unique hS'])) hx hs hμ hf hp
  -- the turns lie in the common windings of the diagram
  obtain ⟨q, hq⟩ := exists_circleSum_eq (fun k => (ha₀.1 k).isEmbedding)
    (mem_windingSpan_of_dual hS ha₀ hQ hn hdim h₂ fun i => by
      obtain ⟨F, hF, -, -, hFc⟩ := B.isDiagram.isPointed.lower_bounds i
      exact h₃ _ ⟨⟨F, hF.continuous⟩, hFc⟩)
  have hqb : C q ∈ windingSpan (range (range ∘ B.upper)) := by
    rw [show C q = _ from hq]
    refine mem_windingSpan_of_dual hS hb₀ hQ hn hdim h₂ fun i => ?_
    obtain ⟨F, hF, -, -, hFc⟩ := B.isDiagram.isPointed.upper_bounds i
    exact h₃ _ ⟨⟨F, hF.continuous⟩, hFc⟩
  have e : χ w = χ (u q) := eq_of_evalClass_eq hχ.eq_zero <| by
    rw [h₂, hu q hqb]
    exact congrArg (fun L => Q ((Int.castAddHom ℚ).toIntLinearMap ∘ₗ L)) hq.symm
  rw [← hq]
  refine Eq.trans ?_ (hκ q hqb).symm
  have := hk q hqb
  rw [← e, ← h₁] at this
  exact_mod_cast this.symm

/-- **The label of a structure** on one embedded surface: all generators of the structure of all
diagrams on it have the label. -/
theorem exists_spinLabel {D : AnalyticDiagram X.orientation} (hg : 0 < D.genus)
    (hne : (D.spinGenerators s).Nonempty) :
    ∃ κ : H1 D.Surface, ∀ (D' : AnalyticDiagram X.orientation) (h : C(D'.Surface, D.Surface)),
      (∀ p, D.inclusion (h p) = D'.inclusion p) → D'.lowerBody = D.lowerBody →
        ∀ x ∈ D'.spinGenerators s,
          HasLabel (pullback h κ) D'.lower D'.upper D'.basepoint x.1 := by
  obtain ⟨κ, hκ⟩ := exists_forall_hasLabel hg hne
  refine ⟨κ, fun D' h hh h₁ x ⟨q, hq, hqs⟩ => ?_⟩
  have h₂ : D'.upperBody = D.upperBody := by
    rw [← compl_inj_iff, ← MOV.interior_fst_eq D'.isDiagram.isPointed.isHeegaardSplitting,
      ← MOV.interior_fst_eq D.isDiagram.isPointed.isHeegaardSplitting, h₁]
  obtain ⟨ψ, -⟩ := exists_marking (B := D) (D := D') (by omega) h₁ h₂
  have hd : 0 < D'.genus + 1 - 1 := by
    rw [FloerTheory.TriangleEdges.genus_eq_of_homeomorph ψ.toHomeomorph]
    omega
  obtain ⟨φ, hφ, hφι⟩ := exists_marking (B := D') (D := D) hd h₁.symm h₂.symm
  have e : h = φ.toHomeomorph := ContinuousMap.ext fun p =>
    D.isDiagram.complexStructure.isEmbedding.injective ((hh p).trans (congrFun hφι p).symm)
  rw [e]
  refine (hasLabel_pushforward_iff (D := AnalyticBridge.pointed D' hd) φ hφ (0 : Fin 1) κ x).1 ?_
  set E := (AnalyticBridge.pointed D' hd).pushforward φ hφ with hE
  refine hκ (n := D'.genus) (a := E.lower) (b := E.upper) (z := E.w (0 : Fin 1)) ?_ E.isOfType
    (isAttachingFamily_of_isDiagramFamily (D := E) rfl (isDiagramFamily_lower E) (0 : Fin 1))
    (isAttachingFamily_of_isDiagramFamily (D := E) rfl (isDiagramFamily_upper E) (0 : Fin 1))
    E.crosses _ ((AnalyticBridge.pointed D' hd).pushGenerator φ hφ x).2 ⟨φ ∘ q, ?_, ?_⟩
  · have := D'.isDiagram.isPointed
    simp only [← hφι, h₁, h₂] at this
    exact this
  · exact (SymFamily.symmetricMap_mk φ q).symm.trans (congrArg (SymFamily.symmetricMap φ) hq)
  · simp only [← hφι, h₁, h₂] at hqs
    exact hqs

end FurtherProofs.FloerNaturality
