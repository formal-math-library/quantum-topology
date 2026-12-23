/-
Admissible diagrams on one embedded surface are guarded settings.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.SpinReferences.Proofs.MultiLifts
import Canon.Lemmas.FurtherProofs.FloerNaturality.SpinReferences.Proofs.SpinSystem
import Canon.Lemmas.FurtherProofs.FloerNaturality.TopConstant.Proofs.CircleSets
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.Orientation.Torsor.Proofs.Duality
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.SpinAdmissible.ChernExists
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.SpinPairing.Proofs.PositiveFrame

/-!
# Guarded settings of admissible diagrams

The circles of a diagram that is admissible for a `Spin^c` structure, read on the surface of another
diagram with the same embedded surface, are guarded for the pairing with this structure.

## Main results

* `FurtherProofs.FloerNaturality.isGuardedSetting_of_isAdmissibleFor`: the guarded setting.
-/

open Set Function Filter Topology HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open Manifold3 FloerAnalysis.Isotopy FloerAnalysis.MOV
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {X : BasedThreeManifold} {f : Flavour} {s : X.SpinClass}
  {B D : AnalyticDiagram X.orientation} {hd : 0 < B.genus + 1 - 1}
  {χ : C(B.Surface, AddCircle (1 : ℝ)) →+ ℝ} {a b : Fin (B.genus + 1 - 1) → Circle → B.Surface}

/-- A pair is in general position. -/
theorem IsPair.areFamilies (h : IsPair hd a b) :
    AreFamilies (AnalyticBridge.pointed B hd) ![a, b] :=
  areFamilies_pair h.lower h.upper h.crosses

/-- **The pairing of a periodic domain** of two families with the circles of a diagram `D`. -/
theorem IsChernFunction.exists_hasChernPairing (hχ : IsChernFunction B.inclusion X.orientation s χ)
    (h : IsPair hd a b) (h₁ : D.lowerBody = B.lowerBody) (h₂ : D.upperBody = B.upperBody)
    (ha : (circleSet fun i => B.inclusion ∘ a i) = circleSet fun i => D.inclusion ∘ D.lower i)
    (hb : (circleSet fun i => B.inclusion ∘ b i) = circleSet fun i => D.inclusion ∘ D.upper i)
    {F G : CutFamily B.Surface (Fin (B.genus + 1 - 1))} (hF : F.union = circleSet a)
    (hG : G.union = circleSet b) {P : B.Surface → ℤ}
    (hP : IsPeriodicDomain univ (circleSet a) (circleSet b) {B.basepoint} P)
    {v u : Fin (B.genus + 1 - 1) → ℤ} {L : C(B.Surface, ℝ)}
    (hL : IsPeriodicLift F G {B.basepoint} v u L)
    (hv : ∀ x ∉ F.union ∪ G.union, liftValue F G v u L x = P x) :
    ∃ k : ℤ, HasChernPairing X.orientation D.lowerBody D.upperBody
      (fun i => D.inclusion ∘ D.lower i) (fun i => D.inclusion ∘ D.upper i)
      (extend B.inclusion P 0) s k ∧
        (k : ℝ) = -χ (comboClass F v) ∧ (k : ℝ) = χ (comboClass G u) := by
  have hC := B.isDiagram.complexStructure
  have hper := FloerTheory.TriangleEdges.isPeriodicDomain_extend hC.isEmbedding hC.range_eq hP
  rw [ha, hb, ← h₁, ← h₂] at hper
  obtain ⟨e, he, ho⟩ := DInvariant.FloerAnalysis.SpinPairing.exists_positive_frame X.orientation
  obtain ⟨θ, hθ⟩ := DInvariant.FloerAnalysis.Orientation.exists_isDual_of_isPeriodicDomain
    X.orientation
    D.isDiagram.isPointed hper
  obtain ⟨k, hk⟩ := DInvariant.FloerAnalysis.SpinAdmissible.exists_hasChernPairing X.orientation he
    ho
    (continuous_subtype_val.comp θ.continuous) (fun y => Circle.norm_coe _) hθ s
  exact ⟨k, hk, hχ.eq_of_lift (F := F) (G := G) hC.isEmbedding.continuous
    (by rw [h₁, h₂, hC.range_eq])
    (fun x => by rw [← ha, circleSet_comp, hC.isEmbedding.injective.mem_set_image, hF])
    (fun x => by rw [← hb, circleSet_comp, hC.isEmbedding.injective.mem_set_image, hG])
    (exists_crossingCharts (h.areFamilies.multi.isCurveFamily_curve 0)
      (h.areFamilies.multi.isCurveFamily_curve 1) h.crosses hF hG) hk hL fun x hx => by
        rw [hv x hx, hC.isEmbedding.injective.extend_apply]⟩

/-- **The circles of an admissible diagram are guarded.** -/
theorem isGuardedSetting_of_isAdmissibleFor (hχ : IsChernFunction B.inclusion X.orientation s χ)
    (hr : IsRelatedPair hd a b) (hadm : D.IsAdmissibleFor f s)
    (h₁ : D.lowerBody = B.lowerBody) (h₂ : D.upperBody = B.upperBody)
    (hw : D.inclusion D.basepoint = B.inclusion B.basepoint)
    (ha : (range fun i => range (B.inclusion ∘ a i)) =
      range fun i => range (D.inclusion ∘ D.lower i))
    (hb : (range fun i => range (B.inclusion ∘ b i)) =
      range fun i => range (D.inclusion ∘ D.upper i)) :
    IsGuardedSetting (E := AnalyticBridge.pointed B hd) χ (0 : Fin 1) B.lower B.upper f ![a, b] {0}
      {1} := by
  have hC := B.isDiagram.complexStructure
  have : CompactSpace B.Surface := (AnalyticBridge.pointed B hd).isOfType.compactSpace
  have h := hr.toIsPair.areFamilies
  obtain ⟨F, hF⟩ := exists_cutFamily_of_circles hr.lower.isSmoothEmbedding hr.lower.disjoint
  obtain ⟨G, hG⟩ := exists_cutFamily_of_circles hr.upper.isSmoothEmbedding hr.upper.disjoint
  have hFu : F.union = circleSet a := iUnion_congr hF
  have hGu : G.union = circleSet b := iUnion_congr hG
  refine ⟨h, by simp, by simpa using hr.lower_rel, by simpa using hr.upper_rel, ![F, G],
    Fin.forall_fin_two.2 ⟨hFu, hGu⟩, fun q hq _ k hk hP hle => ?_⟩
  by_contra hne
  have hq' := neg_mem hq
  obtain ⟨φ, hφ, hv⟩ := h.exists_isMultiPeriodicDomain rfl (Fin.forall_fin_two.2 ⟨hFu, hGu⟩) hq'
  have hU : ⋃ i, circleSet ((![a, b] : Fin 2 → _) i) = circleSet a ∪ circleSet b := by
    ext x
    simp [Fin.exists_fin_two]
  have hU' : ⋃ i, ((![F, G] : Fin 2 → _) i).union = circleSet a ∪ circleSet b := by
    ext x
    simp [Fin.exists_fin_two, hFu, hGu]
  -- the lift of the pair
  have hval : ∀ x, liftValue F G ((-q).1 0) ((-q).1 1) (-q).2 x = φ x := fun x => by
    rw [← hv]
    simp [liftValue, cutValue]
  have hL : IsPeriodicLift F G {B.basepoint} ((-q).1 0) ((-q).1 1) (-q).2 := by
    refine ⟨fun x => ?_, fun y hy => ?_⟩
    · have h1 := DFunLike.congr_fun (mem_cutLifts.1 hq').1 x
      rw [realClass_apply, cutClass_apply, Fin.sum_univ_two] at h1
      exact h1.symm
    · rw [mem_singleton_iff.1 hy, hval, ← hv]
      exact (mem_cutLifts.1 hq').2
  -- the domain in the manifold
  have hper : IsPeriodicDomain univ (circleSet a) (circleSet b) {B.basepoint} φ := by
    have h0 := hφ 0
    have e : (⋃ j ∈ {j : Fin 2 | j ≠ 0}, ⋃ i, range (h.multi.curve j i)) = circleSet b := by
      ext x
      simp [circleSet, Fin.exists_fin_two]
    rw [e, show range h.multi.w = {B.basepoint} from range_const] at h0
    exact h0
  have hα := circleSet_eq_of_range_eq ha
  have hβ := circleSet_eq_of_range_eq hb
  obtain ⟨k', hk', hk2, -⟩ := hχ.exists_hasChernPairing hr.toIsPair h₁ h₂ hα hβ hFu hGu hper hL
    fun x _ => hval x
  have hk2 : k' = -2 * k := by
    rw [show (-q).1 0 = -q.1 0 from rfl, map_neg, map_neg, neg_neg] at hk2
    rw [sidePairing_singleton] at hk
    have : (k' : ℝ) = ((-2 * k : ℤ) : ℝ) := by
      push_cast
      rw [hk2, neg_mul, hk, neg_neg]
      rfl
    exact_mod_cast this
  have hperM := FloerTheory.TriangleEdges.isPeriodicDomain_extend hC.isEmbedding hC.range_eq hper
  rw [hα, hβ, ← hw, ← h₁, ← h₂] at hperM
  -- its values
  have hR : (D.lowerBody ∩ D.upperBody) \ (circleSet (fun i => D.inclusion ∘ D.lower i) ∪
      circleSet fun i => D.inclusion ∘ D.upper i) =
      B.inclusion '' (circleSet a ∪ circleSet b)ᶜ := by
    rw [← hα, ← hβ, h₁, h₂, ← hC.range_eq, circleSet_comp, circleSet_comp, ← image_union,
      ← image_univ, ← image_sdiff hC.isEmbedding.injective, compl_eq_univ_sdiff]
  have hle' : ∀ x ∉ circleSet a ∪ circleSet b, φ x ≤ -k := fun x hx => by
    have h1 := hle x (by rw [hU']; exact hx)
    have h2 := hv x
    rw [map_neg] at h2
    have : (φ x : ℝ) ≤ ((-k : ℤ) : ℝ) := by
      push_cast
      linarith
    exact_mod_cast this
  have hwU : B.basepoint ∉ circleSet a ∪ circleSet b := fun hm => hm.elim
    (hr.lower.w_notMem (0 : Fin 1)) (hr.upper.w_notMem (0 : Fin 1))
  have hk0 : k ≤ 0 := by
    have h1 := hle' _ hwU
    rw [hper.2.1 _ rfl] at h1
    omega
  have hex : ∃ y ∈ (D.lowerBody ∩ D.upperBody) \ (circleSet (fun i => D.inclusion ∘ D.lower i) ∪
      circleSet fun i => D.inclusion ∘ D.upper i), extend B.inclusion φ 0 y ≠ 0 := by
    by_contra! hcon
    refine hne (neg_eq_zero.1 (h.eq_zero_of_cutValue (F := ![F, G]) (q := -q)
      (Fin.forall_fin_two.2 ⟨hF, hG⟩) fun x hx => ?_))
    rw [hU] at hx
    have h1 := hcon (B.inclusion x) (hR ▸ mem_image_of_mem _ hx)
    rw [hC.isEmbedding.injective.extend_apply] at h1
    rw [hv, h1, Int.cast_zero]
  by_cases hneg : (-1 : ℤ) ∈ f.levels
  · obtain ⟨y, hy, hlt⟩ := hadm.1 hneg _ hperM hex (-k).toNat (by
      rw [show 2 * ((-k).toNat : ℤ) = k' by omega]
      exact hk')
    rw [hR] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    rw [hC.isEmbedding.injective.extend_apply] at hlt
    have := hle' x hx
    omega
  · have hk0 := hP.resolve_left hneg
    obtain ⟨⟨y, hy, hlt⟩, -⟩ := hadm.2 hneg _ hperM hex (by
      rw [show (0 : ℤ) = k' by omega]
      exact hk')
    rw [hR] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    rw [hC.isEmbedding.injective.extend_apply] at hlt
    have := hle' x hx
    omega

end FurtherProofs.FloerNaturality
