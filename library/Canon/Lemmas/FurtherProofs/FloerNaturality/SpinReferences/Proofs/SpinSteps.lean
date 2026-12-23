/-
Triangle steps on one embedded surface are guarded settings.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.Edges.Proofs.StepGuard
import Canon.Lemmas.FurtherProofs.FloerNaturality.Readings.Proofs.Marking
import Canon.Lemmas.FurtherProofs.FloerNaturality.SpinReferences.Proofs.SpinVertices
import Canon.Lemmas.FurtherProofs.FloerNaturality.SpinReferences.Proofs.TripleGuards

/-!
# Guarded settings of triangle steps

The three families of circles of a change of the upper or of the lower circles, read on the surface
of another diagram with the same embedded surface, are guarded for the pairing with the `Spin^c`
structure of the step.

## Main results

* `FurtherProofs.FloerNaturality.isGuardedSetting_upper`,
  `FurtherProofs.FloerNaturality.isGuardedSetting_lower`: the guarded settings.
-/

open Set Function HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open Manifold3 FloerAnalysis.Isotopy FloerAnalysis.MOV FloerTheory.TriangleEdges
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.FloerNaturality

section Admissible

variable {M : Type*} [TopologicalSpace M] {n n' : ℕ} {H : Set M} {c₁ c₂ c₃ : (M → ℤ) → ℤ → Prop}
  {f : Flavour}

/-- Admissibility of a triple depends on the points of its circles only. -/
theorem isAdmissibleForPairings_congr {A B C : Fin n → Circle → M} {A' B' C' : Fin n' → Circle → M}
    {z : M} (hA : circleSet A = circleSet A') (hB : circleSet B = circleSet B')
    (hC : circleSet C = circleSet C') (h : IsAdmissibleForPairings H A B C z c₁ c₂ c₃ f) :
    IsAdmissibleForPairings H A' B' C' z c₁ c₂ c₃ f := by
  rw [IsAdmissibleForPairings, hA, hB, hC] at h
  exact h

/-- **Sums of periodic domains of an admissible triple** that are at most half of their pairing
vanish. -/
theorem eq_zero_of_isAdmissibleForPairings {S : Type} [TopologicalSpace S] {ι : S → M}
    {c : Fin 3 → Fin n → Circle → S} {z : S} (hι : Topology.IsEmbedding ι) (hH : range ι = H)
    (h : IsAdmissibleForPairings H (fun i => ι ∘ c 0 i) (fun i => ι ∘ c 1 i) (fun i => ι ∘ c 2 i)
      (ι z) c₁ c₂ c₃ f) (hz : z ∉ ⋃ a, circleSet (c a)) {P₁ P₂ : S → ℤ}
    (h₁ : IsPeriodicDomain univ (circleSet (c 0)) (circleSet (c 1)) {z} P₁)
    (h₂ : IsPeriodicDomain univ (circleSet (c 1)) (circleSet (c 2)) {z} P₂) {k₁ k₂ k : ℤ}
    (hk₁ : c₁ (extend ι P₁ 0) k₁) (hk₂ : c₂ (extend ι P₂ 0) k₂) (hk₃ : c₃ (fun _ => 0) 0)
    (hk : k₁ + k₂ = 2 * k) (hf : (-1 : ℤ) ∈ f.levels ∨ k = 0)
    (hle : ∀ x ∉ ⋃ a, circleSet (c a), P₁ x + P₂ x ≤ k)
    (h0 : (∀ x ∉ ⋃ a, circleSet (c a), P₁ x + P₂ x = 0) → k = 0) :
    ∀ x ∉ ⋃ a, circleSet (c a), P₁ x + P₂ x = 0 := by
  have hU : ⋃ a, circleSet (c a) = circleSet (c 0) ∪ circleSet (c 1) ∪ circleSet (c 2) := by
    ext x
    simp [Fin.exists_fin_succ, or_assoc]
  rw [hU] at hz hle h0 ⊢
  have hz₁ : P₁ z = 0 := h₁.2.1 _ rfl
  have hz₂ : P₂ z = 0 := h₂.2.1 _ rfl
  have he : extend ι (fun _ => 0) (0 : M → ℤ) = fun _ => 0 := extend_zero ι
  have key := eq_of_le_of_isAdmissibleForPairings (k₃ := 0) hι hH h hz h₁ h₂
    SpinAdmissible.isPeriodicDomain_zero hk₁ hk₂ (he.symm ▸ hk₃) (f := fun x => P₁ x + P₂ x)
    (f₀ := fun _ => k) (by simp [hz₁, hz₂, hk]) (fun w _ => by simp [hz₁, hz₂]) hle
    (hf.symm.imp_left fun h => by simp [hz₁, hz₂, h]) fun h => by
      rw [h0 fun x hx => by
        have := h x hx
        simp only [hz₁, hz₂] at this
        omega]
      simp [hz₁, hz₂]
  intro x hx
  have h1 := key _ hz
  have h2 := key _ hx
  simp only [hz₁, hz₂] at h1 h2
  omega

end Admissible

variable {X : BasedThreeManifold} {f : Flavour} {s : X.SpinClass}
  {B D D' : AnalyticDiagram X.orientation} {J : D.StructurePath} {J' : D'.StructurePath}
  {hd : 0 < B.genus + 1 - 1} {χ : C(B.Surface, AddCircle (1 : ℝ)) →+ ℝ}
  {c : Fin 3 → Fin (B.genus + 1 - 1) → Circle → B.Surface}
  (hχ : IsChernFunction B.inclusion X.orientation s χ)
  (hc : AreFamilies (AnalyticBridge.pointed B hd) c)
  (h₁ : D.lowerBody = B.lowerBody) (h₂ : D.upperBody = B.upperBody)
  (hw : D.inclusion D.basepoint = B.inclusion B.basepoint)
include hχ hc h₁ h₂ hw

/-- **A change of the upper circles is guarded.** -/
theorem isGuardedSetting_upper (σ : UpperTriangleStep f s D J D' J')
    (h0 : AreEquivalentFamilies B.basepoint B.lower (c 0))
    (h1 : AreEquivalentFamilies B.basepoint B.upper (c 1))
    (h2 : AreEquivalentFamilies B.basepoint B.upper (c 2))
    (ha : (range fun i => range (B.inclusion ∘ c 0 i)) =
      range fun i => range (D.inclusion ∘ D.lower i))
    (hb : (range fun i => range (B.inclusion ∘ c 1 i)) =
      range fun i => range (D.inclusion ∘ D.upper i))
    (hb' : (range fun i => range (B.inclusion ∘ c 2 i)) =
      range fun i => range (D'.inclusion ∘ D'.upper i)) :
    IsGuardedSetting (E := AnalyticBridge.pointed B hd) χ (0 : Fin 1) B.lower B.upper f c {0}
      {1, 2} := by
  have hC := B.isDiagram.complexStructure
  have : CompactSpace B.Surface := (AnalyticBridge.pointed B hd).isOfType.compactSpace
  choose F hF using fun a => exists_cutFamily_of_circles (hc.isDiagramFamily a).isSmoothEmbedding
    (hc.isDiagramFamily a).disjoint
  have hFu : ∀ a, (F a).union = circleSet (c a) := fun a => iUnion_congr (hF a)
  have hthird : (range fun i => range (D.inclusion ∘ σ.third i)) =
      range fun i => range (D'.inclusion ∘ D'.upper i) := by
    simpa using image_family_eq σ.inclusion_eq.1 σ.upper_eq
  have hα := circleSet_eq_of_range_eq ha
  have hβ := circleSet_eq_of_range_eq hb
  have hadm := isAdmissibleForPairings_congr hα.symm hβ.symm
    (circleSet_eq_of_range_eq (hthird.trans hb'.symm)) σ.isAdmissibleForPairings
  rw [hw] at hadm
  refine ⟨hc, by simp, by simpa using h0, by simpa using ⟨h1, h2⟩, F, hFu,
    (hc.isGuarded_of_related (m := (0 : Fin 1)) (i := 0) (j := 1) (l := 2) rfl (by decide)
      ((areEquivalentFamilies_symm ((isSystem_diagram hd).2.isSmoothCircleIsotopy rfl) h1).trans h2)
      (by decide)
      (by decide) hF (ψ := -(χ.comp (comboClass (F 0)))) (fun q _ => sidePairing_singleton 0 q.1)
      ?_).mono (subset_univ _) subset_rfl⟩
  intro P P' v u L k hP hP' hL hLP hk hR hle h00
  obtain ⟨k', hk', hkv, -⟩ := hχ.exists_hasChernPairing (hd := hd) (D := D)
    ⟨hc.isDiagramFamily 0, hc.isDiagramFamily 1, hc.crosses 0 1 (by decide)⟩ h₁ h₂ hα hβ (hFu 0)
    (hFu 1) hP hL hLP
  have hk2 : k' = 2 * k := by
    exact_mod_cast hkv.trans hk.symm
  obtain ⟨Φ, -, -⟩ := exists_marking hd h₁ h₂
  have hd' : 0 < D.genus + 1 - 1 := by rwa [genus_eq_of_homeomorph Φ.toHomeomorph]
  have he : extend D.inclusion (fun _ => 0) (0 : X.carrier → ℤ) = fun _ => 0 := extend_zero _
  exact eq_zero_of_isAdmissibleForPairings hC.isEmbedding (by rw [h₁, h₂, hC.range_eq]) hadm
    (fun hm => (mem_iUnion.1 hm).elim fun a ha => (hc.isDiagramFamily a).w_notMem (0 : Fin 1) ha)
    hP hP' hk' rfl (he ▸ hasChernPairing_zero (upperOutput hd' σ) s) (by rw [hk2, add_zero]) hR hle
    h00

/-- **A change of the lower circles is guarded.** -/
theorem isGuardedSetting_lower (σ : LowerTriangleStep f s D J D' J')
    (h0 : AreEquivalentFamilies B.basepoint B.lower (c 0))
    (h1 : AreEquivalentFamilies B.basepoint B.lower (c 1))
    (h2 : AreEquivalentFamilies B.basepoint B.upper (c 2))
    (ha' : (range fun i => range (B.inclusion ∘ c 0 i)) =
      range fun i => range (D'.inclusion ∘ D'.lower i))
    (ha : (range fun i => range (B.inclusion ∘ c 1 i)) =
      range fun i => range (D.inclusion ∘ D.lower i))
    (hb : (range fun i => range (B.inclusion ∘ c 2 i)) =
      range fun i => range (D.inclusion ∘ D.upper i)) :
    IsGuardedSetting (E := AnalyticBridge.pointed B hd) χ (0 : Fin 1) B.lower B.upper f c {0, 1}
      {2} := by
  have hC := B.isDiagram.complexStructure
  have : CompactSpace B.Surface := (AnalyticBridge.pointed B hd).isOfType.compactSpace
  choose F hF using fun a => exists_cutFamily_of_circles (hc.isDiagramFamily a).isSmoothEmbedding
    (hc.isDiagramFamily a).disjoint
  have hFu : ∀ a, (F a).union = circleSet (c a) := fun a => iUnion_congr (hF a)
  have hthird : (range fun i => range (D.inclusion ∘ σ.third i)) =
      range fun i => range (D'.inclusion ∘ D'.lower i) := by
    simpa using image_family_eq σ.inclusion_eq.1 σ.lower_eq
  have hα := circleSet_eq_of_range_eq ha
  have hβ := circleSet_eq_of_range_eq hb
  have hadm := isAdmissibleForPairings_congr (circleSet_eq_of_range_eq (hthird.trans ha'.symm))
    hα.symm hβ.symm σ.isAdmissibleForPairings
  rw [hw] at hadm
  have hT : ({0, 1} : Set (Fin 3)) = {2}ᶜ := by
    ext a
    fin_cases a <;> simp
  refine ⟨hc, by simp, by simpa using ⟨h0, h1⟩, by simpa using h2, F, hFu,
    (hc.isGuarded_of_related (m := (0 : Fin 1)) (i := 2) (j := 1) (l := 0) rfl (by decide)
      ((areEquivalentFamilies_symm ((isSystem_diagram hd).1.isSmoothCircleIsotopy rfl) h1).trans h0)
      (by decide)
      (by decide) hF (ψ := χ.comp (comboClass (F 2)))
      (fun q hq => hT ▸ sidePairing_compl_singleton hχ.eq_zero hq 2) ?_).mono (subset_univ _)
      subset_rfl⟩
  intro P P' v u L k hP hP' hL hLP hk hR hle h00
  have hP := isPeriodicDomain_swap hP
  obtain ⟨k', hk', -, hkv⟩ := hχ.exists_hasChernPairing (hd := hd) (D := D)
    ⟨hc.isDiagramFamily 1, hc.isDiagramFamily 2, hc.crosses 1 2 (by decide)⟩ h₁ h₂ hα hβ (hFu 1)
    (hFu 2) hP hL.swap fun x hx => by
      rw [union_comm] at hx
      rw [← hLP x hx, liftValue, liftValue, add_comm]
  have hk2 : k' = 2 * k := by
    exact_mod_cast hkv.trans hk.symm
  obtain ⟨Φ, -, -⟩ := exists_marking hd h₁ h₂
  have hd' : 0 < D.genus + 1 - 1 := by rwa [genus_eq_of_homeomorph Φ.toHomeomorph]
  have he : extend D.inclusion (fun _ => 0) (0 : X.carrier → ℤ) = fun _ => 0 := extend_zero _
  simp only [add_comm (P _)] at hle h00 ⊢
  exact eq_zero_of_isAdmissibleForPairings hC.isEmbedding (by rw [h₁, h₂, hC.range_eq]) hadm
    (fun hm => (mem_iUnion.1 hm).elim fun a ha => (hc.isDiagramFamily a).w_notMem (0 : Fin 1) ha)
    (isPeriodicDomain_swap hP') hP rfl hk' (he ▸ hasChernPairing_zero (lowerOutput hd' σ) s)
    (by rw [hk2, zero_add]) hR hle h00

end FurtherProofs.FloerNaturality
