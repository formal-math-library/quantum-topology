/-
The exchange of the circle of a handle for a dual one and back, on every surface.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.TopTriples
import Canon.Lemmas.FurtherProofs.FloerNaturality.ExchangeMaps.Proofs.ReadExchanges
import Canon.Lemmas.FurtherProofs.FloerNaturality.ExchangeMaps.Proofs.TopPaths
import Canon.Lemmas.FurtherProofs.FloerNaturality.Pairs.Proofs.PairVertices
import Canon.Lemmas.FurtherProofs.FloerNaturality.ReturnedExchanges.Proofs.ComplementImages
import Canon.Lemmas.FurtherProofs.FloerNaturality.ReturnedExchanges.Proofs.ReturnTriples
import Canon.Lemmas.FurtherProofs.FloerNaturality.Surgeries.Proofs.AdmissibleFamilies
import Canon.Lemmas.FurtherProofs.FloerNaturality.Surgeries.Proofs.BodySurgeries
import Canon.Lemmas.FurtherProofs.FloerNaturality.TorsionPairs.Proofs.TorsionExchanges

/-!
# The exchange of a circle for a dual one and back

Every surface with one more handle is the sum of a surface and a torus with a thin pair of circles
and a dual one.  So the exchange of the dual circle for the circle of the handle complements the
action of the new circle, and after the exchange in the other direction it takes the highest class
to its image under this action.

## Main results

* `FurtherProofs.FloerNaturality.exists_isReturnTriple`: the exchange of the dual circle.
* `FurtherProofs.FloerNaturality.exists_hasLoopImage`: both exchanges.
-/

open Set Function Metric Canon HeegaardFloer FloerAnalysis FloerAnalysis.Stab
open FurtherTheory.FloerNaturality Manifold3
open scoped Manifold ContDiff NNReal ENNReal

noncomputable section

namespace FurtherProofs

open NeckTriangles

namespace FloerNaturality

open BasedSurface

variable [Fact (1 ≤ (3 : ℝ≥0∞))]

variable {F : BasedSurface} {K : Cut F} (e : K.Dual) {V X : Body K.base}
  (hV : ∃ (n : ℕ) (a : Fin n → SimpleClosedCurve (𝓡 2) K.base), V.IsCompleteSystem a)
  (hX : ∃ (n : ℕ) (x : Fin n → SimpleClosedCurve (𝓡 2) K.base), X.IsCompleteSystem x)
include hV hX

/-- **The handle that a three-handle removes.** The first of three families of circles belongs to a
handlebody with one more handle, the second to another one with this handle, and for the third the
circle of the handle is exchanged for a dual one.  The maps of the exchange from the third family to
the first one complement the action of the new circle. -/
theorem exists_isReturnTriple (f : Flavour) :
    ∃ (M : MultiDiagram 3) (m : Fin M.k) (d : M.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F) (k : Fin M.d)
      (q : Fin 2 → M.Surface) (Δ : MultiAnalyticData M), M.k = 1 ∧ M.IsAdmissible ∧
      F.IsReadOn (M.w m) d ∧ Body.IsReadBy (K.addCut X) d (M.curve 0) ∧
      Body.IsReadBy (K.addCut V) d (M.curve 1) ∧ Body.IsReadBy (K.addDual e X) d (M.curve 2) ∧
      IsReturnTriple M m k q ∧ ∀ P R φ, Δ.IsRegularPath 3 1 2 (by decide) P →
        Δ.IsRegularPath 3 1 0 (by decide) R → IsUpperMap (i := 1) (j := 2) (l := 0)
          (S₁ := torsionGenerators M m 1 2) (S₃ := torsionGenerators M m 1 0) Δ m f (by decide) P R
            φ → IsComplement (lowerLevel (ZMod 2) (torsionGenerators M m 1 2) f.levels)
          (pathDifferential (D := M) m f (torsionGenerators M m 1 2) P)
          (lowerLevel (ZMod 2) (torsionGenerators M m 1 0) f.levels)
          (pathDifferential (D := M) m f (torsionGenerators M m 1 0) R)
          (loopMap (D := M) m f (torsionGenerators M m 1 0) q R) φ := by
  obtain ⟨E, p, d₀, hk, hd₀, -⟩ := hX.choose_spec.choose_spec.haveDiagram_self
    isKeptByHandles_hasTopClass
  obtain ⟨γ, hγ, hγX⟩ := Body.exists_isSystem_isReadBy hk hd₀ hX
  obtain ⟨δ, hδ, hδV⟩ := Body.exists_isSystem_isReadBy hk hd₀ hV
  have hβ : ∀ i, MOV.IsSystem {E.w p} ((![γ, δ, γ] : Fin 3 → CircleFamily E) i) :=
    Fin.forall_fin_succ.2 ⟨hγ, Fin.forall_fin_two.2 ⟨hδ, hγ⟩⟩
  obtain ⟨a, ha, hadm, hj⟩ := exists_isAdmissibleFamily hk hβ
  let D := ha.multi
  have hread : ∀ {i} {U : Body K.base}, U.IsReadBy d₀ ((![γ, δ, γ] : Fin 3 → CircleFamily E) i) →
      AreEquivalentFamilies (E.w p) ((![γ, δ, γ] : Fin 3 → CircleFamily E) i) (a i) →
        U.IsReadBy d₀ (D.curve i) := fun {i U} hU h =>
    hU.of_areEquivalentFamilies hd₀.map_point (range_w_eq_singleton hk E.w p ▸
      (isDiagramFamily_iff_isSystem hk).1 (ha.isDiagramFamily i)) (hβ i) h
  have h₀ : X.IsReadBy d₀ (D.curve 0) := hread (i := 0) hγX (hj 0)
  have h₁ : V.IsReadBy d₀ (D.curve 1) := hread (i := 1) hδV (hj 1)
  have h₂ : X.IsReadBy d₀ (D.curve 2) := hread (i := 2) hγX (hj 2)
  have hrel : ∀ b ∈ ({0, 2} : Set (Fin 3)), ∀ b' ∈ ({0, 2} : Set (Fin 3)),
      AreEquivalentFamilies (D.w p) (D.curve b) (D.curve b') := by
    have h : ∀ b ∈ ({0, 2} : Set (Fin 3)), X.IsReadBy d₀ (D.curve b) := by
      rintro _ (rfl | rfl)
      exacts [h₀, h₂]
    exact fun b hb b' hb' => (h b hb).areEquivalentFamilies (h b' hb') hd₀
      (D.curve_isSmoothEmbedding b) (D.curve_isSmoothEmbedding b')
  obtain ⟨η, R, z, h0, h1, hz, c, hc, hdis, Δ, hw, hcomp⟩ :=
    exists_isComplement (D := D) (f := f) p hk hadm hrel
  let M := modelMultiDiagram D c hc hdis (thinCircles h0 h1 hz).isTorusSystem
  obtain ⟨d, hd, hM₀, hM₁, hM₂⟩ := exists_isReadBy_thinTriple (D := D) (m := p) hk hc hdis h0.ne'
    (abs_le.2 ⟨by linarith, by linarith⟩) e hd₀ (.inl ⟨rfl, rfl⟩) h₀ h₁ h₂
  rw [← K.addCut_eq_add] at hM₀ hM₁
  exact ⟨M, p, d, Fin.last D.d, ![newMap c (AngleTorus.proj (z 1)), oldMap c (D.w p)], Δ, hk,
    isAdmissible_modelMultiDiagram hc hdis _ hadm (isAdmissible_thinDiagram h0 h1 hz), hd, hM₀, hM₁,
    hM₂, isReturnTriple_thinCircles hk (hrel 2 (by simp) 0 (by simp)) h0 h1 hz hw, hcomp⟩

omit hV in
/-- **The circle of a handle is exchanged for a dual one and back.** -/
theorem exists_hasLoopImage :
    ∃ (M : MultiDiagram 3) (m : Fin M.k) (d : M.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F) (k : Fin M.d)
      (q : Fin 2 → M.Surface) (Δ : MultiAnalyticData M), M.k = 1 ∧ M.IsAdmissible ∧
      F.IsReadOn (M.w m) d ∧ Body.IsReadBy (K.addCut X) d (M.curve 0) ∧
      Body.IsReadBy (K.addCut X) d (M.curve 1) ∧ Body.IsReadBy (K.addDual e X) d (M.curve 2) ∧
      IsReturnTriple M m k q ∧ IsProductSetting M m .minus .minus .minus (torsionGenerators M m 1 2)
        (torsionGenerators M m 2 0) (torsionGenerators M m 1 0) ∧
      HasLoopImage Δ m (i := 1) (j := 2) (l := 0) (by decide) (by decide) (by decide) q := by
  obtain ⟨M, p, d, k, q, Δ, hk, hM, hd, hM₀, hM₁, hM₂, hr, hcomp⟩ :=
    exists_isReturnTriple e hX hX .minus
  refine ⟨M, p, d, k, q, Δ, hk, hM, hd, hM₀, hM₁, hM₂, hr, ?_⟩
  -- top generators
  obtain ⟨_, x, hX⟩ := hX
  obtain ⟨_, _, hex⟩ := ((IsExchangeSystem.refl (V := ⊤) hX).exists_handle inferInstance e).2.2
  have hex := hex.mono le_top
  have hsm : ∀ i k, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (M.curve i k) :=
    M.curve_isSmoothEmbedding
  have h10 : AreEquivalentFamilies (M.w p) (M.curve 1) (M.curve 0) :=
    hM₁.areEquivalentFamilies hM₀ hd (hsm 1) (hsm 0)
  have t₁₂ := hex.symm.hasTopClass (E := M.pair 1 2 (by decide)) (m := p) hk hd hM₁ hM₂ (hsm 1)
    (hsm 2) .refl .refl (hM.pair (by decide))
  have t₂₀ := hex.hasTopClass (E := M.pair 2 0 (by decide)) (m := p) hk hd hM₂ hM₀ (hsm 2)
    (hsm 0) .refl .refl (hM.pair (by decide))
  have t₁₀ := hasTopClass_of_areEquivalentFamilies (E := M.pair 1 0 (by decide)) (m := p) hk
    (hM.pair (by decide)) h10
  -- regular paths
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h10' : (1 : Fin 3) ≠ 0 := by decide
  obtain ⟨P, hP⟩ := exists_regularPath Δ h12
  obtain ⟨Q, hQ⟩ := exists_regularPath Δ h20
  obtain ⟨R, hR⟩ := exists_regularPath Δ h10'
  obtain ⟨J, rfl, rfl, rfl⟩ := exists_trianglePaths_eq h12 h20 P Q R
  obtain ⟨L, hL⟩ := exists_regularFamily hP hQ hR
  obtain ⟨t, ht⟩ := t₁₂.exists_isTopGenerator_of_isRegularPath hk hM hP
  obtain ⟨θ, hθ⟩ := t₂₀.exists_isTopGenerator_of_isRegularPath hk hM hQ
  obtain ⟨u, hu⟩ := t₁₀.exists_isTopGenerator_of_isRegularPath hk hM hR
  have hrel : HaveFamilyRelations (D := M) hk p 1 2 0 := .of_last (le_sup_of_le_left (le_inf
    (familySpan_le_of_areEquivalentFamilies (D := M) hk (areEquivalentFamilies_curve_symm h10))
    le_rfl))
  have H := isProductSetting_of_pairRelations (D := M) hk p h12 h20 h10' hrel hM
    (isClassClosed_torsionGenerators p h12) (isClassClosed_torsionGenerators p h20)
    (isClassClosed_torsionGenerators p h10') subset_rfl subset_rfl subset_rfl .minus .minus .minus
  exact ⟨H, hasLoopImage_of_isComplement H hrel hr.notMem hP hQ hR hL ht hθ hu
    (hcomp _ _ _ hP hR (isUpperMap_rightProduct h12 h20 hL hθ hQ))⟩

end FloerNaturality

end FurtherProofs

end
