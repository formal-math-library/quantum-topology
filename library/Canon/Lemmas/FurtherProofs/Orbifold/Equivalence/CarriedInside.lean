/-
Perturbations which are carried along identifications of bundles for another metric.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Equivalence.FormerFrames
import Canon.Lemmas.FurtherProofs.Orbifold.Equivalence.InsideTerms

/-!
# Perturbations which are carried along identifications

Let open sets of two four-orbifolds with bundles of quaternion algebras be identified, for another
metric on one of them.  A perturbation which lives on a compact set in one of these open sets is
carried to the other orbifold.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.exists_isInside_image`,
  `FurtherProofs.Orbifold.QuaternionBundle.exists_isInside_preimage`: the perturbations.
* `FurtherProofs.Orbifold.QuaternionBundle.IsConnection.exists_components_eq`,
  `FurtherProofs.Orbifold.QuaternionBundle.IsConnection.exists_eq_components`: connections.
-/

open scoped Manifold ContDiff Quaternion NNReal ENNReal Topology
open Set Manifold Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [I.Boundaryless] {E' : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N]
  [OrbifoldSpace I' N] [I'.Boundaryless] {T : MetricFrame I M 4} {T' : MetricFrame I' N 4}
  {F : QuaternionBundle T} {F' : QuaternionBundle T'} {j : OpenPartialHomeomorph N M} {C : Set N}

/-- **A cut-off on both orbifolds** which is one on a compact set in the source. -/
theorem MetricFrame.IsIdentification.exists_isSharedCutoff_one [T2Space M] [T2Space N]
    (h : T'.IsIdentification T j) (hC : IsCompact C) (hCj : C ⊆ j.source) :
    ∃ δ χ χ', T'.IsSharedCutoff T j δ χ χ' ∧ (∀ x ∈ C, χ =ᶠ[𝓝 x] 1) ∧
      ∀ y ∈ j '' C, χ' =ᶠ[𝓝 y] 1 := by
  have : LocallyCompactSpace N := locallyCompactSpace_quotient I' N
  obtain ⟨L, hL, hCL, hLj⟩ := exists_compact_between hC j.open_source hCj
  obtain ⟨χ, hχ, h1, h0, h01⟩ := exists_isSmoothFunction_one_nhds I' hC.isClosed hCL
  have hs : tsupport χ ⊆ L := closure_minimal (fun x hx => by_contra fun h => hx (h0 x h))
    hL.isClosed
  obtain ⟨δ, χ', h2⟩ := h.exists_isSharedCutoff hχ (HasCompactSupport.intro hL h0) (hs.trans hLj)
    fun x => abs_le.2 ⟨by linarith [(h01 x).1], (h01 x).2⟩
  have h3 (x) (hx : x ∈ C) : χ =ᶠ[𝓝 x] 1 := h1.filter_mono (nhds_le_nhdsSet hx)
  refine ⟨δ, χ, χ', h2, h3, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hx' := hCj hx
  have h4 : Tendsto j.symm (𝓝 (j x)) (𝓝 x) := by
    simpa only [j.left_inv hx'] using (j.continuousAt_symm (j.map_source hx')).tendsto
  filter_upwards [j.open_target.mem_nhds (j.map_source hx'), h4.eventually (h3 x hx)] with y hy hy'
  rw [← j.right_inv hy, h2.apply_eq _ (j.map_target hy), hy', Pi.one_apply, Pi.one_apply]

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [MeasurableSpace E']
  [BorelSpace E'] [MeasurableSpace N] [BorelSpace N] {δ : ℝ} {χ : N → ℝ} {χ' : M → ℝ}

/-- Perturbations which are carried along identifications live inside of the image. -/
private theorem MetricFrame.IsSharedCutoff.exists_isInside [T2Space M] [T2Space N]
    (h : T'.IsSharedCutoff T j δ χ χ') (hχ : ∀ x ∈ C, χ =ᶠ[𝓝 x] 1)
    (hj : F'.toMetricBundle.IsIdentification F.toMetricBundle j) (hC : IsClosed C)
    {Q : Perturbation F'} (hQ : Q.IsWithin C) : ∃ P : Perturbation F, P.IsInside (j '' C) ∧
      ∀ {A A'}, F.IsConnection A → F'.IsConnection A' → (∀ x ∈ C, A (j x) = A' x) →
        ∀ x ∈ C, P.toFun A (j x) = Q.toFun A' x := by
  obtain ⟨P, hP, hP', hPA⟩ := h.exists_perturbation hχ hj (fun f g => hQ.eqOn) hC hQ.support_subset
  refine ⟨P, ⟨hP.subset, fun {f g} hfg => ?_, fun f x hx => ?_⟩, fun {A A'} hA hA' hAA' x hx => ?_⟩
  · have h1 : C.indicator (f ∘ j) = C.indicator (g ∘ j) :=
      indicator_congr fun x hx => hfg (mem_image_of_mem j hx)
    rw [hP', hP', h1]
  · rw [hP', indicator_of_notMem hx]
  · have hx' := h.mem_source hχ hx
    rw [hPA, indicator_of_mem (j.map_source hx'), j.left_inv hx']
    refine congrFun (hQ.toFun_eq ⟨h.isSmooth_smul_comp hj.forms hA.1, fun y i => ?_⟩ hA'
      fun y hy => ?_) x
    · show (χ y • A (j y) i).re = 0
      rw [Quaternion.re_smul, hA.2, smul_zero]
    · show χ y • A (j y) = A' y
      rw [(hχ y hy).eq_of_nhds, Pi.one_apply, one_smul, hAA' y hy]

section Stretch

variable {G : T.Stretch} {K S : Set M}

omit [I.Boundaryless] in
/-- A perturbation for an equal bundle. -/
private theorem Perturbation.exists_of_eq {T₁ : MetricFrame I M 4} {F₁ : QuaternionBundle T₁}
    (h : (⟨_, F⟩ : Σ T : MetricFrame I M 4, QuaternionBundle T) = ⟨_, F₁⟩) (P : Perturbation F) :
    ∃ P₁ : Perturbation F₁, P₁.toFun = P.toFun ∧ (P.IsInside S → P₁.IsInside S) := by
  cases h
  exact ⟨P, rfl, id⟩

variable [T2Space M] (hK : IsCompact K) (hG : ∀ x ∉ K, G.toFun x = 1)
include hK hG

/-- Perturbations which live inside of a set, for another metric. -/
theorem Perturbation.IsInside.stretch {P : Perturbation F} (hP : P.IsInside S) :
    (P.stretch hK hG).IsInside S where
  support_subset := hP.support_subset
  majorant_congr hfg := funext fun x =>
    congrArg (_ * · : ℝ≥0∞ → ℝ≥0∞) (congrFun (hP.majorant_congr hfg) x)
  majorant_eq_zero f _ hx :=
    (congrArg (_ * · : ℝ≥0∞ → ℝ≥0∞) (hP.majorant_eq_zero f hx)).trans (mul_zero _)

/-- The way back from the other metric. -/
private theorem Perturbation.IsInside.exists_former {Q : Perturbation (F.stretch G)}
    (hQ : Q.IsInside S) :
    ∃ P : Perturbation F, P.IsInside S ∧ ∀ A, P.toFun A = Q.toFun (G.components A) := by
  have h' (x) (hx : x ∉ K) : (G.relative 1).toFun x = 1 :=
    G.relative_toFun_eq_one _ (hG x hx).symm
  obtain ⟨P, hP, h⟩ := (Q.stretch hK h').exists_of_eq (S := S) (F.stretch_relative_one G)
  refine ⟨P, h (hQ.stretch hK h'), fun A => ?_⟩
  have h1 : (G.relative 1).components (G.components A) = A := by
    rw [G.relative_components]
    exact funext fun x => MetricFrame.Stretch.components_of_eq_one _ A rfl
  rw [hP]
  exact (congrArg _ h1.symm).trans (Q.stretch_toFun hK h' (G.components A))

end Stretch

variable [T2Space M] [T2Space N] {G : T.Stretch} {K : Set M} (hK : IsCompact K)
  (hG : ∀ x ∉ K, G.toFun x = 1)
  (hj : F'.toMetricBundle.IsIdentification (F.stretch G).toMetricBundle j) (hC : IsCompact C)
  (hCj : C ⊆ j.source)
include hK hG hj hC hCj

/-- **Perturbations are carried along identifications for another metric.** -/
theorem QuaternionBundle.exists_isInside_image {Q : Perturbation F'} (hQ : Q.IsWithin C) :
    ∃ P : Perturbation F, P.IsInside (j '' C) ∧ ∀ {A A'}, F.IsConnection A → F'.IsConnection A' →
      (∀ x ∈ C, G.components A (j x) = A' x) → ∀ x ∈ C, P.toFun A (j x) = Q.toFun A' x := by
  obtain ⟨δ, χ, χ', h, h1, -⟩ := hj.toIsIdentification.exists_isSharedCutoff_one hC hCj
  obtain ⟨P, hP, h2⟩ := h.exists_isInside h1 hj hC.isClosed hQ
  obtain ⟨P', hP', h3⟩ := hP.exists_former hK hG
  exact ⟨P', hP', fun {A A'} hA hA' hAA' x hx => (congrFun (h3 A) (j x)).trans
    (h2 ((F.isConnection_components G).2 hA) hA' hAA' x hx)⟩

/-- **Perturbations are carried back along identifications for another metric.** -/
theorem QuaternionBundle.exists_isInside_preimage {P : Perturbation F} (hP : P.IsWithin (j '' C)) :
    ∃ Q : Perturbation F', Q.IsInside C ∧ ∀ {A A'}, F.IsConnection A → F'.IsConnection A' →
      (∀ x ∈ C, G.components A (j x) = A' x) → ∀ x ∈ C, Q.toFun A' x = P.toFun A (j x) := by
  obtain ⟨δ, χ, χ', h, h1, h2⟩ := hj.toIsIdentification.exists_isSharedCutoff_one hC hCj
  obtain ⟨Q, hQ, h3⟩ := h.symm.exists_isInside h2 hj.symm (h.isClosed_image h1 hC.isClosed)
    (hP.stretch hK hG)
  have h4 {x} (hx : x ∈ C) : j.symm (j x) = x := j.left_inv (hCj hx)
  have h5 : j.symm '' (j '' C) = C := by
    rw [image_image]
    exact (image_congr fun x hx => h4 hx).trans (image_id' C)
  rw [h5] at hQ
  refine ⟨Q, hQ, fun {A A'} hA hA' hAA' x hx => ?_⟩
  have h6 := h3 hA' ((F.isConnection_components G).2 hA) ?_ (j x) (mem_image_of_mem j hx)
  · rw [h4 hx] at h6
    exact h6.trans (congrFun (P.stretch_toFun hK hG A) (j x))
  · rintro _ ⟨z, hz, rfl⟩
    rw [h4 hz, hAA' z hz]

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [MeasurableSpace E']
  [BorelSpace E'] [MeasurableSpace N] [BorelSpace N] hK hG

/-- **Connections are carried along identifications**, up to a cut-off. -/
theorem QuaternionBundle.IsConnection.exists_components_eq {A' : N → FormSpace}
    (hA' : F'.IsConnection A') :
    ∃ A, F.IsConnection A ∧ ∀ x ∈ C, G.components A (j x) = A' x := by
  obtain ⟨δ, χ, χ', h, -, h1⟩ := hj.toIsIdentification.exists_isSharedCutoff_one hC hCj
  have h2 : (F.stretch G).IsConnection fun y => χ' y • A' (j.symm y) :=
    ⟨h.symm.isSmooth_smul_comp hj.symm.forms hA'.1, fun y i => by
      show (χ' y • A' (j.symm y) i).re = 0
      rw [Quaternion.re_smul, hA'.2, smul_zero]⟩
  rw [← G.components_components_inv fun y => χ' y • A' (j.symm y), F.isConnection_components] at h2
  refine ⟨_, h2, fun x hx => ?_⟩
  rw [G.components_components_inv, (h1 _ (mem_image_of_mem j hx)).eq_of_nhds, Pi.one_apply,
    one_smul, j.left_inv (hCj hx)]

/-- **Connections are carried back along identifications**, up to a cut-off. -/
theorem QuaternionBundle.IsConnection.exists_eq_components {A : M → FormSpace}
    (hA : F.IsConnection A) :
    ∃ A', F'.IsConnection A' ∧ ∀ x ∈ C, G.components A (j x) = A' x := by
  obtain ⟨δ, χ, χ', h, h1, -⟩ := hj.toIsIdentification.exists_isSharedCutoff_one hC hCj
  have h2 := (F.isConnection_components G).2 hA
  refine ⟨fun x => χ x • G.components A (j x), ⟨h.isSmooth_smul_comp hj.forms h2.1, fun y i => ?_⟩,
    fun x hx => ?_⟩
  · show (χ y • G.components A (j y) i).re = 0
    rw [Quaternion.re_smul, h2.2, smul_zero]
  · show _ = χ x • G.components A (j x)
    rw [(h1 x hx).eq_of_nhds, Pi.one_apply, one_smul]

end FurtherProofs.Orbifold
