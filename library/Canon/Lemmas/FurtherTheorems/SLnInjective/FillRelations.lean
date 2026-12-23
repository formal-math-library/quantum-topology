/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.FillClass
import Canon.Lemmas.FurtherTheorems.SLnInjective.PluggedClass
import Canon.Lemmas.FurtherTheorems.SLnInjective.RefilledPicture
import Canon.Lemmas.FurtherTheorems.SLnInjective.RefilledStandard

/-!
# Relations between webs with given tangles over the faces

The class of a web in standard position, as a function of the class of the framed tangle over one
face, satisfies the interior relations between webs.

## Main results

* `FurtherTheorems.SLnInjective.IsFilled.exists_isReplaced`: the tangle over a face may be replaced by
  any other one.
* `FurtherTheorems.SLnInjective.isWebFunctional_fillValue`,
  `FurtherTheorems.SLnInjective.isWebFunctional_faceClass`: the relations.
-/

open scoped Manifold ContDiff
open Set Skein CategoryTheory TangleB

noncomputable section

namespace FurtherTheorems.SLnInjective

variable {a c a' c' n : ℕ} {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {F E : Type*} {o : Manifold.Orientation (𝓡∂ 2) S}
  {lam : Surface.IdealTriangulation S F E} {κ : F → EuclideanSpace ℝ (Fin 2) → S}
  {ε : F → Fin 3 → ℝ} {w : F → Fin 3 → List Bool} {x : ∀ f, FaceTangle n (portWord (w f))} {f : F}
  {P : List (ℝ × Bool)} {T : FramedTangleB a c} {T' : FramedTangleB a' c'}
  {W : FramedWeb (𝓡∂ 2) S n}

section Refilled

variable [DecidableEq F]

/-- **The tangle over a face may be replaced by any other one** that fits over the same vertices. -/
theorem IsRefilled.exists_isReplaced [T2Space S] (hk : IsFaceCharts o lam κ)
    (h : IsRefilled lam κ ε w x f P T W) {v : List Bool} (hv : T.HasEnds v [])
    (hT' : IsPlain T') (hPT' : IsOver n (w f) P T') {g : FT.of v ⟶ FT.of []}
    (hg : FT.IsMember g T') :
    ∃ W₁ W' : FramedWeb (𝓡∂ 2) S n, IsReplaced (boxChart (κ f) (ε f)) T W g W₁ ∧ W₁.Isotopic W' ∧
      IsRefilled lam κ ε w x f P T' W' := by
  have hφ := hk.isOrientedBall_boxChart f (ε f)
  have hφi := hk.injective_boxChart f (ε f)
  have hφ' : IsOrientedChart o (boxChart (κ f) (ε f)) univ :=
    ⟨isOpen_univ, hφ.1.contMDiffOn, fun p _ => hφ.2.1 p, hφi.injOn⟩
  obtain ⟨W₁, hW₁⟩ := h.plugged.exists_isReplaced hφ hφ' (subset_univ _) h.plain hv g
  obtain ⟨a₁, c₁, T₁, hT₁, he, hg₁, hp₁, ha₁⟩ := id hW₁
  have hends : ∀ x : ℝ, (x, 0, 0) ∈ T₁.carrier ↔ (x, 0, 0) ∈ T'.carrier := fun x => by
    have h1 : (x, 0, 0) ∈ T₁.carrier ↔ (x, 0, 0) ∈ T.carrier := by
      rw [T₁.toTangleB.mem_carrier_iff_exists, T.toTangleB.mem_carrier_iff_exists]
      exact exists_congr fun v => (he.bot x v).symm
    rw [h1, mem_carrier_iff_mem_tanglePicture, mem_carrier_iff_mem_tanglePicture]
    refine exists_congr fun y => and_congr_left fun hy => ?_
    have hy0 : y.1 0 < 1 / 16 := by
      rw [hy]
      exact (by norm_num : (0 : ℝ) < 1 / 16)
    exact (h.isOver hk y hy0).trans (hPT' y hy0).symm
  have hin : ∀ q, 0 ≤ q 0 → boxChart (κ f) (ε f) q ∈ W₁.carrier →
      q ∈ tangleBox T₁.width T₁.height := fun q hq hqW => by
    rw [← he.width, ← he.height]
    by_contra hqT
    refine hqT (h.inside q hq (FramedWeb.AgreeOutside.mem_carrier
      ⟨ha₁.1.symm, ha₁.2.1.symm, fun k => (ha₁.2.2 k).symm⟩ hqW ?_))
    rwa [hφi.mem_set_image]
  obtain ⟨W', h1, h2, h3, -, h4⟩ := hp₁.exists_isotopic_of_class hφ hφi hT₁ hT' hg₁ hg hends hin
  have h5 := agreeOutside_mono ha₁ (image_mono fun q hq => nonneg_of_mem_tangleBox hq)
  exact ⟨W₁, W', hW₁, h1, h.of_agreeOutside hk ⟨h5.1.trans h4.1, h5.2.1.trans h4.2.1,
    fun k => (h5.2.2 k).trans (h4.2.2 k)⟩ hT' h2 h3 hPT'⟩

/-- **The tangle over a face of a filled web may be replaced by any other one.** -/
theorem IsFilled.exists_isReplaced [T2Space S] (hk : IsFaceCharts o lam κ)
    {z : FaceTangle n (portWord (w f))} (h : IsFilled lam κ ε w (Function.update x f z) W) :
    ∃ (a c : ℕ) (T : FramedTangleB a c), IsPlain T ∧ FT.IsMember z.2 T ∧
      IsPlugged (boxChart (κ f) (ε f)) T W ∧ ∀ g : FT.of (portWord (w f) ++ fans n z.1) ⟶ FT.of [],
        ∃ W₁ W' : FramedWeb (𝓡∂ 2) S n, IsReplaced (boxChart (κ f) (ε f)) T W g W₁ ∧
          W₁.Isotopic W' ∧ IsFilled lam κ ε w (Function.update x f ⟨z.1, g⟩) W' := by
  obtain ⟨a, c, T, hT, hz⟩ := h.isRefilled f
  rw [Function.update_self] at hT hz
  refine ⟨a, c, T, hT.plain, hz, hT.plugged, fun g => ?_⟩
  have h1 := exists_isOver (n := n) (w := w f) (isVertexRow_standardRow z.1)
  rw [map_snd_standardRow] at h1
  obtain ⟨a', c', T', hT', hg', hP⟩ := h1 g
  obtain ⟨W₁, W', h2, h3, h4⟩ := hT.exists_isReplaced hk hz.1 hT' hP hg'
  have h5 := Function.update_idem (β := fun f => FaceTangle n (portWord (w f))) z ⟨z.1, g⟩ x
  exact ⟨W₁, W', h2, h3, h5 ▸ h4.isFilled hk hg'⟩

end Refilled

open Classical in
/-- **Webs with all tangles over given vertices.**  If there is a web with the tangles `x` over the
faces, then there is one with any other tangles `y` over the same vertices. -/
theorem IsFilled.exists_of_rows [Finite F] [T2Space S] (hk : IsFaceCharts o lam κ)
    (h : IsFilled lam κ ε w x W) {y : ∀ f, FaceTangle n (portWord (w f))}
    (hy : ∀ f, (y f).1 = (x f).1) : ∃ W', IsFilled lam κ ε w y W' := by
  have := Fintype.ofFinite F
  suffices H : ∀ s : Finset F, ∃ W', IsFilled lam κ ε w (fun f => if f ∈ s then y f else x f) W' by
    obtain ⟨W', hW'⟩ := H Finset.univ
    exact ⟨W', by simpa using hW'⟩
  intro s
  induction s using Finset.induction with
  | empty => exact ⟨W, by simpa using h⟩
  | insert f s hf ih =>
    obtain ⟨W₁, hW₁⟩ := ih
    have e : (fun g => if g ∈ insert f s then y g else x g) =
        Function.update (fun g => if g ∈ s then y g else x g) f (y f) := by
      funext g
      by_cases hg : g = f
      · subst hg
        simp
      · simp [hg]
    have hrow := hy f
    rw [e]
    rw [← Function.update_eq_self f fun g => if g ∈ s then y g else x g, if_neg hf] at hW₁
    obtain ⟨_, _, _, -, -, -, hg⟩ := hW₁.exists_isReplaced hk
    generalize y f = z at hrow ⊢
    obtain ⟨v, g⟩ := z
    obtain rfl : v = _ := hrow
    obtain ⟨_, W', -, -, hW'⟩ := hg g
    exact ⟨W', hW'⟩

variable {R : Type*} [CommRing R]

open Classical in
/-- **Relations between webs with given tangles over the faces.**  The class of a web with given
vertices over the face `f`, as a function of the class of the framed tangle above them, satisfies
the interior relations. -/
theorem isWebFunctional_fillValue [Finite F] [T2Space S] (hk : IsFaceCharts o lam κ) (q : Rˣ)
    (ε : F → Fin 3 → ℝ) (w : F → Fin 3 → List Bool) (x : ∀ f, FaceTangle n (portWord (w f)))
    (f : F) (v : List Bool) :
    IsWebFunctional n (q ^ 2) fun g : FT.of (portWord (w f) ++ fans n v) ⟶ FT.of [] =>
      fillValue o q lam κ ε w (Function.update x f ⟨v, g⟩) := by
  by_cases h : ∃ g W, IsFilled lam κ ε w (Function.update x f ⟨v, g⟩) W
  · obtain ⟨g₀, W, hW⟩ := h
    obtain ⟨a, c, T, hT, hz, hp, hg⟩ := hW.exists_isReplaced hk
    have hφ := hk.isOrientedBall_boxChart f (ε f)
    obtain ⟨l, hl, hl'⟩ := hp.exists_isWebFunctional hφ ⟨isOpen_univ, hφ.1.contMDiffOn,
      fun p _ => hφ.2.1 p, (hk.injective_boxChart f (ε f)).injOn⟩ (subset_univ _) hT hz.1 q
    convert hl with g
    obtain ⟨W₁, W', h1, h2, h3⟩ := hg g
    rw [hl' g W₁ h1, h3.fillValue_eq q hk]
    exact (RingQuot.mkAlgHom_rel R (.inl ⟨_, _, h2, rfl, rfl⟩)).symm
  · convert isWebFunctional_zero n (q ^ 2) with g
    exact dif_neg fun hW => h ⟨g, hW⟩

open Classical in
/-- The relations modulo webs with fewer points on the edges. -/
theorem isWebFunctional_faceClass [Fintype F] [T2Space S] (hk : IsFaceCharts o lam κ) (q : Rˣ)
    (ε : F → Fin 3 → ℝ) (w : F → Fin 3 → List Bool) (x : ∀ f, FaceTangle n (portWord (w f)))
    (f : F) (v : List Bool) :
    IsWebFunctional n (q ^ 2) fun g : FT.of (portWord (w f) ++ fans n v) ⟶ FT.of [] =>
      faceClass o q lam κ ε w x f ⟨v, g⟩ :=
  (isWebFunctional_fillValue hk q ε w x f v).map (Submodule.mkQ _)

end FurtherTheorems.SLnInjective
