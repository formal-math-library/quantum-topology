/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.FaceThick
import Canon.Lemmas.FurtherTheorems.SLnInjective.FaceValue
import Canon.Lemmas.FurtherTheorems.SLnInjective.PluggedMember
import Canon.Lemmas.FurtherTheorems.SLnInjective.PositionAgree

/-!
# Webs with the same tangles over the faces are isotopic

Two webs in standard position which are members of the same classes of tangles over all faces are
isotopic: the tangles of the first are replaced by those of the second, over one face after the
other.

## Main results

* `FurtherTheorems.SLnInjective.IsFilled.isotopic`: the theorem.
-/

open scoped Manifold ContDiff
open Set Function Skein CategoryTheory TangleB

noncomputable section

namespace FurtherTheorems.SLnInjective

/-- Sets which agree outside a union of sets and in each of these sets are equal. -/
theorem eq_of_diff_eq {α ι : Type*} {X Y : Set α} {D : ι → Set α}
    (h : X \ ⋃ i, D i = Y \ ⋃ i, D i) (h' : ∀ i, X ∩ D i = Y ∩ D i) : X = Y := by
  ext p
  by_cases hp : p ∈ ⋃ i, D i
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hp
    exact ⟨fun hX => ((h' i).subset ⟨hX, hi⟩).1, fun hY => ((h' i).symm.subset ⟨hY, hi⟩).1⟩
  · exact ⟨fun hX => (h.subset ⟨hX, hp⟩).1, fun hY => (h.symm.subset ⟨hY, hp⟩).1⟩

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {n : ℕ} {W W' : FramedWeb (𝓡∂ 2) S n}

/-- A picture in a region is not changed by a change of the web outside this region. -/
theorem hasPicture_of_agreeOutside {φ : EuclideanSpace ℝ (Fin 3) → S × ℝ}
    {B V : Set (EuclideanSpace ℝ (Fin 3))}
    {A : Set (TangentPair (𝓡 3) (EuclideanSpace ℝ (Fin 3)))} {D : Set (S × ℝ)}
    (h : W.HasPicture φ B A V fun _ => ∅) (hD : FramedWeb.AgreeOutside D W W')
    (hB : Disjoint (φ '' B) D) : W'.HasPicture φ B A V fun _ => ∅ := by
  have key : ∀ {Y Z : Set (S × ℝ)}, Y \ D = Z \ D → Y ∩ φ '' B = Z ∩ φ '' B := by
    intro Y Z hYZ
    ext p
    refine and_congr_left fun hp => ?_
    have hpD : p ∉ D := disjoint_left.1 hB hp
    exact ⟨fun h => (hYZ.subset ⟨h, hpD⟩).1, fun h => (hYZ.symm.subset ⟨h, hpD⟩).1⟩
  refine ⟨Eq.trans ?_ h.1, (key hD.2.1).symm.trans h.2.1, fun k =>
    (key (hD.2.2 k)).symm.trans (h.2.2 k)⟩
  ext x
  refine and_congr_left fun hx => ?_
  have hxD : x.1 ∉ D := disjoint_left.1 hB hx
  exact ⟨fun h => (hD.1.symm.subset ⟨h, hxD⟩).1, fun h => (hD.1.subset ⟨h, hxD⟩).1⟩

variable {F E : Type*} {o : Manifold.Orientation (𝓡∂ 2) S}
  {lam : Surface.IdealTriangulation S F E} {κ : F → EuclideanSpace ℝ (Fin 2) → S}
  {ε : F → Fin 3 → ℝ} {w : F → Fin 3 → List Bool}

/-- Webs in standard position with the same strands and vertices have the same points on the plane
at the bottom of the box over a face. -/
theorem IsPlaced.boxChart_mem_carrier_iff {v : F → List Bool} (h : IsPlaced lam κ ε w v W)
    (h' : IsPlaced lam κ ε w v W') (f : F) {q : EuclideanSpace ℝ (Fin 3)} (hq : q 0 = 0) :
    boxChart (κ f) (ε f) q ∈ W.carrier ↔ boxChart (κ f) (ε f) q ∈ W'.carrier := by
  have hfr := (h.bottom f).1.trans (h'.bottom f).1.symm
  have hmem : boxChart (κ f) (ε f) q ∈
      thickChart (κ f) (ε f) '' {p | p 0 ∈ Ioo (0 : ℝ) (3 / 16)} := by
    rw [boxChart_of_nonneg _ _ hq.ge]
    refine ⟨_, ?_, rfl⟩
    change q 0 + 1 / 8 ∈ Ioo (0 : ℝ) (3 / 16)
    rw [hq]
    norm_num
  constructor
  · rintro ⟨y, hy, hyp⟩
    exact ⟨y, (hfr.subset ⟨hy, show y.1 ∈ _ from hyp ▸ hmem⟩).1, hyp⟩
  · rintro ⟨y, hy, hyp⟩
    exact ⟨y, (hfr.symm.subset ⟨hy, show y.1 ∈ _ from hyp ▸ hmem⟩).1, hyp⟩

/-- **Webs in standard position with the same tangles over the faces are isotopic.** -/
theorem IsFilled.isotopic [Finite F] [T2Space S] (hk : IsFaceCharts o lam κ)
    {x : ∀ f, FaceTangle n (portWord (w f))} (h : IsFilled lam κ ε w x W)
    (h' : IsFilled lam κ ε w x W') : W.Isotopic W' := by
  classical
  have : Fintype F := Fintype.ofFinite F
  choose a c T hm hT hp hr using h.tangle
  choose a' c' T' hm' hT' hp' hr' using h'.tangle
  let φ : F → EuclideanSpace ℝ (Fin 3) → S × ℝ := fun f => boxChart (κ f) (ε f)
  let U : Set (EuclideanSpace ℝ (Fin 3)) := {q | 0 ≤ q 0}
  have hφ : ∀ f, Injective (φ f) := fun f => hk.injective_boxChart f (ε f)
  have hdisj : ∀ {f g}, f ≠ g → Disjoint (φ f '' U) (φ g '' U) := fun hfg =>
    (hk.disjoint_range_boxChart hfg _ _).mono (image_subset_range _ _) (image_subset_range _ _)
  have hends : ∀ f (x : ℝ), (x, 0, 0) ∈ (T f).carrier ↔ (x, 0, 0) ∈ (T' f).carrier := fun f x =>
    ((hp f).mem_carrier_iff_of_nonneg (hφ f) (hr f) le_rfl).symm.trans
      ((h.placed.boxChart_mem_carrier_iff h'.placed f rfl).trans
        ((hp' f).mem_carrier_iff_of_nonneg (hφ f) (hr' f) le_rfl))
  have hpic : ∀ f {a c : ℕ} {T : FramedTangleB a c} {W : FramedWeb (𝓡∂ 2) S n},
      IsPlugged (φ f) T W → (∀ q, 0 ≤ q 0 → φ f q ∈ W.carrier → q ∈ tangleBox T.width T.height) →
        W.HasPicture (φ f) U (tanglePicture T) ∅ fun _ => ∅ := fun f _ _ T W h1 h2 =>
    h1.hasPicture (fun q hq => nonneg_of_mem_tangleBox hq) h2
  -- the tangles are changed over one face after the other
  have key : ∀ s : Finset F, ∃ W₁, W.Isotopic W₁ ∧
      (∀ f ∈ s, W₁.HasPicture (φ f) U (tanglePicture (T' f)) ∅ fun _ => ∅) ∧
      (∀ f ∉ s, W₁.HasPicture (φ f) U (tanglePicture (T f)) ∅ fun _ => ∅) ∧
      FramedWeb.AgreeOutside (⋃ f, φ f '' U) W W₁ := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨W, .refl W, fun f hf => absurd hf (Finset.notMem_empty f),
        fun f _ => hpic f (hp f) (hr f), rfl, rfl, fun _ => rfl⟩
    | @insert g s hg ih =>
      obtain ⟨W₁, h1, h2, h3, h4⟩ := ih
      obtain ⟨h5, h6⟩ := isPlugged_of_hasPicture (hφ g) (fun q hq => nonneg_of_mem_tangleBox hq)
        (h3 g hg)
      obtain ⟨W₂, h7, h8, h9, -, h10⟩ := h5.exists_isotopic_of_class
        (hk.isOrientedBall_boxChart g (ε g)) (hφ g) (hT g) (hT' g) (hm g) (hm' g) (hends g) h6
      refine ⟨W₂, h1.trans _ _ _ h7, fun f hf => ?_, fun f hf => ?_, ?_⟩
      · by_cases hfg : f = g
        · exact hfg ▸ hpic g h8 h9
        · exact hasPicture_of_agreeOutside (h2 f ((Finset.mem_insert.1 hf).resolve_left hfg)) h10
            (hdisj hfg)
      · rw [Finset.mem_insert, not_or] at hf
        exact hasPicture_of_agreeOutside (h3 f hf.2) h10 (hdisj hf.1)
      · have h11 := agreeOutside_mono h10 (subset_iUnion (fun f => φ f '' U) g)
        exact ⟨h4.1.trans h11.1, h4.2.1.trans h11.2.1, fun k => (h4.2.2 k).trans (h11.2.2 k)⟩
  obtain ⟨W₁, h1, h2, -, h3⟩ := key Finset.univ
  have hout := h.placed.agreeOutside hk h'.placed h.highest h'.highest
  simp only [← image_boxChart] at hout
  have h4 := fun f => h2 f (Finset.mem_univ f)
  have h5 := fun f => hpic f (hp' f) (hr' f)
  have hpairs : (pairsOver (⋃ f, φ f '' U) : Set (TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ))) =
      ⋃ f, pairsOver (φ f '' U) := preimage_iUnion
  have e : W₁ = W' := FramedWeb.ext
    (eq_of_diff_eq (hpairs ▸ h3.1.symm.trans hout.1) fun f => (h4 f).1.trans (h5 f).1.symm)
    (eq_of_diff_eq (h3.2.1.symm.trans hout.2.1) fun f => (h4 f).2.1.trans (h5 f).2.1.symm)
    (funext fun k => eq_of_diff_eq ((h3.2.2 k).symm.trans (hout.2.2 k)) fun f =>
      ((h4 f).2.2 k).trans ((h5 f).2.2 k).symm)
  exact e ▸ h1

end FurtherTheorems.SLnInjective
