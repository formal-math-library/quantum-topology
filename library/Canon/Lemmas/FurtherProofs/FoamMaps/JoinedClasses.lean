/-
Two instantons with the same limit in the middle make up one marked bundle.
-/
import Canon.Lemmas.GaugeAnalysis.WebCriticalClass
import Canon.Lemmas.FurtherProofs.FoamMaps.ChangedLimits
import Canon.Lemmas.FurtherProofs.FoamMaps.ExistsJoined
import Canon.Lemmas.FurtherProofs.FoamMaps.JoinOn
import Canon.Lemmas.FurtherProofs.FoamMaps.JoinedIso
import Canon.Lemmas.FurtherProofs.FoamMaps.MarkedSlices
import Canon.Lemmas.FurtherProofs.FoamMaps.PartMarked
import Canon.Lemmas.FurtherProofs.FoamMaps.StaticIso
import Canon.Lemmas.FurtherProofs.Orbifold.Official.Classes

/-!
# Two instantons make up one marked bundle

Classes of instantons of index zero on two cobordisms with the same limit in the middle make up a
marked bundle over the composite, which is unique up to isomorphism.

## Main result

* `FurtherProofs.FoamMaps.Composite.exists_joinOn`
-/

open scoped Manifold ContDiff
open Set InstantonWeb GaugeAnalysis GaugeAnalysis.BifoldConnection
open FarTopology.Excision.FrameHolonomy (mul_star_of_isRotation)
open GaugeAnalysis.MarkedExamples (equivalence_isIso)
open FurtherProofs.Orbifold.Official (IsFree)

namespace FurtherProofs.FoamMaps.Composite

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {S U w S' U' w' S'' U'' w'' : Set M} {a : FloerData (𝓡 3) S U w} {b : FloerData (𝓡 3) S' U' w'}
  {c : FloerData (𝓡 3) S'' U'' w''} {S₁ U₁ w₁ S₂ U₂ w₂ S₃ U₃ w₃ : Set (ℝ × M)}
  {X : CylinderCobordism a.metric a.perturbation b.metric b.perturbation S₁ U₁ w₁}
  {Y : CylinderCobordism b.metric b.perturbation c.metric c.perturbation S₂ U₂ w₂}
  {Z : CylinderCobordism a.metric a.perturbation c.metric c.perturbation S₃ U₃ w₃}

/-- On the first end a joined bundle is the pull-back of the limit of its first part. -/
private theorem IsJoined.isMarkedPullBack_left {h : Composite X Y Z} {T : X.Triple}
    (hT : X.HasLimits T) {β : MarkedConnection b.atlas U' w'} {c₂ : MarkedConnection Y.atlas U₂ w₂}
    {d : MarkedConnection Z.atlas U₃ w₃} (hd : h.IsJoined T.1 β c₂ d) :
    IsMarkedPullBack d T.2.1 (Iio 0) Z.left.index := by
  obtain ⟨h1, h2, h3, -⟩ := hT.2.2.1
  rw [show Z.left.index = fun i => h.index (.inl (X.left.index i)) from funext h.index_left]
  exact hd.isMarkedPart_early.isMarkedPullBack_comp (X.left.isPiece isOpen_Iio) ⟨h1, h2, h3⟩

/-- Isomorphic connections make up isomorphic marked bundles. -/
private theorem IsJoined.sameBundle [CompactSpace M] {h : Composite X Y Z} (hb : IsFree b)
    (hU : ∀ t : ℝ, ∃ f : ℝ × (ℝ × M) → ℝ × M,
      ContinuousOn f (Icc 0 1 ×ˢ (U₃ \ (S₃ ∪ w₃))) ∧
        MapsTo f (Icc 0 1 ×ˢ (U₃ \ (S₃ ∪ w₃))) (U₃ \ (S₃ ∪ w₃)) ∧
          ∀ p ∈ U₃ \ (S₃ ∪ w₃), f (0, p) = p ∧ (f (1, p)).1 = t)
    {T T₁ : X.Triple} {T' T₁' : Y.Triple} (hT : X.HasLimits T) (hT₁ : X.HasLimits T₁)
    (hT' : Y.HasLimits T') (hT₁' : Y.HasLimits T₁') {τ : FrameZeroForm X.atlas}
    (hτ : T.1.IsIso T₁.1 τ) {τ' : FrameZeroForm Y.atlas} (hτ' : T'.1.IsIso T₁'.1 τ')
    (e : T.2.2 = T'.2.1) (e₁ : T₁.2.2 = T₁'.2.1) {d d₁ : MarkedConnection Z.atlas U₃ w₃}
    (hd : h.IsJoined T.1 T.2.2 T'.1 d) (hd₁ : h.IsJoined T₁.1 T₁.2.2 T₁'.1 d₁) :
    d.SameBundle d₁ := by
  obtain ⟨q, σ, ρ, r, hq, hσ, hρ, hl, hr⟩ := X.exists_static hT hT₁ hτ
  obtain ⟨q', ρ', -, r', hq', hρ', -, hl', -⟩ := Y.exists_static hT' hT₁' hτ'
  rw [← e, ← e₁] at hρ'
  -- the isomorphisms of the limits in the middle are the same
  have h1 (i) (x) (hx : x ∈ b.atlas.domain i) : ρ' i x = ρ i x := by
    have h2 : star (ρ' i x) * ρ i x = 1 :=
      hb ⟨T.2.2, hT.2.1⟩ _ (isIso_trans hρ (isIso_symm hρ')) i x hx
    rw [← mul_one (ρ' i x), ← h2, ← mul_assoc, mul_star_of_isRotation (hρ'.1.2.1 i x hx), one_mul]
  obtain ⟨τ₃, hτ₃, h3, -⟩ := h.exists_isBundleIso hd hd₁ (isBundleIso_trans hq.isBundleIso hτ.1)
    (isBundleIso_trans hq'.isBundleIso hτ'.1) hρ.1 (r := max r r')
    (fun i t ht x hx => hr i t ((le_max_left _ _).trans_lt ht) x hx)
    (fun i t ht x hx => (hl' i t (ht.trans_le (neg_le_neg (le_max_right _ _))) x hx).trans
      (h1 i x hx))
  -- a slice before the first part
  obtain ⟨t, ht, ht₀⟩ : ∃ t : ℝ, t < -r ∧ t < 0 :=
    ⟨min (-r) 0 - 1, (sub_one_lt _).trans_le (min_le_left _ _),
      (sub_one_lt _).trans_le (min_le_right _ _)⟩
  obtain ⟨f, hf, hfm, hf'⟩ := hU t
  refine Z.sameBundle_of_isCompatible_slice (hd.isMarkedPullBack_left hT)
    (hd₁.isMarkedPullBack_left hT₁) hτ₃ ht₀ (isCompatible_congr hσ.2.2 fun i x hx => ?_) hf hfm hf'
  rw [h.index_left, h3 _ _ (X.left.domain_index i ▸ ⟨ht₀, hx⟩)]
  exact (hl i t ht x hx).symm

/-- **Two instantons with the same limit in the middle** make up one marked bundle. -/
theorem exists_joinOn [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] (h : Composite X Y Z)
    (hb : IsFree b)
    (hU : ∀ t : ℝ, ∃ f : ℝ × (ℝ × M) → ℝ × M,
      ContinuousOn f (Icc 0 1 ×ˢ (U₃ \ (S₃ ∪ w₃))) ∧
        MapsTo f (Icc 0 1 ×ˢ (U₃ \ (S₃ ∪ w₃))) (U₃ \ (S₃ ∪ w₃)) ∧
          ∀ p ∈ U₃ \ (S₃ ∪ w₃), f (0, p) = p ∧ (f (1, p)).1 = t)
    {x : a.CriticalClass} {y : b.CriticalClass} {z : c.CriticalClass} (q : X.ModuliSpace x y)
    (q' : Y.ModuliSpace y z) : ∃ d, ∀ d', h.JoinOn d' q q' ↔ d'.SameBundle d := by
  obtain ⟨T, rfl⟩ := Quot.exists_rep q
  obtain ⟨T', rfl⟩ := Quot.exists_rep q'
  obtain ⟨hT, hT₀, hTx, hTy⟩ := T.2
  obtain ⟨hT', hT₀', hTy', hTz⟩ := T'.2
  -- instantons with one limit in the middle
  obtain ⟨β, σ, hσ, hβ⟩ := T.1.2.2.exists_isReduced
  obtain ⟨σ', hσ'⟩ := (criticalClass_eq_iff b _ _).1 (hTy'.trans hTy.symm)
  obtain ⟨c₁, τ₁, hc₁, hl₁⟩ := X.exists_isIso_right hT₀.1 hσ hβ
  obtain ⟨c₂, τ₂, hc₂, hl₂⟩ := Y.exists_isIso_left hT₀'.1 (isIso_trans hσ' hσ) hβ
  have h₁ := X.isInstanton_of_isIso hT₀.1 hl₁ hc₁
  have h₂ := Y.isInstanton_of_isIso hT₀'.1 hl₂ hc₂
  have hy : (Quot.mk _ ⟨β, hl₁.2.1⟩ : b.CriticalClass) = y :=
    (Quot.sound ⟨_, isIso_symm hσ⟩).trans hTy
  let T₁ : X.ZeroInstanton x y := ⟨(c₁, T.1.2.1, β), h₁.1 hT, h₁.2.2 0 hT₀, hTx, hy⟩
  let T₁' : Y.ZeroInstanton y z := ⟨(c₂, β, T'.1.2.2), h₂.1 hT', h₂.2.2 0 hT₀', hy, hTz⟩
  obtain ⟨d, hd⟩ := h.exists_isJoined (c₁ := c₁) (β := β) (c₂ := c₂)
    ⟨hl₁.2.2.2.1, hl₁.2.2.2.2.1, hl₁.2.2.2.2.2.1⟩ ⟨hl₂.2.2.1.1, hl₂.2.2.1.2.1, hl₂.2.2.1.2.2.1⟩
  refine ⟨d, fun d' => ⟨?_, fun hd' => ⟨T₁, T₁', d, Quot.sound ⟨_, isIso_symm hc₁⟩,
    Quot.sound ⟨_, isIso_symm hc₂⟩, rfl, hd, hd'⟩⟩⟩
  rintro ⟨T₂, T₂', d₂, h3, h4, h5, h6, h7⟩
  obtain ⟨τ, hτ⟩ := ((equivalence_isIso (A := X.atlas)).comap fun T : X.ZeroInstanton x y =>
    T.1.1).eqvGen_iff.1 (Quot.eqvGen_exact h3)
  obtain ⟨τ', hτ'⟩ := ((equivalence_isIso (A := Y.atlas)).comap fun T : Y.ZeroInstanton y z =>
    T.1.1).eqvGen_iff.1 (Quot.eqvGen_exact h4)
  exact h7.trans (h6.sameBundle hb hU T₂.2.2.1.1 hl₁ T₂'.2.2.1.1 hl₂ (isIso_trans hτ hc₁)
    (isIso_trans hτ' hc₂) h5 rfl hd)

end FurtherProofs.FoamMaps.Composite
