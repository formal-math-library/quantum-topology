/-
Low and high cores, and the frames made of them.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.Proofs.BasedSides.FrameJoined
import Canon.Lemmas.FurtherTheory.FloerNaturality.Proofs.BasedSides.Ordered
import Canon.Lemmas.FurtherTheory.FloerNaturality.Proofs.BasedSides.ThinCores

/-!
# Cores

A low core through `w` is the lower half of a frame, a high core the upper half. The part of the
manifold below a cut of a pseudo-gradient which has only low critical points below it is a low core,
and unions of low cores for one germ are low cores; the same holds for high cores.

## Main definitions and results

* `FurtherTheory.FloerNaturality.IsLowCore`, `FurtherTheory.FloerNaturality.IsHighCore`: cores;
* `FurtherTheory.FloerNaturality.IsLowCore.isFrame`: a low and a high core make a frame;
* `FurtherTheory.FloerNaturality.isLowCore_of_cut`, `FurtherTheory.FloerNaturality.isHighCore_of_cut`:
  the two parts of a splitting are cores.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace FurtherTheory.FloerNaturality

open Canon HandleCalculus

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]

/-- The closed set `A` with the seam `S` is the lower half of a frame through `w`. -/
structure IsLowCore (g : M → ℝ) (Z : M → E3) (S A : Set M) (w : M) : Prop where
  isClosed_seam : IsClosed S
  isClosed : IsClosed A
  seam_subset : S ⊆ A
  mem_seam : w ∈ S
  pos : ∀ x ∈ S, 0 < differential (𝓡 3) 𝓘(ℝ, ℝ) g x (Z x)
  lt : ∀ x ∈ A, x ≠ w → g x < g w
  flow_mem : ∀ {X : M → E3} {φ : ℝ → M → M}, IsFlowOf φ X →
    ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) M)) →
    (∀ x ∈ S, X =ᶠ[𝓝 x] Z) → ∀ x ∈ A, ∀ t ≤ 0, φ t x ∈ A
  nondegenerate : ∀ p ∈ A, IsCriticalPoint (𝓡 3) g p → IsNondegenerateCriticalPoint (𝓡 3) g p
  low : ∀ p ∈ A, IsCriticalPoint (𝓡 3) g p → IsLowCritical g p

/-- The closed set `B` with the seam `S` is the upper half of a frame through `w`. -/
structure IsHighCore (g : M → ℝ) (Z : M → E3) (S B : Set M) (w : M) : Prop where
  isClosed_seam : IsClosed S
  isClosed : IsClosed B
  seam_subset : S ⊆ B
  mem_seam : w ∈ S
  pos : ∀ x ∈ S, 0 < differential (𝓡 3) 𝓘(ℝ, ℝ) g x (Z x)
  lt : ∀ x ∈ B, x ≠ w → g w < g x
  flow_mem : ∀ {X : M → E3} {φ : ℝ → M → M}, IsFlowOf φ X →
    ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) M)) →
    (∀ x ∈ S, X =ᶠ[𝓝 x] Z) → ∀ x ∈ B, ∀ t, 0 ≤ t → φ t x ∈ B
  nondegenerate : ∀ p ∈ B, IsCriticalPoint (𝓡 3) g p → IsNondegenerateCriticalPoint (𝓡 3) g p
  high : ∀ p ∈ B, IsCriticalPoint (𝓡 3) g p → ¬IsLowCritical g p

variable {g g' : M → ℝ} {Z Z' : M → E3} {S S' A A' B B' : Set M} {w : M}

namespace IsLowCore

/-- The common point belongs to a low core. -/
theorem mem (h : IsLowCore g Z S A w) : w ∈ A := h.seam_subset h.mem_seam

/-- Being a low core depends only on the germs. -/
theorem congr (h : IsLowCore g Z S A w) (hg : ∀ x ∈ A, g' =ᶠ[𝓝 x] g) (hZ : ∀ x ∈ S, Z' =ᶠ[𝓝 x] Z) :
    IsLowCore g' Z' S A w where
  isClosed_seam := h.isClosed_seam
  isClosed := h.isClosed
  seam_subset := h.seam_subset
  mem_seam := h.mem_seam
  pos x hx := by
    rw [(hZ x hx).eq_of_nhds, show differential (𝓡 3) 𝓘(ℝ, ℝ) g' x = differential (𝓡 3) 𝓘(ℝ, ℝ) g x from
      (hg x (h.seam_subset hx)).mfderiv_eq]
    exact h.pos x hx
  lt x hx hxw := by
    rw [(hg x hx).eq_of_nhds, (hg w h.mem).eq_of_nhds]
    exact h.lt x hx hxw
  flow_mem hφ hX hXZ := h.flow_mem hφ hX fun x hx => (hXZ x hx).trans (hZ x hx)
  nondegenerate p hp hc := (h.nondegenerate p hp ((isCriticalPoint_iff_of_eventuallyEq (hg p hp)).1
    hc)).congr_of_eventuallyEq (hg p hp)
  low p hp hc := (isLowCritical_iff_of_eventuallyEq (hg p hp)).2
    (h.low p hp ((isCriticalPoint_iff_of_eventuallyEq (hg p hp)).1 hc))

/-- The union of two low cores for one germ is a low core. -/
theorem union (h : IsLowCore g Z S A w) (h' : IsLowCore g Z S' A' w) :
    IsLowCore g Z (S ∪ S') (A ∪ A') w where
  isClosed_seam := h.isClosed_seam.union h'.isClosed_seam
  isClosed := h.isClosed.union h'.isClosed
  seam_subset := union_subset_union h.seam_subset h'.seam_subset
  mem_seam := .inl h.mem_seam
  pos x hx := hx.elim (h.pos x) (h'.pos x)
  lt x hx hxw := hx.elim (fun hx => h.lt x hx hxw) fun hx => h'.lt x hx hxw
  flow_mem hφ hX hXZ x hx t ht := hx.imp
    (fun hx => h.flow_mem hφ hX (fun x hx => hXZ x (.inl hx)) x hx t ht)
    fun hx => h'.flow_mem hφ hX (fun x hx => hXZ x (.inr hx)) x hx t ht
  nondegenerate p hp := hp.elim (h.nondegenerate p) (h'.nondegenerate p)
  low p hp := hp.elim (h.low p) (h'.low p)

end IsLowCore

namespace IsHighCore

/-- The common point belongs to a high core. -/
theorem mem (h : IsHighCore g Z S B w) : w ∈ B := h.seam_subset h.mem_seam

/-- Being a high core depends only on the germs. -/
theorem congr (h : IsHighCore g Z S B w) (hg : ∀ x ∈ B, g' =ᶠ[𝓝 x] g) (hZ : ∀ x ∈ S, Z' =ᶠ[𝓝 x] Z) :
    IsHighCore g' Z' S B w where
  isClosed_seam := h.isClosed_seam
  isClosed := h.isClosed
  seam_subset := h.seam_subset
  mem_seam := h.mem_seam
  pos x hx := by
    rw [(hZ x hx).eq_of_nhds, show differential (𝓡 3) 𝓘(ℝ, ℝ) g' x = differential (𝓡 3) 𝓘(ℝ, ℝ) g x from
      (hg x (h.seam_subset hx)).mfderiv_eq]
    exact h.pos x hx
  lt x hx hxw := by
    rw [(hg x hx).eq_of_nhds, (hg w h.mem).eq_of_nhds]
    exact h.lt x hx hxw
  flow_mem hφ hX hXZ := h.flow_mem hφ hX fun x hx => (hXZ x hx).trans (hZ x hx)
  nondegenerate p hp hc := (h.nondegenerate p hp ((isCriticalPoint_iff_of_eventuallyEq (hg p hp)).1
    hc)).congr_of_eventuallyEq (hg p hp)
  high p hp hc := fun hl => h.high p hp ((isCriticalPoint_iff_of_eventuallyEq (hg p hp)).1 hc)
    ((isLowCritical_iff_of_eventuallyEq (hg p hp)).1 hl)

/-- The union of two high cores for one germ is a high core. -/
theorem union (h : IsHighCore g Z S B w) (h' : IsHighCore g Z S' B' w) :
    IsHighCore g Z (S ∪ S') (B ∪ B') w where
  isClosed_seam := h.isClosed_seam.union h'.isClosed_seam
  isClosed := h.isClosed.union h'.isClosed
  seam_subset := union_subset_union h.seam_subset h'.seam_subset
  mem_seam := .inl h.mem_seam
  pos x hx := hx.elim (h.pos x) (h'.pos x)
  lt x hx hxw := hx.elim (fun hx => h.lt x hx hxw) fun hx => h'.lt x hx hxw
  flow_mem hφ hX hXZ x hx t ht := hx.imp
    (fun hx => h.flow_mem hφ hX (fun x hx => hXZ x (.inl hx)) x hx t ht)
    fun hx => h'.flow_mem hφ hX (fun x hx => hXZ x (.inr hx)) x hx t ht
  nondegenerate p hp := hp.elim (h.nondegenerate p) (h'.nondegenerate p)
  high p hp := hp.elim (h.high p) (h'.high p)

end IsHighCore

/-- A low and a high core for one germ make a frame. -/
theorem IsLowCore.isFrame (hA : IsLowCore g Z S A w) (hB : IsHighCore g Z S' B w)
    (hZ : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, Z x⟩ : TangentBundle (𝓡 3) M)) :
    IsFrame g Z (S ∪ S') A B w where
  isClosed_seam := hA.isClosed_seam.union hB.isClosed_seam
  isClosed_low := hA.isClosed
  isClosed_high := hB.isClosed
  inter_eq := Subset.antisymm (fun x hx => by_contra fun hxw =>
    (hA.lt x hx.1 hxw).asymm (hB.lt x hx.2 hxw)) (singleton_subset_iff.2 ⟨hA.mem, hB.mem⟩)
  seam_subset := union_subset_union hA.seam_subset hB.seam_subset
  mem_seam := .inl hA.mem_seam
  contMDiff_field := hZ
  pos x hx := hx.elim (hA.pos x) (hB.pos x)
  eq_of_level := Eventually.of_forall fun x hx h0 => by_contra fun hxw =>
    hx.elim (fun hx => (hA.lt x hx hxw).ne h0) fun hx => (hB.lt x hx hxw).ne' h0
  flow_mem_low hφ hX hXZ := hA.flow_mem hφ hX fun x hx => hXZ x (.inl hx)
  flow_mem_high hφ hX hXZ := hB.flow_mem hφ hX fun x hx => hXZ x (.inr hx)
  nondegenerate p hp := hp.elim (hA.nondegenerate p) (hB.nondegenerate p)
  low := hA.low
  high := hB.high

/-- The part below a cut with only low critical points below it is a low core. -/
theorem isLowCore_of_cut {f a : M → ℝ} {X : M → E3} (hf : IsMorseFunction (𝓡 3) f)
    (hX : IsPseudoGradient f X) (ha : IsFlowCut X a) (haw : a w = 0)
    (hlt : ∀ x, a x ≤ 0 → x ≠ w → f x < f w)
    (hlow : ∀ p, IsCriticalPoint (𝓡 3) f p → a p < 0 → IsLowCritical f p) :
    IsLowCore f X {x | a x = 0} {x | a x ≤ 0} w where
  isClosed_seam := isClosed_eq ha.contMDiff.continuous continuous_const
  isClosed := isClosed_le ha.contMDiff.continuous continuous_const
  seam_subset x (hx : a x = 0) := hx.le
  mem_seam := haw
  pos x hx := hX.pos x fun hc => ha.ne_zero_of_field_eq_zero (hX.eq_zero x hc) hx
  lt := hlt
  flow_mem {Y φ} hφ hY hYX x (hx : a x ≤ 0) t ht := by
    have hcut : IsFlowCut Y a := ⟨ha.contMDiff, fun x hx => by
      rw [(hYX x hx).eq_of_nhds]; exact ha.pos x hx⟩
    show a (φ t x) ≤ 0
    rcases ht.eq_or_lt with rfl | hlt
    · rwa [hφ.map_zero]
    by_contra! h
    have := hcut.pos_of_lt hφ h.le hlt
    rw [hφ.map_zero] at this
    exact this.not_ge hx
  nondegenerate p _ := hf.2 p
  low p (hp : a p ≤ 0) hc := hlow p hc
    (lt_of_le_of_ne hp (ha.ne_zero_of_field_eq_zero (hX.eq_zero p hc)))

/-- The part above a cut with only high critical points above it is a high core. -/
theorem isHighCore_of_cut {f b : M → ℝ} {X : M → E3} (hf : IsMorseFunction (𝓡 3) f)
    (hX : IsPseudoGradient f X) (hb : IsFlowCut X b) (hbw : b w = 0)
    (hlt : ∀ x, 0 ≤ b x → x ≠ w → f w < f x)
    (hhigh : ∀ p, IsCriticalPoint (𝓡 3) f p → 0 < b p → ¬IsLowCritical f p) :
    IsHighCore f X {x | b x = 0} {x | 0 ≤ b x} w where
  isClosed_seam := isClosed_eq hb.contMDiff.continuous continuous_const
  isClosed := isClosed_le continuous_const hb.contMDiff.continuous
  seam_subset x (hx : b x = 0) := hx.ge
  mem_seam := hbw
  pos x hx := hX.pos x fun hc => hb.ne_zero_of_field_eq_zero (hX.eq_zero x hc) hx
  lt := hlt
  flow_mem {Y φ} hφ hY hYX x (hx : 0 ≤ b x) t ht := by
    have hcut : IsFlowCut Y b := ⟨hb.contMDiff, fun x hx => by
      rw [(hYX x hx).eq_of_nhds]; exact hb.pos x hx⟩
    show 0 ≤ b (φ t x)
    rcases ht.eq_or_lt with rfl | hlt
    · rwa [hφ.map_zero]
    exact (hcut.pos_of_lt hφ (by rwa [hφ.map_zero]) hlt).le
  nondegenerate p _ := hf.2 p
  high p (hp : 0 ≤ b p) hc := hhigh p hc
    (lt_of_le_of_ne hp (hb.ne_zero_of_field_eq_zero (hX.eq_zero p hc)).symm)

end FurtherTheory.FloerNaturality

end
