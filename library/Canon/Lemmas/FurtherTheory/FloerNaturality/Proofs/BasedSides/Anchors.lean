/-
Ordered functions with one germ along an orbit through the basepoint.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.Proofs.BasedSides.Potential

/-!
# Anchors

An anchor is the germ of a function and a field along the closure of one orbit, which leads from a
minimum `m` through the point `w` of the level zero to a maximum `m'`. An ordered function with a
field is anchored when it has this germ and the zeros of the field are linear. The points whose
orbits do not cross the level zero form its spines. Every neighbourhood of the spines and the anchor
holds cores.

## Main definitions and results

* `FurtherTheory.FloerNaturality.IsAnchor`, `FurtherTheory.FloerNaturality.IsAnchored`;
* `FurtherTheory.FloerNaturality.IsAnchored.pushField`: diffeomorphisms at rest near the anchor;
* `FurtherTheory.FloerNaturality.IsAnchored.exists_isCored`: thin cores.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace FurtherTheory.FloerNaturality

open Canon HandleCalculus

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]

/-- The germ of `g` and `Z` along `E`, which is for every field with this germ the orbit of `w` with
its limits, a minimum `m` and a maximum `m'` of `g`. -/
structure IsAnchor (g : M → ℝ) (Z : M → E3) (E : Set M) (w m m' : M) : Prop where
  isClosed : IsClosed E
  apply_eq : g w = 0
  isLinearZero_bot : IsLinearZero Z m 0
  isLinearZero_top : IsLinearZero Z m' 3
  eq_insert : ∀ {X : M → E3} {φ : ℝ → M → M}, IsFlowOf φ X →
    ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) M)) →
    (∀ x ∈ E, X =ᶠ[𝓝 x] Z) → E = insert m (insert m' (range fun t => φ t w)) ∧
      Tendsto (fun t => φ t w) atBot (𝓝 m) ∧ Tendsto (fun t => φ t w) atTop (𝓝 m')

/-- The ordered function `f` and its field `X`, with linear zeros, have the germ of `g` and `Z`
along `E`. -/
structure IsAnchored (g : M → ℝ) (Z : M → E3) (E : Set M) (f : M → ℝ) (X : M → E3) : Prop where
  ordered : IsOrdered f X
  isLinearZero : ∀ p, IsCriticalPoint (𝓡 3) f p → ∃ i, IsLinearZero X p i
  eq : ∀ x ∈ E, f =ᶠ[𝓝 x] g ∧ X =ᶠ[𝓝 x] Z

/-- The points whose orbits do not meet the level zero. -/
def spines (φ : ℝ → M → M) (f : M → ℝ) : Set M := (IsFlowCut.crossed φ f)ᶜ

variable {g f : M → ℝ} {Z X : M → E3} {E : Set M} {w m m' : M} {φ : ℝ → M → M}

/-- A linear zero is carried to a linear zero. -/
theorem isLinearZero_pushField (e : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) {p : M} {i : ℕ} (h : IsLinearZero X p i) :
    IsLinearZero (pushField e X) (e p) i := by
  obtain ⟨hi, χ, hχ, hp, hp0, hlin⟩ := h
  refine ⟨hi, e.symm.toHomeomorph.toOpenPartialHomeomorph.trans χ,
    (e.symm.toHomeomorph.toOpenPartialHomeomorph.trans χ).mem_maximalAtlas_of_contMDiffOn
      ((contMDiffOn_of_mem_maximalAtlas hχ).comp e.symm.contMDiff.contMDiffOn fun x hx => hx.2)
      (e.contMDiff.comp_contMDiffOn
        ((contMDiffOn_symm_of_mem_maximalAtlas hχ).mono fun y hy => hy.1)), ?_, ?_, fun y hy l => ?_⟩
  · exact ⟨trivial, by simpa using hp⟩
  · show χ (e.symm (e p)) = 0
    rw [e.symm_apply_apply, hp0]
  · obtain ⟨x, rfl⟩ : ∃ x, e x = y := e.surjective y
    have hx : x ∈ χ.source := by
      have h1 : e.symm (e x) ∈ χ.source := hy.2
      rwa [e.symm_apply_apply] at h1
    have h1 : MDifferentiableAt (𝓡 3) (𝓡 3) (χ ∘ e.symm) (e x) := by
      refine MDifferentiableAt.comp (e x) ?_ (e.symm.contMDiff.mdifferentiableAt (by simp))
      rw [e.symm_apply_apply]
      exact (contMDiffAt_of_mem_maximalAtlas hχ hx).mdifferentiableAt (by simp)
    have h2 := mfderiv_comp x h1 (e.contMDiff.mdifferentiableAt (by simp))
    rw [show (χ ∘ e.symm) ∘ e = χ from funext fun z => by simp] at h2
    have h3 : differential (𝓡 3) (𝓡 3) (χ ∘ e.symm) (e x) (pushField e X (e x)) =
        differential (𝓡 3) (𝓡 3) χ x (X x) := by
      rw [pushField_apply]
      exact (DFunLike.congr_fun h2 (X x)).symm
    show differential (𝓡 3) (𝓡 3) (χ ∘ e.symm) (e x) (pushField e X (e x)) l =
      morseSign i l * χ (e.symm (e x)) l
    rw [h3, e.symm_apply_apply]
    exact hlin x hx l

/-- Diffeomorphisms at rest near the anchor carry anchored functions to such. -/
theorem IsAnchored.pushField (h : IsAnchored g Z E f X) (e : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M)
    (he : ∀ x ∈ E, ∀ᶠ y in 𝓝 x, e y = y) : IsAnchored g Z E (f ∘ e.symm) (pushField e X) where
  ordered := h.ordered.pushField e
  isLinearZero y hy := by
    obtain ⟨x, rfl⟩ : ∃ x, e x = y := e.surjective y
    obtain ⟨i, hi⟩ := h.isLinearZero x ((isCriticalPoint_comp_symm_iff e h.ordered.morse.1 x).1 hy)
    exact ⟨i, isLinearZero_pushField e hi⟩
  eq x hx := by
    obtain ⟨h1, h2⟩ := eventuallyEq_of_eventually_eq (he x hx) f X
    exact ⟨h1.trans (h.eq x hx).1, h2.trans (h.eq x hx).2⟩

variable [T2Space M] [CompactSpace M]

/-- **Thin cores.** Every neighbourhood of the spines and the anchor holds cores. -/
theorem IsAnchored.exists_isCored (h : IsAnchored g Z E f X) (hE : IsAnchor g Z E w m m')
    (hφ : IsFlowOf φ X) {O : Set M} (hO : IsOpen O) (hsp : spines φ f ⊆ O) (hEO : E ⊆ O) :
    ∃ a b, IsCored f X a b w ∧ cores a b ⊆ O := by
  have hs := h.ordered.splitting
  have hX := hs.pseudoGradient.contMDiff_field
  obtain ⟨hins, -, -⟩ := hE.eq_insert hφ hX fun x hx => (h.eq x hx).2
  have horb : ∀ t, φ t w ∈ E := fun t => hins ▸ .inr (.inr ⟨t, rfl⟩)
  have hw : w ∈ E := by simpa [hφ.map_zero] using horb 0
  have hfw : f w = 0 := (h.eq w hw).1.eq_of_nhds.trans hE.apply_eq
  have hcrit : ∀ p, IsCriticalPoint (𝓡 3) f p → p ∉ IsFlowCut.crossed φ f := fun p hp ⟨t, ht⟩ => by
    rw [hφ.eq_self_of_field_eq_zero hX (hs.pseudoGradient.eq_zero p hp)] at ht
    exact hs.cut.ne_zero_of_field_eq_zero (hs.pseudoGradient.eq_zero p hp) ht
  obtain ⟨a, ha, haO, haw, hlow, haf⟩ := exists_thin_low hs.cut hφ hfw hO
    (fun x hx => hsp fun ⟨t, ht⟩ => (hx t).ne ht) fun t _ => hEO (horb t)
  obtain ⟨b, hb, hbO, hbw, hhigh, hbf⟩ := exists_thin_high hs.cut hφ hfw hO
    (fun x hx => hsp fun ⟨t, ht⟩ => (hx t).ne' ht) fun t _ => hEO (horb t)
  exact ⟨a, b, ⟨h.ordered, ⟨hs.pseudoGradient, ha, fun p hp => by
    rw [haf p (hcrit p hp), hs.neg_iff p hp]⟩, ⟨hs.pseudoGradient, hb, fun p hp => by
    rw [hbf p (hcrit p hp), hs.neg_iff p hp]⟩, hfw, haw, hbw, hlow, hhigh⟩,
    fun x hx => hx.elim (haO x) (hbO x)⟩

end FurtherTheory.FloerNaturality

end
