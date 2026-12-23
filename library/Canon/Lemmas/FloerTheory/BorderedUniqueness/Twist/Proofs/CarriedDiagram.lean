/-
Bordered diagrams, codes and crossings carried along a homeomorphism of surfaces.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Analytic.CodeTransport
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Export.CodeTransport
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Taming.Proofs.CarriedCurves

/-!
# Diagrams carried along a homeomorphism of surfaces

Circles carried along a homeomorphism of surfaces have the same code, are nice if the circles are,
and keep their crossings and the connectedness of complements.

## Main results

* `FloerTheory.BorderedUniqueness.IsCarried.isBorderedCode`,
  `FloerTheory.BorderedUniqueness.IsCarried.isNiceBorderedDiagram`: codes and niceness.
* `FloerTheory.BorderedUniqueness.IsCarried.isConnected_sdiff`: complements.
* `FloerTheory.BorderedUniqueness.exists_crossingChart_carried`: crossings of unions of circles.
-/

open Set Topology Filter HeegaardFloer BorderedFloer
open scoped Real

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {M : Type*} [TopologicalSpace M] {S S' : Set M} {h : S ≃ₜ S'}

/-- The surface read in the other one. -/
theorem isEmbedding_carried (h : S ≃ₜ S') :
    IsEmbedding (fun y : S => (h y : M)) ∧ range (fun y : S => (h y : M)) = S' := by
  refine ⟨IsEmbedding.subtypeVal.comp h.isEmbedding, ?_⟩
  rw [show (fun y : S => (h y : M)) = Subtype.val ∘ h from rfl, range_comp, h.range_coe, image_univ,
    Subtype.range_coe]

/-- A crossing of two sets is carried to a crossing of sets they correspond to. -/
theorem exists_crossingChart_carried {A B A' B' : Set M}
    (hA : ∀ y : S, (h y : M) ∈ A' ↔ (y : M) ∈ A) (hB : ∀ y : S, (h y : M) ∈ B' ↔ (y : M) ∈ B)
    {p : S} (hc : ∃ c, Manifold3.IsCrossingChart S A B p c) :
    ∃ c, Manifold3.IsCrossingChart S' A' B' (h p) c := by
  obtain ⟨c, hct, hc0, hc⟩ := hc
  refine ⟨h.symm.transOpenPartialHomeomorph c, hct, ?_, fun z hz => ?_⟩
  · exact congrArg (fun x : S => (h x : M)) (Subtype.ext hc0 : c.symm 0 = p)
  · exact ⟨(hA (c.symm z)).trans (hc z hz).1, (hB (c.symm z)).trans (hc z hz).2⟩

variable {ι : Type*} {a a' : ι → Circle → M}

/-- Membership of the union of carried curves. -/
theorem IsCarried.mem_iUnion_iff (ha : IsCarried h a a') (y : S) :
    (h y : M) ∈ ⋃ i, range (a' i) ↔ (y : M) ∈ ⋃ i, range (a i) := by
  simp only [mem_iUnion, ha.mem_range_iff]

/-- A connected complement of curves is carried to one. -/
theorem IsCarried.isConnected_sdiff (ha : IsCarried h a a')
    (hc : IsConnected (S \ ⋃ i, range (a i))) : IsConnected (S' \ ⋃ i, range (a' i)) := by
  obtain ⟨hE, hEr⟩ := isEmbedding_carried h
  set A : Set S := {y | (y : M) ∉ ⋃ i, range (a i)}
  have hA : Subtype.val '' A = S \ ⋃ i, range (a i) := by
    ext x
    exact ⟨fun ⟨y, hy, e⟩ => e ▸ ⟨y.2, hy⟩, fun hx => ⟨⟨x, hx.1⟩, hx.2, rfl⟩⟩
  have himage : (fun y : S => (h y : M)) '' A = S' \ ⋃ i, range (a' i) := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨(h y).2, fun hm => hy ((ha.mem_iUnion_iff y).1 hm)⟩
    · rintro ⟨hx, hn⟩
      obtain ⟨y, rfl⟩ : x ∈ range fun y : S => (h y : M) := by rwa [hEr]
      exact ⟨y, fun hm => hn ((ha.mem_iUnion_iff y).2 hm), rfl⟩
  rw [← himage]
  have hAc : IsConnected A := by
    refine ⟨image_nonempty.1 (hA ▸ hc.nonempty),
      IsEmbedding.subtypeVal.isInducing.isPreconnected_image.1 ?_⟩
    rw [hA]
    exact hc.isPreconnected
  exact hAc.image _ hE.continuous.continuousOn

/-- Curves with carried partners lie on the surface. -/
theorem IsCarried.apply_mem (ha : IsCarried h a a') (i : ι) (u : Circle) : a i u ∈ S := by
  obtain ⟨x, hx, -⟩ := ha i u
  exact hx ▸ x.2

private theorem range_carried (ha : IsCarried h a a') (i : ι) :
    range (a' i) = (fun y : S => (h y : M)) '' range fun u => (⟨a i u, ha.apply_mem i u⟩ : S) := by
  rw [← range_comp]
  exact congrArg range (funext fun u => (ha.apply_eq i u (ha.apply_mem i u)).symm)

private theorem mk_mem_range_iff (ha : IsCarried h a a') (i : ι) (x : S) :
    (x ∈ range fun u => (⟨a i u, ha.apply_mem i u⟩ : S)) ↔
      (Homeomorph.refl S x : M) ∈ range (a i) :=
  ⟨fun ⟨u, hu⟩ => ⟨u, congrArg Subtype.val hu⟩, fun ⟨u, hu⟩ => ⟨u, Subtype.ext hu⟩⟩

private theorem germ_carried {l l' : Fin 2 → Circle → M} (hl : IsCarried h l l') :
    ∀ s, ∀ ε > 0, ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ t' ∈ Ioo 0 ε, l' s (Circle.exp (2 * π * -t)) =
      (fun y : S => (h y : M)) ⟨l s (Circle.exp (2 * π * -t')), hl.apply_mem s _⟩ := by
  intro s ε hε
  filter_upwards [Ioo_mem_nhdsGT hε] with t ht
  exact ⟨t, ht, (hl.apply_eq s _ (hl.apply_mem s _)).symm⟩

variable {g m : ℕ} {a a' : Fin g → Circle → M} {b b' : Fin (g + 1) → Circle → M}
  {l l' : Fin 2 → Circle → M} (ha : IsCarried h a a') (hb : IsCarried h b b')
  (hl : IsCarried h l l')

include ha hb hl

private theorem subset_surface :
    (⋃ i, range (a i)) ∪ (⋃ s, range (l s)) ∪ (⋃ j, range (b j)) ⊆ S := by
  simp only [union_subset_iff, iUnion_subset_iff, range_subset_iff]
  exact ⟨⟨ha.apply_mem, hl.apply_mem⟩, hb.apply_mem⟩

/-- **The carried circles have the same code.** -/
theorem IsCarried.isBorderedCode {p₀ : Fin m} {edge : Fin m × ZMod 4 → Fin m × ZMod 4}
    {low : Fin m → Fin g ⊕ Fin 2} {up : Fin m → Fin (g + 1)} {P : Finset (Fin m × ZMod 4)}
    (hc : IsBorderedCode S a b l p₀ edge low up P) :
    IsBorderedCode S' a' b' l' p₀ edge low up P := by
  obtain ⟨pt, c, w, hcode⟩ := hc
  obtain ⟨pt', w', -, -, hcode'⟩ := isBorderedCodeAt_pullback (Homeomorph.refl S)
    (mk_mem_range_iff ha) (mk_mem_range_iff hb)
    (l' := fun s u => (⟨l s u, hl.apply_mem s u⟩ : S)) (fun _ _ => rfl)
    (subset_surface ha hb hl) hcode
  exact ⟨_, _, _, isBorderedCodeAt_embedding (isEmbedding_carried h).1 (isEmbedding_carried h).2
    (range_carried ha) (range_carried hb) (range_carried hl)
    (hl.apply_eq 0 1 (hl.apply_mem 0 1)).symm (germ_carried hl) hcode'⟩

/-- **Carried circles of a nice diagram form a nice diagram.** -/
theorem IsCarried.isNiceBorderedDiagram (hn : IsNiceBorderedDiagram S a b l) :
    IsNiceBorderedDiagram S' a' b' l' :=
  isNiceBorderedDiagram_embedding (isEmbedding_carried h).1 (isEmbedding_carried h).2
    (range_carried ha) (range_carried hb) (range_carried hl)
    (hl.apply_eq 0 1 (hl.apply_mem 0 1)).symm (germ_carried hl)
    (isNiceBorderedDiagram_pullback (Homeomorph.refl S)
      (mk_mem_range_iff ha) (mk_mem_range_iff hb)
      (l' := fun s u => (⟨l s u, hl.apply_mem s u⟩ : S)) (fun _ _ => rfl)
      (subset_surface ha hb hl) hn)

end FloerTheory.BorderedUniqueness

end
