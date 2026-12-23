/-
The compact components of a closed smooth curve of the plane.
-/
import Canon.Lemmas.FurtherNotions.AnnularCobordism.RoundCurve

/-!
# The compact components of a plane curve

A closed smooth curve of the plane whose compact components lie in a bounded set consists of a
closed curve without compact components and finitely many circles around discs off this curve.

## Main definitions

* `FurtherNotions.AnnularCobordism.longPart X`: the union of the components that are not compact.

## Main results

* `FurtherNotions.AnnularCobordism.exists_union_circles`
-/

open Set Topology Jordan PlaneCurve

namespace FurtherNotions.AnnularCobordism

/-- The components of a closed set are closed. -/
theorem isClosed_connectedComponentIn {E : Type*} [TopologicalSpace E] {F : Set E}
    (hF : IsClosed F) (x : E) : IsClosed (connectedComponentIn F x) := by
  by_cases hx : x ∈ F
  · exact isClosed_of_closure_subset (isPreconnected_connectedComponentIn.closure
      |>.subset_connectedComponentIn (subset_closure (mem_connectedComponentIn hx))
        (closure_minimal (connectedComponentIn_subset F x) hF))
  · rw [connectedComponentIn_eq_empty hx]
    exact isClosed_empty

/-- A vertical segment lies in one component. -/
theorem mem_component_of_vertical {X : Set ℂ} {p : ℂ} {I : Set ℝ} (hI : IsPreconnected I)
    (hp : p.im ∈ I) (h : ∀ t ∈ I, (⟨p.re, t⟩ : ℂ) ∈ X) {t : ℝ} (ht : t ∈ I) :
    (⟨p.re, t⟩ : ℂ) ∈ connectedComponentIn X p := by
  have hc : Continuous fun t : ℝ => (⟨p.re, t⟩ : ℂ) :=
    Complex.equivRealProdCLM.symm.continuous.comp (continuous_const.prodMk continuous_id)
  refine (hI.image _ hc.continuousOn).subset_connectedComponentIn (F := X) ⟨p.im, hp, rfl⟩ ?_
    (mem_image_of_mem _ ht)
  rintro _ ⟨s, hs, rfl⟩
  exact h s hs

/-- A component that contains a vertical ray is not compact. -/
theorem not_isCompact_of_ray {X : Set ℂ} {p : ℂ}
    (h : (∀ t ≤ p.im, (⟨p.re, t⟩ : ℂ) ∈ X) ∨ ∀ t, p.im ≤ t → (⟨p.re, t⟩ : ℂ) ∈ X) :
    ¬ IsCompact (connectedComponentIn X p) := by
  intro hc
  obtain ⟨R, hR⟩ := (hc.image Complex.continuous_im).isBounded.exists_norm_le
  have key : ∀ I : Set ℝ, IsPreconnected I → p.im ∈ I → (∀ t ∈ I, (⟨p.re, t⟩ : ℂ) ∈ X) →
      ∀ t ∈ I, |t| ≤ R := fun I hI hp hIX t ht =>
    hR t ⟨_, mem_component_of_vertical hI hp hIX ht, rfl⟩
  rcases h with h | h
  · have h1 := key (Iic p.im) isPreconnected_Iic self_mem_Iic h _
      (mem_Iic.2 (min_le_left p.im (-(R + 1))))
    linarith [neg_abs_le (min p.im (-(R + 1))), min_le_right p.im (-(R + 1))]
  · have h1 := key (Ici p.im) isPreconnected_Ici self_mem_Ici h _
      (mem_Ici.2 (le_max_left p.im (R + 1)))
    linarith [le_abs_self (max p.im (R + 1)), le_max_right p.im (R + 1)]

/-- The components of a smooth curve are open in it. -/
theorem exists_inter_subset_component {X : Set ℂ} {p : ℂ} (h : IsCurveAt X p) (hp : p ∈ X) :
    ∃ V : Set ℂ, IsOpen V ∧ p ∈ V ∧ X ∩ V ⊆ connectedComponentIn X p := by
  obtain ⟨g, hg, t, ht⟩ := h.exists_arc hp
  obtain ⟨V, hV, hgV⟩ := isOpen_induced_iff.1 hg.isOpen_range
  have h1 : range (fun t => (g t : ℂ)) ⊆ connectedComponentIn X p :=
    (isPreconnected_range (continuous_subtype_val.comp hg.continuous)).subset_connectedComponentIn
      ⟨t, congrArg Subtype.val ht⟩ (range_subset_iff.2 fun t => (g t).2)
  refine ⟨V, hV, hgV.ge ⟨t, ht⟩, fun x hx => ?_⟩
  obtain ⟨s, hs⟩ := hgV.le (show (⟨x, hx.1⟩ : X) ∈ _ from hx.2)
  exact h1 ⟨s, congrArg Subtype.val hs⟩

/-- The union of the components that are not compact. -/
def longPart (X : Set ℂ) : Set ℂ := {p ∈ X | ¬ IsCompact (connectedComponentIn X p)}

/-- The components that are not compact lie in the given set. -/
theorem longPart_subset (X : Set ℂ) : longPart X ⊆ X := sep_subset _ _

/-- A union of components of a closed smooth curve is a closed smooth curve. -/
theorem isClosed_sep_component {X : Set ℂ} (hX : IsClosed X) (h : ∀ p ∈ X, IsCurveAt X p)
    (P : Set ℂ → Prop) : IsClosed {p ∈ X | P (connectedComponentIn X p)} ∧
      ∀ p ∈ {p ∈ X | P (connectedComponentIn X p)},
        IsCurveAt {p ∈ X | P (connectedComponentIn X p)} p := by
  refine ⟨isClosed_of_closure_subset fun q hq => ?_, fun p hp => ?_⟩
  · have hqX : q ∈ X := closure_minimal (sep_subset _ _) hX hq
    obtain ⟨V, hV, hqV, hVX⟩ := exists_inter_subset_component (h q hqX) hqX
    obtain ⟨p, hpV, hpX, hp⟩ := mem_closure_iff.1 hq V hV hqV
    exact ⟨hqX, by rwa [connectedComponentIn_eq (hVX ⟨hpX, hpV⟩)]⟩
  · obtain ⟨V, hV, hpV, hVX⟩ := exists_inter_subset_component (h p hp.1) hp.1
    refine (h p hp.1).of_inter_eq hV hpV (Subset.antisymm (fun x hx => ⟨⟨hx.1, ?_⟩, hx.2⟩)
      (inter_subset_inter_left _ (sep_subset _ _)))
    rw [← connectedComponentIn_eq (hVX hx)]
    exact hp.2

/-- In a closed set that is a curve near each of its points the components that are not compact form
a closed set. -/
theorem isClosed_longPart {X : Set ℂ} (hX : IsClosed X) (h : ∀ p ∈ X, IsCurveAt X p) :
    IsClosed (longPart X) :=
  (isClosed_sep_component hX h fun A => ¬ IsCompact A).1

/-- The components that are not compact are those of their union. -/
theorem not_isCompact_component_longPart {X : Set ℂ} {p : ℂ} (hp : p ∈ longPart X) :
    ¬ IsCompact (connectedComponentIn (longPart X) p) := by
  have h : connectedComponentIn X p ⊆ longPart X := fun q hq =>
    ⟨connectedComponentIn_subset X p hq, by
      rw [← connectedComponentIn_eq hq]
      exact hp.2⟩
  rw [Subset.antisymm (connectedComponentIn_mono p (longPart_subset X))
    (isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn hp.1) h)]
  exact hp.2

/-- **The compact components of a plane curve** are finitely many circles, if they lie in a bounded
set, and they bound discs off the other components. -/
theorem exists_union_circles {X B : Set ℂ} (hX : IsClosed X) (h : ∀ p ∈ X, IsCurveAt X p)
    (hB : Bornology.IsBounded B) (hXB : ∀ p ∈ X, IsCompact (connectedComponentIn X p) → p ∈ B) :
    ∃ 𝒞 : Set (Set ℂ), X = longPart X ∪ ⋃₀ 𝒞 ∧ 𝒞.Finite ∧ 𝒞.PairwiseDisjoint id ∧
      ∀ K ∈ 𝒞, IsSmoothCircle K ∧ Disjoint (cell K) (longPart X) := by
  set Z : Set ℂ := {p ∈ X | IsCompact (connectedComponentIn X p)}
  obtain ⟨hZ, hZX⟩ := isClosed_sep_component hX h fun A => IsCompact A
  have hZc : IsCompact Z := Metric.isCompact_of_isClosed_isBounded hZ
    (hB.subset fun p hp => hXB p hp.1 hp.2)
  obtain ⟨𝒞, hf, hU, hd, h𝒞⟩ := exists_circles hZc hZX
  replace h𝒞 : ∀ K ∈ 𝒞, IsSmoothCircle K := h𝒞
  refine ⟨𝒞, ?_, hf, hd, fun K hK => ⟨h𝒞 K hK, disjoint_left.2 fun p hp hpY => ?_⟩⟩
  · rw [hU]
    ext p
    simp only [longPart, Z, mem_union, mem_sep_iff, ← and_or_left, and_iff_left (em' _)]
  · have hKZ : K ⊆ Z := hU ▸ subset_sUnion_of_mem hK
    have h1 : Disjoint (connectedComponentIn X p) K := disjoint_left.2 fun x hx hxK => by
      have h2 := (hKZ hxK).2
      rw [← connectedComponentIn_eq hx] at h2
      exact hpY.2 h2
    have h2 := subset_inside_of_isPreconnected isPreconnected_connectedComponentIn h1
      (mem_connectedComponentIn hpY.1) (hp.resolve_right fun hpK => hpY.2 (hKZ hpK).2)
    exact hpY.2 (Metric.isCompact_of_isClosed_isBounded (isClosed_connectedComponentIn hX p)
      ((isBounded_inside (h𝒞 K hK).1.isCompact).subset h2))

end FurtherNotions.AnnularCobordism
