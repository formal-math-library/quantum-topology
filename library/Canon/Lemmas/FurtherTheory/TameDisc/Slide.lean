/-
Arcs across a disc slide over it.
-/
import Canon.Lemmas.BordismPresentation.Markings.DiscSupport
import Canon.Lemmas.Jordan.Arc
import Canon.Lemmas.SkeinStructure.Guts.DiscChords

/-!
# Sliding an arc over a disc

An arc across the inside of a closed disc in a surface is carried to every other one with the same
ends by an isotopy of the surface that moves points inside the disc only.

## Main results

* `FurtherTheory.TameDisc.exists_chord`: such an arc is one of the closed disc.
* `FurtherTheory.TameDisc.exists_slide`: the isotopy.
* `FurtherTheory.TameDisc.exists_slide_union`: two such arcs at once.
-/

open Jordan Set Metric Topology
open scoped unitInterval

namespace FurtherTheory.TameDisc

variable {S : Type*} [TopologicalSpace S] [T2Space S] {φ : closedBall (0 : ℂ) 1 → S}
  {K K' : Set S} {p q : S}

/-- An arc across the inside of a closed disc is an arc of the disc with its ends on the circle. -/
theorem exists_chord (hφ : IsEmbedding φ) (hK : IsArc K p q)
    (hKφ : K \ {p, q} ⊆ φ '' {z | ‖z.1‖ < 1}) (hp : p ∉ φ '' {z | ‖z.1‖ < 1})
    (hq : q ∉ φ '' {z | ‖z.1‖ < 1}) :
    ∃ a : C(I, closedBall (0 : ℂ) 1), IsEmbedding a ∧ (∀ t, ‖(a t).1‖ = 1 ↔ t = 0 ∨ t = 1) ∧
      φ (a 0) = p ∧ φ (a 1) = q ∧ φ '' range a = K := by
  obtain ⟨γ, hγ, hinj, rfl, rfl, rfl⟩ := hK
  have hO : ∀ t : I, t ≠ 0 → t ≠ 1 → γ t ∈ φ '' {z | ‖z.1‖ < 1} := fun t h0 h1 =>
    hKφ ⟨mem_image_of_mem γ t.2, fun h => h.elim
      (fun h => h0 (Subtype.ext (hinj t.2 (left_mem_Icc.2 zero_le_one) h)))
      fun h => h1 (Subtype.ext (hinj t.2 (right_mem_Icc.2 zero_le_one) h))⟩
  have hb : Continuous fun t : I => γ t := continuousOn_iff_continuous_domRestrict.1 hγ
  have hcl : IsClosed (range φ) := by
    have : CompactSpace (closedBall (0 : ℂ) 1) :=
      isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
    exact (isCompact_range hφ.continuous).isClosed
  have hmem : ∀ t : I, γ t ∈ range φ := fun t => by
    have hd : Dense (univ \ {0, 1} : Set I) := dense_univ.sdiff_finite (toFinite _)
    refine (hcl.closure_subset_iff (s := (fun t : I => γ t) '' (univ \ {0, 1}))).2 ?_
      (image_closure_subset_closure_image hb ⟨t, hd t, rfl⟩)
    rintro _ ⟨s, ⟨-, hs⟩, rfl⟩
    exact image_subset_range _ _ (hO s (fun h => hs (Or.inl h)) fun h => hs (Or.inr h))
  choose a ha using hmem
  have hac : Continuous a := hφ.continuous_iff.2 (hb.congr fun t => (ha t).symm)
  have hai : Function.Injective a := fun s t h =>
    Subtype.ext (hinj s.2 t.2 (by rw [← ha, ← ha, h]))
  refine ⟨⟨a, hac⟩, (hac.isClosedEmbedding hai).isEmbedding, fun t => ?_, ha 0, ha 1, ?_⟩
  · constructor
    · intro ht
      by_contra! hc
      obtain ⟨z, hz, hza⟩ := hO t hc.1 hc.2
      rw [← ha] at hza
      exact (hφ.injective hza ▸ hz : ‖(a t).1‖ < 1).ne ht
    · intro ht
      refine (mem_closedBall_zero_iff.1 (a t).2).antisymm (not_lt.1 fun hlt => ?_)
      rcases ht with rfl | rfl
      exacts [hp ⟨_, hlt, ha 0⟩, hq ⟨_, hlt, ha 1⟩]
  · rw [← range_comp]
    ext x
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨t, t.2, (ha t).symm⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨⟨t, ht⟩, ha ⟨t, ht⟩⟩

open BordismPresentation.Markings MarkedSurface in
/-- **Sliding an arc.**  Two arcs with the same ends across the inside of a closed disc are carried
onto each other by an isotopy that moves points inside the disc only. -/
theorem exists_slide (hφ : IsEmbedding φ) (ho : IsOpen (φ '' {z | ‖z.1‖ < 1})) (hK : IsArc K p q)
    (hK' : IsArc K' p q) (hKφ : K \ {p, q} ⊆ φ '' {z | ‖z.1‖ < 1})
    (hKφ' : K' \ {p, q} ⊆ φ '' {z | ‖z.1‖ < 1}) (hp : p ∉ φ '' {z | ‖z.1‖ < 1})
    (hq : q ∉ φ '' {z | ‖z.1‖ < 1}) :
    ∃ u : S ≃ₜ S, Homeomorph.IsotopicThrough (Homeomorph.fixing (φ '' {z | ‖z.1‖ < 1})ᶜ) u 1 ∧
      u '' K = K' := by
  obtain ⟨a, ha, ha1, rfl, rfl, rfl⟩ := exists_chord hφ hK hKφ hp hq
  obtain ⟨b, hb, hb1, hb0, hb1', rfl⟩ := exists_chord hφ hK' hKφ' hp hq
  obtain ⟨Φ, hΦ, hΦa⟩ := SkeinStructure.Guts.exists_homeomorph_chord a ha ha1
  obtain ⟨Ψ, hΨ, hΨb⟩ := SkeinStructure.Guts.exists_homeomorph_chord b hb hb1
  have hO : φ '' {z | ‖z.1‖ < 1} = range φ \ φ '' {z | ‖z.1‖ = 1} := by
    rw [← image_univ, ← image_sdiff hφ.injective]
    exact congrArg (φ '' ·) (Set.ext fun z => ⟨fun h => ⟨trivial, ne_of_lt h⟩, fun h =>
      (mem_closedBall_zero_iff.1 z.2).lt_of_ne h.2⟩)
  rw [hO] at ho ⊢
  obtain ⟨u, hu, hux⟩ := exists_homeomorph_of_isEmbedding_closedBall φ hφ ho
    (Φ.trans Ψ.symm) fun z hz => (congrArg Ψ.symm (hΦ z hz)).trans (by
      rw [Ψ.symm_apply_eq, hΨ z hz])
  refine ⟨u, isotopicThrough_of_isDisk ⟨φ, hφ, rfl, rfl⟩ ho hux, ?_⟩
  rw [image_image]
  simp only [hu]
  rw [← image_image φ]
  congr 1
  rw [hφ.injective hb0, hφ.injective hb1', ← hΦa] at hΨb
  exact (image_comp Ψ.symm Φ _).trans (hΨb ▸ Ψ.toEquiv.symm_image_image _)

/-- A homeomorphism keeps every set that contains all points that it moves. -/
theorem image_eq_of_forall_notMem {S : Type*} [TopologicalSpace S] {f : S ≃ₜ S} {O A : Set S}
    (hf : ∀ x ∉ O, f x = x) (hO : O ⊆ A) : f '' A = A := by
  refine Subset.antisymm ?_ fun y hy => ?_
  · rintro _ ⟨x, hx, rfl⟩
    by_contra h
    exact h ((f.injective (hf _ fun h' => h (hO h'))).symm ▸ hx)
  · obtain ⟨x, rfl⟩ := f.surjective y
    refine ⟨x, ?_, rfl⟩
    by_contra h
    exact h (hf x (fun h' => h (hO h')) ▸ hy)

omit [T2Space S] in
/-- An isotopy to the identity through a group, as a family that starts at the identity. -/
theorem exists_family {G : Subgroup (S ≃ₜ S)} {u : S ≃ₜ S} (h : Homeomorph.IsotopicThrough G u 1) :
    ∃ g : I → S ≃ₜ S, Continuous (fun p : I × S => g p.1 p.2) ∧ g 0 = Homeomorph.refl S ∧
      (∀ t, g t ∈ G) ∧ g 1 = u := by
  obtain ⟨F, h0, h1, hF⟩ := Homeomorph.isotopicThrough_iff.1 h.symm
  choose g hg hgF using hF
  exact ⟨g, F.continuous.congr fun p => (hgF p.1 p.2).symm,
    Homeomorph.ext fun x => (hgF 0 x).trans (h0 x), hg,
    Homeomorph.ext fun x => (hgF 1 x).trans (h1 x)⟩

variable {ψ : closedBall (0 : ℂ) 1 → S} {L L' : Set S}

/-- **Sliding two arcs.**  Curves made of two arcs with given ends across the insides of two
disjoint discs are carried onto each other by an isotopy that moves points inside the discs only. -/
theorem exists_slide_union (hφ : IsEmbedding φ) (hψ : IsEmbedding ψ)
    (ho : IsOpen (φ '' {z | ‖z.1‖ < 1})) (ho' : IsOpen (ψ '' {z | ‖z.1‖ < 1}))
    (hd : Disjoint (φ '' {z | ‖z.1‖ < 1}) (ψ '' {z | ‖z.1‖ < 1}))
    (hp : p ∉ φ '' {z | ‖z.1‖ < 1} ∪ ψ '' {z | ‖z.1‖ < 1})
    (hq : q ∉ φ '' {z | ‖z.1‖ < 1} ∪ ψ '' {z | ‖z.1‖ < 1})
    (hK : IsArc K p q) (hK' : IsArc K' p q) (hKφ : K \ {p, q} ⊆ φ '' {z | ‖z.1‖ < 1})
    (hKφ' : K' \ {p, q} ⊆ φ '' {z | ‖z.1‖ < 1})
    (hL : IsArc L p q) (hL' : IsArc L' p q) (hLψ : L \ {p, q} ⊆ ψ '' {z | ‖z.1‖ < 1})
    (hLψ' : L' \ {p, q} ⊆ ψ '' {z | ‖z.1‖ < 1}) :
    ∃ g : I → S ≃ₜ S, Continuous (fun p : I × S => g p.1 p.2) ∧ g 0 = Homeomorph.refl S ∧
      (∀ t, ∀ x ∉ φ '' {z | ‖z.1‖ < 1} ∪ ψ '' {z | ‖z.1‖ < 1}, g t x = x) ∧
      g 1 '' (K ∪ L) = K' ∪ L' := by
  obtain ⟨u, hu, huK⟩ := exists_slide hφ ho hK hK' hKφ hKφ' (fun h => hp (Or.inl h))
    fun h => hq (Or.inl h)
  obtain ⟨v, hv, hvL⟩ := exists_slide hψ ho' hL hL' hLψ hLψ' (fun h => hp (Or.inr h))
    fun h => hq (Or.inr h)
  obtain ⟨f, hf, hf0, hfG, rfl⟩ := exists_family hu
  obtain ⟨g, hg, hg0, hgG, rfl⟩ := exists_family hv
  refine ⟨fun t => (f t).trans (g t), hg.comp (continuous_fst.prodMk hf), ?_, fun t x hx => ?_, ?_⟩
  · show (f 0).trans (g 0) = _
    rw [hf0, hg0]
    rfl
  · show g t (f t x) = x
    rw [hfG t x fun h => hx (Or.inl h), hgG t x fun h => hx (Or.inr h)]
  · have hfL : f 1 '' L = L := (image_congr fun x hx => hfG 1 x fun h => by
      by_cases hx' : x ∈ ({p, q} : Set S)
      · exact hx'.elim (fun e => hp (Or.inl (e ▸ h))) fun e => hq (Or.inl (e ▸ h))
      · exact Set.disjoint_left.1 hd h (hLψ ⟨hx, hx'⟩)).trans (image_id L)
    have hgK : g 1 '' K' = K' := (image_congr fun x hx => hgG 1 x fun h => by
      by_cases hx' : x ∈ ({p, q} : Set S)
      · exact hx'.elim (fun e => hp (Or.inr (e ▸ h))) fun e => hq (Or.inr (e ▸ h))
      · exact Set.disjoint_left.1 hd (hKφ' ⟨hx, hx'⟩) h).trans (image_id K')
    show (g 1 ∘ f 1) '' (K ∪ L) = _
    rw [image_comp, image_union, huK, hfL, image_union, hgK, hvL]

end FurtherTheory.TameDisc
