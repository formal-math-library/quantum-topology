/-
Equivalence of regions of named tetrahedra is equivalence by bistellar moves.
-/
import Canon.Lemmas.Links2.Proofs.GluingRegion.Step

/-!
# Equivalence of regions

Two finite sets of tetrahedra, given by their vertices, are equivalent in the proofs when 2–3 moves,
1–4 moves and their inverses lead from one to the other; no move touches a marked vertex, and none
begins or ends with a single tetrahedron. Without marked vertices this means that official bistellar
moves, without renaming of vertices, lead from one generated complex to the other: a way through a
single tetrahedron can be replaced by one around it.

## Main statements

* `Published2.Links.GluingRegion.regionEquivalent_iff_moves`: equivalence without marked vertices.
* `Published2.Links.GluingRegion.regionEquivalent_iff`: equivalence in general.
* `Published2.Links.GluingRegion.regionEquivalent_iff_eq`: the remaining sets of tetrahedra.
-/

open Finset TetrahedralGluing
open Canon.Bistellar (omitting mem_omitting mem_flip card_filter_omitting)
open Published2.Links.SimplicialComplex Published2.SimplicialComplex

namespace Published2.Links.GluingRegion

variable {U B : Type} [DecidableEq U] {F F' : Finset (Finset U)} {P Q : Finset U}

/-! ### Exchanges -/

/-- The tetrahedra `F` admit an exchange at `P` and `Q`: those that contain `P` are the tetrahedra
on `P ∪ Q` that omit a vertex of `Q`, and none contains `Q`. -/
structure IsExchange (F : Finset (Finset U)) (P Q : Finset U) : Prop where
  nonempty_left : P.Nonempty
  nonempty_right : Q.Nonempty
  disjoint : Disjoint P Q
  card_add_card : P.card + Q.card = 5
  not_subset : ∀ f ∈ F, ¬ Q ⊆ f
  filter_eq : F.filter (P ⊆ ·) = omitting P Q

theorem isBistellarMove_iff_isExchange (hF : ∀ s ∈ F, s.card = 4)
    {L : PreAbstractSimplicialComplex U} :
    (generatedBy (F : Set (Finset U))).IsBistellarMoveOfDim 3 L ↔
      ∃ P Q, IsExchange F P Q ∧ L = generatedBy (Canon.Bistellar.flip F P Q : Set (Finset U)) :=
  (isBistellarMoveOfDim_complexOf_iff (F := F) (n := 3) hF).trans
    ⟨fun ⟨P, Q, h1, h2, h3, h4, h5, h6, h7⟩ => ⟨P, Q, ⟨h1, h2, h3, h4, h5, h6⟩, h7⟩,
      fun ⟨P, Q, ⟨h1, h2, h3, h4, h5, h6⟩, h7⟩ => ⟨P, Q, h1, h2, h3, h4, h5, h6, h7⟩⟩

namespace IsExchange

variable (h : IsExchange F P Q)
include h

theorem omitting_subset : omitting P Q ⊆ F := h.filter_eq ▸ filter_subset _ _

theorem subset_of_mem_omitting {f : Finset U} (hf : f ∈ omitting Q P) : Q ⊆ f := by
  obtain ⟨a, ha, rfl⟩ := mem_omitting.1 hf
  exact subset_erase.2 ⟨subset_union_left, disjoint_left.1 h.disjoint ha⟩

/-- The exchange can be undone. -/
theorem symm : IsExchange (Canon.Bistellar.flip F P Q) Q P where
  nonempty_left := h.nonempty_right
  nonempty_right := h.nonempty_left
  disjoint := h.disjoint.symm
  card_add_card := add_comm Q.card P.card ▸ h.card_add_card
  not_subset f hf hPf := by
    obtain ⟨hfF, hf⟩ | hf := mem_flip.1 hf
    · exact hf (h.filter_eq ▸ mem_filter.2 ⟨hfF, hPf⟩)
    · obtain ⟨a, ha, rfl⟩ := mem_omitting.1 hf
      exact notMem_erase a _ (hPf ha)
  filter_eq := Finset.ext fun f => by
    rw [mem_filter, mem_flip]
    exact ⟨fun hf => hf.1.resolve_left fun h' => h.not_subset f h'.1 hf.2,
      fun hf => ⟨Or.inr hf, h.subset_of_mem_omitting hf⟩⟩

theorem flip_flip : Canon.Bistellar.flip (Canon.Bistellar.flip F P Q) Q P = F := by
  refine Finset.ext fun f => ?_
  rw [mem_flip, mem_flip]
  constructor
  · rintro (⟨⟨hf, -⟩ | hf, hf'⟩ | hf)
    · exact hf
    · exact absurd hf hf'
    · exact h.omitting_subset hf
  · intro hf
    by_cases hfo : f ∈ omitting P Q
    · exact Or.inr hfo
    · exact Or.inl ⟨Or.inl ⟨hf, hfo⟩, fun hf' => h.not_subset f hf (h.subset_of_mem_omitting hf')⟩

theorem card_flip_filter (t : Finset U) (ht : t ⊆ P ∪ Q) :
    ((Canon.Bistellar.flip F P Q).filter (t ⊆ ·)).card + (Q \ t).card =
      (F.filter (t ⊆ ·)).card + (P \ t).card := by
  have h1 := card_filter_omitting P Q t ht
  have h2 := card_filter_omitting Q P t (union_comm P Q ▸ ht)
  have hd : Disjoint ((F \ omitting P Q).filter (t ⊆ ·)) ((omitting Q P).filter (t ⊆ ·)) :=
    disjoint_left.2 fun f hf hf' => h.not_subset f (mem_sdiff.1 (mem_filter.1 hf).1).1
      (h.subset_of_mem_omitting (mem_filter.1 hf').1)
  have h3 : ((F \ omitting P Q).filter (t ⊆ ·)).card + (Q \ t).card = (F.filter (t ⊆ ·)).card := by
    rw [show (F \ omitting P Q).filter (t ⊆ ·) = F.filter (t ⊆ ·) \ (omitting P Q).filter (t ⊆ ·) by
      ext; simp only [mem_filter, mem_sdiff]; tauto, ← h1]
    exact card_sdiff_add_card_eq_card (filter_subset_filter _ h.omitting_subset)
  rw [Canon.Bistellar.flip, filter_union, card_union_of_disjoint hd]
  omega

theorem card_flip : (Canon.Bistellar.flip F P Q).card + Q.card = F.card + P.card := by
  simpa using h.card_flip_filter ∅ (empty_subset _)

theorem card_four (hF : ∀ s ∈ F, s.card = 4) : ∀ s ∈ Canon.Bistellar.flip F P Q, s.card = 4 := by
  intro f hf
  obtain ⟨hf, -⟩ | hf := mem_flip.1 hf
  · exact hF f hf
  · obtain ⟨a, ha, rfl⟩ := mem_omitting.1 hf
    rw [card_erase_of_mem (mem_union_right Q ha), card_union_of_disjoint h.disjoint.symm,
      add_comm, h.card_add_card]

variable [Fintype B] {w : B → Fin 4 → U}

/-- An exchange makes regions into regions with the same ports. -/
theorem isRegion (hF : IsRegion F w) : IsRegion (Canon.Bistellar.flip F P Q) w := by
  refine ⟨h.card_four hF.card_four, hF.card_port, hF.port_injective, fun t ht => ?_⟩
  have hdeg := hF.degree t ht
  have hport : (univ.filter fun b => portTriangle w b = t).card ≤ 1 :=
    card_le_one.2 fun b hb b' hb' =>
      hF.port_injective b b' ((mem_filter.1 hb).2.trans (mem_filter.1 hb').2.symm)
  rw [triangleDegree] at hdeg ⊢
  by_cases htU : t ⊆ P ∪ Q
  · have hc := h.card_flip_filter t htU
    have hs : (P \ t).card + (Q \ t).card = 2 := by
      have := card_sdiff_add_card_eq_card htU
      rw [union_sdiff_distrib, card_union_of_disjoint (h.disjoint.mono sdiff_subset sdiff_subset),
        card_union_of_disjoint h.disjoint, h.card_add_card, ht] at this
      omega
    have hP : (Q \ t).card = 0 → (F.filter (t ⊆ ·)).card = 0 := fun h0 =>
      card_eq_zero.2 (filter_eq_empty_iff.2 fun f hf htf =>
        h.not_subset f hf ((sdiff_eq_empty_iff_subset.1 (card_eq_zero.1 h0)).trans htf))
    have hQ : (P \ t).card = 0 → ((Canon.Bistellar.flip F P Q).filter (t ⊆ ·)).card = 0 := fun h0 =>
      card_eq_zero.2 (filter_eq_empty_iff.2 fun f hf htf =>
        h.symm.not_subset f hf ((sdiff_eq_empty_iff_subset.1 (card_eq_zero.1 h0)).trans htf))
    omega
  · have key : (Canon.Bistellar.flip F P Q).filter (t ⊆ ·) = F.filter (t ⊆ ·) := by
      have hn {P Q : Finset U} (htU : ¬ t ⊆ P ∪ Q) {f : Finset U} (hf : f ∈ omitting P Q) :
          ¬ t ⊆ f := fun h' => htU (by
        obtain ⟨b, -, rfl⟩ := mem_omitting.1 hf
        exact h'.trans (erase_subset _ _))
      ext f
      rw [mem_filter, mem_filter, mem_flip]
      exact and_congr_left fun htf => ⟨fun hf => hf.elim (fun hf => hf.1) fun hf =>
        absurd htf (hn (union_comm P Q ▸ htU) hf), fun hf => Or.inl ⟨hf, fun h' => hn htU h' htf⟩⟩
    rw [key]
    exact hdeg

end IsExchange

variable [Fintype B] {w : B → Fin 4 → U} {μ : U → Prop}

/-! ### Exchanges and steps -/

/-- The complex `L` comes from `K` by a bistellar move of dimension three that neither removes nor
creates a vertex with the property `μ`. -/
def MarkedMove (μ : U → Prop) (K L : PreAbstractSimplicialComplex U) : Prop :=
  K.IsBistellarMoveOfDim 3 L ∧ ∀ v, μ v → ({v} ∈ K.faces ↔ {v} ∈ L.faces)

omit [DecidableEq U] in
theorem singleton_mem_generatedBy {v : U} :
    {v} ∈ (generatedBy (F : Set (Finset U))).faces ↔ ∃ s ∈ F, v ∈ s :=
  ⟨fun ⟨_, s, hs, hv⟩ => ⟨s, hs, singleton_subset_iff.1 hv⟩,
    fun ⟨s, hs, hv⟩ => ⟨singleton_nonempty v, s, hs, singleton_subset_iff.2 hv⟩⟩

/-- A step of regions is a move of the complexes. -/
theorem markedMove_of_regionStep (h : RegionStep w μ F F') :
    MarkedMove μ (generatedBy (F : Set (Finset U))) (generatedBy (F' : Set (Finset U))) := by
  obtain ⟨-, -, -, -, hμ, hmove⟩ := regionStep_iff.1 h
  refine ⟨hmove, fun v hv => ?_⟩
  rw [singleton_mem_generatedBy, singleton_mem_generatedBy]
  refine ⟨fun ⟨s, hs, hvs⟩ => ?_, fun ⟨s, hs, hvs⟩ => by_contra fun h' =>
    hμ s hs v hvs (fun t ht hvt => h' ⟨t, ht, hvt⟩) hv⟩
  have key {ν : Fin 5 → U} {A A' : Finset (Finset (Fin 5))} (hA : ∀ i, ∃ t ∈ A', i ∈ t) :
      ∃ t ∈ exchangeFacets F ν A A', v ∈ t := by
    by_cases hsA : s ∈ A.image (·.image ν)
    · obtain ⟨t, -, rfl⟩ := mem_image.1 hsA
      obtain ⟨i, -, rfl⟩ := mem_image.1 hvs
      obtain ⟨t', ht', hi⟩ := hA i
      exact ⟨_, mem_union_right _ (mem_image_of_mem _ ht'), mem_image_of_mem ν hi⟩
    · exact ⟨s, mem_union_left _ (mem_sdiff.2 ⟨hs, hsA⟩), hvs⟩
  cases h
  exacts [key (by decide +kernel), key (by decide +kernel)]

/-- An exchange of regions with more than one tetrahedron is a step or the inverse of a step. -/
theorem symmGen_regionStep (h : IsExchange F P Q) (hF : IsRegion F w) (h1 : 1 < F.card)
    (h2 : 1 < (Canon.Bistellar.flip F P Q).card)
    (hμ : ∀ v, μ v → ((∃ s ∈ F, v ∈ s) ↔ ∃ s ∈ Canon.Bistellar.flip F P Q, v ∈ s)) :
    Relation.SymmGen (RegionStep w μ) F (Canon.Bistellar.flip F P Q) := by
  have hF' := h.isRegion hF
  have hc := h.card_flip
  have h5 := h.card_add_card
  rcases lt_or_gt_of_ne (show Q.card ≠ P.card by omega) with hlt | hlt
  · refine Or.inl (regionStep_iff.2 ⟨hF, hF'.card_four, h1, by omega, fun s hs v hv hvF hvμ => ?_,
      (isBistellarMove_iff_isExchange hF.card_four).2 ⟨P, Q, h, rfl⟩⟩)
    obtain ⟨t, ht, hvt⟩ := (hμ v hvμ).2 ⟨s, hs, hv⟩
    exact hvF t ht hvt
  · refine Or.inr (regionStep_iff.2 ⟨hF', hF.card_four, h2, by omega, fun s hs v hv hvF hvμ => ?_,
      (isBistellarMove_iff_isExchange hF'.card_four).2 ⟨Q, P, h.symm, by rw [h.flip_flip]⟩⟩)
    obtain ⟨t, ht, hvt⟩ := (hμ v hvμ).1 ⟨s, hs, hv⟩
    exact hvF t ht hvt

/-! ### Around a region with a single tetrahedron -/

/-- The cones over the faces of the tetrahedron `{2, 3, 4, 5}`, with apex `0`. -/
private def coneFacets : Finset (Finset (Fin 6)) := omitting {0} {2, 3, 4, 5}

/-- The cones after the 1–4 move at `{0, 2, 3, 4}` with the new vertex `1`. -/
private def coneFacets₁ : Finset (Finset (Fin 6)) :=
  exchangeFacets coneFacets ![0, 2, 3, 4, 1] oneFacet fourFacets

/-- These tetrahedra after the 2–3 move at the triangle `{0, 2, 3}` with the new edge `{1, 5}`. -/
private def coneFacets₂ : Finset (Finset (Fin 6)) :=
  exchangeFacets coneFacets₁ ![0, 2, 3, 1, 5] twoFacets threeFacets

private theorem image_exchangeFacets {e : Fin 6 → U} (he : Function.Injective e)
    (F : Finset (Finset (Fin 6))) (ν : Fin 5 → Fin 6) (A A' : Finset (Finset (Fin 5))) :
    (exchangeFacets F ν A A').image (·.image e) =
      exchangeFacets (F.image (·.image e)) (e ∘ ν) A A' := by
  rw [exchangeFacets, exchangeFacets, image_union, image_sdiff _ _ (image_injective he)]
  simp only [image_image, Function.comp_def]

private theorem image_comp_subset {e : Fin 6 → U} {F : Finset (Finset (Fin 6))} {ν : Fin 5 → Fin 6}
    {A : Finset (Finset (Fin 5))} (h : A.image (·.image ν) ⊆ F) :
    A.image (·.image (e ∘ ν)) ⊆ F.image (·.image e) := by
  simpa only [image_image, Function.comp_def] using image_subset_image (f := (·.image e)) h

private theorem eqvGen_cone {e : Fin 6 → U} (he : Function.Injective e)
    (hF : IsRegion (coneFacets.image (·.image e)) w) (hμ : ¬ μ (e 1)) :
    Relation.EqvGen (RegionStep w μ) (coneFacets.image (·.image e))
      (coneFacets₂.image (·.image e)) := by
  have h1 : RegionStep w μ (coneFacets.image (·.image e)) (coneFacets₁.image (·.image e)) := by
    rw [coneFacets₁, image_exchangeFacets he]
    refine .oneFour _ hF (he.comp (by decide)) (image_comp_subset (by decide +kernel))
      (fun s hs h => ?_) hμ ?_
    · obtain ⟨t, ht, rfl⟩ := mem_image.1 hs
      have key : ∀ t ∈ coneFacets, 1 ∉ t := by decide +kernel
      exact key t ht (he.mem_finset_image.1 h)
    · have key : (coneFacets \ oneFacet.image (·.image ![0, 2, 3, 4, 1])).Nonempty := by
        decide +kernel
      simpa only [image_sdiff _ _ (image_injective he), image_image, Function.comp_def] using
        key.image (·.image e)
  have h2 : RegionStep w μ (coneFacets₁.image (·.image e)) (coneFacets₂.image (·.image e)) := by
    rw [coneFacets₂, image_exchangeFacets he]
    refine .twoThree _ h1.isRegion_right (he.comp (by decide))
      (image_comp_subset (by decide +kernel)) fun s hs h h' => ?_
    obtain ⟨t, ht, rfl⟩ := mem_image.1 hs
    have key : ∀ t ∈ coneFacets₁, 1 ∈ t → 5 ∉ t := by decide +kernel
    exact key t ht (he.mem_finset_image.1 h) (he.mem_finset_image.1 h')
  exact .trans _ _ _ (.rel _ _ h1) (.rel _ _ h2)

private theorem image_omitting {W : Type} [DecidableEq W] {e : W → U} (he : Function.Injective e)
    (P Q : Finset W) : (omitting P Q).image (·.image e) = omitting (P.image e) (Q.image e) := by
  simp only [omitting, image_image, Function.comp_def, image_erase he, image_union]

/-- The cones over the faces of a tetrahedron with two different apices are joined by steps. -/
private theorem eqvGen_omitting {s : Finset U} {v v' : U} (hs : s.card = 4) (hv : v ∉ s)
    (hv' : v' ∉ s) (hμ : ¬ μ v) (hμ' : ¬ μ v') (h : IsRegion (omitting {v} s) w)
    (h' : IsRegion (omitting {v'} s) w) :
    Relation.EqvGen (RegionStep w μ) (omitting {v} s) (omitting {v'} s) := by
  by_cases hvv : v = v'
  · exact hvv ▸ .refl _
  let x : Fin 4 → U := fun i => ((s.equivFinOfCardEq hs).symm i : U)
  have hx (i) : x i ∈ s := ((s.equivFinOfCardEq hs).symm i).2
  have hxs : univ.image x = s := by
    refine Finset.ext fun u => ⟨fun hu => ?_, fun hu => ?_⟩
    · obtain ⟨i, -, rfl⟩ := mem_image.1 hu
      exact hx i
    · exact mem_image.2 ⟨s.equivFinOfCardEq hs ⟨u, hu⟩, mem_univ _, by simp [x]⟩
  let e : Fin 6 → U := Fin.cons v (Fin.cons v' x : Fin 5 → U)
  have he : Function.Injective e := by
    refine Fin.cons_injective_iff.2 ⟨?_, Fin.cons_injective_iff.2
      ⟨?_, Subtype.val_injective.comp (Equiv.injective _)⟩⟩
    · rintro ⟨i, hi⟩
      refine Fin.cases (fun hi => hvv hi.symm) (fun i hi => hv ?_) i hi
      exact hi ▸ hx i
    · rintro ⟨i, rfl⟩
      exact hv' (hx i)
  have hse : ({2, 3, 4, 5} : Finset (Fin 6)).image e = s := by
    rw [show ({2, 3, 4, 5} : Finset (Fin 6)) = univ.image fun i : Fin 4 => i.succ.succ by decide,
      image_image]
    exact hxs
  let σ : Fin 6 → Fin 6 := ![1, 0, 4, 5, 2, 3]
  have hσ : Function.Injective σ := by decide
  have h0 : coneFacets.image (·.image e) = omitting {v} s := by
    rw [coneFacets, image_omitting he, hse, image_singleton]
    rfl
  have h1 : coneFacets.image (·.image (e ∘ σ)) = omitting {v'} s := by
    rw [coneFacets, image_omitting (he.comp hσ), ← image_image, ← image_image,
      show ({2, 3, 4, 5} : Finset (Fin 6)).image σ = {2, 3, 4, 5} by decide, hse, image_singleton]
    rfl
  have h2 : coneFacets₂.image (·.image (e ∘ σ)) = coneFacets₂.image (·.image e) := by
    have key : coneFacets₂.image (·.image σ) = coneFacets₂ := by decide +kernel
    conv_rhs => rw [← key]
    rw [image_image]
    simp only [Function.comp_def, image_image]
  have k1 := eqvGen_cone (μ := μ) he (h0 ▸ h) hμ'
  have k2 := eqvGen_cone (μ := μ) (he.comp hσ) (h1 ▸ h') hμ
  rw [h0] at k1
  rw [h1, h2] at k2
  exact .trans _ _ _ k1 (.symm _ _ k2)

/-- An exchange at a single tetrahedron makes it the cone over its faces with a new apex. -/
private theorem IsExchange.of_singleton {s : Finset U} (h : IsExchange {s} P Q) :
    ∃ v ∉ s, s.card = 4 ∧ Canon.Bistellar.flip {s} P Q = omitting {v} s ∧
      ∃ t ∈ omitting {v} s, v ∈ t := by
  have hc : (omitting P Q).card = Q.card := by
    simpa using card_filter_omitting P Q ∅ (empty_subset _)
  have hQ := h.nonempty_right.card_pos
  have hle := card_le_card h.omitting_subset
  rw [hc, card_singleton] at hle
  obtain ⟨v, rfl⟩ := card_eq_one.1 (show Q.card = 1 by omega)
  have hv : v ∉ P := disjoint_singleton_right.1 h.disjoint
  obtain rfl : P = s := by
    have := mem_singleton.1 (h.omitting_subset (mem_omitting.2 ⟨v, mem_singleton_self v, rfl⟩))
    rwa [union_comm, ← insert_eq, erase_insert hv] at this
  have h5 := h.card_add_card
  rw [card_singleton] at h5
  obtain ⟨a, ha⟩ := h.nonempty_left
  refine ⟨v, hv, by omega, ?_, _, mem_omitting.2 ⟨a, ha, rfl⟩,
    mem_erase.2 ⟨fun h => hv (h ▸ ha), by simp⟩⟩
  rw [Canon.Bistellar.flip, sdiff_eq_empty_iff_subset.2, empty_union]
  rw [← h.filter_eq]
  simp

omit [DecidableEq U] in
private theorem eq_of_generatedBy_eq (hF : ∀ s ∈ F, s.card = 4) (hF' : ∀ s ∈ F', s.card = 4)
    (h : generatedBy (F : Set (Finset U)) = generatedBy (F' : Set (Finset U))) : F = F' :=
  Finset.ext fun s => by rw [← mem_facets_generatedBy hF, h, mem_facets_generatedBy hF']

private theorem markedMove_symm (hF : ∀ s ∈ F, s.card = 4) (hF' : ∀ s ∈ F', s.card = 4)
    (h : MarkedMove μ (generatedBy (F : Set (Finset U))) (generatedBy (F' : Set (Finset U)))) :
    MarkedMove μ (generatedBy (F' : Set (Finset U))) (generatedBy (F : Set (Finset U))) := by
  obtain ⟨P, Q, he, heq⟩ := (isBistellarMove_iff_isExchange hF).1 h.1
  obtain rfl := eq_of_generatedBy_eq hF' (he.card_four hF) heq
  exact ⟨(isBistellarMove_iff_isExchange hF').2 ⟨Q, P, he.symm, by rw [he.flip_flip]⟩,
    fun v hv => (h.2 v hv).symm⟩

/-- The complexes that moves reach from the complex of a region. -/
private theorem exists_region_of_reflTransGen {L : PreAbstractSimplicialComplex U}
    (hF : IsRegion F w) (h1 : 1 < F.card)
    (h : Relation.ReflTransGen (MarkedMove μ) (generatedBy (F : Set (Finset U))) L) :
    ∃ G : Finset (Finset U), L = generatedBy (G : Set (Finset U)) ∧ IsRegion G w ∧
      (1 < G.card → RegionEquivalent w μ F G) ∧
      ∀ s, G = {s} → ∃ v ∉ s, ¬ μ v ∧ RegionEquivalent w μ F (omitting {v} s) := by
  induction h with
  | refl => exact ⟨F, rfl, hF, fun _ => .refl _, fun s hs => by simp [hs] at h1⟩
  | tail _ hstep ih =>
    obtain ⟨G, rfl, hG, ihG, ihs⟩ := ih
    obtain ⟨hmove, hμ⟩ := hstep
    obtain ⟨P, Q, h, rfl⟩ := (isBistellarMove_iff_isExchange hG.card_four).1 hmove
    have hG' := h.isRegion hG
    simp only [singleton_mem_generatedBy] at hμ
    refine ⟨_, rfl, hG', ?_⟩
    have hcard {G : Finset (Finset U)} {P Q : Finset U} (h : IsExchange G P Q) (h1 : ¬ 1 < G.card) :
        ∃ s, G = {s} := card_eq_one.1 (by
      have := (h.nonempty_right.image (P ∪ Q).erase).mono h.omitting_subset |>.card_pos
      omega)
    by_cases hG1 : 1 < G.card
    · refine ⟨fun hG1' => .trans _ _ _ (ihG hG1) ?_, fun s hs => ?_⟩
      · exact Relation.EqvGen.symmGen_le_eqvGen _ _ _ (symmGen_regionStep h hG hG1 hG1' hμ)
      · have h' := h.symm
        have hGf := h.flip_flip
        rw [hs] at h' hGf hμ
        obtain ⟨v, hv, hs4, hv', ht⟩ := h'.of_singleton
        rw [← hv', hGf] at ht
        refine ⟨v, hv, fun hvμ => hv ?_, by rw [← hv', hGf]; exact ihG hG1⟩
        simpa using (hμ v hvμ).1 ht
    · obtain ⟨s, rfl⟩ := hcard h hG1
      obtain ⟨v, hv, hs4, hv', ht⟩ := h.of_singleton
      obtain ⟨u, hu, huμ, hFu⟩ := ihs s rfl
      rw [hv'] at hμ hG' ⊢
      have hvμ : ¬ μ v := fun hvμ => hv (by simpa using (hμ v hvμ).2 ht)
      have hc : (omitting {v} s).card = 4 := by
        simpa [hs4] using card_filter_omitting {v} s ∅ (empty_subset _)
      exact ⟨fun _ => .trans _ _ _ hFu (eqvGen_omitting hs4 hu hv huμ hvμ
        ((RegionEquivalent.isRegion_iff hFu).1 hF) hG'), fun t ht => by simp [ht] at hc⟩

/-- **Equivalent regions.**  A region `F` with more than one tetrahedron is equivalent to `F'` in
the sense of the proofs exactly if `F'` is a set of more than one tetrahedron and bistellar moves
that neither remove nor create marked vertices lead from the complex generated by `F` to that
generated by `F'`. -/
theorem regionEquivalent_iff (hF : IsRegion F w) (h1 : 1 < F.card) :
    RegionEquivalent w μ F F' ↔ (∀ s ∈ F', s.card = 4) ∧ 1 < F'.card ∧
      Relation.ReflTransGen (MarkedMove μ) (generatedBy (F : Set (Finset U)))
        (generatedBy (F' : Set (Finset U))) := by
  constructor
  · intro h
    rw [RegionEquivalent, ← Relation.EqvGen.reflTransGen_symmGen] at h
    suffices key : IsRegion F' w ∧ 1 < F'.card ∧ Relation.ReflTransGen (MarkedMove μ)
        (generatedBy (F : Set (Finset U))) (generatedBy (F' : Set (Finset U))) from
      ⟨key.1.card_four, key.2⟩
    induction h with
    | refl => exact ⟨hF, h1, .refl⟩
    | tail _ hstep ih =>
      obtain ⟨hG, hG1, ih⟩ := ih
      obtain hstep | hstep := hstep
      · have h4 := regionStep_iff.1 hstep
        exact ⟨hstep.isRegion_right, by omega, ih.tail (markedMove_of_regionStep hstep)⟩
      · have h4 := regionStep_iff.1 hstep
        exact ⟨hstep.isRegion_left, by omega, ih.tail (markedMove_symm
          hstep.isRegion_left.card_four hstep.isRegion_right.card_four
            (markedMove_of_regionStep hstep))⟩
  · rintro ⟨hF', h1', h⟩
    obtain ⟨G, hG, hreg, hGF, -⟩ := exists_region_of_reflTransGen hF h1 h
    obtain rfl := eq_of_generatedBy_eq hF' hreg.card_four hG
    exact hGF h1'

/-- Regions without marked vertices are equivalent when bistellar moves lead from the complex of one
to that of the other. -/
theorem regionEquivalent_iff_moves (hF : IsRegion F w) (h1 : 1 < F.card) :
    RegionEquivalent w (fun _ => False) F F' ↔ (∀ s ∈ F', s.card = 4) ∧ 1 < F'.card ∧
      Relation.ReflTransGen (PreAbstractSimplicialComplex.IsBistellarMoveOfDim 3)
        (generatedBy (F : Set (Finset U))) (generatedBy (F' : Set (Finset U))) := by
  have key : MarkedMove (fun _ : U => False) =
      PreAbstractSimplicialComplex.IsBistellarMoveOfDim 3 :=
    funext₂ fun K L => propext (and_iff_left fun _ h => h.elim)
  rw [regionEquivalent_iff hF h1, key]

/-- Sets of tetrahedra that are no region, and those with at most one tetrahedron, are equivalent to
no others. -/
theorem regionEquivalent_iff_eq (h : ¬ (IsRegion F w ∧ 1 < F.card)) :
    RegionEquivalent w μ F F' ↔ F = F' := by
  refine ⟨fun h' => ?_, fun h' => h' ▸ .refl _⟩
  rw [RegionEquivalent, ← Relation.EqvGen.reflTransGen_symmGen] at h'
  obtain h' | ⟨G, hstep | hstep, -⟩ := h'.cases_head
  · exact h'
  · have h4 := regionStep_iff.1 hstep
    exact absurd ⟨h4.1, h4.2.2.1⟩ h
  · have h4 := regionStep_iff.1 hstep
    exact absurd ⟨hstep.isRegion_right, by omega⟩ h

end Published2.Links.GluingRegion
