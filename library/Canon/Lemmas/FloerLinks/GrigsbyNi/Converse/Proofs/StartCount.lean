/-
Lemmas only: the counts of the two signs of a signed interface add up to vertices less squares.
-/
import Canon.Lemmas.FloerLinks.Detection.Start.Proofs.SignedLayoutCurve
import Canon.Lemmas.FloerLinks.Detection.Tongue.Invariant

/-!
# The counts of a signed interface

The positive squares of a signed interface and the negative ones meet in the vertices of the
curve that bounds them, so the counts of the first levels of the layout and of the one with the
signs exchanged add up to the number of vertices of the interface less that of its squares.

## Main results

* `FloerLinks.Lattice.IsTwoSided.firstLevelCount_add`
-/

open Grid.Cubical
open FloerLinks.Detection (outerFaces squareVertices firstLevelCount)

namespace FloerLinks.Lattice

variable {P : Finset Vertex} {σ : Square → Bool} {S : Finset Vertex}
  {next : Equiv.Perm Vertex}

/-- The curve goes through the ends of the edges of the boundary of the positive squares. -/
theorem mem_iff_exists_interfaceChain_ne_zero (hcv : IsCurve S next)
    (hchain : ∀ u w, interfaceChain P σ u w = curveChain S next u w) (u : Vertex) :
    u ∈ S ↔ ∃ w, interfaceChain P σ u w ≠ 0 := by
  refine ⟨fun hu => ⟨next u, ?_⟩, fun ⟨w, hw⟩ => by_contra fun hu => hw ?_⟩
  · rw [hchain, curveChain, if_pos ⟨hu, rfl⟩, if_neg fun h => hcv.not_back u hu h.2]
    norm_num
  · rw [hchain]
    exact Detection.curveChain_eq_zero_of_notMem hcv (.inl hu)

/-- A vertex is on the curve just when squares of both signs are at it. -/
theorem IsTwoSided.mem_curve_iff (h : IsTwoSided P) (hσ : IsLayeredSign P σ) (hcv : IsCurve S next)
    (hchain : ∀ u w, interfaceChain P σ u w = curveChain S next u w) (v : Vertex) :
    v ∈ S ↔ (∃ s ∈ outerFaces P, σ s = true ∧ v ∈ squareVertices s) ∧
      ∃ s ∈ outerFaces P, σ s = false ∧ v ∈ squareVertices s := by
  rw [mem_iff_exists_interfaceChain_ne_zero hcv hchain]
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨s, hs, hσs, hb, honly, -⟩ := h.exists_of_interfaceChain_ne_zero hw
    obtain ⟨s', hs', hne, hb', -, -⟩ := h.exists_other_face σ hs hb
    exact ⟨⟨s, hs, hσs, Detection.mem_squareVertices_of_boundary_ne_zero hb⟩,
      s', hs', Bool.eq_false_iff.2 fun e => hne (honly s' hs' e hb'),
      Detection.mem_squareVertices_of_boundary_ne_zero hb'⟩
  · rintro ⟨⟨s, hs, hσs, hv⟩, s', hs', hσs', hv'⟩
    obtain ⟨o, hf, he, -⟩ := exists_face_of_mem hs hv true
    obtain ⟨o', hf', he', -⟩ := exists_face_of_mem hs' hv' true
    exact h.exists_interfaceChain_ne_zero hσ he he' (by rw [hf, hf', hσs, hσs']; simp)

open Classical in
/-- The count of the first level is that of the squares of the positive sign. -/
theorem firstLevelCount_signedLayout (P : Finset Vertex) (σ : Square → Bool) (S : Finset Vertex) :
    firstLevelCount S (fun t : (signedLayout P σ).squares => (t : Square))
        (fun t => (signedLayout P σ).level t) =
      ((((outerFaces P).filter fun s => σ s = true).biUnion squareVertices).card : ℚ) -
        ((outerFaces P).filter fun s => σ s = true).card - (S.card : ℚ) / 2 := by
  have e : ((Finset.univ.filter fun t : (signedLayout P σ).squares =>
      (signedLayout P σ).level t = 0).map ⟨Subtype.val, Subtype.val_injective⟩) =
      (outerFaces P).filter fun s => σ s = true := by
    ext s
    simp only [Finset.mem_map, Finset.mem_filter, signedLayout, Function.Embedding.coeFn_mk]
    refine ⟨fun ⟨t, ht, hts⟩ => ?_,
      fun ⟨hs, hσ⟩ => ⟨⟨s, hs⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, if_pos hσ⟩, rfl⟩⟩
    subst hts
    exact ⟨t.2, by simpa using (Finset.mem_filter.1 ht).2⟩
  rw [firstLevelCount, ← e, Finset.card_map, Finset.map_eq_image, Finset.image_biUnion]
  rfl

open Classical in
/-- **The counts of the two signs add up** to the vertices of the interface less its squares. -/
theorem IsTwoSided.firstLevelCount_add (h : IsTwoSided P) (hσ : IsLayeredSign P σ)
    (hcv : IsCurve S next)
    (hchain : ∀ u w, interfaceChain P σ u w = curveChain S next u w) :
    firstLevelCount S (fun t : (signedLayout P σ).squares => (t : Square))
        (fun t => (signedLayout P σ).level t) +
      firstLevelCount S (fun t : (signedLayout P fun s => !σ s).squares => (t : Square))
        (fun t => (signedLayout P fun s => !σ s).level t) =
      (((outerFaces P).biUnion squareVertices).card : ℚ) - (outerFaces P).card := by
  rw [firstLevelCount_signedLayout, firstLevelCount_signedLayout]
  set p := (outerFaces P).filter fun s => σ s = true
  set q := (outerFaces P).filter fun s => (!σ s) = true
  have hpq : p ∪ q = outerFaces P := by
    ext s
    cases hs : σ s <;> simp [p, q, hs]
  have hdisj : Disjoint p q := by
    refine Finset.disjoint_filter.2 fun s _ h₁ h₂ => ?_
    simp [h₁] at h₂
  have hS : p.biUnion squareVertices ∩ q.biUnion squareVertices = S := by
    ext v
    simp only [Finset.mem_inter, Finset.mem_biUnion, p, q, Finset.mem_filter,
      Bool.not_eq_true', h.mem_curve_iff hσ hcv hchain v, and_assoc]
  have hV := Finset.card_union_add_card_inter (p.biUnion squareVertices)
    (q.biUnion squareVertices)
  rw [hS, ← Finset.union_biUnion, hpq] at hV
  have hF : p.card + q.card = (outerFaces P).card := by
    rw [← Finset.card_union_of_disjoint hdisj, hpq]
  have hV' : ((((outerFaces P).biUnion squareVertices).card : ℚ)) + S.card =
      (p.biUnion squareVertices).card + (q.biUnion squareVertices).card := by exact_mod_cast hV
  have hF' : (p.card : ℚ) + q.card = (outerFaces P).card := by exact_mod_cast hF
  linarith

end FloerLinks.Lattice
