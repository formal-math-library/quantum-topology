/-
Surfaces made of pieces in a complex of tetrahedra are determined by the numbers of their pieces.
-/
import Canon.Lemmas.FurtherNotions.NormalSurface.OneFace
import Canon.Lemmas.FurtherNotions.NormalSurface.PieceStep
import Canon.Lemmas.NormalSurface.Gluing.Realisation

/-!
# Surfaces made of pieces in a complex

Tetrahedra of a standard simplex are given by their corners.  A set that lies in them and meets each
of them in disjoint pieces, so many of each type, is determined by these numbers up to an isotopy of
the simplex that preserves all faces.  The isotopy is put together face by face: once two such sets
agree on the proper faces of a face, a homeomorphism of this face that fixes its proper faces
makes them agree on it, and it extends to an isotopy which moves no other face of the same size.

## Main definitions and results

* `NormalSurface.HasPieces`: the sets made of pieces.
* `NormalSurface.HasPieces.exists_isFaceIsotopy`: equal numbers give an isotopy.
-/

open AbstractSimplicialComplex Set Function Checks.SimplexIsotopy

namespace NormalSurface

variable {τ ι : Type*} [Fintype ι] {σ : τ → Fin 4 → ι} {x : τ × Fin 10 → ℕ}
  {Z Z' : Set (stdSimplex ℝ ι)}

/-- The set `Z` lies in the tetrahedra with the corners `σ t`, and it meets each of them in disjoint
pieces, `x (t, k)` of them of the type `k`. -/
def HasPieces (σ : τ → Fin 4 → ι) (x : τ × Fin 10 → ℕ) (Z : Set (stdSimplex ℝ ι)) : Prop :=
  (∀ z ∈ Z, ∃ t y, stdSimplex.map (σ t) y = z) ∧
    ∀ t, ∃ D : (Σ k : Fin 10, Fin (x (t, k))) → Set (stdSimplex ℝ (Fin 4)),
      (∀ p, IsPieceOfType p.1 (D p)) ∧ Pairwise (fun p q => Disjoint (D p) (D q)) ∧
        stdSimplex.map (σ t) ⁻¹' Z = ⋃ p, D p

variable [DecidableEq ι] (hσ : ∀ t, Injective (σ t))
include hσ

/-- Isotopies that preserve the faces keep the numbers of pieces. -/
theorem HasPieces.image (h : HasPieces σ x Z) {H : unitInterval × stdSimplex ℝ ι → stdSimplex ℝ ι}
    (hH : IsFaceIsotopy H) : HasPieces σ x ((fun z => H (1, z)) '' Z) := by
  choose φ hφ hφf using fun t => hH.exists_homeomorph (hσ t)
  refine ⟨?_, fun t => ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨t, y, rfl⟩ := h.1 z hz
    exact ⟨t, φ t y, hφ t y⟩
  obtain ⟨D, hD, hd, hu⟩ := h.2 t
  refine ⟨fun p => φ t '' D p, fun p => (hD p).image (isFacePreserving_of_closedFace (hφf t)),
    fun p q hpq => disjoint_image_of_injective (φ t).injective (hd hpq), ?_⟩
  rw [← image_iUnion, ← hu]
  refine Subset.antisymm (fun y hy => ?_) (image_subset_iff.2 fun y hy => ⟨_, hy, (hφ t y).symm⟩)
  obtain ⟨z, hz, hzy⟩ := hy
  obtain ⟨y', rfl⟩ := (φ t).surjective y
  rw [hφ] at hzy
  exact ⟨y', mem_preimage.2 (hH.injective 1 hzy ▸ hz), rfl⟩

/-- **Two sets with the same numbers of pieces that agree on the proper faces of a face** are made
to agree on it by an isotopy that moves no other face, unless it contains this one. -/
theorem HasPieces.exists_isFaceIsotopy_face (h : HasPieces σ x Z) (h' : HasPieces σ x Z')
    {u : Finset ι} (hu : ∀ w ⊂ u, Z ∩ Subtype.val ⁻¹' closedFace w =
      Z' ∩ Subtype.val ⁻¹' closedFace w) :
    ∃ H : unitInterval × stdSimplex ℝ ι → stdSimplex ℝ ι, IsFaceIsotopy H ∧
      (fun z => H (1, z)) '' (Z ∩ Subtype.val ⁻¹' closedFace u) =
        Z' ∩ Subtype.val ⁻¹' closedFace u ∧
      ∀ w, ¬u ⊆ w → ∀ z : stdSimplex ℝ ι, z.1 ∈ closedFace w → H (1, z) = z := by
  by_cases hut : ∃ t, u.Nonempty ∧ u ⊆ Finset.univ.image (σ t)
  · obtain ⟨t, hne, ht⟩ := hut
    obtain ⟨G, -, rfl⟩ := Finset.subset_image_iff.1 ht
    obtain ⟨D, hD, hd, hZ⟩ := h.2 t
    obtain ⟨D', hD', hd', hZ'⟩ := h'.2 t
    obtain ⟨ψ, hψ, hψb, hfix, hψD⟩ := exists_bijOn_pieces hD hD' hd hd' G fun w hw => by
      rw [← hZ, ← hZ', ← map_preimage_inter_closedFace (hσ t),
        ← map_preimage_inter_closedFace (hσ t), hu _ ⟨Finset.image_subset_image hw.1, fun hle =>
          hw.2 fun b hb => (hσ t).mem_finset_image.1 (hle (Finset.mem_image_of_mem _ hb))⟩]
    obtain ⟨H, hH, hH1, hH2⟩ := exists_isFaceIsotopy_map (hσ t) (Finset.image_nonempty.1 hne) hψ hψb
      hfix
    refine ⟨H, hH, ?_, hH2⟩
    rw [inter_closedFace_eq_image (hσ t), inter_closedFace_eq_image (hσ t), hZ, hZ', ← hψD,
      image_image, image_image]
    exact image_congr fun y hy => hH1 y hy.2
  · have hsub : ∀ {A B : Set (stdSimplex ℝ ι)}, HasPieces σ x A →
        (∀ w ⊂ u, A ∩ Subtype.val ⁻¹' closedFace w = B ∩ Subtype.val ⁻¹' closedFace w) →
          A ∩ Subtype.val ⁻¹' closedFace u ⊆ B ∩ Subtype.val ⁻¹' closedFace u :=
      fun {A B} hA hAB z hz => by
        obtain ⟨t, y, rfl⟩ := hA.1 z hz.1
        have hz' : (stdSimplex.map (σ t) y).1 ∈ closedFace (u ∩ Finset.univ.image (σ t)) :=
          ⟨hz.2.1, fun i hi => by
            by_cases hiu : i ∈ u
            · exact map_apply_of_notMem y fun b hb => hi (Finset.mem_inter.2
                ⟨hiu, hb ▸ Finset.mem_image_of_mem _ (Finset.mem_univ b)⟩)
            · exact hz.2.2 i hiu⟩
        refine ⟨((hAB _ (Finset.inter_subset_left.ssubset_of_ne fun e => hut ⟨t, ?_,
          e ▸ Finset.inter_subset_right⟩)).subset ⟨hz.1, hz'⟩).1, hz.2⟩
        rw [Finset.nonempty_iff_ne_empty]
        rintro rfl
        exact absurd (sum_eq_one_of_mem hz.2) (by simp)
    refine ⟨_, isFaceIsotopy_snd, ?_, fun _ _ _ _ => rfl⟩
    rw [image_id']
    exact (hsub h hu).antisymm (hsub h' fun w hw => (hu w hw).symm)

/-- **Sets with equal numbers of pieces are carried onto one another** by an isotopy of the simplex
that preserves all faces. -/
theorem HasPieces.exists_isFaceIsotopy (h : HasPieces σ x Z) (h' : HasPieces σ x Z') :
    ∃ H : unitInterval × stdSimplex ℝ ι → stdSimplex ℝ ι, IsFaceIsotopy H ∧
      (fun z => H (1, z)) '' Z = Z' := by
  suffices key : ∀ L : Finset (Finset ι), (∀ u ∈ L, ∀ w ⊂ u, w ∈ L) →
      ∃ H : unitInterval × stdSimplex ℝ ι → stdSimplex ℝ ι, IsFaceIsotopy H ∧ ∀ u ∈ L,
        (fun z => H (1, z)) '' Z ∩ Subtype.val ⁻¹' closedFace u =
          Z' ∩ Subtype.val ⁻¹' closedFace u by
    obtain ⟨H, hH, hHZ⟩ := key Finset.univ fun _ _ _ _ => Finset.mem_univ _
    have huniv : (Subtype.val ⁻¹' closedFace Finset.univ : Set (stdSimplex ℝ ι)) = univ :=
      eq_univ_of_forall fun y => ⟨y.2, fun i hi => (hi (Finset.mem_univ i)).elim⟩
    have h1 := hHZ Finset.univ (Finset.mem_univ _)
    rw [huniv, inter_univ, inter_univ] at h1
    exact ⟨H, hH, h1⟩
  intro L
  refine Finset.induction_on_max_value Finset.card L (fun _ => ⟨_, isFaceIsotopy_snd, fun u hu =>
    absurd hu (Finset.notMem_empty u)⟩) fun a L haL hmax ih hL => ?_
  have hlt : ∀ u ∈ L, ¬a ⊆ u := fun u hu hau =>
    haL (Finset.eq_of_subset_of_card_le hau (hmax u hu) ▸ hu)
  have hmem : ∀ u ∈ insert a L, ∀ w ⊂ u, w ∈ L := fun u hu w hw => by
    refine (Finset.mem_insert.1 (hL u hu w hw)).resolve_left fun e => ?_
    rw [e] at hw
    rcases Finset.mem_insert.1 hu with e' | hu
    · exact hw.ne e'.symm
    · exact hlt u hu hw.1
  obtain ⟨H, hH, hHL⟩ := ih fun u hu => hmem u (Finset.mem_insert_of_mem hu)
  obtain ⟨K, hK, hKa, hKw⟩ := (h.image hσ hH).exists_isFaceIsotopy_face hσ h' (u := a)
    fun w hw => hHL w (hmem a (Finset.mem_insert_self a L) w hw)
  refine ⟨fun p => K (p.1, H p), hK.comp hH, fun u hu => ?_⟩
  have h2 : (fun z => K (1, H (1, z))) '' Z ∩ Subtype.val ⁻¹' closedFace u =
      (fun z => K (1, z)) '' ((fun z => H (1, z)) '' Z ∩ Subtype.val ⁻¹' closedFace u) := by
    rw [image_inter (hK.injective 1), hK.image_face, image_image]
  rw [h2]
  rcases Finset.mem_insert.1 hu with rfl | hu
  · exact hKa
  · rw [hHL u hu]
    refine (image_congr fun z hz => hKw u (hlt u hu) z hz.2).trans (image_id' _)

end NormalSurface
