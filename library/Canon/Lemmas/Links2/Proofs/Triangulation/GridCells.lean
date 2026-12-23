/-
The Kuhn triangulation of a set of cells of the integer grid.
-/
import Canon.Other.Proofs.Lemmas.Manifold.GridExterior.Kuhn
import Canon.Published2.Triangulation.KuhnComplex
import Mathlib.Data.Fin.Tuple.Sort

/-!
# The Kuhn triangulation of grid cells

The proofs on exteriors in the integer grid cut every cell into six tetrahedra, one for each order
of the axes, and form the complex of the tetrahedra of a finite set of cells.  Their vertices are
integer triples in lexicographic order, with the coordinates `Canon.GridPoint.coord`.

## Main results

* `Published2.Links.Kuhn.image_coord_kuhnTet`: the tetrahedron of a cell and an order of the axes is
  the translated simplex of the official Kuhn triangulation of the unit cube.
* `Published2.Links.Kuhn.mem_complex_iff`: the faces of the official triangulation of a set of cubes
  are the nonempty sets of vertices of these translated simplices, in every dimension.
* `Published2.Links.Kuhn.mem_complex_coord_iff` and `Published2.Links.Kuhn.mem_tets_iff`: the
  complex of the proofs is the official one, for every finite set of cells.
-/

open Canon Canon.GridPoint Published2.Kuhn Published3

namespace Published2.Links.Kuhn

/-- The vertex number `k` of the tetrahedron of a cell is the vertex number `k` of the official
simplex of the unit cube, translated to the cell. -/
theorem coord_corner_leadingAxes (c : GridPoint) (σ : Equiv.Perm (Fin 3)) (k : Fin 4) :
    coord (corner c (leadingAxes σ k)) = coord c + kuhnVertex σ k := by
  funext i
  simp [kuhnVertex, leadingAxes, Fin.lt_def]

/-- **The tetrahedron of a cell `c` and an order `σ` of the axes is the simplex of the official Kuhn
triangulation of the unit cube that belongs to `σ`, translated by `c`.** -/
theorem image_coord_kuhnTet (c : GridPoint) (σ : Equiv.Perm (Fin 3)) :
    (kuhnTet c σ).image coord = Finset.univ.image fun k => coord c + kuhnVertex σ k := by
  rw [kuhnTet, Finset.image_image]
  exact Finset.image_congr fun k _ => coord_corner_leadingAxes c σ k

/-- The faces of the official triangulation of a set of cubes are the nonempty sets of vertices of
the translated simplices, for a set of cubes of every dimension. -/
theorem mem_complex_iff {N : ℕ} {C : Set (Fin N → ℤ)} {s : Finset (Fin N → ℤ)} :
    s ∈ complex C ↔ s.Nonempty ∧ ∃ c ∈ C, ∃ σ : Equiv.Perm (Fin N),
      s ⊆ Finset.univ.image fun k => c + kuhnVertex σ k := by
  constructor
  · rintro ⟨⟨hne, hs⟩, c, hc, hsc⟩
    refine ⟨hne, c, hc, Tuple.sort fun i => -∑ w ∈ s, (w i - c i), fun v hv => ?_⟩
    let σ : Equiv.Perm (Fin N) := Tuple.sort fun i => -∑ w ∈ s, (w i - c i)
    have hm : ∀ a b, a ≤ b → ∑ w ∈ s, (w (σ b) - c (σ b)) ≤ ∑ w ∈ s, (w (σ a) - c (σ a)) :=
      fun a b hab => neg_le_neg_iff.1 (Tuple.monotone_sort (fun i => -∑ w ∈ s, (w i - c i)) hab)
    have h01 : ∀ w ∈ s, ∀ i, c i ≤ w i ∧ w i ≤ c i + 1 := fun w hw i =>
      ⟨(hsc w hw).1 i, (hsc w hw).2 i⟩
    -- the coordinates raised in `v` come first in the order `σ`
    have hv' : ∀ a b, a ≤ b → v (σ a) = c (σ a) → v (σ b) = c (σ b) := fun a b hab ha => by
      by_contra hb
      refine (hm a b hab).not_gt (Finset.sum_lt_sum (fun w hw => ?_) ⟨v, hv, ?_⟩)
      · have h₁ := h01 w hw (σ a)
        have h₂ := h01 w hw (σ b)
        have h₃ := h01 v hv (σ b)
        rcases (hs w hw v hv).1 with h | h
        · have : w (σ a) ≤ v (σ a) := h (σ a)
          omega
        · have : v (σ b) ≤ w (σ b) := h (σ b)
          omega
      · have := h01 v hv (σ b)
        omega
    obtain ⟨k, hk⟩ : ∃ k : Fin (N + 1), ∀ t : Fin N, t.castSucc < k ↔ v (σ t) ≠ c (σ t) := by
      by_cases h : ∃ t, v (σ t) = c (σ t)
      · exact ⟨(Fin.find _ h).castSucc, fun t => Fin.castSucc_lt_castSucc_iff.trans
          ⟨Fin.find_min h, fun ht => not_le.1 fun h' => ht (hv' _ _ h' (Fin.find_spec h))⟩⟩
      · exact ⟨Fin.last N, fun t => by simpa [Fin.castSucc_lt_last] using fun e => h ⟨t, e⟩⟩
    refine Finset.mem_image.2 ⟨k, Finset.mem_univ k, funext fun i => ?_⟩
    obtain ⟨t, rfl⟩ := σ.surjective i
    have h₁ := h01 v hv (σ t)
    have h₂ := hk t
    change c (σ t) + (if (σ.symm (σ t)).castSucc < k then 1 else 0) = _
    rw [σ.symm_apply_apply]
    split_ifs with h
    · have := h₂.1 h
      omega
    · have := mt h₂.2 h
      omega
  · rintro ⟨hne, c, hc, σ, h⟩
    have hm : Monotone (kuhnVertex σ) := fun a b hab i => by
      unfold kuhnVertex
      split_ifs with h₁ h₂
      · rfl
      · exact absurd (h₁.trans_le hab) h₂
      · exact zero_le_one
      · rfl
    have h' : ∀ v ∈ s, ∃ k, c + kuhnVertex σ k = v := fun v hv => by simpa using h hv
    have h01 : ∀ k i, kuhnVertex σ k i = 0 ∨ kuhnVertex σ k i = 1 := fun k i => by
      unfold kuhnVertex
      split_ifs <;> simp
    refine ⟨⟨hne, fun v hv w hw => ?_⟩, c, hc, fun v hv => ?_⟩
    · obtain ⟨a, rfl⟩ := h' v hv
      obtain ⟨b, rfl⟩ := h' w hw
      refine ⟨(le_total a b).imp (fun h => add_le_add_right (hm h) c)
        fun h => add_le_add_right (hm h) c, fun i => abs_le.2 ?_⟩
      simp only [Pi.add_apply]
      have := h01 a i
      have := h01 b i
      omega
    · obtain ⟨k, rfl⟩ := h' v hv
      refine ⟨fun i => ?_, fun i => ?_⟩ <;> simp only [Pi.add_apply, Pi.one_apply] <;>
        have := h01 k i <;> omega

/-- **The complex of a finite set of cells is the official Kuhn triangulation of these cells**: a
finite set of lattice points is a face of the triangulation exactly when it is nonempty and consists
of vertices of one of the tetrahedra. -/
theorem mem_complex_coord_iff (Q : Finset GridPoint) (s : Finset (Fin 3 → ℤ)) :
    s ∈ complex (coord '' Q) ↔ s.Nonempty ∧ ∃ t ∈ (kuhnComplex Q).tets, s ⊆ t.image coord := by
  rw [mem_complex_iff]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨_, ⟨c, hc, rfl⟩, σ, h⟩
    exact ⟨_, mem_kuhnComplex.2 ⟨c, hc, σ, rfl⟩, image_coord_kuhnTet c σ ▸ h⟩
  · rintro ⟨_, ht, h⟩
    obtain ⟨c, hc, σ, rfl⟩ := mem_kuhnComplex.1 ht
    exact ⟨_, ⟨c, hc, rfl⟩, σ, image_coord_kuhnTet c σ ▸ h⟩

/-- The tetrahedra of the complex of a finite set of cells are the faces of dimension three of the
official Kuhn triangulation of these cells. -/
theorem mem_tets_iff (Q : Finset GridPoint) (t : Finset GridPoint) :
    t ∈ (kuhnComplex Q).tets ↔ t.card = 4 ∧ t.image coord ∈ complex (coord '' Q) := by
  rw [mem_complex_coord_iff, Finset.image_nonempty]
  refine ⟨fun h => ⟨(kuhnComplex Q).card_of_mem t h, ?_, t, h, subset_rfl⟩, ?_⟩
  · exact Finset.card_pos.1 ((kuhnComplex Q).card_of_mem t h ▸ Nat.succ_pos 3)
  · rintro ⟨h4, -, t', ht', h⟩
    rwa [Finset.eq_of_subset_of_card_le ((Finset.image_subset_image_iff coord_injective).1 h)
      (((kuhnComplex Q).card_of_mem t' ht').trans h4.symm).le]

end Published2.Links.Kuhn
