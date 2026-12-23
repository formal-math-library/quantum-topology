import Canon.Lemmas.Combinatorics.PictureCurvature
import Canon.Lemmas.FurtherTheory.UpperPolyhedron.Walks
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.ComponentEuler
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.CutRim
import Canon.Published2.GroupPicture

/-!
# Pictures whose vertices are tails or lie in cells

`PictureCurvature.Picture` describes the spherical pictures over the words of value one in the
generators of a cell and over the words of a letter and its inverse, together with a labelling of
the regions and a choice of the cells.

## Main results

* `Published2.Links.GroupPicture.exists_picture_iff`: for a given map, letters, labels of the
  regions and cells of the vertices, there is a `PictureCurvature.Picture` with these data exactly
  when the map is a picture with a region labelling.
* `Published2.Links.GroupPicture.exists_map`: every `PictureCurvature.Picture` has such data.
-/

open CombinatorialMapB Equiv Function PictureCurvature Published2.GroupPicture

namespace Published2.Links.GroupPicture

universe t

/-- A map has genus zero exactly when each of its components is a sphere. -/
private theorem isGenusZero_iff_aux {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) :
    IsGenusZero M.rot⁻¹ M.flip ↔ ∀ c, M.componentEulerChar c = 2 := by
  classical
  have := Fintype.ofFinite D
  have : Finite M.Component := inferInstanceAs (Finite (Quotient _))
  have := Fintype.ofFinite M.Component
  have hV := ShortProofs.TuraevViroExtended.numOrbits_rot_inv M
  have hE : numOrbits ({M.flip} : Set (Perm D)) = Nat.card E :=
    numOrbits_singleton_eq_card_of_classifier _ M.edge (fun d => M.edge_flip_eq d)
      M.edge_surjective fun d d' e => by
        rcases (M.edge_eq_iff d d').1 e with rfl | rfl
        exacts [Perm.SameCycle.refl _ _, ⟨1, by simp⟩]
  have hF : numOrbits ({M.rot⁻¹ * M.flip} : Set (Perm D)) = Nat.card F :=
    numOrbits_singleton_eq_card_of_classifier _ M.face
      (fun d => (M.face_eq_iff _ _).2 ⟨-1, by simp⟩)
      M.face_surjective fun d d' e => (M.face_eq_iff d d').1 e
  have hC : numOrbits ({M.rot⁻¹, M.flip} : Set (Perm D)) = Nat.card M.Component :=
    numOrbits_congr (by
      rw [Set.insert_eq, Subgroup.closure_union, Subgroup.closure_singleton_inv,
        ← Subgroup.closure_union, ← Set.insert_eq])
  have hD := card_eq_two_mul_numOrbits M.flip_flip M.flip_ne
  have hsum := ShortProofs.TuraevViroExtended.sum_componentEulerChar M
  have h2 : ∀ c ∈ Finset.univ, 0 ≤ 2 - M.componentEulerChar c := fun c _ => by
    induction c using Quotient.inductionOn' with
    | h x => exact sub_nonneg.2 (ShortProofs.TuraevViroExtended.componentEulerChar_le_two M x)
  have h3 := Finset.sum_eq_zero_iff_of_nonneg h2
  simp only [Finset.sum_sub_distrib, hsum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Finset.mem_univ, forall_const, sub_eq_zero, eq_comm (a := (2 : ℤ))] at h3
  rw [IsGenusZero, hV, hE, hF, hC, Nat.card_eq_fintype_card (α := D),
    Nat.card_eq_fintype_card (α := M.Component), ← h3]
  omega

private theorem ncard_image_ker {D X : Type*} (f : D → X) (s : Set D) :
    (Quotient.mk (Setoid.ker f) '' s).ncard = (f '' s).ncard := by
  rw [← Set.ncard_image_of_injective _ (Setoid.kerLift_injective f), Set.image_image]
  rfl

/-- A map has genus zero exactly when each of its components is a sphere. -/
theorem isGenusZero_iff_componentEulerChar {D V E F : Type*} [Finite D]
    (M : CombinatorialMapB D V E F) :
    IsGenusZero M.rot⁻¹ M.flip ↔ ∀ c, M.componentEulerChar c = 2 := by
  let M' : CombinatorialMapB D (Quotient (Setoid.ker M.vert)) (Quotient (Setoid.ker M.edge))
      (Quotient (Setoid.ker M.face)) :=
    { M with
      vert := Quotient.mk _
      edge := Quotient.mk _
      face := Quotient.mk _
      vert_surjective := Quotient.mk_surjective
      edge_surjective := Quotient.mk_surjective
      face_surjective := Quotient.mk_surjective
      vert_eq_iff := fun d d' => Quotient.eq.trans (M.vert_eq_iff d d')
      edge_eq_iff := fun d d' => Quotient.eq.trans (M.edge_eq_iff d d')
      face_eq_iff := fun d d' => Quotient.eq.trans (M.face_eq_iff d d') }
  refine (isGenusZero_iff_aux M').trans (forall_congr' fun c => ?_)
  have h : M'.componentEulerChar c = M.componentEulerChar c := by
    unfold componentEulerChar
    rw [← ncard_image_ker M.vert, ← ncard_image_ker M.edge, ← ncard_image_ker M.face]
    rfl
  rw [h]

variable {β G C D V E F : Type*} [Group G] [Finite D] {ν : β → G}

/-- The value of a letter as a word. -/
private theorem lift_letter (a : β × Bool) : FreeGroup.lift ν (.mk [a]) = letterValue ν a := by
  simp [FreeGroup.lift_mk, letterValue]

private theorem discWord_eq (M : CombinatorialMapB D V E F) (lab : D → β × Bool) (d : D) :
    discWord M lab d = ((List.range (minimalPeriod M.rot.symm d)).map
      fun n => lab (M.rot.symm^[n] d) : List (β × Bool)) := by
  rw [discWord, periodicOrbit, Cycle.map_coe, List.map_map]
  rfl

private theorem discWord_eq_pair_iff (M : CombinatorialMapB D V E F) (lab : D → β × Bool) (d : D) :
    discWord M lab d = [lab d, ((lab d).1, !(lab d).2)] ↔ M.rot.symm (M.rot.symm d) = d ∧
      M.rot.symm d ≠ d ∧ lab (M.rot.symm d) = ((lab d).1, !(lab d).2) := by
  rw [discWord_eq, Cycle.coe_eq_coe]
  refine ⟨fun h => ?_, fun ⟨h1, h2, h3⟩ => ?_⟩
  · have hp : minimalPeriod M.rot.symm d = 2 := by simpa using h.perm.length_eq
    rw [hp] at h
    refine ⟨?_, fun hd => ?_, ?_⟩
    · have := iterate_minimalPeriod (f := M.rot.symm) (x := d)
      rwa [hp] at this
    · rw [minimalPeriod_eq_one_iff_isFixedPt.2 hd] at hp
      omega
    · simpa [List.range_succ] using h.perm
  · have hp : minimalPeriod M.rot.symm d = 2 := minimalPeriod_eq_prime h1 h2
    rw [hp, ← h3]
    exact .refl _

/-- For given letters, labels of the regions and cells of the vertices of a map, there is a
`PictureCurvature.Picture` with these data exactly when the map is a picture over the words of value
one in the generators of a cell and over the words of a letter and its inverse, the labels label its
regions, the word around a vertex without a cell is a letter and its inverse, and the letters and
the regions around the other vertices lie in their cells. -/
theorem exists_picture_iff (𝒢 : Geometry ν C) (M : CombinatorialMapB D V E F) (lab : D → β × Bool)
    (g : F → G) (cell : V → Option C) :
    (∃ P : Picture 𝒢 D, P.rot = M.rot⁻¹ ∧ P.edge = M.flip ∧ P.lab = lab ∧ P.pos = g ∘ M.face ∧
      P.cell = cell ∘ M.vert) ↔
    IsPicture M lab {w | (∃ a, w = [a, (a.1, !a.2)]) ∨
      (∃ c, ∀ a ∈ w, a.1 ∈ 𝒢.gens c) ∧ FreeGroup.lift ν (.mk w) = 1} ∧
    IsRegionLabelling M lab ν g ∧
    (∀ d, cell (M.vert d) = none → discWord M lab d = [lab d, ((lab d).1, !(lab d).2)]) ∧
    ∀ d c, cell (M.vert d) = some c → (lab d).1 ∈ 𝒢.gens c ∧ g (M.face d) ∈ 𝒢.verts c := by
  have hface (d : D) : M.face (M.rot⁻¹ d) = M.face (M.flip d) :=
    ((M.face_eq_iff _ _).2 ⟨1, by simp [M.flip_flip]⟩).symm
  have hvert (d : D) : M.vert (M.rot⁻¹ d) = M.vert d :=
    (M.vert_eq_iff _ _).2 ⟨1, by simp⟩
  have hiter (n : ℕ) (d : D) : M.vert (M.rot.symm^[n] d) = M.vert d := by
    induction n with
    | zero => rfl
    | succ n ih => rw [iterate_succ_apply']; exact (hvert _).trans ih
  constructor
  · rintro ⟨P, hrot, hedge, rfl, hpos, hcell⟩
    have hreg : IsRegionLabelling M P.lab ν g := fun d => by
      have := P.pos_edge d
      rwa [hpos, hedge, ← lift_letter] at this
    have hnone (d : D) (hd : cell (M.vert d) = none) :
        discWord M P.lab d = [P.lab d, ((P.lab d).1, !(P.lab d).2)] := by
      have := P.tail d (by rw [hcell]; exact hd)
      rw [hrot] at this
      exact (discWord_eq_pair_iff M P.lab d).2 this
    have hsome (d : D) (c : C) (hd : cell (M.vert d) = some c) :
        (P.lab d).1 ∈ 𝒢.gens c ∧ g (M.face d) ∈ 𝒢.verts c := by
      have := P.mem_cell d c (by rw [hcell]; exact hd)
      rwa [hpos] at this
    refine ⟨⟨(isGenusZero_iff_componentEulerChar M).1 (hrot ▸ hedge ▸ P.genus),
      fun d => hedge ▸ P.lab_edge d, fun d => ?_⟩, hreg, hnone, hsome⟩
    obtain hd | ⟨c, hd⟩ := Option.eq_none_or_eq_some (cell (M.vert d))
    · exact ⟨_, .inl ⟨_, rfl⟩, .inl (hnone d hd)⟩
    · refine ⟨_, .inr ⟨⟨c, fun a ha => ?_⟩, ?_⟩, .inl (discWord_eq M P.lab d)⟩
      · obtain ⟨n, -, rfl⟩ := List.mem_map.1 ha
        refine (hsome _ c ?_).1
        rw [← hd]
        exact congrArg cell (hiter n d)
      · have h (n : ℕ) : g (M.face (M.rot.symm^[n] d)) = g (M.face d) *
            FreeGroup.lift ν (.mk ((List.range n).map fun i => P.lab (M.rot.symm^[i] d))) := by
          induction n with
          | zero => simp [← FreeGroup.one_eq_mk]
          | succ n ih =>
            rw [List.range_succ, List.map_append, ← FreeGroup.mul_mk, map_mul, ← mul_assoc, ← ih,
              iterate_succ_apply', ← Perm.inv_def, hface]
            exact hreg _
        have := h (minimalPeriod M.rot.symm d)
        rwa [iterate_minimalPeriod, left_eq_mul] at this
  · rintro ⟨hP, hreg, hnone, hsome⟩
    exact ⟨{
      rot := M.rot⁻¹
      edge := M.flip
      lab := lab
      pos := g ∘ M.face
      cell := cell ∘ M.vert
      edge_edge := M.flip_flip
      edge_ne := M.flip_ne
      lab_edge := hP.label_flip
      pos_edge := fun d => lift_letter (ν := ν) (lab d) ▸ hreg d
      genus := (isGenusZero_iff_componentEulerChar M).2 hP.eulerChar_eq
      pos_rot := fun d => congrArg g (hface d)
      cell_rot := fun d => congrArg cell (hvert d)
      tail := fun d hd => (discWord_eq_pair_iff M lab d).1 (hnone d hd)
      mem_cell := hsome }, rfl, rfl, rfl, rfl, rfl⟩

/-- Every `PictureCurvature.Picture` has a map, labels of the regions and cells of the vertices. -/
theorem exists_map {D : Type t} [Finite D] {𝒢 : Geometry ν C} (P : Picture 𝒢 D) :
    ∃ (V E F : Type t) (M : CombinatorialMapB D V E F) (g : F → G) (cell : V → Option C),
      P.rot = M.rot⁻¹ ∧ P.edge = M.flip ∧ P.pos = g ∘ M.face ∧ P.cell = cell ∘ M.vert := by
  have h : P.edge * (P.rot * P.edge)⁻¹ = P.rot⁻¹ := by simp
  have hcell (x y : D) (hxy : (P.edge * (P.rot * P.edge)⁻¹).SameCycle x y) :
      P.cell x = P.cell y := by
    rw [h, Perm.sameCycle_inv] at hxy
    exact Perm.SameCycle.rel_of_forall_rel_apply (r := fun u v => P.cell u = P.cell v)
      ⟨fun _ => rfl, Eq.symm, Eq.trans⟩ (fun u => (P.cell_rot u).symm) hxy
  exact ⟨_, _, _, FurtherTheory.mapOfWalk (P.rot * P.edge)⁻¹ P.edge P.edge_edge P.edge_ne,
    Quotient.lift P.pos fun x y hxy => P.pos_face (Perm.sameCycle_inv.1 hxy),
    Quotient.lift P.cell hcell, inv_eq_iff_eq_inv.1 h.symm, rfl, rfl, rfl⟩

end Published2.Links.GroupPicture
