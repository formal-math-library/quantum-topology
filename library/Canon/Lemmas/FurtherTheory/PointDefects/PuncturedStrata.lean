import Canon.Lemmas.FurtherTheory.PointDefects.ConnectedStrata
import Canon.Lemmas.FurtherTheory.PointDefects.StratumBalls

/-!
# Strata of balls without two smaller balls

* `FurtherTheory.isConnectedStratum_of_isTwicePunctured`: the stratum in the middle of a ball stays
  connected when two smaller balls are removed, if its dimension is at least two.
* `FurtherTheory.eq_or_lt_of_isTwicePunctured`: the other strata have larger dimension.
-/

open Finset Relation CategoryTheory MonoidalCategory DefectTQFT DefectTQFT.StratifiedComplex
open DefectTQFT.Prebordism

universe u

namespace FurtherTheory

variable {n : ℕ} {D : DefectTQFT.DefectData.{u} (n + 1)} {S : DefectObj D}
  {B : DefectBordism (DefectObj.empty D) S} {x : Σ i, D.Label i}

/-- The strata of the ball around a point of a stratum, apart from this one, have larger
dimension. -/
theorem eq_or_lt_of_isStratumBall (hB : IsStratumBall B x) {s : Finset ℕ} {y : Σ i, D.Label i}
    (hs : B.complex.label s = some y) : y = x ∨ x.1 < y.1 := by
  obtain ⟨o, R, ⟨e⟩⟩ := exists_joinSphere_of_isStratumBall hB
  obtain ⟨a, ha, hBa, hBl, hBb⟩ := hB
  by_cases hsa : s = {a}
  · exact .inl (Option.some_inj.1 (hs.symm.trans (hsa ▸ hBl)))
  have hsf : s ∈ B.complex.faces := mem_faces.2 (hs ▸ rfl)
  obtain ⟨v, hv, hva⟩ : ∃ v ∈ s, v ≠ a := by
    by_contra! h
    exact hsa ((nonempty_of_mem_faces hsf).subset_singleton_iff.1 fun v hv =>
      mem_singleton.2 (h v hv))
  have hr : s.erase a ∈ B.complex.faces :=
    B.complex.isSome_of_subset hsf (erase_subset a s) ⟨v, mem_erase.2 ⟨hva, hv⟩⟩
  have hl : B.complex.label (s.erase a) = some y := by
    rw [← hBa.label_insert _ hr fun h => notMem_erase a s (h ▸ mem_singleton_self a),
      show insert a (s.erase a) = insert a s by grind, hBa.label_insert s hsf hsa, hs]
  obtain ⟨t, ht, hts⟩ := hBb _ hr (notMem_erase a s)
  rw [← hts, B.label_out t ht] at hl
  obtain ⟨t, ht⟩ := e.exists_label_eq hl
  exact eq_or_lt_of_label_joinSphere ht

/-- The sphere around a point of a stratum meets this stratum in a sphere, which is connected if its
dimension is positive. -/
theorem isConnectedStratum_of_isStratumBall (hx : 2 ≤ (x.1 : ℕ)) (hB : IsStratumBall B x) :
    IsConnectedStratum S.complex x := by
  obtain ⟨o, R, ⟨e⟩⟩ := exists_joinSphere_of_isStratumBall hB
  exact (isConnectedStratum_joinSphere hx o R).of_iso e

/-- A ball without two smaller balls becomes the ball when these are glued in. -/
theorem exists_iso_of_isTwicePunctured {W : DefectBordism (S ⊗ S) S}
    (hW : IsTwicePunctured B.toHom W.toHom) :
    ∃ U : DefectBordism (𝟙_ (DefectObj D)) (𝟙_ _ ⊗ 𝟙_ _),
      Nonempty (Iso (U.comp ((B.tensor B).comp W)).complex B.complex) := by
  obtain ⟨U, hU⟩ := DefectBordism.exists_toHom_eq (ρ_ (𝟙_ (DefectObj D))).inv
  have h : U.toHom ≫ (B.toHom ⊗ₘ B.toHom) ≫ W.toHom = B.toHom := by
    refine Eq.trans ?_ hW
    rw [hU, fill, tensorHom_def, Category.assoc, rightUnitor_inv_naturality_assoc]
  obtain ⟨e, -, -⟩ := DefectBordism.equivalent_iff_isoRelEnds.1 (DefectBordism.toHom_eq_toHom_iff.1
    (show (U.comp ((B.tensor B).comp W)).toHom = B.toHom from h))
  exact ⟨U, ⟨e⟩⟩

/-- The strata of a ball without two smaller balls are among those of the ball. -/
theorem eq_or_lt_of_isTwicePunctured {W : DefectBordism (S ⊗ S) S} (hB : IsStratumBall B x)
    (hW : IsTwicePunctured B.toHom W.toHom) {s : Finset ℕ} {y : Σ i, D.Label i}
    (hs : W.complex.label s = some y) : y = x ∨ x.1 < y.1 := by
  obtain ⟨U, ⟨e⟩⟩ := exists_iso_of_isTwicePunctured hW
  have h1 := (label_comp_right (B.tensor B).hasEnds W.hasEnds (mem_faces.2 (hs ▸ rfl))).trans hs
  have h2 := (label_comp_right U.hasEnds ((B.tensor B).comp W).hasEnds
    (mem_faces.2 (h1 ▸ rfl))).trans h1
  obtain ⟨t, ht⟩ := e.exists_label_eq h2
  exact eq_or_lt_of_isStratumBall hB ht

/-- The strata of the disjoint union of two copies of an object. -/
theorem label_tensor_self (S : DefectObj D) {i : ℕ} (hi : i < 2) {s : Finset ℕ}
    (hs : s ∈ S.complex.faces) :
    (S ⊗ S).complex.label (s.image (2 * · + i)) = S.complex.label s := by
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · exact ((Sub.union_left _ _).label_eq _ ((mem_faces_map (injOn_two_mul _)).2
      ⟨s, hs, rfl⟩)).trans (label_map_image (injOn_two_mul _) (subset_vertexFinset hs))
  · exact ((Sub.union_right_of_disjoint (disjoint_map_two _ _)).label_eq _
      ((mem_faces_map (injOn_two_mul_add_one _)).2 ⟨s, hs, rfl⟩)).trans
        (label_map_image (injOn_two_mul_add_one _) (subset_vertexFinset hs))

/-- Every stratum of the disjoint union of two copies of an object is in one of them. -/
theorem exists_of_label_tensor_self {s : Finset ℕ} (hs : (S ⊗ S).complex.label s = some x) :
    ∃ i < 2, ∃ t, S.complex.label t = some x ∧ t.image (2 * · + i) = s := by
  have hsf : s ∈ (S ⊗ S).complex.faces := mem_faces.2 (hs ▸ rfl)
  have key : ∃ i < 2, ∃ t ∈ S.complex.faces, t.image (2 * · + i) = s := by
    rcases (faces_union _ _).subset hsf with h | h
    exacts [⟨0, by decide, exists_of_mem_faces_map h⟩, ⟨1, by decide, exists_of_mem_faces_map h⟩]
  obtain ⟨i, hi, t, ht, rfl⟩ := key
  exact ⟨i, hi, t, (label_tensor_self S hi ht).symm.trans hs, rfl⟩

/-- **The stratum in the middle of a ball** stays connected when two smaller balls are removed, if
its dimension is at least two. -/
theorem isConnectedStratum_of_isTwicePunctured {W : DefectBordism (S ⊗ S) S}
    (hx : 2 ≤ (x.1 : ℕ)) (hB : IsStratumBall B x) (hW : IsTwicePunctured B.toHom W.toHom) :
    IsConnectedStratum W.complex x := by
  obtain ⟨U, ⟨e⟩⟩ := exists_iso_of_isTwicePunctured hW
  obtain ⟨a, -, hBa, hBl, -⟩ := id hB
  have h : IsConnectedStratum ((B.tensor B).comp W).complex x := by
    refine ((isConnectedStratum_of_isConeAt hBa hBl).of_iso e).of_comp U.hasEnds
      ((B.tensor B).comp W).hasEnds 0 (fun _ _ _ _ _ _ => rfl) fun s _ hs => ?_
    obtain ⟨-, -, t, ht, -⟩ := exists_of_label_tensor_self hs
    exact nomatch (show none = some x from ht)
  refine h.of_comp (B.tensor B).hasEnds W.hasEnds (· % 2) (fun s hs => ?_)
    fun s t hs ht v hv w hw hvw => ?_
  · rcases (faces_union _ _).subset hs with hs | hs <;>
      obtain ⟨t, -, rfl⟩ := exists_of_mem_faces_map hs <;> simp
  · obtain ⟨i, hi, s, hs', rfl⟩ := exists_of_label_tensor_self hs
    obtain ⟨j, hj, t, ht', rfl⟩ := exists_of_label_tensor_self ht
    obtain ⟨v, -, rfl⟩ := mem_image.1 hv
    obtain ⟨w, -, rfl⟩ := mem_image.1 hw
    have hmod : ∀ v, (B.tensor B).outMap v % 2 = v % 2 := fun v => by
      change (if v % 2 = 0 then 2 * B.outMap (v / 2) else 2 * B.outMap (v / 2) + 1) % 2 = v % 2
      split_ifs <;> omega
    obtain rfl : i = j := by
      have := (hmod (2 * v + i)).symm.trans (hvw.trans (hmod (2 * w + j)))
      omega
    exact (isConnectedStratum_of_isStratumBall hx hB s t hs' ht').lift
      (fun r : Finset ℕ => r.image (2 * · + i)) fun p q hpq =>
        ⟨(label_tensor_self S hi (mem_faces.2 (hpq.1 ▸ rfl))).trans hpq.1,
          hpq.2.imp (image_subset_image ·) (image_subset_image ·)⟩

end FurtherTheory
