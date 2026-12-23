/-
The orientations of the regions of a triangulated simple polyhedron.
-/
import Canon.Lemmas.FurtherTheory.ShadowStateSum.Choices

/-!
# Orientations of the regions

If the regions of a triangulated simple polyhedron can be oriented, then each of them has two
orientations, and these can be chosen for each region by itself.

## Main results

* `FurtherTheory.SimpleComplex.exists_triangle_region`: every region contains a triangle.
* `FurtherTheory.SimpleComplex.exists_equiv_regionOrientation`: the orientations.
-/

noncomputable section

open Set Geometry Geometry.SimplicialComplex

namespace FurtherTheory.SimpleComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {T : SimplicialComplex ℝ E}

/-- Every region contains the barycentre of a triangle. -/
theorem exists_triangle_region (hT : T.faces.Finite) (hX : IsClosedPLSimplePolyhedron T.space)
    (Y : Regions T.space) :
    ∃ t ∈ T.faces, t.card = 3 ∧ regionAt T.space (t.centroid ℝ id) = Y.1 := by
  obtain ⟨_, x, hx, rfl⟩ := Y
  obtain ⟨t, ht, h3, hxt⟩ := exists_triangle hT hX (weights_spec hx.1).2.2.1
  obtain ⟨hc, hcs⟩ := support_weights_centroid ht
  refine ⟨t, ht, h3, connectedComponentIn_eq
    ((convex_segment _ _).isPreconnected.subset_connectedComponentIn
      (left_mem_segment ℝ _ _) ?_ (right_mem_segment ℝ _ _))⟩
  rintro _ ⟨a, b, ha, hb, hab, rfl⟩
  rcases ha.eq_or_lt with rfl | ha
  · obtain rfl : b = 1 := by linarith
    rwa [zero_smul, one_smul, zero_add]
  · obtain ⟨h, h1, h2⟩ := support_weights_combination ht hc hx.1 hcs.subset hxt ha hb hab
    rw [hcs] at h1
    exact mem_discPoints_of_card hT hX h (by rw [← h1.antisymm h2, h3])

/-- The barycentre of a listed triangle. -/
theorem centroid_image {v : Fin 3 → E} (hv : Function.Injective v) :
    (Finset.univ.image v).centroid ℝ id = (3 : ℝ)⁻¹ • (v 0 + v 1 + v 2) := by
  have h3 : (Finset.univ.image v).card = 3 := by
    rw [Finset.card_image_of_injective _ hv, Finset.card_univ, Fintype.card_fin]
  rw [Finset.centroid_def, Finset.affineCombination_eq_linear_combination _ _ _
    (Finset.sum_centroidWeights_eq_one_of_card_ne_zero ℝ _ (by rw [h3]; norm_num))]
  simp only [Finset.centroidWeights_apply, h3, id_eq]
  rw [Finset.sum_image fun _ _ _ _ h => hv h, Fin.sum_univ_three]
  norm_num

/-- **An orientation of all regions orients each region freely.**  In a triangulated simple
polyhedron with an orientation `ε` of the regions, the orientations of the regions correspond to the
functions from the regions to the signs: such an orientation is `ε` on some regions and the opposite
of `ε` on the others, and every set of regions occurs. -/
theorem exists_equiv_regionOrientation (hT : T.faces.Finite)
    (hX : IsClosedPLSimplePolyhedron T.space) (ε : T.RegionOrientation) :
    ∃ e : T.RegionOrientation ≃ (Regions T.space → ℤˣ),
      ∀ (ε' : T.RegionOrientation) (Y : Regions T.space) (v : Fin 3 → E), T.IsOrderedFace v →
        (3 : ℝ)⁻¹ • (v 0 + v 1 + v 2) ∈ Y.1 → ε'.toFun v = e ε' Y * ε.toFun v := by
  have h3 {v : Fin 3 → E} (hv : T.IsOrderedFace v) : (Finset.univ.image v).card = 3 := by
    rw [Finset.card_image_of_injective _ hv.1, Finset.card_univ, Fintype.card_fin]
  -- the region of a listed triangle
  have hmem {v : Fin 3 → E} (hv : T.IsOrderedFace v) :
      (Finset.univ.image v).centroid ℝ id ∈ discPoints T.space :=
    centroid_mem_discPoints hT hX hv.2 (h3 hv)
  have hreg {v : Fin 3 → E} (hv : T.IsOrderedFace v) {Y : Regions T.space} :
      (3 : ℝ)⁻¹ • (v 0 + v 1 + v 2) ∈ Y.1 ↔
        Y.1 = regionAt T.space ((Finset.univ.image v).centroid ℝ id) := by
    obtain ⟨_, x, hx, rfl⟩ := Y
    rw [← centroid_image hv.1]
    exact ⟨fun h => connectedComponentIn_eq h, fun h => h ▸ mem_connectedComponentIn (hmem hv)⟩
  let R (v : Fin 3 → E) (hv : T.IsOrderedFace v) : Regions T.space := ⟨_, _, hmem hv, rfl⟩
  let f (ε' : T.RegionOrientation) (Y : Regions T.space) : ℤˣ :=
    if regionAgree ε ε' Y then 1 else -1
  have hf (ε' : T.RegionOrientation) (Y : Regions T.space) (v : Fin 3 → E)
      (hv : T.IsOrderedFace v) (hY : (3 : ℝ)⁻¹ • (v 0 + v 1 + v 2) ∈ Y.1) :
      ε'.toFun v = f ε' Y * ε.toFun v := by
    have h := regionAgree_eq (ε := ε) (ε' := ε') hT hX hv.2 (h3 hv) ((hreg hv).1 hY)
    have hvv : v = ![v 0, v 1, v 2] := by
      funext i
      fin_cases i <;> rfl
    have hi : Finset.univ.image v = {v 0, v 1, v 2} := by
      ext u
      simp [Fin.exists_fin_succ, eq_comm]
    rw [hi, ShadowFrames.agree_eq ε ε' (hvv ▸ hv), ← hvv] at h
    show _ = ((if regionAgree ε ε' Y then 1 else -1 : ℤˣ) : ℤ) * _
    rw [h]
    rcases ε.toFun_eq_one_or v hv with h1 | h1 <;> rcases ε'.toFun_eq_one_or v hv with h2 | h2 <;>
      simp [h1, h2]
  refine ⟨Equiv.ofBijective f ⟨fun ε₁ ε₂ h => ?_, fun s => ?_⟩, hf⟩
  · ext v
    by_cases hv : T.IsOrderedFace v
    · have hY := (hreg hv (Y := R v hv)).2 rfl
      rw [hf ε₁ _ v hv hY, hf ε₂ _ v hv hY, h]
    · rw [ε₁.toFun_eq_zero v hv, ε₂.toFun_eq_zero v hv]
  · classical
    let g (v : Fin 3 → E) : ℤ := if hv : T.IsOrderedFace v then s (R v hv) * ε.toFun v else 0
    have hg {v : Fin 3 → E} (hv : T.IsOrderedFace v) {Y : Regions T.space}
        (hY : (3 : ℝ)⁻¹ • (v 0 + v 1 + v 2) ∈ Y.1) : g v = s Y * ε.toFun v := by
      rw [show Y = R v hv from Subtype.ext ((hreg hv).1 hY)]
      exact dif_pos hv
    have himage {v : Fin 3 → E} (π : Equiv.Perm (Fin 3)) :
        Finset.univ.image (v ∘ π) = Finset.univ.image v := by
      ext u
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
      exact (π.surjective.exists (p := fun i => v i = u)).symm
    have hperm {v : Fin 3 → E} (π : Equiv.Perm (Fin 3)) :
        T.IsOrderedFace (v ∘ π) ↔ T.IsOrderedFace v :=
      and_congr ⟨fun h => (π.injective_comp v).1 h, fun h => h.comp π.injective⟩ (by rw [himage])
    let ε' : T.RegionOrientation :=
      { toFun := g
        toFun_eq_zero := fun v hv => dif_neg hv
        toFun_eq_one_or := fun v hv => by
          rw [hg hv ((hreg hv (Y := R v hv)).2 rfl)]
          rcases ε.toFun_eq_one_or v hv with h | h <;>
            rcases Int.units_eq_one_or (s (R v hv)) with h' | h' <;> simp [h, h']
        toFun_comp_perm := fun v π => by
          by_cases hv : T.IsOrderedFace v
          · have hY := (hreg ((hperm π).2 hv) (Y := R v hv)).2 (by rw [himage])
            rw [hg hv ((hreg hv (Y := R v hv)).2 rfl), hg ((hperm π).2 hv) hY, ε.toFun_comp_perm]
            ring
          · rw [show g v = 0 from dif_neg hv, show g (v ∘ π) = 0 from dif_neg fun h =>
              hv ((hperm π).1 h), mul_zero]
        opposite := fun a b x y hab hn ha hb => by
          have hi (c : E) : Finset.univ.image ![c, x, y] = {c, x, y} := by
            ext u
            simp [Fin.exists_fin_succ, eq_comm]
          have hxy : x ≠ y := (ShadowFrames.isOrderedFace_triple.1 ha).2.2.1
          have key {c : E} (hc : T.IsOrderedFace ![c, x, y]) :
              regionAt T.space ((Finset.univ.image ![c, x, y]).centroid ℝ id) =
                regionAt T.space (({x, y} : Finset E).centroid ℝ id) :=
            regionAt_centroid_pair hT hX hc.2 (h3 hc) hxy (by rw [hi]; simp [Finset.subset_iff]) hn
          rw [hg ha ((hreg ha (Y := R _ ha)).2 rfl),
            hg hb ((hreg hb (Y := R _ ha)).2 ((key ha).trans (key hb).symm)),
            ε.opposite a b x y hab hn ha hb, mul_neg] }
    refine ⟨ε', funext fun Y => ?_⟩
    obtain ⟨t, ht, ht3, hY⟩ := exists_triangle_region hT hX Y
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.1 ht3
    have hv : T.IsOrderedFace ![a, b, c] :=
      ShadowFrames.isOrderedFace_triple.2 ⟨hab, hac, hbc, ht⟩
    have hi : Finset.univ.image ![a, b, c] = {a, b, c} := by
      ext u
      simp [Fin.exists_fin_succ, eq_comm]
    have hm := (hreg hv (Y := Y)).2 (by rw [hi, hY])
    have h := (hf ε' Y _ hv hm).symm.trans (hg hv hm)
    refine Units.ext (mul_right_cancel₀ ?_ h)
    rcases ε.toFun_eq_one_or _ hv with h1 | h1 <;> simp [h1]

end FurtherTheory.SimpleComplex

end
