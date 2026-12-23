/-
Numbers do not change when holes are moved.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Replace
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Ring

/-!
# Numbers of spaces whose holes are moved

If the holes of a cylinder are moved and zero remains a regular value where they move, then the
numbers of the twisted spaces which contain the cylinder do not change.

## Main results

* `FurtherProofs.PropertyP.HoledCylinder.forall₂_isImage_places`: the places before the time zero
  in two twisted spaces.
* `FurtherProofs.PropertyP.HoledCylinder.replaces_of_path`: the holes are moved at positive times.
* `FurtherProofs.PropertyP.HoledCylinder.IsInvisible.of_path`: invisible holes are moved.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

/-- The surfaces of corresponding maps on corresponding slabs. -/
theorem Slab.forall₂_isImage_places {G : Type} [Group G] {q : G → ℍ[ℝ]} {X Y : Piece G q}
    {f : X → Y} {S : Slab X} {S' : Slab Y} (h : S'.region = f '' S.region)
    (ht : ∀ x ∈ S.region, S'.time (f x) = S.time x) {ι : Type*} {E : ι → S.angles}
    {E' : ι → S'.angles} (hE : ∀ i, ∀ x ∈ S.region, (E' i : Y → ℂ) (f x) = (E i : X → ℂ) x) (k : ℕ)
    (w : List ι) :
    List.Forall₂ (Place.IsImage f) (S.places k (w.map E)) (S'.places k (w.map E')) := by
  induction w generalizing k with
  | nil => exact .nil
  | cons i w ih =>
    refine .cons ⟨h, fun x hx => ?_⟩ (ih (k + 1))
    show S'.placeFun (E' i) _ _ (f x) = S.placeFun (E i) _ _ x
    rw [Slab.placeFun, Slab.placeFun, ht x hx, hE i x hx]

namespace HoledCylinder

variable {n : Counting} {C : HoledCylinder}

section Places

variable [CompactSpace C] {F : ℝ × C → ℂ}
  {hF : ContMDiffOn (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ F C.region} {X X' : TwistedSpace}
  {j : C.piece → X.toPiece} {j' : (C.withHole F hF).piece → X'.toPiece}

/-- **The places before the time zero** in two twisted spaces, if there the map `ι` respects the
cylinders. -/
theorem forall₂_isImage_places (h : C.IsClear) (h' : (C.withHole F hF).IsClear)
    (hj : Piece.IsPart j) (hj' : Piece.IsPart j') {ι : X.toPiece → X'.toPiece}
    (hι : ∀ (g : Fin 2 → ℤˣ) x, (C.base x).1 < 0 → ι (g • j x) = g • ι (j x))
    (hιj : ∀ x y, C.base x = (C.withHole F hF).base y → (C.base x).1 < 0 →
      ∃ g : Fin 2 → ℤˣ, ι (j x) = g • j' y) (w : List {E : C → ℂ // IsCircleMap E}) :
    List.Forall₂ (Place.IsImage ι) (earlyPlaces h hj w) (earlyPlaces h' hj' w) := by
  have h1 : ∀ x, (C.base x).1 ∈ Ioo (-1 : ℝ) 0 → ∃ y, ι (j x) = j' y ∧
      (C.withHole F hF).base y = C.base x := fun x hx => by
    obtain ⟨y, hy⟩ : C.base x ∈ range (C.withHole F hF).base :=
      range_base.symm.subset (h' _ hx (C.base x).2)
    obtain ⟨g, hg⟩ := hιj x y hy.symm hx.2
    exact ⟨g • y, hg.trans (hj'.map_smul g y).symm, (base_smul g y).trans hy⟩
  refine Slab.forall₂_isImage_places (Subset.antisymm ?_ ?_) ?_ ?_ 0 w
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨x, hx⟩ : (C.withHole F hF).base y ∈ range C.base := range_base.symm.subset (h _ hy _)
    obtain ⟨g, hg⟩ := hιj x y hx (hx ▸ hy.2)
    refine ⟨_, ⟨g⁻¹ • x, ?_, rfl⟩, ?_⟩
    · show (C.base (g⁻¹ • x)).1 ∈ Ioo (-1 : ℝ) 0
      rw [base_smul, hx]
      exact hy
    · rw [hj.map_smul, hι _ _ (hx ▸ hy.2), hg, inv_smul_smul]
  · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    obtain ⟨y, hy, hyx⟩ := h1 x hx
    exact ⟨y, (congrArg (fun p : ℝ × C => p.1 ∈ Ioo (-1 : ℝ) 0) hyx).mpr hx, hy.symm⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hyx⟩ := h1 x hx
    rw [hy]
    exact (hj'.injective.extend_apply (fun y => (((C.withHole F hF).base y).1 - -1) / (0 - -1)) 0
      y).trans ((congrArg (fun p : ℝ × C => (p.1 - -1) / (0 - -1)) hyx).trans
        (hj.injective.extend_apply (fun x => ((C.base x).1 - -1) / (0 - -1)) 0 x).symm)
  · rintro E _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hyx⟩ := h1 x hx
    rw [hy]
    exact (hj'.injective.extend_apply (fun y => E.1 ((C.withHole F hF).base y).2) 0 y).trans
      ((congrArg (fun p : ℝ × C => E.1 p.2) hyx).trans
        (hj.injective.extend_apply (fun x => E.1 (C.base x).2) 0 x).symm)

end Places

variable {F : ℝ × (ℝ × C) → ℂ} {K U : Set (ℝ × C)}

/-- **Holes are moved at positive times.** -/
theorem replaces_of_path [CompactSpace C] (hn : IsInvariant n)
    (hC : (C.region : Set (ℝ × C)) = Ioo (-1 : ℝ) 1 ×ˢ univ)
    (hF : ContMDiffOn (𝓘(ℝ).prod (𝓘(ℝ).prod (𝓡 3))) 𝓘(ℝ, ℂ) ∞ F (univ ×ˢ (C.region : Set (ℝ × C))))
    (hK : IsCompact K) (hKC : K ⊆ Ioo (0 : ℝ) 1 ×ˢ univ)
    (hreg : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ K, F (t, p) = 0 →
      Function.Surjective (mfderiv (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) (fun p => F (t, p)) p))
    (hoff : ∀ p ∈ C.region, p ∉ K → ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      F (s, p) = 0 → F (t, p) = 0) :
    C.Replaces n (fun p => F (0, p)) fun p => F (1, p) := by
  intro hF₀ h v hv hv1 X j hj l hX hl hlj
  have hF₁ : ContMDiffOn (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ (fun p => F (1, p)) C.region :=
    hF.comp (contMDiff_const.prodMk contMDiff_id).contMDiffOn fun p hp => ⟨mem_univ _, hp⟩
  obtain ⟨m, hm, hms, hmU, -, hmv⟩ : ∃ m : (C.withHole _ hF₁).piece → (C.withHole _ hF₀).piece, _ :=
    exists_isPart_withHole (C := C.withHole _ hF₀) hF hF₁ (fun _ _ => rfl) (fun _ _ => rfl)
      hreg hK (isOpen_Ioo.prod isOpen_univ) hKC
      ((prod_mono (Ioo_subset_Ioo_left (by norm_num)) subset_rfl).trans hC.symm.subset) hoff
  have h' : (C.withHole _ hF₁).IsClear := fun t ht y => ⟨(h t ht y).1, fun h0 => (h t ht y).2
    (hoff _ (h t ht y).1 (fun h => ht.2.not_gt (hKC h).1.1) 1 (right_mem_Icc.2 zero_le_one) 0
      (left_mem_Icc.2 zero_le_one) h0)⟩
  have hj' : (C.withHole _ hF₁).IsIn v X (j ∘ m) :=
    ⟨hj.isPart.comp hm, hj.carriesField.comp (hmv v hv hv1) hj.isPart hm⟩
  obtain ⟨ε, hε⟩ := hn.part (f := id) hX .id Function.surjective_id
    ⟨∅, isCompact_empty, fun x _ => ⟨1, one_mem _, fun i => by simp [Matrix.one_apply]⟩⟩
  refine ⟨hF₁, h', X, j ∘ m, hj', l, ε, hX, hl, fun p hp => (hlj p hp).mono_right
    (range_comp_subset_range m j), by simp, fun w => ?_⟩
  have h2 := hε _ _ (Slab.isSeparated_places hl fun p hp x hx hxS =>
      (disjoint_left.1 (hlj p hp) hx (image_subset_range _ _ hxS)).elim)
    (List.rel_append (forall₂_isImage_places h h' hj.isPart hj'.isPart (fun _ _ _ => rfl)
      (fun x y hxy hx => ?_) w)
      (List.forall₂_same.2 fun p _ => ⟨(image_id _).symm, fun _ _ => rfl⟩))
  · exact_mod_cast h2
  · obtain ⟨g, hg⟩ := base_eq_iff.1 (hxy.trans (hmU y fun h => hx.not_gt (hxy ▸ h).1.1).symm)
    refine ⟨g⁻¹, ?_⟩
    show j x = g⁻¹ • j (m y)
    rw [← hg, hj.isPart.map_smul, inv_smul_smul]

/-- **Invisible holes are moved.** -/
theorem IsInvisible.of_path
    (hF : ContMDiffOn (𝓘(ℝ).prod (𝓘(ℝ).prod (𝓡 3))) 𝓘(ℝ, ℂ) ∞ F (univ ×ˢ (C.region : Set (ℝ × C))))
    (hF₀ : ContMDiffOn (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ (fun p => F (0, p)) C.region)
    (hF₁ : ContMDiffOn (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ (fun p => F (1, p)) C.region)
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) (hUC : U ⊆ C.region)
    (hreg : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ K, F (t, p) = 0 →
      Function.Surjective (mfderiv (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) (fun p => F (t, p)) p))
    (hoff : ∀ p ∈ C.region, p ∉ K → ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      F (s, p) = 0 → F (t, p) = 0)
    (h : (C.withHole (fun p => F (0, p)) hF₀).IsInvisible n U) :
    (C.withHole (fun p => F (1, p)) hF₁).IsInvisible n U := by
  intro v hv hv1 X j hj hX l hl hlj
  have := Manifold.locallyCompact_of_finiteDimensional (M := ℝ × C) (𝓘(ℝ).prod (𝓡 3))
  obtain ⟨L, hL, hKL, hLU⟩ := exists_compact_between hK hU hKU
  obtain ⟨m, hm, -, hmL, hmL', hmv⟩ := exists_isPart_of_path hF hF₀ hF₁ (fun _ _ => rfl)
    (fun _ _ => rfl) hreg hK.isClosed hKL hL (hLU.trans hUC) hoff
  refine h hv hv1 ⟨hj.isPart.comp hm, hj.carriesField.comp (hmv (fun p => v p.2)
    (hv.comp contMDiff_snd) fun p => hv1 p.2) hj.isPart hm⟩ hX l hl fun p hp =>
      (hlj p hp).mono_right ?_
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨m x, ?_, rfl⟩
  by_cases hxL : (C.withHole _ hF₀).base x ∈ L
  · exact hLU (hmL' x hxL)
  · exact (congrArg (· ∈ U) (hmL x (.inl hxL))).mpr hx

end HoledCylinder

end FurtherProofs.PropertyP
