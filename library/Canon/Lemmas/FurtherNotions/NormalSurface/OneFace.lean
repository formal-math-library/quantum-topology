/-
Isotopies of a simplex that move one face.
-/
import Canon.Lemmas.Checks.NormalSurface.SimplexIsotopy

/-!
# Isotopies that move one face

A homeomorphism of a closed face that is the identity on its proper faces is the end of an isotopy
of the whole simplex that preserves all faces and moves no point of a face which does not contain
the given one.

## Main results

* `Checks.SimplexIsotopy.IsFaceMap.exists_isFaceIsotopy_rel`: the isotopy.
-/

open AbstractSimplicialComplex Set Function

namespace Checks.SimplexIsotopy

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {f : (ι → ℝ) → ι → ℝ} {v : ι} {W s : Finset ι}

/-- A map that fixes the proper faces of the face of `W` and `v`, shrunk into `v`, moves no point of
a face that does not contain `W` and `v`. -/
theorem cornerMap_eq_self_of_not_subset (hv : v ∉ W) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hf : ∀ u ⊂ insert v W, ∀ y ∈ closedFace u, f y = y) {u : Finset ι} (hu : ¬insert v W ⊆ u)
    {x : ι → ℝ} (hx : x ∈ closedFace u) : cornerMap f v W t x = x := by
  have h0 : 0 ≤ ∑ j ∈ W, x j := Finset.sum_nonneg fun i _ => hx.1.1 i
  by_cases hvu : v ∈ u
  · have h1 := cornerPoint_mem hv hx.1.1 (le_max_right (cornerSize v W t x) (∑ j ∈ W, x j))
    rw [cornerMap, hf (insert v W ∩ u) (Finset.inter_subset_left.ssubset_of_ne fun e =>
      hu (e ▸ Finset.inter_subset_right)) _ ⟨h1.1, fun i hi => ?_⟩, sub_self, smul_zero, add_zero]
    by_cases hi' : i ∈ u
    · exact h1.2 i fun h => hi (Finset.mem_inter.2 ⟨h, hi'⟩)
    · rw [cornerPoint, if_neg (ne_of_mem_of_not_mem hvu hi').symm, hx.2 i hi', zero_div, ite_self]
  · refine cornerMap_eq_self hv hx.1.1 ht.1 (hf W (Finset.ssubset_insert hv)) ?_
    rw [cornerSize, hx.2 v hvu, zero_add]
    exact mul_le_of_le_one_left h0 ht.2

/-- **A homeomorphism of a face relative to its proper faces** is the end of an isotopy of the whole
simplex that moves no other face, unless it contains this one. -/
theorem IsFaceMap.exists_isFaceIsotopy_rel (h : IsFaceMap s f) (hs : s.Nonempty)
    (hf : ∀ u ⊂ s, ∀ y ∈ closedFace u, f y = y) :
    ∃ H : unitInterval × stdSimplex ℝ ι → stdSimplex ℝ ι, IsFaceIsotopy H ∧
      (∀ x : stdSimplex ℝ ι, x.1 ∈ closedFace s → (H (1, x)).1 = f x.1) ∧
      ∀ u, ¬s ⊆ u → ∀ x : stdSimplex ℝ ι, x.1 ∈ closedFace u → H (1, x) = x := by
  obtain ⟨v, hvs⟩ := hs
  obtain ⟨W, hv, rfl⟩ : ∃ W, v ∉ W ∧ insert v W = s :=
    ⟨s.erase v, Finset.notMem_erase v s, Finset.insert_erase hvs⟩
  obtain ⟨g, hg, hgf, hfg⟩ := h.exists_inverse
  have hW := hf W (Finset.ssubset_insert hv)
  obtain ⟨H, hH, hH'⟩ := exists_isFaceIsotopy_cornerMap hv h.continuousOn (fun _ => h.mapsTo)
    (fun _ => hg.mapsTo) hgf hfg hW fun y hy => by
      conv_lhs => rw [← hW y hy]
      exact hgf (closedFace_mono (Finset.subset_insert v W) hy)
  refine ⟨H, hH, fun x hx => ?_, fun u hu x hx => Subtype.ext ?_⟩
  · exact (hH' _).trans (cornerMap_one hv hx)
  · rw [hH']
    exact cornerMap_eq_self_of_not_subset hv ⟨zero_le_one, le_rfl⟩ hf hu hx

/-! ### Placed simplices -/

section Place

variable {κ ι : Type*} [Fintype κ] [Fintype ι] {s : κ → ι}

/-- The weight of a corner in a placed simplex. -/
theorem map_apply (hs : Injective s) (y : stdSimplex ℝ κ) (b : κ) :
    (stdSimplex.map s y).1 (s b) = y.1 b := by
  classical
  refine (FunOnFinite.linearMap_apply_apply ℝ ℝ s y.1 (s b)).trans ?_
  rw [show Finset.univ.filter (fun a => s a = s b) = {b} by ext a; simp [hs.eq_iff],
    Finset.sum_singleton]

/-- The weight of another vertex vanishes in a placed simplex. -/
theorem map_apply_of_notMem (y : stdSimplex ℝ κ) {i : ι} (hi : ∀ b, s b ≠ i) :
    (stdSimplex.map s y).1 i = 0 := by
  classical
  refine (FunOnFinite.linearMap_apply_apply ℝ ℝ s y.1 i).trans ?_
  rw [show Finset.univ.filter (fun a => s a = i) = ∅ by ext a; simp [hi a], Finset.sum_empty]

/-- Placing a simplex is injective. -/
theorem map_injective (hs : Injective s) :
    Injective (stdSimplex.map s : stdSimplex ℝ κ → stdSimplex ℝ ι) := fun y z h =>
  Subtype.ext (funext fun b => by rw [← map_apply hs y b, h, map_apply hs])

/-- The points with no other weights are placed. -/
theorem exists_map_eq (hs : Injective s) {w : stdSimplex ℝ ι}
    (hw : ∀ i, (∀ b, s b ≠ i) → w.1 i = 0) : ∃ y, stdSimplex.map s y = w := by
  classical
  have hsum : ∑ b, w.1 (s b) = 1 := by
    rw [← w.2.2, ← Finset.sum_image (f := w.1) fun a _ b _ e => hs e]
    exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi => hw i fun b e =>
      hi (e ▸ Finset.mem_image_of_mem s (Finset.mem_univ b))
  refine ⟨⟨fun b => w.1 (s b), fun b => w.2.1 _, hsum⟩, Subtype.ext (funext fun i => ?_)⟩
  by_cases hi : ∃ b, s b = i
  · obtain ⟨b, rfl⟩ := hi
    rw [map_apply hs]
  · push Not at hi
    rw [map_apply_of_notMem _ hi, hw i hi]

variable [DecidableEq ι]

/-- The faces of a placed simplex. -/
theorem map_mem_closedFace_iff (hs : Injective s) {G : Finset κ} {y : stdSimplex ℝ κ} :
    (stdSimplex.map s y).1 ∈ closedFace (G.image s) ↔ y.1 ∈ closedFace G := by
  refine ⟨fun h => ⟨y.2, fun b hb => ?_⟩, fun h => ⟨Subtype.coe_prop _, fun i hi => ?_⟩⟩
  · rw [← map_apply hs]
    exact h.2 _ fun hb' => hb ((hs.mem_finset_image).1 hb')
  · by_cases hi' : ∃ b, s b = i
    · obtain ⟨b, rfl⟩ := hi'
      rw [map_apply hs]
      exact h.2 b fun hb => hi (Finset.mem_image_of_mem s hb)
    · push Not at hi'
      exact map_apply_of_notMem y hi'

/-- The points of a face of a placed simplex are placed. -/
theorem exists_map_eq_of_mem (hs : Injective s) {G : Finset κ} {w : stdSimplex ℝ ι}
    (hw : w.1 ∈ closedFace (G.image s)) : ∃ y, y.1 ∈ closedFace G ∧ stdSimplex.map s y = w := by
  obtain ⟨y, rfl⟩ := exists_map_eq hs fun i hi => hw.2 i fun h => by
    obtain ⟨b, -, hb⟩ := Finset.mem_image.1 h
    exact hi b hb
  exact ⟨y, (map_mem_closedFace_iff hs).1 hw, rfl⟩

/-- The part of a set in a face, read in a placed simplex. -/
theorem map_preimage_inter_closedFace (hs : Injective s) (A : Set (stdSimplex ℝ ι)) (G : Finset κ) :
    stdSimplex.map s ⁻¹' (A ∩ Subtype.val ⁻¹' closedFace (G.image s)) =
      stdSimplex.map s ⁻¹' A ∩ Subtype.val ⁻¹' closedFace G := by
  ext y
  exact and_congr_right fun _ => map_mem_closedFace_iff hs

/-- The part of a set in a face of a placed simplex is placed. -/
theorem inter_closedFace_eq_image (hs : Injective s) (A : Set (stdSimplex ℝ ι)) (G : Finset κ) :
    A ∩ Subtype.val ⁻¹' closedFace (G.image s) =
      stdSimplex.map s '' (stdSimplex.map s ⁻¹' A ∩ Subtype.val ⁻¹' closedFace G) := by
  rw [← map_preimage_inter_closedFace hs, image_preimage_eq_of_subset fun z hz => ?_]
  obtain ⟨y, -, hy⟩ := exists_map_eq_of_mem hs hz.2
  exact ⟨y, hy⟩

/-- **A homeomorphism of a face of a placed simplex** that fixes the proper faces is the end of an
isotopy that moves no other face, unless it contains this one. -/
theorem exists_isFaceIsotopy_map (hs : Injective s) {G : Finset κ} (hG : G.Nonempty)
    {ψ : stdSimplex ℝ κ → stdSimplex ℝ κ} (hψ : ContinuousOn ψ (Subtype.val ⁻¹' closedFace G))
    (hb : BijOn ψ (Subtype.val ⁻¹' closedFace G) (Subtype.val ⁻¹' closedFace G))
    (hfix : ∀ u ⊂ G, ∀ y : stdSimplex ℝ κ, y.1 ∈ closedFace u → ψ y = y) :
    ∃ H : unitInterval × stdSimplex ℝ ι → stdSimplex ℝ ι, IsFaceIsotopy H ∧
      (∀ y : stdSimplex ℝ κ, y.1 ∈ closedFace G →
        H (1, stdSimplex.map s y) = stdSimplex.map s (ψ y)) ∧
      ∀ u, ¬G.image s ⊆ u → ∀ w : stdSimplex ℝ ι, w.1 ∈ closedFace u → H (1, w) = w := by
  classical
  let θ : (ι → ℝ) → ι → ℝ := extend (fun y : stdSimplex ℝ κ => (stdSimplex.map s y).1)
    (fun y => (stdSimplex.map s (ψ y)).1) id
  have hθ : ∀ y : stdSimplex ℝ κ, θ (stdSimplex.map s y).1 = (stdSimplex.map s (ψ y)).1 :=
    (Subtype.val_injective.comp (map_injective hs)).extend_apply _ _
  have hex : ∀ {u : Finset ι} {w : ι → ℝ}, u ⊆ G.image s → w ∈ closedFace u →
      ∃ y : stdSimplex ℝ κ, y.1 ∈ closedFace (G.filter fun b => s b ∈ u) ∧
        (stdSimplex.map s y).1 = w := fun {u w} hu hw => by
    have hu' : (G.filter fun b => s b ∈ u).image s = u := by
      ext i
      simp only [Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨b, ⟨-, hb⟩, rfl⟩
        exact hb
      · intro hi
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 (hu hi)
        exact ⟨b, ⟨hb, hi⟩, rfl⟩
    obtain ⟨y, hy, hyw⟩ := exists_map_eq_of_mem hs (w := ⟨w, hw.1⟩) (G := G.filter fun b => s b ∈ u)
      (by rw [hu']; exact hw)
    exact ⟨y, hy, congrArg Subtype.val hyw⟩
  have hθfix : ∀ u ⊂ G.image s, ∀ w ∈ closedFace u, θ w = w := fun u hu w hw => by
    obtain ⟨y, hy, rfl⟩ := hex hu.1 hw
    rw [hθ, hfix _ ⟨Finset.filter_subset _ _, fun hle => hu.2 fun i hi => ?_⟩ y hy]
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hi
    exact (Finset.mem_filter.1 (hle hb)).2
  have hex' : ∀ {w : ι → ℝ}, w ∈ closedFace (G.image s) →
      ∃ y : stdSimplex ℝ κ, y.1 ∈ closedFace G ∧ (stdSimplex.map s y).1 = w := fun hw => by
    obtain ⟨y, hy, hyw⟩ := hex subset_rfl hw
    exact ⟨y, closedFace_mono (Finset.filter_subset _ _) hy, hyw⟩
  have hmap : IsFaceMap (G.image s) θ := by
    refine ⟨?_, fun w hw w' hw' e => ?_, fun u hu => ?_⟩
    · rw [continuousOn_iff_continuous_domRestrict]
      choose p hp hpw using fun w : closedFace (G.image s) => hex' w.2
      have hpc : Continuous p := Continuous.subtype_mk (f := fun w => (p w).1)
        (continuous_pi fun b => ((continuous_apply (s b)).comp continuous_subtype_val).congr
          fun w => by rw [comp_apply, ← map_apply hs, hpw]) _
      exact (continuous_subtype_val.comp ((stdSimplex.continuous_map s).comp
        (hψ.comp_continuous hpc hp))).congr fun w => (hθ (p w)).symm.trans (congrArg θ (hpw w))
    · obtain ⟨y, hy, rfl⟩ := hex' hw
      obtain ⟨y', hy', rfl⟩ := hex' hw'
      rw [hθ, hθ] at e
      rw [hb.injOn hy hy' (map_injective hs (Subtype.ext e))]
    · obtain rfl | hne := eq_or_ne u (G.image s)
      · refine Subset.antisymm (image_subset_iff.2 fun w hw => ?_) fun w hw => ?_
        · obtain ⟨y, hy, rfl⟩ := hex' hw
          rw [mem_preimage, hθ]
          exact (map_mem_closedFace_iff hs).2 (hb.mapsTo hy)
        · obtain ⟨y, hy, rfl⟩ := hex' hw
          obtain ⟨z, hz, rfl⟩ := hb.surjOn hy
          exact ⟨_, (map_mem_closedFace_iff hs).2 hz, hθ z⟩
      · exact (image_congr (hθfix u (hu.ssubset_of_ne hne))).trans (image_id' _)
  obtain ⟨H, hH, hH1, hH2⟩ := hmap.exists_isFaceIsotopy_rel (hG.image s) hθfix
  exact ⟨H, hH, fun y hy => Subtype.ext
    ((hH1 _ ((map_mem_closedFace_iff hs).2 hy)).trans (hθ y)), hH2⟩

omit [DecidableEq ι] in
/-- An isotopy that preserves the faces keeps each point in its faces. -/
theorem IsFaceIsotopy.mem_closedFace_iff {H : unitInterval × stdSimplex ℝ ι → stdSimplex ℝ ι}
    (hH : IsFaceIsotopy H) (t : unitInterval) {u : Finset ι} {w : stdSimplex ℝ ι} :
    (H (t, w)).1 ∈ closedFace u ↔ w.1 ∈ closedFace u := by
  refine ⟨fun h => ?_, fun h => (hH.image_face t u).subset ⟨w, h, rfl⟩⟩
  obtain ⟨z, hz, hzw⟩ := (hH.image_face t u).superset h
  exact hH.injective t hzw ▸ hz

/-- The end of an isotopy that preserves the faces, read in a placed simplex. -/
theorem IsFaceIsotopy.exists_homeomorph {H : unitInterval × stdSimplex ℝ ι → stdSimplex ℝ ι}
    (hH : IsFaceIsotopy H) (hs : Injective s) :
    ∃ φ : stdSimplex ℝ κ ≃ₜ stdSimplex ℝ κ,
      (∀ y, stdSimplex.map s (φ y) = H (1, stdSimplex.map s y)) ∧
        ∀ y G, (φ y).1 ∈ closedFace G ↔ y.1 ∈ closedFace G := by
  have huniv : ∀ y : stdSimplex ℝ κ, y.1 ∈ closedFace Finset.univ := fun y =>
    ⟨y.2, fun b hb => (hb (Finset.mem_univ b)).elim⟩
  have hex : ∀ y : stdSimplex ℝ κ, ∃ z, stdSimplex.map s z = H (1, stdSimplex.map s y) :=
    fun y => by
      obtain ⟨z, -, hz⟩ := exists_map_eq_of_mem hs (G := Finset.univ) ((hH.mem_closedFace_iff 1).2
        ((map_mem_closedFace_iff hs).2 (huniv y)))
      exact ⟨z, hz⟩
  choose f hf using hex
  have hc : Continuous f := by
    rw [((stdSimplex.continuous_map s).isClosedEmbedding (map_injective hs)).continuous_iff]
    exact (hH.continuous.comp ((Continuous.prodMk_right 1).comp
      (stdSimplex.continuous_map s))).congr fun y => (hf y).symm
  have hb : Bijective f := by
    refine ⟨fun y z e => map_injective hs (hH.injective 1 ?_), fun z => ?_⟩
    · show H (1, stdSimplex.map s y) = H (1, stdSimplex.map s z)
      rw [← hf, ← hf, e]
    · obtain ⟨w, hw, hwz⟩ := (hH.image_face 1 (Finset.univ.image s)).superset
        ((map_mem_closedFace_iff hs).2 (huniv z))
      obtain ⟨y, -, rfl⟩ := exists_map_eq_of_mem hs hw
      exact ⟨y, map_injective hs ((hf y).trans hwz)⟩
  refine ⟨hc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hb), hf, fun y G => ?_⟩
  have h := hH.mem_closedFace_iff 1 (u := G.image s) (w := stdSimplex.map s y)
  rwa [← hf, map_mem_closedFace_iff hs, map_mem_closedFace_iff hs] at h

end Place

end Checks.SimplexIsotopy
