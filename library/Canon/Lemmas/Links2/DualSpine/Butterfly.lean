/-
The triangles of a butterfly, and the butterfly in barycentric coordinates.
-/
import Canon.Published2.DualSpine.Basic
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.StdSimplex

/-!
# The triangles of a butterfly

The butterfly `Published2.DualSpine.butterfly v` is the union of the triangles on the barycentres
of the tetrahedron, of a face and of an edge of that face.  In barycentric coordinates it consists
of the points whose largest coordinate is attained at least twice.
-/

namespace Published2.DualSpine

open Finset

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- A chain of three faces of a tetrahedron none of which is a vertex consists of the tetrahedron,
a face and an edge of that face. -/
theorem exists_triple {c : Finset (Finset (Fin 4))}
    (h : c ∈ (DefectTQFT.barycentricSubdivision (⊤ : PreAbstractSimplicialComplex (Fin 4))).faces)
    (hc : c.card = 3) (h1 : ∀ i, {i} ∉ c) :
    ∃ i j k : Fin 4, (i ≠ j ∧ i ≠ k ∧ j ≠ k) ∧ c = {univ, {i, j, k}, {i, j}} := by
  obtain ⟨-, hne, hch⟩ := h
  have hinj : Set.InjOn card (c : Set (Finset (Fin 4))) := fun s hs t ht hst =>
    (hch.total hs ht).elim (fun h => eq_of_subset_of_card_le h hst.ge)
      fun h => (eq_of_subset_of_card_le h hst.le).symm
  have himg : c.image card = {2, 3, 4} := by
    refine eq_of_subset_of_card_le ?_ (by rw [card_image_of_injOn hinj, hc]; rfl)
    intro n hn
    obtain ⟨s, hs, rfl⟩ := mem_image.1 hn
    have h0 : s.card ≠ 0 := (card_pos.2 (show s.Nonempty from hne s hs)).ne'
    have h1' : s.card ≠ 1 := fun h => by
      obtain ⟨i, rfl⟩ := card_eq_one.1 h
      exact h1 i hs
    have h4 : s.card ≤ 4 := card_le_univ s
    simp only [mem_insert, mem_singleton]
    omega
  have hmem : ∀ n ∈ ({2, 3, 4} : Finset ℕ), ∃ s ∈ c, s.card = n := fun n hn => by
    rw [← himg] at hn
    exact mem_image.1 hn
  obtain ⟨e, he, he2⟩ := hmem 2 (by simp)
  obtain ⟨f, hf, hf3⟩ := hmem 3 (by simp)
  obtain ⟨u, hu, hu4⟩ := hmem 4 (by simp)
  obtain rfl : u = univ := eq_univ_of_card u (by rw [hu4]; rfl)
  have hef : e ⊆ f := (hch.total he hf).elim id fun h => by
    have := card_le_card h
    omega
  obtain ⟨i, j, hij, rfl⟩ := card_eq_two.1 he2
  obtain ⟨k, hk⟩ : (f \ {i, j}).Nonempty := by
    rw [← card_pos, card_sdiff_of_subset hef]
    omega
  rw [mem_sdiff, mem_insert, mem_singleton, not_or] at hk
  have hf' : f = {i, j, k} := by
    refine (eq_of_subset_of_card_le ?_ ?_).symm
    · intro l hl
      simp only [mem_insert, mem_singleton] at hl
      rcases hl with rfl | rfl | rfl
      · exact hef (by simp)
      · exact hef (by simp)
      · exact hk.1
    · rw [hf3, card_eq_three.2 ⟨i, j, k, hij, Ne.symm hk.2.1, Ne.symm hk.2.2, rfl⟩]
  subst hf'
  refine ⟨i, j, k, ⟨hij, Ne.symm hk.2.1, Ne.symm hk.2.2⟩, (eq_of_subset_of_card_le ?_ ?_).symm⟩
  · intro s hs
    simp only [mem_insert, mem_singleton] at hs
    rcases hs with rfl | rfl | rfl <;> assumption
  · rw [hc, card_eq_three.2 ⟨univ, {i, j, k}, {i, j}, ?_, ?_, ?_, rfl⟩]
    · intro h; rw [← h] at hf3; omega
    · intro h; rw [← h] at he2; omega
    · intro h; rw [← h] at he2; omega

/-- A tetrahedron, a face and an edge of that face form such a chain. -/
theorem triple_mem {i j k : Fin 4} (h : i ≠ j ∧ i ≠ k ∧ j ≠ k) :
    ({univ, {i, j, k}, {i, j}} : Finset (Finset (Fin 4))) ∈
      {c ∈ (DefectTQFT.barycentricSubdivision (⊤ : PreAbstractSimplicialComplex (Fin 4))).faces |
        c.card = 3 ∧ ∀ i, {i} ∉ c} := by
  have h2 : ({i, j} : Finset (Fin 4)).card = 2 := card_pair h.1
  have h3 : ({i, j, k} : Finset (Fin 4)).card = 3 :=
    card_eq_three.2 ⟨i, j, k, h.1, h.2.1, h.2.2, rfl⟩
  have h4 : (univ : Finset (Fin 4)).card = 4 := rfl
  have h23 : ({i, j} : Finset (Fin 4)) ⊆ {i, j, k} := by
    intro l; simp only [mem_insert, mem_singleton]; tauto
  refine ⟨⟨insert_nonempty _ _, ?_, ?_⟩, card_eq_three.2 ⟨univ, {i, j, k}, {i, j}, ?_, ?_, ?_, rfl⟩,
    fun l hl => ?_⟩
  · intro s hs
    simp only [mem_insert, mem_singleton] at hs
    change s.Nonempty
    rcases hs with rfl | rfl | rfl <;> simp
  · simp only [coe_insert, coe_singleton]
    refine IsChain.insert (IsChain.insert Set.subsingleton_singleton.isChain ?_) ?_
    · rintro s rfl -
      exact Or.inr h23
    · intro s _ _
      exact Or.inr (subset_univ s)
  · intro h; rw [← h] at h3; omega
  · intro h; rw [← h] at h2; omega
  · intro h; rw [← h] at h2; omega
  · have h5 : ({l} : Finset (Fin 4)).card = 1 := card_singleton l
    simp only [mem_insert, mem_singleton] at hl
    rcases hl with h | h | h <;> rw [h] at h5 <;> omega

/-- The butterfly is the union of the triangles on the barycentres of the tetrahedron, of a face
and of an edge of that face. -/
theorem butterfly_eq_iUnion (v : Fin 4 → E) :
    butterfly v = ⋃ (i : Fin 4) (j : Fin 4) (k : Fin 4) (_ : i ≠ j ∧ i ≠ k ∧ j ≠ k),
      convexHull ℝ {univ.centroid ℝ v, ({i, j, k} : Finset (Fin 4)).centroid ℝ v,
        ({i, j} : Finset (Fin 4)).centroid ℝ v} := by
  ext x
  simp only [butterfly, Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨c, ⟨hc, hc3, hc1⟩, hx⟩
    obtain ⟨i, j, k, h, rfl⟩ := exists_triple hc hc3 hc1
    refine ⟨i, j, k, h, ?_⟩
    simpa only [coe_insert, coe_singleton, Set.image_insert_eq, Set.image_singleton] using hx
  · rintro ⟨i, j, k, h, hx⟩
    refine ⟨_, triple_mem h, ?_⟩
    simpa only [coe_insert, coe_singleton, Set.image_insert_eq, Set.image_singleton] using hx

/-- The barycentre of a face as the mean of its corners. -/
theorem centroid_eq (v : Fin 4 → E) {s : Finset (Fin 4)} (hs : s.Nonempty) :
    s.centroid ℝ v = (s.card : ℝ)⁻¹ • ∑ i ∈ s, v i := by
  rw [centroid_eq_centerMass s hs, Finset.centerMass]
  simp only [centroidWeights_apply, sum_const, nsmul_eq_mul]
  rw [mul_inv_cancel₀ (by exact_mod_cast (card_pos.2 hs).ne'), inv_one, one_smul, smul_sum]

/-- An affine map carries the butterfly of a tetrahedron onto that of the image. -/
theorem image_butterfly (f : E →ᵃ[ℝ] F) (v : Fin 4 → E) :
    f '' butterfly v = butterfly (f ∘ v) := by
  simp only [butterfly, Set.image_iUnion, f.image_convexHull, ← Set.image_comp]
  refine Set.iUnion_congr fun c => Set.iUnion_congr fun hc => congrArg _ (Set.image_congr ?_)
  intro s hs
  rw [Function.comp_apply, centroid_def, centroid_def, map_affineCombination _ _ _
    (sum_centroidWeights_eq_one_of_nonempty ℝ s (hc.1.2.1 s hs))]

/-- The points of a triangle are the convex combinations of its corners. -/
theorem mem_convexHull_triple {a b c x : E} : x ∈ convexHull ℝ {a, b, c} ↔
    ∃ p q r : ℝ, 0 ≤ p ∧ 0 ≤ q ∧ 0 ≤ r ∧ p + q + r = 1 ∧ p • a + q • b + r • c = x := by
  constructor
  · intro hx
    refine convexHull_min (t := {x | ∃ p q r : ℝ, 0 ≤ p ∧ 0 ≤ q ∧ 0 ≤ r ∧ p + q + r = 1 ∧
      p • a + q • b + r • c = x}) ?_ ?_ hx
    · rintro y (rfl | rfl | rfl)
      · exact ⟨1, 0, 0, by simp⟩
      · exact ⟨0, 1, 0, by simp⟩
      · exact ⟨0, 0, 1, by simp⟩
    · rintro _ ⟨p, q, r, hp, hq, hr, h1, rfl⟩ _ ⟨p', q', r', hp', hq', hr', h1', rfl⟩ s t hs ht hst
      exact ⟨s * p + t * p', s * q + t * q', s * r + t * r', by positivity, by positivity,
        by positivity, by linear_combination s * h1 + t * h1' + hst, by module⟩
  · rintro ⟨p, q, r, hp, hq, hr, h1, rfl⟩
    have := (convex_convexHull ℝ ({a, b, c} : Set E)).sum_mem (t := (univ : Finset (Fin 3)))
      (w := ![p, q, r]) (z := ![a, b, c]) (fun i _ => by fin_cases i <;> assumption)
      (by simpa [Fin.sum_univ_three] using h1)
      (fun i _ => subset_convexHull ℝ _ (by fin_cases i <;> simp))
    simpa [Fin.sum_univ_three] using this

/-- The barycentric coordinates of the barycentre of a face. -/
theorem centroid_single_apply {s : Finset (Fin 4)} (hs : s.Nonempty) (l : Fin 4) :
    s.centroid ℝ (fun i => (Pi.single i 1 : Fin 4 → ℝ)) l =
      if l ∈ s then (s.card : ℝ)⁻¹ else 0 := by
  rw [centroid_eq _ hs]
  simp [Finset.sum_apply, Pi.single_apply]

/-- The barycentric coordinates of the points of one triangle of the butterfly. -/
theorem mem_convexHull_centroids_iff {i j k l : Fin 4} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hli : l ≠ i) (hlj : l ≠ j) (hlk : l ≠ k) (x : Fin 4 → ℝ) :
    x ∈ convexHull ℝ {univ.centroid ℝ (fun i => (Pi.single i 1 : Fin 4 → ℝ)),
      ({i, j, k} : Finset (Fin 4)).centroid ℝ (fun i => (Pi.single i 1 : Fin 4 → ℝ)),
      ({i, j} : Finset (Fin 4)).centroid ℝ (fun i => (Pi.single i 1 : Fin 4 → ℝ))} ↔
    x ∈ stdSimplex ℝ (Fin 4) ∧ x i = x j ∧ x k ≤ x i ∧ x l ≤ x k := by
  have h2 : ({i, j} : Finset (Fin 4)).card = 2 := card_pair hij
  have h3 : ({i, j, k} : Finset (Fin 4)).card = 3 :=
    card_eq_three.2 ⟨i, j, k, hij, hik, hjk, rfl⟩
  have hu : (univ : Finset (Fin 4)) = {i, j, k, l} := by
    refine (eq_of_subset_of_card_le (subset_univ _) ?_).symm
    rw [card_insert_of_notMem (by simp [hij, hik, hli.symm]),
      card_insert_of_notMem (by simp [hjk, hlj.symm]), card_pair hlk.symm]
    rfl
  have hsum (y : Fin 4 → ℝ) : ∑ a, y a = y i + (y j + (y k + y l)) := by
    rw [hu, sum_insert (by simp [hij, hik, hli.symm]),
      sum_insert (by simp [hjk, hlj.symm]), sum_pair hlk.symm]
  have hall {p : Fin 4 → Prop} : (∀ a, p a) ↔ p i ∧ p j ∧ p k ∧ p l := by
    constructor
    · intro ha
      exact ⟨ha i, ha j, ha k, ha l⟩
    · rintro ⟨a1, a2, a3, a4⟩ a
      have : a ∈ ({i, j, k, l} : Finset (Fin 4)) := hu ▸ mem_univ a
      simp only [mem_insert, mem_singleton] at this
      rcases this with rfl | rfl | rfl | rfl <;> assumption
  rw [mem_convexHull_triple]
  simp only [funext_iff (β := fun _ => ℝ), Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    centroid_single_apply univ_nonempty, centroid_single_apply (insert_nonempty _ _), h2, h3,
    stdSimplex, Set.mem_ofPred_eq, hsum, hall]
  simp only [card_univ, Fintype.card_fin, mem_univ, if_true, mem_insert, mem_singleton, hij, hik,
    hjk, hli, hlj, hlk, hij.symm, hik.symm, hjk.symm, or_true, or_false, if_false]
  constructor
  · rintro ⟨p, q, r, hp, hq, hr, h1, e1, e2, e3, e4⟩
    norm_num at e1 e2 e3 e4
    refine ⟨⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩, ?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨⟨⟨h1, h2, h3, h4⟩, h5⟩, h6, h7, h8⟩
    refine ⟨4 * x l, 3 * (x k - x l), 2 * (x i - x k), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      norm_num <;> linarith

/-- In barycentric coordinates the butterfly consists of the points of the tetrahedron whose
largest coordinate is attained at two different vertices. -/
theorem mem_butterfly_single_iff (x : Fin 4 → ℝ) :
    x ∈ butterfly (fun i => (Pi.single i 1 : Fin 4 → ℝ)) ↔
      x ∈ stdSimplex ℝ (Fin 4) ∧ ∃ i j, i ≠ j ∧ x i = x j ∧ ∀ k, x k ≤ x i := by
  rw [butterfly_eq_iUnion]
  simp only [Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨i, j, k, ⟨hij, hik, hjk⟩, hx⟩
    obtain ⟨l, hli, hlj, hlk, hall⟩ :
        ∃ l, l ≠ i ∧ l ≠ j ∧ l ≠ k ∧ ∀ a, a = i ∨ a = j ∨ a = k ∨ a = l := by
      clear hx
      decide +revert
    rw [mem_convexHull_centroids_iff hij hik hjk hli hlj hlk] at hx
    refine ⟨hx.1, i, j, hij, hx.2.1, fun a => ?_⟩
    rcases hall a with rfl | rfl | rfl | rfl
    · exact le_rfl
    · exact hx.2.1.ge
    · exact hx.2.2.1
    · exact hx.2.2.2.trans hx.2.2.1
  · rintro ⟨hx, i, j, hij, h, hmax⟩
    obtain ⟨k, l, hik, hjk, hli, hlj, hlk⟩ :
        ∃ k l, i ≠ k ∧ j ≠ k ∧ l ≠ i ∧ l ≠ j ∧ l ≠ k := by
      clear hx h hmax
      decide +revert
    rcases le_total (x l) (x k) with hkl | hkl
    · exact ⟨i, j, k, ⟨hij, hik, hjk⟩,
        (mem_convexHull_centroids_iff hij hik hjk hli hlj hlk x).2 ⟨hx, h, hmax k, hkl⟩⟩
    · exact ⟨i, j, l, ⟨hij, hli.symm, hlj.symm⟩, (mem_convexHull_centroids_iff hij hli.symm hlj.symm
        hik.symm hjk.symm hlk.symm x).2 ⟨hx, h, hmax l, hkl⟩⟩

end Published2.DualSpine
