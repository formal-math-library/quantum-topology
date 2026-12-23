/-
General position of the centre lines of a family of bands against the vertical lines of a column.
-/
import Canon.Lemmas.FurtherNotions.Column.Basic
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Vertical lines missed by the centre lines of a family of bands

Let `Φ : plane × [0, 1] → W` be a column in a three-manifold.  The vertical lines of the column form
a two-parameter family, so a smooth curve of `W` meets a one-parameter family of them only.  For a
family of bands depending on a time, the pairs `(w₁, w₂)` such that at one time a centre line meets
the line over `w₁` and a centre line meets the line over `w₂` form the image of a three-dimensional
set in a four-dimensional space.  So there are two lines, as near as we like to any two given ones,
which are never met at the same time, and which are not met at all at the two ends of the family.

The centre lines of rectangles are parametrised by a closed interval, so the dimension count is
made for maps that are continuously differentiable on a relatively open subset of a convex set.

## Main results

* `FurtherNotions.Column.dimH_image_inter_le_finrank`: the dimension count.
* `FurtherNotions.Column.IsColumn.exists_pair_forall_not`: two vertical lines not met at the same time
  by countably many surfaces.
* `FurtherNotions.Column.IsColumn.exists_pair_cores_forall_not`: two vertical lines not met at the same
  time by the centre lines of a family of bands.
-/

open Set Function
open scoped Manifold ContDiff Topology

namespace FurtherNotions.Column

/-- The image of a relatively open subset `K ∩ U` of a convex set `K` of a finite-dimensional
space under a map which is continuously differentiable on it has Hausdorff dimension at most the
dimension of the space. -/
theorem dimH_image_inter_le_finrank {P G : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] [NormedAddCommGroup G] [NormedSpace ℝ G] {f : P → G} {K U : Set P}
    (hK : Convex ℝ K) (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f (K ∩ U)) :
    dimH (f '' (K ∩ U)) ≤ Module.finrank ℝ P := by
  refine (dimH_image_le_of_locally_lipschitzOn fun x hx => ?_).trans ?_
  · have h1 : ContDiffWithinAt ℝ 1 f K x :=
      (contDiffWithinAt_inter (hU.mem_nhds hx.2)).1 (hf x hx)
    obtain ⟨C, t, ht, hlip⟩ := h1.exists_lipschitzOnWith hK
    exact ⟨C, t, nhdsWithin_mono x inter_subset_left ht, hlip⟩
  · calc dimH (K ∩ U) ≤ dimH (univ : Set P) := dimH_mono (subset_univ _)
      _ = Module.finrank ℝ P := Real.dimH_univ_eq_finrank _

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  {Φ : EuclideanSpace ℝ (Fin 2) × unitInterval → W}

/-- **Two vertical lines not met at the same time.**  Let `Φ` be a column in a three-manifold `W`
and let `g k`, for `k` in a countable set, be maps into `W` of two variables, a time `u` and a
parameter `s`, each smooth on a convex set `K k`.  Then there are points `w₁ ≠ w₂` of the plane, in
any two given nonempty open sets, such that at no time a point `g k (u, s)` lies over `w₁` while a
point `g k' (u, s')` lies over `w₂`, and such that at the times of a given countable set `T` no
point lies over `w₁` or over `w₂`. -/
theorem IsColumn.exists_pair_forall_not (hΦ : IsColumn I Φ)
    {ι : Type*} [Countable ι] {g : ι → ℝ × ℝ → W} {K : ι → Set (ℝ × ℝ)}
    (hK : ∀ k, Convex ℝ (K k))
    (hg : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ (g k) (K k))
    {T : Set ℝ} (hT : T.Countable)
    {U₁ U₂ : Set (EuclideanSpace ℝ (Fin 2))} (hU₁ : IsOpen U₁) (hne₁ : U₁.Nonempty)
    (hU₂ : IsOpen U₂) (hne₂ : U₂.Nonempty) :
    ∃ w₁ ∈ U₁, ∃ w₂ ∈ U₂, w₁ ≠ w₂ ∧
      (∀ u, ¬((∃ k s, (u, s) ∈ K k ∧ g k (u, s) ∈ line Φ w₁) ∧
        ∃ k s, (u, s) ∈ K k ∧ g k (u, s) ∈ line Φ w₂)) ∧
      ∀ u ∈ T, ∀ k s, (u, s) ∈ K k → g k (u, s) ∉ line Φ w₁ ∧ g k (u, s) ∉ line Φ w₂ := by
  have hinj : Injective Φ := hΦ.injective
  -- the point of the plane under a point of the column
  have hσ : ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ (shadow Φ) (range Φ) := fun x hx =>
    (hΦ.contMDiffAt_shadow hx).contMDiffWithinAt
  -- the open sets cutting out the parameters of the points of the column
  have hU : ∀ k, ∃ U : Set (ℝ × ℝ), IsOpen U ∧
      g k ⁻¹' range Φ ∩ K k = U ∩ K k := fun k =>
    continuousOn_iff'.1 (hg k).continuousOn _ hΦ.isOpen_range
  choose U hUo hUeq using hU
  have hmem : ∀ k q, q ∈ K k → g k q ∈ range Φ → q ∈ K k ∩ U k := fun k q hq hr =>
    ⟨hq, ((hUeq k).subset ⟨hr, hq⟩).1⟩
  have hmaps : ∀ k, MapsTo (g k) (K k ∩ U k) (range Φ) := fun k q hq =>
    ((hUeq k).superset ⟨hq.2, hq.1⟩).1
  set h : ι → ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := fun k q => shadow Φ (g k q) with hh
  have hsm : ∀ k, ContDiffOn ℝ 1 (h k) (K k ∩ U k) := fun k =>
    (contMDiffOn_iff_contDiffOn.1
      (hσ.comp ((hg k).mono inter_subset_left) (hmaps k))).of_le (by simp)
  -- the bad pairs: both lines met at one time
  set B₁ : Set (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :=
    ⋃ p : ι × ι, (fun q : ℝ × ℝ × ℝ => (h p.1 (q.1, q.2.1), h p.2 (q.1, q.2.2))) ''
      (((fun q : ℝ × ℝ × ℝ => ((q.1, q.2.1) : ℝ × ℝ)) ⁻¹' K p.1 ∩
          (fun q : ℝ × ℝ × ℝ => ((q.1, q.2.2) : ℝ × ℝ)) ⁻¹' K p.2) ∩
        ((fun q : ℝ × ℝ × ℝ => ((q.1, q.2.1) : ℝ × ℝ)) ⁻¹' U p.1 ∩
          (fun q : ℝ × ℝ × ℝ => ((q.1, q.2.2) : ℝ × ℝ)) ⁻¹' U p.2)) with hB₁
  -- the bad pairs: the first line met at a special time
  set B₂ : Set (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :=
    ⋃ p : T × ι, (fun q : ℝ × EuclideanSpace ℝ (Fin 2) => (h p.2 ((p.1 : ℝ), q.1), q.2)) ''
      ({q : ℝ × EuclideanSpace ℝ (Fin 2) | ((p.1 : ℝ), q.1) ∈ K p.2} ∩
        {q : ℝ × EuclideanSpace ℝ (Fin 2) | ((p.1 : ℝ), q.1) ∈ U p.2}) with hB₂
  -- the bad pairs: the second line met at a special time
  set B₃ : Set (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :=
    ⋃ p : T × ι, (fun q : ℝ × EuclideanSpace ℝ (Fin 2) => (q.2, h p.2 ((p.1 : ℝ), q.1))) ''
      ({q : ℝ × EuclideanSpace ℝ (Fin 2) | ((p.1 : ℝ), q.1) ∈ K p.2} ∩
        {q : ℝ × EuclideanSpace ℝ (Fin 2) | ((p.1 : ℝ), q.1) ∈ U p.2}) with hB₃
  -- the diagonal
  set B₄ : Set (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :=
    (fun w : EuclideanSpace ℝ (Fin 2) => (w, w)) '' (univ ∩ univ) with hB₄
  have : Countable T := hT.to_subtype
  have hslice : ∀ (u : ℝ) (k : ι),
      Convex ℝ {q : ℝ × EuclideanSpace ℝ (Fin 2) | (u, q.1) ∈ K k} := by
    intro u k q hq q' hq' a b ha hb hab
    have h1 := hK k hq hq' ha hb hab
    have h2 : a • ((u, q.1) : ℝ × ℝ) + b • ((u, q'.1) : ℝ × ℝ) = (u, (a • q + b • q').1) := by
      ext
      · simp [← add_mul, hab]
      · simp
    rw [h2] at h1
    exact h1
  have hsliceo : ∀ (u : ℝ) (k : ι),
      IsOpen {q : ℝ × EuclideanSpace ℝ (Fin 2) | (u, q.1) ∈ U k} := fun u k =>
    (hUo k).preimage (by fun_prop)
  have hd₁ : dimH B₁ ≤ 3 := by
    rw [hB₁, dimH_iUnion]
    refine iSup_le fun p => ?_
    have hc₁ : ContDiff ℝ 1 fun q : ℝ × ℝ × ℝ => ((q.1, q.2.1) : ℝ × ℝ) := by fun_prop
    have hc₂ : ContDiff ℝ 1 fun q : ℝ × ℝ × ℝ => ((q.1, q.2.2) : ℝ × ℝ) := by fun_prop
    have h1 := dimH_image_inter_le_finrank
      (f := fun q : ℝ × ℝ × ℝ => (h p.1 (q.1, q.2.1), h p.2 (q.1, q.2.2)))
      (K := (fun q : ℝ × ℝ × ℝ => ((q.1, q.2.1) : ℝ × ℝ)) ⁻¹' K p.1 ∩
          (fun q : ℝ × ℝ × ℝ => ((q.1, q.2.2) : ℝ × ℝ)) ⁻¹' K p.2)
      (U := (fun q : ℝ × ℝ × ℝ => ((q.1, q.2.1) : ℝ × ℝ)) ⁻¹' U p.1 ∩
          (fun q : ℝ × ℝ × ℝ => ((q.1, q.2.2) : ℝ × ℝ)) ⁻¹' U p.2)
      (((hK p.1).is_linear_preimage ⟨fun _ _ => rfl, fun _ _ => rfl⟩).inter
        ((hK p.2).is_linear_preimage ⟨fun _ _ => rfl, fun _ _ => rfl⟩))
      (((hUo p.1).preimage hc₁.continuous).inter ((hUo p.2).preimage hc₂.continuous))
      (((hsm p.1).comp hc₁.contDiffOn fun q hq => ⟨hq.1.1, hq.2.1⟩).prodMk
        ((hsm p.2).comp hc₂.contDiffOn fun q hq => ⟨hq.1.2, hq.2.2⟩))
    refine h1.trans (le_of_eq ?_)
    simp [Module.finrank_prod]
  have hd₂ : dimH B₂ ≤ 3 := by
    rw [hB₂, dimH_iUnion]
    refine iSup_le fun p => ?_
    have hc : ContDiff ℝ 1 fun q : ℝ × EuclideanSpace ℝ (Fin 2) => (((p.1 : ℝ), q.1) : ℝ × ℝ) := by
      fun_prop
    have h1 := dimH_image_inter_le_finrank
      (f := fun q : ℝ × EuclideanSpace ℝ (Fin 2) => (h p.2 ((p.1 : ℝ), q.1), q.2))
      (hslice p.1 p.2) (hsliceo p.1 p.2)
      (((hsm p.2).comp hc.contDiffOn fun q hq => ⟨hq.1, hq.2⟩).prodMk contDiff_snd.contDiffOn)
    refine h1.trans (le_of_eq ?_)
    simp [Module.finrank_prod]
  have hd₃ : dimH B₃ ≤ 3 := by
    rw [hB₃, dimH_iUnion]
    refine iSup_le fun p => ?_
    have hc : ContDiff ℝ 1 fun q : ℝ × EuclideanSpace ℝ (Fin 2) => (((p.1 : ℝ), q.1) : ℝ × ℝ) := by
      fun_prop
    have h1 := dimH_image_inter_le_finrank
      (f := fun q : ℝ × EuclideanSpace ℝ (Fin 2) => (q.2, h p.2 ((p.1 : ℝ), q.1)))
      (hslice p.1 p.2) (hsliceo p.1 p.2)
      (contDiff_snd.contDiffOn.prodMk ((hsm p.2).comp hc.contDiffOn fun q hq => ⟨hq.1, hq.2⟩))
    refine h1.trans (le_of_eq ?_)
    simp [Module.finrank_prod]
  have hd₄ : dimH B₄ ≤ 3 := by
    have h1 := dimH_image_inter_le_finrank
      (f := fun w : EuclideanSpace ℝ (Fin 2) => (w, w)) convex_univ isOpen_univ
      (contDiff_id.prodMk contDiff_id).contDiffOn
    refine h1.trans ?_
    simp only [finrank_euclideanSpace_fin]
    norm_num
  have hdense : Dense (B₁ ∪ B₂ ∪ B₃ ∪ B₄)ᶜ := by
    refine dense_compl_of_dimH_lt_finrank ?_
    rw [dimH_union, dimH_union, dimH_union]
    refine lt_of_le_of_lt (max_le (max_le (max_le hd₁ hd₂) hd₃) hd₄) ?_
    simp [Module.finrank_prod]
    norm_num
  obtain ⟨w, hw, hwU⟩ := hdense.exists_mem_open (hU₁.prod hU₂) (hne₁.prod hne₂)
  simp only [mem_compl_iff, mem_union, not_or] at hw
  obtain ⟨⟨⟨hw₁, hw₂⟩, hw₃⟩, hw₄⟩ := hw
  refine ⟨w.1, hwU.1, w.2, hwU.2, fun heq => hw₄ ⟨w.1, ⟨mem_univ _, mem_univ _⟩, ?_⟩,
    fun u hu => ?_, fun u hu k s hs => ⟨fun h1 => ?_, fun h2 => ?_⟩⟩
  · exact Prod.ext rfl heq
  · obtain ⟨⟨k, s, hs, h1⟩, k', s', hs', h2⟩ := hu
    have hq := hmem k (u, s) hs (line_subset_range _ _ h1)
    have hq' := hmem k' (u, s') hs' (line_subset_range _ _ h2)
    refine hw₁ (mem_iUnion.2 ⟨(k, k'), (u, s, s'), ⟨⟨hq.1, hq'.1⟩, hq.2, hq'.2⟩, ?_⟩)
    simp only [hh, shadow_of_mem_line hinj h1, shadow_of_mem_line hinj h2]
  · have hq := hmem k (u, s) hs (line_subset_range _ _ h1)
    refine hw₂ (mem_iUnion.2 ⟨(⟨u, hu⟩, k), (s, w.2), ⟨hq.1, hq.2⟩, ?_⟩)
    simp only [hh, shadow_of_mem_line hinj h1]
  · have hq := hmem k (u, s) hs (line_subset_range _ _ h2)
    refine hw₃ (mem_iUnion.2 ⟨(⟨u, hu⟩, k), (s, w.1), ⟨hq.1, hq.2⟩, ?_⟩)
    simp only [hh, shadow_of_mem_line hinj h2]

/-- **Two vertical lines not met at the same time by the centre lines of a family of bands.**
Let `Φ` be a column in a three-manifold `W`, and let `b u i` and `a u j` be closed bands and
rectangles in `W` depending smoothly on a time `u`, as in `Skein.Directed.RelBandIsotopic`.  Then
there are points `w₁ ≠ w₂` of the plane, in any two given nonempty open sets, such that at no time a
centre line `b u i (s, 0)` or `a u j (s, 0)`, `0 ≤ s ≤ 1`, meets the vertical line over `w₁` while
another or the same one meets the vertical line over `w₂`, and such that at the times `0` and `1` no
centre line meets either of them.  In particular the centre lines never meet the two cocores
`{w₁} × [3/4, 1]` and `{w₂} × [3/4, 1]` of the dent at the same time. -/
theorem IsColumn.exists_pair_cores_forall_not (hΦ : IsColumn I Φ) {n m : ℕ}
    {b : ℝ → Fin n → ℝ × ℝ → W} {a : ℝ → Fin m → ℝ × ℝ → W}
    (hb : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun q : ℝ × ℝ × ℝ => b q.1 i q.2)
    (ha : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞
      (fun q : ℝ × ℝ × ℝ => a q.1 j q.2) (univ ×ˢ (Icc 0 1 ×ˢ Icc (-1) 1)))
    {U₁ U₂ : Set (EuclideanSpace ℝ (Fin 2))} (hU₁ : IsOpen U₁) (hne₁ : U₁.Nonempty)
    (hU₂ : IsOpen U₂) (hne₂ : U₂.Nonempty) :
    ∃ w₁ ∈ U₁, ∃ w₂ ∈ U₂, w₁ ≠ w₂ ∧
      (∀ u, ¬(((∃ i s, b u i (s, 0) ∈ line Φ w₁) ∨
            ∃ j, ∃ s ∈ Icc (0 : ℝ) 1, a u j (s, 0) ∈ line Φ w₁) ∧
          ((∃ i s, b u i (s, 0) ∈ line Φ w₂) ∨
            ∃ j, ∃ s ∈ Icc (0 : ℝ) 1, a u j (s, 0) ∈ line Φ w₂))) ∧
      ∀ u ∈ ({0, 1} : Set ℝ),
        (∀ i s, b u i (s, 0) ∉ line Φ w₁ ∧ b u i (s, 0) ∉ line Φ w₂) ∧
          ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, a u j (s, 0) ∉ line Φ w₁ ∧ a u j (s, 0) ∉ line Φ w₂ := by
  have hc : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
      fun q : ℝ × ℝ => ((q.1, q.2, 0) : ℝ × ℝ × ℝ) :=
    contMDiff_iff_contDiff.2 (by fun_prop)
  obtain ⟨w₁, hw₁, w₂, hw₂, hne, hpair, hT⟩ := hΦ.exists_pair_forall_not
    (ι := Fin n ⊕ Fin m)
    (g := Sum.elim (fun i q => b q.1 i (q.2, 0)) fun j q => a q.1 j (q.2, 0))
    (K := Sum.elim (fun _ => univ) fun _ => univ ×ˢ Icc (0 : ℝ) 1)
    (by
      rintro (i | j)
      · exact convex_univ
      · exact convex_univ.prod (convex_Icc 0 1))
    (by
      rintro (i | j)
      · exact ((hb i).comp hc).contMDiffOn
      · exact (ha j).comp hc.contMDiffOn fun q hq =>
          ⟨mem_univ _, hq.2, by norm_num, by norm_num⟩)
    (T := {0, 1}) (by simp) hU₁ hne₁ hU₂ hne₂
  refine ⟨w₁, hw₁, w₂, hw₂, hne, fun u hu => hpair u ⟨?_, ?_⟩, fun u hu =>
    ⟨fun i s => hT u hu (Sum.inl i) s (mem_univ _), fun j s hs =>
      hT u hu (Sum.inr j) s ⟨mem_univ _, hs⟩⟩⟩
  · rcases hu.1 with ⟨i, s, h⟩ | ⟨j, s, hs, h⟩
    · exact ⟨Sum.inl i, s, mem_univ _, h⟩
    · exact ⟨Sum.inr j, s, ⟨mem_univ _, hs⟩, h⟩
  · rcases hu.2 with ⟨i, s, h⟩ | ⟨j, s, hs, h⟩
    · exact ⟨Sum.inl i, s, mem_univ _, h⟩
    · exact ⟨Sum.inr j, s, ⟨mem_univ _, hs⟩, h⟩


end FurtherNotions.Column
