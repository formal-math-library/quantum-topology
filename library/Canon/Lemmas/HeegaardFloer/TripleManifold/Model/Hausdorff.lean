/-
A glued four-manifold is a Hausdorff space.
-/
import Canon.Lemmas.HeegaardFloer.TripleManifold.Model.Gluing

/-!
# The map of the glued space to the plane

The space glued from the products of the interval and three open handlebodies is mapped to the large
triangle, the cores of the handlebodies to its corners.  Two points with the same image lie in one
of the products, so that the space is a Hausdorff space.

## Main results

* `FloerAnalysis.TripleManifold.IsGluing.exists_continuous`: the map to the plane.
* `FloerAnalysis.TripleManifold.IsGluing.t2Space`: the glued space is a Hausdorff space.
-/

open Set Topology Function Filter

noncomputable section

namespace FloerAnalysis.TripleManifold

variable {S : Type} [TopologicalSpace S]

/-- The barycentric coordinate is a continuous function on an open handlebody, minus one on its
core. -/
private theorem continuous_extend_tanh {V : Type} [TopologicalSpace V] {k : S × ℝ → V}
    (hk : IsOpenEmbedding k) (hcl : ∀ a, IsClosed (k '' (univ ×ˢ Ici a))) :
    Continuous (extend k (fun q => Real.tanh q.2) fun _ => -1) := by
  have h1 (q : S × ℝ) : extend k (fun q => Real.tanh q.2) (fun _ => -1) (k q) = Real.tanh q.2 :=
    hk.injective.extend_apply ..
  have h2 (v : V) (hv : v ∉ range k) : extend k (fun q => Real.tanh q.2) (fun _ => -1) v = -1 :=
    extend_apply' _ _ _ hv
  refine continuous_iff_continuousAt.2 fun v => ?_
  by_cases hv : v ∈ range k
  · obtain ⟨q, rfl⟩ := hv
    rw [← hk.continuousAt_iff, extend_comp hk.injective]
    exact (contDiff_tanh.continuous.comp continuous_snd).continuousAt
  rw [ContinuousAt, h2 v hv]
  refine tendsto_order.2 ⟨fun a ha => .of_forall fun w => ?_, fun a ha => ?_⟩
  · by_cases hw : w ∈ range k
    · obtain ⟨q, rfl⟩ := hw
      exact ha.trans (h1 q ▸ (tanh_mem_Ioo _).1)
    · rwa [h2 w hw]
  · have hb : min a 0 ∈ Ioo (-1 : ℝ) 1 := ⟨lt_min ha (by norm_num), by simp⟩
    filter_upwards [(hcl (Real.artanh (min a 0))).isOpen_compl.mem_nhds fun ⟨q, _, hq⟩ =>
      hv ⟨q, hq⟩] with w hw
    by_cases hw' : w ∈ range k
    · obtain ⟨q, rfl⟩ := hw'
      have h3 : q.2 < Real.artanh (min a 0) := not_le.1 fun h3 => hw ⟨q, ⟨trivial, h3⟩, rfl⟩
      rw [← Real.artanh_tanh q.2, Real.artanh_lt_artanh_iff (tanh_mem_Ioo _) hb] at h3
      exact h1 q ▸ h3.trans_le (min_le_left _ _)
    · rwa [h2 w hw']

variable {V : Fin 3 → Type} [∀ i, TopologicalSpace (V i)] {k : ∀ i, S × ℝ → V i}
  {X : Type} [TopologicalSpace X] {j : ∀ i, unitInterval × V i → X} {f : ℂ × S → X}

/-- The glued space has a map to the plane that agrees with the polar coordinates on the ends and
maps the cores to the corners. -/
theorem IsGluing.exists_continuous (h : IsGluing k j f) (hk : ∀ i, IsOpenEmbedding (k i))
    (hcl : ∀ i a, IsClosed (k i '' (univ ×ˢ Ici a))) :
    ∃ g : X → ℂ, Continuous g ∧ (∀ i q, g (j i (Prod.map id (k i) q)) = (toPlane i q).1) ∧
      ∀ i y, y.2 ∉ range (k i) → g (j i y) = polar i 0 (-1) := by
  let l (i : Fin 3) : V i → ℝ := extend (k i) (fun q => Real.tanh q.2) fun _ => -1
  have hl (i : Fin 3) (q : S × ℝ) : l i (k i q) = Real.tanh q.2 := (hk i).injective.extend_apply ..
  have h1 (i m : Fin 3) (y z) (hyz : j i y = j m z) :
      polar i y.1 (l i y.2) = polar m z.1 (l m z.2) := by
    by_cases him : i = m
    · subst him
      rw [(h.isOpenEmbedding i).injective hyz]
    · obtain ⟨q, q', rfl, rfl, hq⟩ := h.exists_toPlane_eq i m y z hyz him
      simpa [hl, toPlane] using congrArg Prod.fst hq
  choose i y hy using h.exists_eq
  have h2 (m : Fin 3) (z : unitInterval × V m) := h1 _ m _ z (hy (j m z))
  refine ⟨fun x => polar (i x) (y x).1 (l (i x) (y x).2), ?_, fun m q => ?_, fun m z hz => ?_⟩
  · refine continuous_iff_continuousAt.2 fun x => ?_
    rw [← hy x, ← (h.isOpenEmbedding _).continuousAt_iff]
    refine Continuous.continuousAt ?_
    convert (contDiff_polar (i x)).continuous.comp ((continuous_subtype_val.comp
      continuous_fst).prodMk ((continuous_extend_tanh (hk (i x)) (hcl _)).comp continuous_snd))
      using 1
    exact funext fun z => h2 (i x) z
  · exact (h2 m _).trans (by simp [hl, toPlane])
  · exact (h2 m z).trans (by rw [show l m z.2 = -1 from extend_apply' _ _ _ hz, polar_neg_one])

/-- **The glued space is a Hausdorff space.** -/
theorem IsGluing.t2Space [∀ i, T2Space (V i)] (h : IsGluing k j f) (hk : ∀ i, IsOpenEmbedding (k i))
    (hcl : ∀ i a, IsClosed (k i '' (univ ×ˢ Ici a))) : T2Space X := by
  obtain ⟨g, hg, hg₁, hg₂⟩ := h.exists_continuous hk hcl
  have hr (i : Fin 3) (y : unitInterval × V i) (hy : y.2 ∈ range (k i)) :
      ∃ q, Prod.map id (k i) q = y := by
    obtain ⟨q, hq⟩ := hy
    exact ⟨(y.1, q), Prod.ext rfl hq⟩
  have key (i m : Fin 3) (y : unitInterval × V i) (z : unitInterval × V m)
      (hyz : g (j i y) = g (j m z)) (hy : y.2 ∈ range (k i)) : ∃ y', j i y' = j m z := by
    obtain ⟨q, rfl⟩ := hr i y hy
    have h1 := coord_toPlane_mem_Ioo i q
    rw [hg₁] at hyz
    by_cases hz : z.2 ∈ range (k m)
    · obtain ⟨q', rfl⟩ := hr m z hz
      rw [hg₁] at hyz
      refine ⟨Prod.map id (k i) (ofPlane i (toPlane m q')), ?_⟩
      rw [h.apply_end, h.apply_end, toPlane_ofPlane (toPlane_mem_largeTriangle m q') (hyz ▸ h1)]
    · rw [hyz, hg₂ m z hz, coord_polar_neg_one] at h1
      split_ifs at h1 <;> simp at h1
  refine ⟨fun x x' hx => ?_⟩
  by_cases hgx : g x = g x'
  · have h1 : ∃ i y y', j i y = x ∧ j i y' = x' := by
      obtain ⟨i, y, rfl⟩ := h.exists_eq x
      obtain ⟨m, z, rfl⟩ := h.exists_eq x'
      by_cases hy : y.2 ∈ range (k i)
      · obtain ⟨y', hy'⟩ := key i m y z hgx hy
        exact ⟨i, y, y', rfl, hy'⟩
      by_cases hz : z.2 ∈ range (k m)
      · obtain ⟨z', hz'⟩ := key m i z y hgx.symm hz
        exact ⟨m, z', z, hz', rfl⟩
      · have h2 := congrArg (coord i) hgx
        rw [hg₂ i y hy, hg₂ m z hz, coord_polar_neg_one, coord_polar_neg_one, if_pos rfl] at h2
        split_ifs at h2 with him
        · subst him
          exact ⟨i, y, z, rfl, rfl⟩
        · norm_num at h2
    obtain ⟨i, y, y', rfl, rfl⟩ := h1
    exact separated_by_isOpenEmbedding (h.isOpenEmbedding i) fun h => hx (congrArg _ h)
  · exact separated_by_continuous hg hgx

end FloerAnalysis.TripleManifold
