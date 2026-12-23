/-
Discs in leaf planes which cast shadows on a limit plane.
-/
import Canon.Lemmas.FurtherProofs.GraphManifold.LeafPlaneLift
import Canon.Lemmas.FurtherProofs.GraphManifold.LeafPlaneLocal
import Canon.Lemmas.FurtherProofs.GraphManifold.LeafShadow

/-!
# Shadows on the limit of leaf planes

Simply connected parts of leaf planes that are covered by a bounded number of small balls cast
shadows on the leaf plane through a point of the foliated space to which their base points tend.

## Main results

* `frequently_exists_isShadow`: shadows on the limit plane.
-/

open Set Filter Topology Topology.Pseudogroup Metric
open scoped unitInterval

noncomputable section

namespace FurtherProofs.GraphManifold

universe u

variable {Y : Type u} [MetricSpace Y] {F : CodimensionFoliation 3 1 Y} {S : Set (HeightChart Y)}
  {J : Type*} {l : Filter J} {ε r η θ : ℝ} {q : ℂ → Y}

variable [CompactSpace Y]

/-- **Finer nets.**  A part of a leaf plane that is covered by finitely many small balls is covered
by a bounded number of smaller balls. -/
theorem exists_finer_net (hS : IsCoorientation F S) (hε : IsBoxSize S ε) (hr : 2 * r < ε)
    (hθ : 0 < θ) :
    ∃ s : Set Y, s.Finite ∧ ∀ p, IsLeafPlane F p → ∀ D : Set ℂ, D.Nonempty →
      ∀ {ι : Type} (e : ι → ℂ), (∀ b ∈ D, ∃ i, IsNear p r (e i) b) →
        ∃ e' : ι × s → ℂ, ∀ b ∈ D, ∃ i, IsNear p θ (e' i) b := by
  obtain ⟨ω, hω, h⟩ := exists_isNear_of_dist_lt hS hε hr hθ
  obtain ⟨s, -, hs, hsY⟩ := (isCompact_univ (X := Y)).finite_cover_balls (half_pos hω)
  refine ⟨s, hs, fun p hp D ⟨b₀, hb₀⟩ ι e he => ?_⟩
  have h1 (i : ι × s) : ∃ c, ∀ b, IsNear p r (e i.1) b → dist (p b) i.2 < ω / 2 →
      IsNear p r (e i.1) c ∧ dist (p c) i.2 < ω / 2 := by
    by_cases h2 : ∃ b, IsNear p r (e i.1) b ∧ dist (p b) i.2 < ω / 2
    · exact ⟨h2.choose, fun _ _ _ => h2.choose_spec⟩
    · exact ⟨b₀, fun b hb hb' => (h2 ⟨b, hb, hb'⟩).elim⟩
  choose e' he' using h1
  refine ⟨e', fun b hb => ?_⟩
  obtain ⟨i, hi⟩ := he b hb
  obtain ⟨y, hy, hby⟩ := mem_iUnion₂.1 (hsY (mem_univ (p b)))
  obtain ⟨h3, h4⟩ := he' (i, ⟨y, hy⟩) b hi hby
  exact ⟨(i, ⟨y, hy⟩), h p hp _ _ ((h3.symm.trans hi).mono (two_mul r).ge)
    ((dist_triangle_right _ _ y).trans_lt ((add_lt_add h4 hby).trans_eq (add_halves ω)))⟩

/-- Limits of near points of leaf planes are near in their leaf. -/
theorem eventually_isLeafNear (hS : IsCoorientation F S) (hε : IsBoxSize S ε) (hr : r < ε)
    (hrθ : r < θ) {p : J → ℂ → Y} (hp : ∀ j, IsLeafPlane F (p j)) {u v : J → ℂ} {y z : Y}
    (hu : Tendsto (fun j => p j (u j)) l (𝓝 y)) (hv : Tendsto (fun j => p j (v j)) l (𝓝 z)) :
    ∀ᶠ j in l, IsNear (p j) r (u j) (v j) → IsLeafNear F θ y z := by
  by_contra h
  have h1 := (not_eventually.1 h).mono fun j => Classical.not_imp.1
  obtain ⟨-, -, h2⟩ := h1.exists
  refine h2 ?_
  let A := {j | IsNear (p j) r (u j) (v j)}
  have hA : (comap (Subtype.val : A → J) l).NeBot := comap_neBot_iff_frequently.2 <| by
    rw [Subtype.range_coe]
    exact h1.mono fun j => And.left
  choose δ hδ using fun j : A => j.2
  obtain ⟨j, d, hd, hdδ⟩ := (exists_path_of_tendsto hS hε hr (hu.comp (tendsto_comap (x := l)))
    (hv.comp tendsto_comap) (δ := fun j : A => (δ j).map (hp j).continuous) (fun j =>
      (Leafwise.continuous_of_comp_iff.1 ((hp j).continuous_of.comp (δ j).continuous)).2) hδ
        (half_pos (sub_pos.2 hrθ))).exists
  refine ⟨Leafwise.path d hd, fun s t => ?_⟩
  show dist (d s) (d t) < θ
  have h3 : dist (d s) (p j (δ j s)) < (θ - r) / 2 := hdδ s
  have h4 : dist (d t) (p j (δ j t)) < (θ - r) / 2 := hdδ t
  rw [dist_comm] at h4
  linarith [hδ j s t, dist_triangle4 (d s) (p j (δ j s)) (p j (δ j t)) (d t)]

/-- **Shadows on the limit plane.**  Simply connected parts of leaf planes that are covered by a
bounded number of small balls cast shadows on the leaf plane to which their base points tend. -/
theorem frequently_exists_isShadow [l.NeBot] (hS : IsCoorientation F S) (hε : IsBoxSize S ε)
    (hr : 4 * r < ε) (hq : IsLeafPlane F q) {p : J → ℂ → Y}
    (hp : ∀ j, IsLeafPlane F (p j)) {D : J → Set ℂ} (hDo : ∀ j, IsOpen (D j))
    (hD : ∀ j, SimplyConnectedSpace (D j)) {N : ℕ} {e : J → Fin N → ℂ}
    (he : ∀ j, ∀ b ∈ D j, ∃ i, IsNear (p j) r (e j i) b) {x : J → ℂ} (hxD : ∀ j, x j ∈ D j) {a : ℂ}
    (hx : Tendsto (fun j => p j (x j)) l (𝓝 (q a))) (hη : 0 < η) :
    ∃ᶠ j in l, ∃ φ : ℂ → ℂ, IsShadow (p j) q η (D j) φ ∧ IsNear q η (φ (x j)) a := by
  obtain ⟨j₀⟩ := l.nonempty_of_neBot
  have hr0 : 0 < r := (he j₀ _ (hxD j₀)).choose_spec.pos
  obtain ⟨θ, hθ, hθε, hθη⟩ : ∃ θ > 0, 12 * θ ≤ ε ∧ 4 * θ ≤ η :=
    ⟨min ε η / 12, div_pos (lt_min (by linarith) hη) (by norm_num),
      by linarith [min_le_left ε η], by linarith [min_le_right ε η]⟩
  obtain ⟨s, hs, hnet⟩ := exists_finer_net hS hε (r := r) (by linarith) hθ
  choose e' he' using fun j => hnet (p j) (hp j) (D j) ⟨x j, hxD j⟩ (e j) (he j)
  have := hs.to_subtype
  -- the limits of the nets
  let 𝒰 := Ultrafilter.of l
  have hy (i : Fin N × s) : ∃ y, Tendsto (fun j => p j (e' j i)) 𝒰 (𝓝 y) := by
    obtain ⟨y, -, hy⟩ := isCompact_univ.ultrafilter_le_nhds (𝒰.map fun j => p j (e' j i)) (by simp)
    exact ⟨y, hy⟩
  choose y hy using hy
  have hx' := hx.mono_left (Ultrafilter.of_le l)
  have h1 : ∀ᶠ j in 𝒰, ∀ i k, IsNear (p j) (3 * θ) (e' j i) (e' j k) →
      IsLeafNear F (4 * θ) (y i) (y k) :=
    eventually_all.2 fun i => eventually_all.2 fun k =>
      eventually_isLeafNear hS hε (by linarith) (by linarith) hp (hy i) (hy k)
  have h2 : ∀ᶠ j in 𝒰, ∀ i, IsNear (p j) θ (e' j i) (x j) → IsLeafNear F (4 * θ) (y i) (q a) :=
    eventually_all.2 fun i =>
      eventually_isLeafNear hS hε (by linarith) (by linarith) hp (hy i) hx'
  have h3 : ∀ᶠ j in 𝒰, ∀ i, dist (p j (e' j i)) (y i) < θ :=
    eventually_all.2 fun i => (hy i).eventually (ball_mem_nhds _ hθ)
  refine Frequently.filter_mono (Eventually.frequently ?_) (Ultrafilter.of_le l)
  filter_upwards [h1, h2, h3] with j h1 h2 h3
  -- the step function lifts to the leaf plane
  choose i hi using he' j
  have := hD j
  have := (hDo j).locallyPathConnectedSpace
  obtain ⟨c₀, hc₀, hac⟩ := (h2 _ (hi (x j) (hxD j))).symm.exists_lift hq rfl
  obtain ⟨ψ, h4, h5, h6⟩ := hq.exists_lift_of_isLeafNear (ε := 4 * θ) (B := D j)
    (φ := fun b => y (i b b.2)) (a₀ := ⟨x j, hxD j⟩)
    (fun a b hab h => hq.eq_of_isNear hS hε (hab.mono (by linarith)) h) (fun b => by
      filter_upwards [continuous_subtype_val.continuousAt.eventually
        (eventually_isNear (hp j).continuous hθ b.1)] with b' hb'
      exact h1 _ _ (((hi b b.2).trans (hb'.trans (hi b' b'.2).symm)).mono (by linarith)))
    ((Leafwise.of F).injective hc₀)
  classical
  refine ⟨fun b => if hb : b ∈ D j then ψ ⟨b, hb⟩ else 0, ⟨fun b hb => ?_, fun b hb => ?_⟩, ?_⟩
  · rw [dif_pos hb, h5]
    linarith [dist_triangle_left (p j b) (y (i b hb)) (p j (e' j (i b hb))), h3 (i b hb),
      (hi b hb).dist_lt]
  · have h7 := h6 ⟨b, hb⟩
    rw [nhds_subtype_eq_comap, eventually_comap] at h7
    filter_upwards [h7] with b' hb' hb'D
    rw [dif_pos hb, dif_pos hb'D]
    exact (hb' ⟨b', hb'D⟩ rfl).mono hθη
  · beta_reduce
    rw [dif_pos (hxD j), h4]
    exact (hac.mono hθη).symm

end FurtherProofs.GraphManifold
