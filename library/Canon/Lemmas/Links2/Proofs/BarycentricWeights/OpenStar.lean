/-
The open stars of barycentric weights and of a simplicial complex.
-/
import Canon.Lemmas.Links2.Proofs.BarycentricWeights.Basic
import Canon.Published2.OpenStar

/-!
# Open stars

For barycentric weights on a space, `Manifold3.Weights.openStar s` consists of the points with
positive weights at the vertices of `s`. If the weights are the barycentric coordinates of a
simplicial complex, this is the official open star of the simplex.

## Main statement

* `Published2.Links.BarycentricWeights.mem_openStar_iff`
-/

noncomputable section

open Set Manifold3
open Geometry (SimplicialComplex)

namespace Published2.Links.BarycentricWeights

variable {M : Type*} [TopologicalSpace M] {V : Type*} {E : Type*} [AddCommGroup E] [Module ℝ E]
  {W : Weights M V} {K : SimplicialComplex ℝ E} {e : V → E} {f : K.space → M}

/-- A positive combination of the vertices of a simplex lies in the interior of this simplex and of
no other one. -/
theorem sum_mem_simplexInterior_iff {s t : Finset E} (hs : s ∈ K.faces) (ht : t ∈ K.faces)
    {c : E → ℝ} (hc : ∀ v ∈ s, 0 < c v) (hc₁ : ∑ v ∈ s, c v = 1) :
    ∑ v ∈ s, c v • v ∈ OpenStar.simplexInterior t ↔ t = s := by
  have hsub : ∀ u ∈ K.faces, ∑ v ∈ s, c v • v ∈ convexHull ℝ (u : Set E) → s ⊆ u := by
    intro u hu hx
    obtain ⟨d, hd, hd₁, h⟩ := Finset.mem_convexHull'.1 hx
    exact (subset_of_sum_eq hs hu hc hc₁ hd hd₁ h.symm).1
  constructor
  · rintro ⟨hx, hx'⟩
    by_contra hne
    refine hx' (mem_iUnion₂.2 ⟨s, (hsub t ht hx).ssubset_of_ne (Ne.symm hne), ?_⟩)
    exact Finset.mem_convexHull'.2 ⟨c, fun v hv => (hc v hv).le, hc₁, rfl⟩
  · rintro rfl
    refine ⟨Finset.mem_convexHull'.2 ⟨c, fun v hv => (hc v hv).le, hc₁, rfl⟩, fun hx => ?_⟩
    obtain ⟨u, hu, hx⟩ := mem_iUnion₂.1 hx
    have hne : u.Nonempty := Finset.coe_nonempty.1 (convexHull_nonempty_iff.1 ⟨_, hx⟩)
    exact hu.2 (hsub u (K.down_closed hs hu.1 hne) hx)

/-- Different vertices of the weights are different vertices of the complex. -/
theorem IsCoordinates.injOn (h : IsCoordinates W K e f) : InjOn e {v | {v} ∈ W.faces} := by
  have key : ∀ v, {v} ∈ W.faces → ∃ x : K.space, (x : E) = e v ∧ 0 < W.weight v (f x) ∧
      ∀ u, 0 < W.weight u (f x) → u = v := by
    intro v hv
    obtain ⟨x, hx, hw⟩ := h.exists_eq hv (w := fun _ => 1) (by simp) (by simp)
    refine ⟨x, by simpa using hx, by simp [hw], fun u hu => ?_⟩
    by_contra huv
    simp [hw, huv] at hu
  intro v hv w hw hvw
  obtain ⟨x, hx, hxv, -⟩ := key v hv
  obtain ⟨y, hy, -, hyw⟩ := key w hw
  obtain rfl : x = y := Subtype.ext (hx.trans (hvw.trans hy.symm))
  exact hyw v hxv

/-- **The open stars agree**: if the weights are the barycentric coordinates of a complex, the
points with positive weights at the vertices `s` are those of the official open star of the simplex
with these vertices. -/
theorem mem_openStar_iff [DecidableEq E] (h : IsCoordinates W K e f) {s : Finset V}
    (hs : s ∈ W.faces) (x : K.space) :
    f x ∈ W.openStar s ↔ (x : E) ∈ OpenStar.openStar K (s.image e) := by
  have hv : ∀ t ∈ W.faces, ∀ v ∈ t, {v} ∈ W.faces := fun t ht v hv =>
    W.mono t ht _ (Finset.singleton_subset_iff.2 hv) (Finset.singleton_nonempty v)
  set c := W.carrier (f x) with hc
  have hcW : c ∈ W.faces := W.carrier_mem _
  have hinj : InjOn e (c : Set V) := h.injOn.mono fun v hvc => hv c hcW v hvc
  have hcK : c.image e ∈ K.faces := (h.mem_faces_iff _).2 ⟨c, hcW, Finset.coe_image⟩
  obtain ⟨d, hd⟩ : ∃ d : E → ℝ, ∀ v ∈ c, d (e v) = W.weight v (f x) := by
    classical
    refine ⟨fun u => if hu : ∃ v ∈ c, e v = u then W.weight hu.choose (f x) else 0,
      fun v hvc => ?_⟩
    have hu : ∃ w ∈ c, e w = e v := ⟨v, hvc, rfl⟩
    exact (dif_pos hu).trans (by rw [hinj hu.choose_spec.1 hvc hu.choose_spec.2])
  have hsum : ∑ u ∈ c.image e, d u • u = (x : E) := by
    rw [Finset.sum_image hinj, ← h.sum_eq x]
    exact Finset.sum_congr rfl fun v hvc => by rw [hd v hvc]
  have hint : ∀ t ∈ K.faces, (x : E) ∈ OpenStar.simplexInterior t ↔ t = c.image e := by
    intro t ht
    rw [← hsum]
    refine sum_mem_simplexInterior_iff hcK ht (fun u hu => ?_) ?_
    · obtain ⟨v, hvc, rfl⟩ := Finset.mem_image.1 hu
      rw [hd v hvc]
      exact W.mem_carrier.1 hvc
    · rw [Finset.sum_image hinj, ← W.sum_carrier (f x)]
      exact Finset.sum_congr rfl hd
  constructor
  · intro hsc
    exact mem_iUnion₂.2 ⟨_, ⟨hcK, Finset.image_subset_image hsc⟩, (hint _ hcK).2 rfl⟩
  · intro hx
    obtain ⟨t, ⟨ht, hst⟩, hxt⟩ := mem_iUnion₂.1 hx
    rw [(hint t ht).1 hxt] at hst
    intro v hvs
    obtain ⟨w, hw, hwv⟩ := Finset.mem_image.1 (hst (Finset.mem_image_of_mem e hvs))
    exact h.injOn (hv c hcW w hw) (hv s hs v hvs) hwv ▸ hw

end Published2.Links.BarycentricWeights
