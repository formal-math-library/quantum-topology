/-
Maps linear in barycentric weights and linear extensions over a simplicial complex.
-/
import Canon.Lemmas.Links2.Proofs.BarycentricWeights.OpenStar
import Canon.Published2.GeometricComplex.Barycentric

/-!
# Linear extensions

For barycentric weights on a space the proofs use, near a vertex `v`, the map that is linear in the
weights and has given values at the vertices.  If the weights are the barycentric coordinates of a
simplicial complex, in the sense of `IsCoordinates`, they are its official barycentric coordinates,
and on the simplices that contain `v` the map is the official linear extension of the values.

## Main definitions and results

* `Published2.Links.BarycentricWeights.IsCoordinates.vertexEquiv`: the vertices.
* `Published2.Links.BarycentricWeights.weight_eq_barycentricCoord`: the coordinates of all points.
* `Published2.Links.BarycentricWeights.linearMapAt_eq_linearExtension`: the maps agree on the
  simplices that contain `v`.
* `Published2.Links.BarycentricWeights.linearMapAt_eq_linearExtension_indicator`: at all points the
  map is the extension of the values at the vertices near `v` and of zero at the other ones.
-/

noncomputable section

open Set Manifold3 Published2.GeometricComplex
open Geometry (SimplicialComplex)

namespace Published2.Links.BarycentricWeights

variable {M : Type*} [TopologicalSpace M] {V : Type*} {E : Type*} [AddCommGroup E] [Module ℝ E]
  {W : Weights M V} {K : SimplicialComplex ℝ E} {e : V → E} {f : K.space → M}

/-- The vertices of the weights are the vertices of the complex. -/
def IsCoordinates.vertexEquiv (h : IsCoordinates W K e f) :
    {v : V | {v} ∈ W.faces} ≃ K.vertices :=
  .ofBijective (fun v => ⟨e v, (h.mem_faces_iff _).2 ⟨{(v : V)}, v.2, by simp⟩⟩)
    ⟨fun v w hvw => Subtype.ext (h.injOn v.2 w.2 (congrArg Subtype.val hvw)), fun x => by
      obtain ⟨s, hs, hx⟩ := (h.mem_faces_iff _).1 x.2
      obtain ⟨v, hv, hvx⟩ : (x : E) ∈ e '' s := hx ▸ by simp
      exact ⟨⟨v, W.mono s hs _ (Finset.singleton_subset_iff.2 hv) (Finset.singleton_nonempty v)⟩,
        Subtype.ext hvx⟩⟩

@[simp] theorem IsCoordinates.coe_vertexEquiv (h : IsCoordinates W K e f)
    (v : {v : V | {v} ∈ W.faces}) : (h.vertexEquiv v : E) = e v := rfl

/-- **Barycentric coordinates.**  The weight of a point at a vertex is the official barycentric
coordinate, for every vertex and every point. -/
theorem weight_eq_barycentricCoord (h : IsCoordinates W K e f) (v : {v : V | {v} ∈ W.faces})
    (x : K.space) : W.weight v (f x) = barycentricCoord K (h.vertexEquiv v) x := by
  classical
  have hex : ∃ t, IsBarycentric K x t := by
    obtain ⟨s, hs, c, hc₀, hc, hc₁, hx⟩ := exists_face_sum_eq x.2
    have ht : (Finsupp.onFinset s c fun u hu => (hc u).2 ((hc₀ u).lt_of_ne' hu)).support = s := by
      ext u
      rw [Finsupp.mem_support_iff, hc]
      exact ⟨fun hu => (hc₀ u).lt_of_ne' hu, fun hu => hu.ne'⟩
    exact ⟨_, ht.symm ▸ hs, hc₀, by rw [ht]; exact hc₁, by rw [ht]; exact hx⟩
  rw [barycentricCoord, dif_pos hex]
  obtain ⟨hs, h₀, h₁, hx⟩ := hex.choose_spec
  set t := hex.choose
  obtain ⟨s, hsW, hst⟩ := (h.mem_faces_iff _).1 hs
  have hsv : ∀ u ∈ s, {u} ∈ W.faces := fun u hu =>
    W.mono s hsW _ (Finset.singleton_subset_iff.2 hu) (Finset.singleton_nonempty u)
  have hinj : InjOn e (s : Set V) := h.injOn.mono hsv
  have hst' : t.support = s.image e := Finset.coe_injective (hst.trans Finset.coe_image.symm)
  rw [hst', Finset.sum_image hinj] at h₁ hx
  obtain ⟨y, hy, hyw⟩ := h.exists_eq hsW (w := fun u => t (e u)) (fun u _ => h₀ _) h₁
  obtain rfl : x = y := Subtype.ext (hx.symm.trans hy.symm)
  rw [hyw, h.coe_vertexEquiv]
  by_cases hv : (v : V) ∈ s
  · rw [indicator_of_mem (Finset.mem_coe.2 hv)]
  · rw [indicator_of_notMem (by simpa using hv)]
    refine (Finsupp.notMem_support_iff.1 fun hvt => hv ?_).symm
    obtain ⟨u, hu, huv⟩ := Finset.mem_image.1 (hst' ▸ hvt)
    exact h.injOn (hsv u hu) v.2 huv ▸ hu

variable {F : Type*} [AddCommGroup F] [Module ℝ F]

/-- The official linear extension as a sum over the vertices with positive weight. -/
theorem linearExtension_eq_sum (h : IsCoordinates W K e f) (P : V → F) (x : K.space) :
    linearExtension K (fun u => P (h.vertexEquiv.symm u)) x =
      ∑ u ∈ W.carrier (f x), W.weight u (f x) • P u := by
  have h1 : linearExtension K (fun u => P (h.vertexEquiv.symm u)) x =
      ∑ᶠ u : {v : V | {v} ∈ W.faces}, W.weight u (f x) • P u := by
    rw [linearExtension, ← finsum_comp_equiv h.vertexEquiv]
    exact finsum_congr fun u => by rw [h.vertexEquiv.symm_apply_apply, weight_eq_barycentricCoord h]
  rw [h1, finsum_set_coe_eq_finsum_mem (f := fun u => W.weight u (f x) • P u)]
  refine finsum_mem_eq_sum_of_inter_support_eq _ (Set.ext fun u => and_congr_left fun hu => ?_)
  have hu' : u ∈ W.carrier (f x) := by
    by_contra hc
    exact hu (by simp [Weights.weight_eq_zero hc])
  exact iff_of_true (W.mono _ (W.carrier_mem _) _ (Finset.singleton_subset_iff.2 hu')
    (Finset.singleton_nonempty u)) hu'

/-- **Linear extension.**  On every simplex that contains the vertex `v`, the map of the proofs with
the values `P` at the vertices is the official linear extension of these values. -/
theorem linearMapAt_eq_linearExtension (h : IsCoordinates W K e f) (P : V → F) {v : V}
    {s : Finset V} (hs : s ∈ W.faces) (hv : v ∈ s) {x : K.space} (hx : f x ∈ W.closedFace s) :
    W.linearMapAt P v (f x) = linearExtension K (fun u => P (h.vertexEquiv.symm u)) x := by
  rw [linearExtension_eq_sum h, Weights.linearMapAt_eq P hs hv hx]
  exact (Finset.sum_subset hx fun u _ hu => by rw [Weights.weight_eq_zero hu, zero_smul]).symm

/-- At every point the map of the proofs is the official linear extension of the values `P` at the
vertices near `v` and of the value zero at the other vertices. -/
theorem linearMapAt_eq_linearExtension_indicator (h : IsCoordinates W K e f) (P : V → F) (v : V)
    (x : K.space) : W.linearMapAt P v (f x) =
      linearExtension K (fun u => (W.nbr v : Set V).indicator P (h.vertexEquiv.symm u)) x := by
  classical
  have h1 : W.linearMapAt P v (f x) =
      ∑ u ∈ W.nbr v, W.weight u (f x) • (W.nbr v : Set V).indicator P u :=
    Finset.sum_congr rfl fun u hu => by rw [indicator_of_mem (Finset.mem_coe.2 hu)]
  rw [h1, linearExtension_eq_sum h, Finset.sum_subset Finset.subset_union_right fun u _ hu => by
      rw [indicator_of_notMem (by simpa using hu), smul_zero]]
  exact (Finset.sum_subset Finset.subset_union_left fun u _ hu => by
    rw [Weights.weight_eq_zero hu, zero_smul]).symm

end Published2.Links.BarycentricWeights
