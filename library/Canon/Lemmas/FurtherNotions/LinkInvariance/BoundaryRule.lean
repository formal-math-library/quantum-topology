/-
The rule of links for the boundary of a combinatorial manifold with boundary.
-/
import Canon.Lemmas.FurtherNotions.LinkInvariance.FreeSimplex

/-!
# The rule of links

Let `K` be a combinatorial `n`-manifold with boundary and `s` a simplex of `K` with `k` vertices.

* `FurtherNotions.LinkInvariance.isCombinatorialManifoldWithBoundary_of_sphere_or_ball`: spheres and
  balls are combinatorial manifolds with boundary.
* `FurtherNotions.LinkInvariance.card_le_and_link_face`: `k ≤ n + 1`, and for `k ≤ n` the link of `s`
  is a combinatorial sphere or ball of dimension `n - k`.
* `FurtherNotions.LinkInvariance.exists_free_iff_isCombinatorialBall_link`: the simplex `s` lies in an
  `(n - 1)`-simplex that is contained in exactly one `n`-simplex if and only if `k ≤ n` and the
  link of `s` is a combinatorial ball of dimension `n - k`.
* `FurtherNotions.LinkInvariance.not_isCombinatorialSphere_of_isCombinatorialBall`: no complex is both
  a ball and a sphere of the same dimension.
-/

open Finset

namespace FurtherNotions.LinkInvariance

open Geometry Geometry.SimplicialComplex

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- No complex is both a combinatorial ball and a combinatorial sphere of the same dimension: a
ball has a free simplex of codimension one, a sphere has none. -/
theorem not_isCombinatorialSphere_of_isCombinatorialBall {K : SimplicialComplex ℝ E} {m : ℕ}
    (hK : K.IsCombinatorialBall m) : ¬ K.IsCombinatorialSphere m := by
  classical
  obtain ⟨u, hu, hfree⟩ := exists_free_of_isCombinatorialBall hK
  exact fun h => not_free_of_isCombinatorialSphere h hu hfree

variable [DecidableEq E]

/-- The link of a part `t` of the link of `s` is the link of the union. -/
theorem link_link (K : SimplicialComplex ℝ E) {s t : Finset E} (ht : t ∈ (K.link s).faces) :
    (K.link s).link t = K.link (s ∪ t) := by
  refine SimplicialComplex.ext (Set.ext fun u => ⟨?_, ?_⟩)
  · rintro ⟨⟨hu, hsu, -⟩, htu, -, -, hstu⟩
    exact ⟨hu, disjoint_union_left.2 ⟨hsu, htu⟩, union_assoc s t u ▸ hstu⟩
  · rintro ⟨hu, hd, hstu⟩
    obtain ⟨hsu, htu⟩ := disjoint_union_left.1 hd
    rw [union_assoc] at hstu
    have hne := K.nonempty_of_mem_faces hu
    refine ⟨⟨hu, hsu, K.down_closed hstu (union_subset_union_right subset_union_right)
      (hne.mono subset_union_right)⟩, htu, K.down_closed hstu subset_union_right
      (hne.mono subset_union_right), disjoint_union_right.2 ⟨ht.2.1, hsu⟩, hstu⟩

/-- **Spheres and balls are manifolds with boundary.** -/
theorem isCombinatorialManifoldWithBoundary_of_sphere_or_ball {K : SimplicialComplex ℝ E} {m : ℕ}
    (hK : K.IsCombinatorialSphere m ∨ K.IsCombinatorialBall m) :
    K.IsCombinatorialManifoldWithBoundary m := by
  refine ⟨hK.elim (fun ⟨e⟩ => e.isPLMap_toFun.1) fun ⟨e⟩ => e.isPLMap_toFun.1, fun v hv => ?_⟩
  cases m with
  | zero =>
    have hfin : K.space.Finite := hK.elim (fun h => (finite_and_nontrivial_space h).1) fun h =>
      (exists_space_eq_singleton h).elim fun a ha => ha ▸ Set.finite_singleton a
    refine Set.eq_empty_iff_forall_notMem.2 fun t ht => ?_
    have hvt := ht.2.2
    rw [faces_eq_image_singleton_of_finite_space hfin] at hvt
    obtain ⟨x, -, hx : {x} = {v} ∪ t⟩ := hvt
    obtain ⟨y, hy⟩ := K.nonempty_of_mem_faces ht.1
    have hv' : v ∈ ({x} : Finset E) := hx ▸ mem_union_left _ (mem_singleton_self v)
    have hy' : y ∈ ({x} : Finset E) := hx ▸ mem_union_right _ hy
    exact disjoint_left.1 ht.2.1 (mem_singleton_self v)
      ((mem_singleton.1 hv').trans (mem_singleton.1 hy').symm ▸ hy)
  | succ m =>
    exact hK.elim (fun h => Or.inl (isCombinatorialSphere_link h hv)) fun h =>
      isCombinatorialSphere_or_isCombinatorialBall_link h hv

/-- The simplices of a combinatorial `n`-manifold with boundary have at most `n + 1` vertices, and
the link of a simplex with at most `n` vertices is a sphere or a ball of the complementary
dimension. -/
theorem card_le_and_link_face {n : ℕ} {K : SimplicialComplex ℝ E}
    (hK : K.IsCombinatorialManifoldWithBoundary n) {s : Finset E} (hs : s ∈ K.faces) :
    s.card ≤ n + 1 ∧ (s.card ≤ n → (K.link s).IsCombinatorialSphere (n - s.card) ∨
      (K.link s).IsCombinatorialBall (n - s.card)) := by
  obtain ⟨v, hv⟩ := K.nonempty_of_mem_faces hs
  have hvs := singleton_subset_iff.2 hv
  have hvK : {v} ∈ K.faces := K.down_closed hs hvs (singleton_nonempty v)
  have hlink := hK.2 v hvK
  by_cases hsv : s = {v}
  · subst hsv
    rw [card_singleton]
    refine ⟨by omega, fun hn => ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    exact hlink
  · have hmem : s \ {v} ∈ (K.link {v}).faces := by
      refine ⟨K.down_closed hs sdiff_subset ?_, disjoint_sdiff, ?_⟩
      · exact nonempty_iff_ne_empty.2 fun h =>
          hsv (subset_antisymm (sdiff_eq_empty_iff_subset.1 h) hvs)
      · rwa [union_sdiff_of_subset hvs]
    have hcard : (s \ {v}).card + 1 = s.card := by
      rw [← card_singleton v]
      exact card_sdiff_add_card_eq_card hvs
    cases n with
    | zero =>
      have hempty : (K.link {v}).faces = ∅ := hlink
      exact absurd (hempty ▸ hmem) (Set.notMem_empty _)
    | succ n =>
      obtain ⟨h1, h2⟩ := card_le_and_link_face
        (isCombinatorialManifoldWithBoundary_of_sphere_or_ball hlink) hmem
      rw [link_link K hmem, union_sdiff_of_subset hvs] at h2
      refine ⟨by omega, fun hn => ?_⟩
      rw [show n + 1 - s.card = n - (s \ {v}).card by omega]
      exact h2 (by omega)

/-- **The rule of links.** In a combinatorial `n`-manifold with boundary a simplex `s` lies in an
`(n - 1)`-simplex that is contained in exactly one `n`-simplex if and only if `s` has at most `n`
vertices and its link is a combinatorial ball of dimension `n - s.card`. -/
theorem exists_free_iff_isCombinatorialBall_link {n : ℕ} {K : SimplicialComplex ℝ E}
    (hK : K.IsCombinatorialManifoldWithBoundary n) {s : Finset E} (hs : s ∈ K.faces) :
    (∃ u ∈ K.faces, s ⊆ u ∧ u.card = n ∧ ∃! w, w ∈ K.faces ∧ u ⊆ w ∧ w.card = n + 1) ↔
      s.card ≤ n ∧ (K.link s).IsCombinatorialBall (n - s.card) := by
  have hcard : s.card ≤ n → s.card + (n - s.card + 1) = n + 1 := fun h => by omega
  constructor
  · rintro ⟨u, -, hsu, hun, hfree⟩
    have hsn : s.card ≤ n := hun ▸ card_le_card hsu
    refine ⟨hsn, ((card_le_and_link_face hK hs).2 hsn).resolve_left fun h => ?_⟩
    refine not_free_of_isCombinatorialSphere h (u := u \ s) ?_
      ((existsUnique_face_iff_link hsu (n - s.card)).1 (by rwa [hcard hsn]))
    rw [card_sdiff_of_subset hsu, hun]
  · rintro ⟨hsn, hball⟩
    obtain ⟨u, hu, hfree⟩ := exists_free_of_isCombinatorialBall hball
    obtain ⟨w, ⟨hw, huw, -⟩, -⟩ := id hfree
    have hd : Disjoint s u := hw.2.1.mono_right huw
    rw [← union_sdiff_cancel_left hd, ← existsUnique_face_iff_link subset_union_left,
      hcard hsn] at hfree
    refine ⟨s ∪ u, K.down_closed hw.2.2 (union_subset_union_right huw)
      ((K.nonempty_of_mem_faces hs).mono subset_union_left), subset_union_left, ?_, hfree⟩
    rw [card_union_of_disjoint hd, hu]
    omega

end FurtherNotions.LinkInvariance
