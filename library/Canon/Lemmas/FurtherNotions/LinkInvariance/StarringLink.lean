/-
The link of the new vertex of a stellar subdivision at a point.
-/
import Canon.Lemmas.SimplicialComplex.Barycentric
import Canon.Lemmas.SimplicialComplex.StellarPoint

/-!
# The link of the new vertex of a stellar subdivision

Let `l` be barycentric weights on a complex `K` and `x` the point with these weights. The stellar
subdivision `K.starring hl` at `x` has the polyhedron of `K` and `x` as a vertex.

* `FurtherNotions.LinkInvariance.mem_faces_link_starring_iff`: the link of `x` in it consists of the
  nonempty sets `u` that do not contain the carrier of `x` and whose union with the carrier is a
  face of `K`.
* `FurtherNotions.LinkInvariance.exists_subdivision_link_eq_onFinsupp`: the case of a standard
  realisation, where the carrier of a point is given by the support of its coordinates.
-/

open Finset Finsupp

namespace FurtherNotions.LinkInvariance

open Geometry Geometry.SimplicialComplex

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E]

/-- A face contains the point with weights `l` as a vertex only if it contains the carrier of `l`;
so a set that does not contain the carrier, and whose union with it is a face, does not contain
the point. -/
theorem notMem_of_union_mem {K : SimplicialComplex ℝ E} {l : E →₀ ℝ} (hl : l ∈ weights K.faces)
    {u : Finset E} (hu : ¬ l.support ⊆ u) (hul : u ∪ l.support ∈ K.faces) :
    linearCombination ℝ id l ∉ u := fun h =>
  hu (K.support_subset_of_value_mem hl (K.down_closed hul subset_union_left ⟨_, h⟩) h)

/-- The point at which a complex is subdivided is a vertex of the subdivision. -/
theorem singleton_mem_faces_starring {K : SimplicialComplex ℝ E} {l : E →₀ ℝ}
    (hl : l ∈ weights K.faces) : {linearCombination ℝ id l} ∈ (K.starring hl).faces :=
  Or.inr ⟨∅, ⟨fun h => (support_nonempty_of_weight_sum hl.2.2).ne_empty (subset_empty.1 h), by
    rw [empty_union]
    exact hl.1⟩, insert_empty_eq _⟩

/-- **The link of the new vertex** of a stellar subdivision: the nonempty sets that do not contain
the carrier of the point and whose union with the carrier is a face of the complex. -/
theorem mem_faces_link_starring_iff {K : SimplicialComplex ℝ E} {l : E →₀ ℝ}
    (hl : l ∈ weights K.faces) {u : Finset E} :
    u ∈ ((K.starring hl).link {linearCombination ℝ id l}).faces ↔
      u.Nonempty ∧ ¬ l.support ⊆ u ∧ u ∪ l.support ∈ K.faces := by
  constructor
  · rintro ⟨hu, hd, hins⟩
    have hbu : linearCombination ℝ id l ∉ u := disjoint_singleton_left.1 hd
    refine ⟨(K.starring hl).nonempty_of_mem_faces hu, ?_⟩
    rw [← insert_eq] at hins
    obtain ⟨ht, hlt⟩ | ⟨w, ⟨hlw, hw⟩, he⟩ := hins
    · exact absurd (K.support_subset_of_value_mem hl ht (mem_insert_self _ _)) hlt
    · have huw : u = w := by
        rw [← erase_insert hbu, ← erase_insert (notMem_of_union_mem hl hlw hw)]
        exact congrArg (fun t => t.erase (linearCombination ℝ id l)) he.symm
      exact huw ▸ ⟨hlw, hw⟩
  · rintro ⟨hne, hlu, hu⟩
    exact ⟨Or.inl ⟨K.down_closed hu subset_union_left hne, hlu⟩,
      disjoint_singleton_left.2 (notMem_of_union_mem hl hlu hu),
      Or.inr ⟨u, ⟨hlu, hu⟩, insert_eq _ _⟩⟩

/-- A point of a standard realisation is the value of weights on the basis vectors of its
support. -/
theorem exists_weights_of_mem_space_onFinsupp {ι : Type*} [DecidableEq ι]
    {P : PreAbstractSimplicialComplex ι} {x : ι →₀ ℝ} (hx : x ∈ (onFinsupp (𝕜 := ℝ) P).space) :
    ∃ l ∈ weights (onFinsupp (𝕜 := ℝ) P).faces, linearCombination ℝ id l = x ∧
      l.support = x.support.image fun i => Finsupp.single i (1 : ℝ) := by
  obtain ⟨h0, h1, hs⟩ := (mem_space_onFinsupp_iff_support P x).1 hx
  have hsupp := mapDomain_support_of_injective (single_one_injective (ι := ι)) x
  refine ⟨x.mapDomain fun i => Finsupp.single i (1 : ℝ), ⟨?_, fun v => ?_, ?_⟩, ?_, hsupp⟩
  · rw [hsupp]
    exact (image_single_mem_faces_onFinsupp P _).2 hs
  · by_cases hv : v ∈ Set.range fun i : ι => Finsupp.single i (1 : ℝ)
    · obtain ⟨i, rfl⟩ := hv
      rw [mapDomain_apply single_one_injective]
      exact h0 i
    · rw [mapDomain_of_notMem_range _ _ hv]
  · rw [linearCombination_mapDomain]
    exact h1
  · rw [linearCombination_mapDomain, linearCombination_apply]
    simp

/-- The sets that form, with the carrier `A` of a point, faces of the abstract complex `P` and do
not contain `A`: the link of the point after the stellar subdivision of `P` at it. -/
def pointLink {ι : Type*} [DecidableEq ι] (P : PreAbstractSimplicialComplex ι) (A : Finset ι) :
    PreAbstractSimplicialComplex ι where
  faces := {c | c.Nonempty ∧ ¬ A ⊆ c ∧ c ∪ A ∈ P.faces}
  isRelLowerSet_faces _ hc := ⟨hc.1, fun _ hdc hd => ⟨hd, fun h => hc.2.1 (h.trans hdc),
    (P.isRelLowerSet_faces hc.2.2).2 (union_subset_union_left hdc) (hd.mono subset_union_left)⟩⟩

/-- A standard realisation on a finite index type has a subdivision with a given point `x` of its
polyhedron as a vertex, in which the link of `x` is again a standard realisation. -/
theorem exists_subdivision_link_eq_onFinsupp {ι : Type*} [Finite ι] [DecidableEq ι]
    {P : PreAbstractSimplicialComplex ι} {x : ι →₀ ℝ} (hx : x ∈ (onFinsupp (𝕜 := ℝ) P).space) :
    ∃ T : SimplicialComplex ℝ (ι →₀ ℝ), T.faces.Finite ∧ T.space = (onFinsupp (𝕜 := ℝ) P).space ∧
      {x} ∈ T.faces ∧ T.link {x} = onFinsupp (pointLink P x.support) := by
  obtain ⟨l, hl, hlx, hsupp⟩ := exists_weights_of_mem_space_onFinsupp hx
  refine ⟨(onFinsupp P).starring hl, finite_faces_starring _ (finite_faces_onFinsupp P) hl,
    space_starring _ hl, hlx ▸ singleton_mem_faces_starring hl, ?_⟩
  have key : ∀ c : Finset ι, (c.image fun i => Finsupp.single i (1 : ℝ)) ∈
      (((onFinsupp (𝕜 := ℝ) P).starring hl).link {x}).faces ↔
        c ∈ (pointLink P x.support).faces := fun c => by
    rw [← hlx, mem_faces_link_starring_iff, hlx, hsupp, image_nonempty,
      image_subset_image_iff single_one_injective, ← image_union,
      image_single_mem_faces_onFinsupp]
    rfl
  refine SimplicialComplex.ext (Set.ext fun t => ⟨fun ht => ?_, fun ht => ?_⟩)
  · have ht' := ht
    rw [← hlx, mem_faces_link_starring_iff] at ht'
    obtain ⟨c, -, rfl⟩ := exists_image_single_eq_of_mem_faces_onFinsupp
      ((onFinsupp (𝕜 := ℝ) P).down_closed ht'.2.2 subset_union_left ht'.1)
    exact (image_single_mem_faces_onFinsupp _ c).2 ((key c).1 ht)
  · obtain ⟨c, hc, rfl⟩ := exists_image_single_eq_of_mem_faces_onFinsupp ht
    exact (key c).2 hc

end FurtherNotions.LinkInvariance
