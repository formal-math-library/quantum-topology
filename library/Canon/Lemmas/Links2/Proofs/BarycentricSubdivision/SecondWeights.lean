import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.SpineRealisation
import Canon.Lemmas.Links2.BarycentricSubdivision.Coordinate
import Canon.Lemmas.Topology.TetrahedralGluing.ChainClasses
import Canon.Published2.BarycentricSubdivision.Realization

/-!
# Coordinates in the second subdivision of a gluing

`TetrahedralGluing.secondWeights` places the space of a gluing of tetrahedra among the weights on
the vertices of its second barycentric subdivision.  In every tetrahedron these weights are the
barycentric coordinates `Published2.BarycentricSubdivision.secondCoordinate` with respect to the
second subdivision of the tetrahedron.

## Main results

* `Published2.Links.BarycentricSubdivision.isCoordinates_flag`: the coordinates of a point of a
  tetrahedron with respect to the first subdivision.
* `Published2.Links.BarycentricSubdivision.existsUnique_isVertexOf`: the vertex of the second
  subdivision that belongs to a chain of faces.
* `Published2.Links.BarycentricSubdivision.secondWeights_eq`: the two families of coordinates agree.
-/

open Equiv Finset DefectTQFT
open Canon.BarycentricChamber TetrahedralGluing Published2.BarycentricSubdivision

namespace Published2.Links.BarycentricSubdivision

section Flag

variable {V : Type*} [DecidableEq V] {K : PreAbstractSimplicialComplex V} {e : Fin 4 → V}

private theorem card_cellLabels : ∀ (ρ : Perm (Fin 4)) (i : Fin 4),
    (cellLabels ρ i).card = i + 1 := by
  decide +kernel

private theorem monotone_cellLabels (ρ : Perm (Fin 4)) : Monotone (cellLabels ρ) := fun _ _ hij =>
  image_subset_image (monotone_filter_right _ fun _ _ h => h.trans hij)

private theorem card_image_cellLabels (he : Function.Injective e) (ρ : Perm (Fin 4)) (i : Fin 4) :
    ((cellLabels ρ i).image e).card = i + 1 := by
  rw [card_image_of_injective _ he, card_cellLabels]

omit [DecidableEq V] in
private theorem sum_support_single {ι M : Type*} [Fintype ι] [AddCommGroup M] [Module ℝ M]
    (F : ι → Finset V) (w : ι → ℝ) (f : Finset V → M) :
    ∑ s ∈ (∑ i, Finsupp.single (F i) (w i)).support, (∑ i, Finsupp.single (F i) (w i)) s • f s =
      ∑ i, w i • f (F i) := by
  change Finsupp.linearCombination ℝ f _ = _
  simp

/-- **The coordinates of a point of a tetrahedron in the barycentric subdivision.** The
tetrahedron has the vertices `e 0`, `e 1`, `e 2`, `e 3` and the order `ρ` lists them with
decreasing coordinates `z`. -/
theorem isCoordinates_flag (he : Function.Injective e) (hK : univ.image e ∈ K.faces)
    {z : Fin 4 → ℝ} (hz : z ∈ stdSimplex ℝ (Fin 4)) {ρ : Perm (Fin 4)} (hρ : Antitone (z ∘ ρ)) :
    IsCoordinates K (∑ k, Finsupp.single (e k) (z k))
      (∑ i, Finsupp.single ((cellLabels ρ i).image e) (toCentred (z ∘ ρ) i)) := by
  have hw : toCentred (z ∘ ρ) ∈ stdSimplex ℝ (Fin 4) :=
    toCentred_mem (isSorted_comp_perm ⟨z, hz⟩ ρ hρ)
  have hz' : ofCentred (toCentred (z ∘ ρ)) = z ∘ ρ := ofCentred_toCentred _
  generalize toCentred (z ∘ ρ) = w at hw hz' ⊢
  have hmono : Monotone fun i => (cellLabels ρ i).image e := fun i j hij =>
    image_subset_image (monotone_cellLabels ρ hij)
  have hsupp {s : Finset V}
      (hs : s ∈ (∑ i, Finsupp.single ((cellLabels ρ i).image e) (w i)).support) :
      ∃ i, (cellLabels ρ i).image e = s := by
    obtain ⟨i, -, hi⟩ := mem_biUnion.1 (Finsupp.support_finsetSum hs)
    exact ⟨i, (mem_singleton.1 (Finsupp.support_single_subset hi)).symm⟩
  have hsum : ∑ s ∈ (∑ i, Finsupp.single ((cellLabels ρ i).image e) (w i)).support,
      (∑ i, Finsupp.single ((cellLabels ρ i).image e) (w i)) s = 1 := by
    simpa [hw.2] using sum_support_single (fun i => (cellLabels ρ i).image e) w fun _ => (1 : ℝ)
  refine ⟨⟨?_, fun s hs => ?_, fun s hs t ht _ => ?_⟩, fun s => ?_, hsum, ?_⟩
  · rw [nonempty_iff_ne_empty]
    intro h
    rw [h, sum_empty] at hsum
    exact zero_ne_one hsum
  · obtain ⟨i, rfl⟩ := hsupp hs
    refine (K.isRelLowerSet_faces hK).2 (image_subset_image (subset_univ _)) ?_
    exact card_pos.1 (by rw [card_image_cellLabels he]; omega)
  · obtain ⟨i, rfl⟩ := hsupp hs
    obtain ⟨j, rfl⟩ := hsupp ht
    exact (le_total i j).imp (@hmono i j) (@hmono j i)
  · rw [Finsupp.finsetSum_apply]
    refine sum_nonneg fun i _ => ?_
    rw [Finsupp.single_apply]
    split_ifs
    exacts [hw.1 i, le_rfl]
  · rw [sum_support_single (fun i => (cellLabels ρ i).image e)]
    ext v
    have hc (i : Fin 4) : ((cellLabels ρ i).image e).Nonempty :=
      card_pos.1 (by rw [card_image_cellLabels he]; omega)
    simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply, Finsupp.single_apply,
      centroid_single_apply (hc _), card_image_cellLabels he, smul_eq_mul]
    by_cases hv : ∃ k, e (ρ k) = v
    · obtain ⟨k, rfl⟩ := hv
      have hk : z (ρ k) = ofCentred w k := (congrFun hz' k).symm
      have hmem (i : Fin 4) : e (ρ k) ∈ (cellLabels ρ i).image e ↔ k ≤ i := by
        simp [cellLabels, he.eq_iff]
      simp only [hmem, he.eq_iff, sum_ite_eq', mem_univ, if_true, hk]
      clear * -
      fin_cases k <;> simp [Fin.sum_univ_four, ofCentred] <;> norm_num <;> ring
    · have h0 (k : Fin 4) : e k ≠ v := fun h => hv ⟨ρ.symm k, by rwa [apply_symm_apply]⟩
      rw [sum_eq_zero fun i _ => by rw [if_neg, mul_zero]; simpa using fun k _ => h0 k,
        sum_eq_zero fun k _ => if_neg (h0 k)]

end Flag

private theorem injective_cellLabels (π : Perm (Fin 4)) : Function.Injective (cellLabels π) := by
  intro i j h
  have h' := congrArg card h
  rw [card_cellLabels, card_cellLabels] at h'
  omega

variable {σ : Type} (K : TetrahedralGluing σ)

/-- The vertex `v` of the second subdivision of a gluing belongs to the chain `c` of faces of the
tetrahedron `t`: it is the corner with this chain in one of the small tetrahedra inside `t`. -/
def IsVertexOf (t : σ) (c : Finset (Finset (Fin 4))) (v : (secondSubdivision K).Vertices) : Prop :=
  ∃ (π ρ : Perm (Fin 4)) (i : Fin 4), (cellLabels ρ i).image (cellLabels π) = c ∧
    (secondSubdivision K).cornerVertex (((t, π), ρ), i) = v

variable {K}

/-- A chain has at most one vertex. -/
theorem IsVertexOf.unique {t : σ} {c : Finset (Finset (Fin 4))}
    {v v' : (secondSubdivision K).Vertices} (h : IsVertexOf K t c v) (h' : IsVertexOf K t c v') :
    v = v' := by
  obtain ⟨π, ρ, i, rfl, rfl⟩ := h
  obtain ⟨π', ρ', i', h, rfl⟩ := h'
  have hi : i' = i := by
    have h1 := congrArg card h
    simp only [card_image_cellLabels (injective_cellLabels _)] at h1
    omega
  subst hi
  have hk (k : Fin 4) (hk : k ∈ cellLabels ρ i') :
      k ∈ cellLabels ρ' i' ∧ cellLabels π k = cellLabels π' k := by
    obtain ⟨j, hj, hjk⟩ := mem_image.1 (h ▸ mem_image_of_mem (cellLabels π) hk)
    obtain rfl : j = k := by
      have h1 := congrArg card hjk
      rw [card_cellLabels, card_cellLabels] at h1
      omega
    exact ⟨hj, hjk.symm⟩
  have hρ : cellLabels ρ i' = cellLabels ρ' i' :=
    eq_of_subset_of_card_le (fun k h => (hk k h).1) (by rw [card_cellLabels, card_cellLabels])
  have htop : ∀ π π' : Perm (Fin 4), cellLabels π 3 = cellLabels π' 3 := by decide +kernel
  rw [cornerVertex_eq_iff]
  by_cases h3 : i' = 3
  · subst h3
    obtain rfl : π = π' := eq_of_cellLabels _ _ fun k _ => (hk k (by
      rw [htop ρ 1]
      decide +revert +kernel)).2
    have h4 : (subdivision K).SameChain {3} ((t, π), ρ) ((t, π), ρ') :=
      (sameChain_iff_of_three (mem_singleton_self 3)).2
        ⟨rfl, fun k hk => mem_singleton.1 hk ▸ htop ρ ρ'⟩
    exact h4.invariant (fun z => (secondSubdivision K).cornerClass (z, 3)) fun a ha z =>
      (secondSubdivision K).endPair_map (t := z) (fun h => ha (mem_singleton.2 h))
        fun h => ha (mem_singleton.2 h)
  · rw [cornerClass_secondSubdivision_iff K h3]
    refine ⟨rfl, hρ, SameChain.mono (subset_insert 3 _)
      ((sameChain_iff_of_three (mem_insert_self 3 _)).2 ⟨rfl, fun k hk' => ?_⟩)⟩
    rcases mem_insert.1 hk' with rfl | hk'
    exacts [htop π π', (hk k hk').2]

/-- The labels with the largest values come first in a decreasing order. -/
private theorem exists_cellLabels_eq {z : Fin 4 → ℝ} {π : Perm (Fin 4)} (hπ : Antitone (z ∘ π))
    {S : Finset (Fin 4)} (hS : S.Nonempty) (h : ∀ v ∈ S, ∀ w ∉ S, z w < z v) :
    ∃ i, cellLabels π i = S := by
  have hpos := card_pos.2 hS
  have hle : S.card ≤ 4 := card_le_univ S
  have hcard : (cellLabels π ⟨S.card - 1, by omega⟩).card = S.card := by
    rw [card_cellLabels]
    simp only
    omega
  refine ⟨⟨S.card - 1, by omega⟩, eq_of_subset_of_card_le (fun w hw => ?_) hcard.ge⟩
  by_contra hwS
  obtain ⟨v, hv, hvS⟩ : ∃ v ∈ S, v ∉ cellLabels π ⟨S.card - 1, by omega⟩ := by
    by_contra! hcon
    exact hwS (eq_of_subset_of_card_le hcon hcard.le ▸ hw)
  obtain ⟨j, rfl⟩ := π.surjective w
  obtain ⟨k, rfl⟩ := π.surjective v
  have hmem (a b : Fin 4) : π a ∈ cellLabels π b ↔ a ≤ b := by simp [cellLabels]
  rw [hmem] at hw hvS
  exact (h _ hv _ hwS).not_ge (hπ (hw.trans (not_le.1 hvS).le))

/-- Every chain of faces of a tetrahedron has exactly one vertex in the second subdivision. -/
theorem existsUnique_isVertexOf (t : σ) {c : Finset (Finset (Fin 4))}
    (hc : c ∈ (barycentricSubdivision (⊤ : PreAbstractSimplicialComplex (Fin 4))).faces) :
    ∃! v, IsVertexOf K t c v := by
  obtain ⟨hne, hmem, hch⟩ := hc
  obtain ⟨π, hπ⟩ := exists_antitone fun v => ((c.filter (v ∈ ·)).card : ℝ)
  have h1 (s : Finset (Fin 4)) (hs : s ∈ c) : ∃ i, cellLabels π i = s := by
    refine exists_cellLabels_eq hπ (hmem s hs) fun v hv w hw => Nat.cast_lt.2 (card_lt_card ?_)
    have hsub : c.filter (w ∈ ·) ⊆ c.filter (v ∈ ·) := fun u hu => by
      obtain ⟨hu, hwu⟩ := mem_filter.1 hu
      exact mem_filter.2 ⟨hu, (hch.total hs hu).resolve_right (fun h => hw (h hwu)) hv⟩
    exact (ssubset_iff_of_subset hsub).2
      ⟨s, mem_filter.2 ⟨hs, hv⟩, fun h => hw (mem_filter.1 h).2⟩
  obtain ⟨ρ, hρ⟩ := exists_antitone fun i => if cellLabels π i ∈ c then (1 : ℝ) else 0
  obtain ⟨i, hi⟩ := exists_cellLabels_eq (S := univ.filter (cellLabels π · ∈ c)) hρ
    (by
      obtain ⟨s, hs⟩ := hne
      obtain ⟨i, rfl⟩ := h1 s hs
      exact ⟨i, mem_filter.2 ⟨mem_univ i, hs⟩⟩)
    fun v hv w hw => by
      rw [mem_filter] at hv hw
      rw [if_pos hv.2, if_neg fun h => hw ⟨mem_univ w, h⟩]
      exact one_pos
  have hv : IsVertexOf K t c ((secondSubdivision K).cornerVertex (((t, π), ρ), i)) := by
    refine ⟨π, ρ, i, ?_, rfl⟩
    rw [hi]
    ext s
    simp only [mem_image, mem_filter, mem_univ, true_and]
    refine ⟨fun ⟨j, hj, hjs⟩ => hjs ▸ hj, fun hs => ?_⟩
    obtain ⟨j, rfl⟩ := h1 s hs
    exact ⟨j, hs, rfl⟩
  exact ⟨_, hv, fun v' hv' => hv'.unique hv⟩

/-- The coordinates of a point of a tetrahedron in the second subdivision. -/
theorem secondCoordinate_eq {y : Fin 4 → ℝ} (hy : y ∈ stdSimplex ℝ (Fin 4)) {π ρ : Perm (Fin 4)}
    (hπ : Antitone (y ∘ π)) (hρ : Antitone (toCentred (y ∘ π) ∘ ρ)) (c : Finset (Finset (Fin 4))) :
    secondCoordinate ⊤ (Finsupp.equivFunOnFinite.symm y) c =
      ∑ i, if (cellLabels ρ i).image (cellLabels π) = c
        then toCentred (toCentred (y ∘ π) ∘ ρ) i else 0 := by
  have hne (i : Fin 4) : (cellLabels π i).Nonempty := card_pos.1 (by rw [card_cellLabels]; omega)
  have h1 := isCoordinates_flag (K := (⊤ : PreAbstractSimplicialComplex (Fin 4)))
    Function.injective_id (univ_nonempty.image id) hy hπ
  have h2 : (∑ k, Finsupp.single (id k) (y k)) = Finsupp.equivFunOnFinite.symm y := by
    ext k
    simp [Finsupp.finsetSum_apply, Finsupp.single_apply]
  rw [h2] at h1
  have h3 : toSubdivision ⊤ (Finsupp.equivFunOnFinite.symm y) =
      ∑ i, Finsupp.single (cellLabels π i) (toCentred (y ∘ π) i) := by
    ext s
    refine (h1.coordinate_eq s).trans ?_
    simp
  have hw : toCentred (y ∘ π) ∈ stdSimplex ℝ (Fin 4) :=
    toCentred_mem (isSorted_comp_perm ⟨y, hy⟩ π hπ)
  have hflag : univ.image (cellLabels π) ∈
      (barycentricSubdivision (⊤ : PreAbstractSimplicialComplex (Fin 4))).faces := by
    refine ⟨univ_nonempty.image _, fun s hs => ?_, fun s hs t ht _ => ?_⟩
    · obtain ⟨i, -, rfl⟩ := mem_image.1 hs
      exact hne i
    · obtain ⟨i, -, rfl⟩ := mem_image.1 hs
      obtain ⟨j, -, rfl⟩ := mem_image.1 ht
      exact (le_total i j).imp (fun h => monotone_cellLabels π h) fun h => monotone_cellLabels π h
  have h4 := isCoordinates_flag (injective_cellLabels π) hflag hw hρ
  rw [secondCoordinate, h3, h4.coordinate_eq, Finsupp.finsetSum_apply]
  simp only [Finsupp.single_apply]

open Classical in
/-- **The weights at the vertices of the second subdivision of a gluing** are the barycentric
coordinates of the point, in a tetrahedron that contains it, with respect to the second subdivision
of this tetrahedron. Every chain of faces contributes to the vertex that belongs to it. -/
theorem secondWeights_eq [DecidableEq (secondSubdivision K).Vertices] (t : σ)
    (y : stdSimplex ℝ (Fin 4)) (v : (secondSubdivision K).Vertices) :
    K.secondWeights (Quot.mk _ ⟨t, y⟩) v =
      ∑ c with IsVertexOf K t c v, secondCoordinate ⊤ (Finsupp.equivFunOnFinite.symm y) c := by
  have hy : (y : Fin 4 → ℝ) ∈ stdSimplex ℝ (Fin 4) := y.2
  obtain ⟨π, ρ, hπ, hρ⟩ := exists_chamber (y : Fin 4 → ℝ)
  have hv (i : Fin 4) : IsVertexOf K t ((cellLabels ρ i).image (cellLabels π)) v ↔
      (secondSubdivision K).cornerVertex (((t, π), ρ), i) = v :=
    ⟨fun h => IsVertexOf.unique ⟨π, ρ, i, rfl, rfl⟩ h, fun h => ⟨π, ρ, i, rfl, h⟩⟩
  rw [K.secondWeights_mk t y hπ hρ, chamberWeights_apply]
  simp only [secondCoordinate_eq hy hπ hρ]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_ite_eq]
  simp [hv]

end Published2.Links.BarycentricSubdivision
