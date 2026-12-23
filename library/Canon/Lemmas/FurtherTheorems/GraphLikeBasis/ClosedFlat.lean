/-
Flat vectors from closed flat tangles whose middle lines are homotopic to states.
-/
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.ClosedVector

/-!
# Closed flat tangles over curves that are not states

The vector of a closed flat tangle depends on the classes of its middle lines in the skein algebra
alone.  So it is the flat vector of a graph as soon as the curves at level zero have the classes of
a state and of circles round the loops.

## Main results

* `FurtherTheorems.GraphLikeBasis.exists_framedLink_of_isClosed`: the part of an upright link over a
  part of its curves.
* `FurtherTheorems.GraphLikeBasis.isFlatVector_of_classes`: the flat vector.
-/

open scoped Manifold ContDiff IsMulCommutative
open BordismB WRT WRT.PointStateSpace Set Function Skein

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [T2Space F]
  [IsManifold (𝓡 2) ∞ F] {o : Manifold.Orientation (𝓡 2) F} {p : ℕ} {A : ℂˣ}

/-- The link standing over a union of two disjoint closed sets has a part over each of them. -/
theorem exists_framedLink_of_isClosed {B C : Set F} (hB : IsClosed B) (hC : IsClosed C)
    (hBC : Disjoint B C) {V : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (F × ℝ)}
    (hV : (V : Set (F × ℝ)) = (B ∪ C) ×ˢ Icc (-1) 1) :
    ∃ W : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (F × ℝ), (W : Set (F × ℝ)) = B ×ˢ Icc (-1) 1 := by
  obtain ⟨n, b, hb, hVb⟩ := V.exists_bands
  replace hVb : (B ∪ C) ×ˢ Icc (-1 : ℝ) 1 = bandSet b := hV.symm.trans hVb
  have hsub : ∀ i, (∀ s t, |t| ≤ 1 → (b i (s, t)).1 ∈ B) ∨ ∀ s t, |t| ≤ 1 → (b i (s, t)).1 ∈ C :=
    fun i => by
    have hp : IsPreconnected ((fun q => (b i q).1) '' (univ ×ˢ Icc (-1 : ℝ) 1)) :=
      (isPreconnected_univ.prod isPreconnected_Icc).image _
        (continuous_fst.comp (hb.1 i).continuous).continuousOn
    have h1 := isPreconnected_closed_iff.1 hp B C hB hC
    have h2 : (fun q => (b i q).1) '' (univ ×ˢ Icc (-1 : ℝ) 1) ⊆ B ∪ C := by
      rintro _ ⟨⟨s, t⟩, ⟨-, ht⟩, rfl⟩
      have : b i (s, t) ∈ bandSet b := ⟨i, s, t, abs_le.2 ht, rfl⟩
      rw [← hVb] at this
      exact this.1
    by_contra! h
    obtain ⟨⟨s, t, ht, hs⟩, s', t', ht', hs'⟩ := h
    have h3 : ∀ {s t}, |t| ≤ 1 → (b i (s, t)).1 ∈ (fun q => (b i q).1) '' (univ ×ˢ Icc (-1) 1) :=
      fun ht => ⟨_, ⟨mem_univ _, abs_le.1 ht⟩, rfl⟩
    obtain ⟨x, -, hx, hx'⟩ := h1 h2
      ⟨_, h3 ht', (h2 (h3 ht')).resolve_right hs'⟩ ⟨_, h3 ht, (h2 (h3 ht)).resolve_left hs⟩
    exact disjoint_left.1 hBC hx hx'
  obtain ⟨k, e, he, hm⟩ := exists_list_fin fun i => ∀ s t, |t| ≤ 1 → (b i (s, t)).1 ∈ B
  refine ⟨⟨bandSet fun j => b (e j), k, _, hb.reindex he, rfl⟩, Set.ext fun x => ⟨?_, fun hx => ?_⟩⟩
  · rintro ⟨j, s, t, ht, rfl⟩
    have : b (e j) (s, t) ∈ bandSet b := ⟨e j, s, t, ht, rfl⟩
    rw [← hVb] at this
    exact ⟨(hm _).2 ⟨j, rfl⟩ s t ht, this.2⟩
  · obtain ⟨i, s, t, ht, rfl⟩ : x ∈ bandSet b := hVb ▸ ⟨Or.inl hx.1, hx.2⟩
    obtain ⟨j, rfl⟩ := (hm i).1 ((hsub i).resolve_right fun h =>
      disjoint_left.1 hBC hx.1 (h s t ht))
    exact ⟨j, s, t, ht, rfl⟩

/-- **Disjoint curves at one level are a product**: of curves with classes in a commutative ring and
of the rest. -/
theorem exists_mk_eq_prod_of_disjoint {ι R : Type*} [CommRing R] (φ : R →+* SkeinAlgebra o ℂ A)
    {z : ι → R} (s : Finset ι) {Z : ι → Set F} (hZc : ∀ q ∈ s, IsClosed (Z q)) {C : Set F}
    (hC : IsClosed C) (hZ : (s : Set ι).PairwiseDisjoint Z) (hZC : ∀ q ∈ s, Disjoint (Z q) C)
    (hz : ∀ q ∈ s, ∀ W : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (F × ℝ),
      (W : Set (F × ℝ)) = Z q ×ˢ Icc (-1) 1 →
        φ (z q) = SkeinModule.mk (thickenedOrientation o) ℂ A W)
    {V : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (F × ℝ)}
    (hV : (V : Set (F × ℝ)) = (C ∪ ⋃ q ∈ s, Z q) ×ˢ Icc (-1) 1) :
    ∃ V' : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (F × ℝ), (V' : Set (F × ℝ)) = C ×ˢ Icc (-1) 1 ∧
      (SkeinModule.mk (thickenedOrientation o) ℂ A V : SkeinAlgebra o ℂ A) = φ (∏ q ∈ s, z q) *
        (SkeinModule.mk (thickenedOrientation o) ℂ A V' : SkeinAlgebra o ℂ A) := by
  classical
  induction s using Finset.induction_on generalizing V with
  | empty => exact ⟨V, by simpa using hV, by rw [Finset.prod_empty, map_one, one_mul]⟩
  | insert a s ha ih =>
    have hcl : IsClosed (C ∪ ⋃ q ∈ s, Z q) := hC.union (s.finite_toSet.isClosed_biUnion fun q hq =>
      hZc q (Finset.mem_insert_of_mem hq))
    have hdis : Disjoint (Z a) (C ∪ ⋃ q ∈ s, Z q) := by
      rw [disjoint_union_right, disjoint_iUnion₂_right]
      exact ⟨hZC a (Finset.mem_insert_self a s), fun q hq => hZ (Finset.mem_insert_self a s)
        (Finset.mem_insert_of_mem hq) fun h => ha (h ▸ hq)⟩
    have hV' : (V : Set (F × ℝ)) = (Z a ∪ (C ∪ ⋃ q ∈ s, Z q)) ×ˢ Icc (-1) 1 := by
      rw [hV, Finset.set_biUnion_insert, union_left_comm]
    obtain ⟨W, hW⟩ := exists_framedLink_of_isClosed (hZc a (Finset.mem_insert_self a s)) hcl hdis
      hV'
    obtain ⟨U, hU⟩ := exists_framedLink_of_isClosed hcl (hZc a (Finset.mem_insert_self a s))
      hdis.symm (hV'.trans (by rw [union_comm]))
    obtain ⟨V₀, hV₀, he⟩ := ih (fun q hq => hZc q (Finset.mem_insert_of_mem hq))
      (hZ.subset (Finset.coe_subset.2 (Finset.subset_insert a s)))
      (fun q hq => hZC q (Finset.mem_insert_of_mem hq))
      (fun q hq => hz q (Finset.mem_insert_of_mem hq)) hU
    refine ⟨V₀, hV₀, ?_⟩
    rw [Finset.prod_insert ha, map_mul, mul_assoc, ← he, hz a (Finset.mem_insert_self a s) W hW]
    refine (SkeinAlgebra.mk_mul_mk_of_disjoint o ℂ A ?_ ?_).symm
    · rw [hW, hU]
      exact hdis.mono (fst_image_prod_subset _ _) (fst_image_prod_subset _ _)
    · rw [hV', hW, hU, union_prod]

variable {S E : ExtendedSurface} [IsEmpty E.surface.carrier] {H : ExtendedBordismB E S}
  {κ : H.toBordismB.carrier → F × ℝ}
  {Φ : SkeinModule (thickenedOrientation o) ℂ A →ₗ[ℂ] PointStateSpace p A (BandedPoints.empty S)}
  {nV nE g : ℕ} {G : StripGraph F nV nE} {loop : Fin g → Fin nE} {colour : Fin nE → ℕ}
  {D : ∀ e, TemperleyLiebB.Diagram (colour e) (colour e)}

/-- **The flat vector of curves with the classes of a state and of circles.**  A closed flat tangle
over the curves `C` at level zero and circles `Z q` at different positive levels, or at level zero
and disjoint from the rest, has the flat vector of the graph if `C` has the class of its states and
`Z q` the class of the circle round the loop. -/
theorem isFlatVector_of_classes (hv : ∀ v, (G.halfEdges v).card ≠ 1) (hl : Injective loop)
    (hends : ∀ i, G.ends (loop i) false = G.ends (loop i) true)
    (hκs : ContMDiff (𝓡∂ (2 + 1)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ κ) (hκi : Injective κ)
    (hκd : ∀ y, Injective (mfderiv (𝓡∂ (2 + 1)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) κ y))
    (hΦ : ∀ (T : Set H.toBordismB.carrier)
      (hT : (BandedPoints.empty S).IsTangle H.toBordismB.outCollar T) (n : ℕ)
      (b : Fin n → ℝ × ℝ → H.toBordismB.carrier), IsBandFamily (𝓡∂ (2 + 1)) b → T = bandSet b →
      ∀ L : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (F × ℝ), (L : Set (F × ℝ)) = κ '' T →
        PointStateSpace.mk p A ⟨⟨E, inferInstance⟩, H, T, hT⟩ =
          Φ (SkeinModule.mk (thickenedOrientation o) ℂ A L))
    {z : Fin g → SkeinAlgebra o ℂ A} (hz : ∀ i, G.IsColouredSkein o A (Pi.single (loop i) 1) (z i))
    {n : Fin g → ℕ} {s : Finset (Σ i, Fin (n i))} {w : PointStateSpace p A (BandedPoints.empty S)}
    (hw : IsFlatVector G loop H κ colour D s w) {l : (Σ i, Fin (n i)) → ℝ} (hl0 : ∀ q ∈ s, 0 ≤ l q)
    (hli : InjOn l {q ∈ s | l q ≠ 0}) {C : Set F} {Z : (Σ i, Fin (n i)) → Set F}
    {T K : Set H.toBordismB.carrier}
    (hT : (BandedPoints.empty S).IsTangle H.toBordismB.outCollar T) {k : ℕ} (hk : k = 0)
    {ξ : Fin k → ℝ → H.toBordismB.carrier} (hK : Directed.IsRelFramingOf (𝓡∂ (2 + 1)) univ ξ T K)
    (hKC : κ '' K = C ×ˢ {0} ∪ ⋃ q ∈ s, Z q ×ˢ {l q})
    (hflat : κ '' T ⊆ univ ×ˢ insert 0 (l '' s)) (hCc : IsClosed C)
    (hZc : ∀ q ∈ s, l q = 0 → IsClosed (Z q)) (hZC : ∀ q ∈ s, l q = 0 → Disjoint (Z q) C)
    (hZZ : {q | q ∈ s ∧ l q = 0}.PairwiseDisjoint Z)
    (hC : ∀ C₀, G.IsTangleState colour D C₀ →
      ∀ V₀ V : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (F × ℝ), (V₀ : Set (F × ℝ)) = C₀ ×ˢ Icc (-1) 1 →
        (V : Set (F × ℝ)) = C ×ˢ Icc (-1) 1 → SkeinModule.mk (thickenedOrientation o) ℂ A V₀ =
          SkeinModule.mk (thickenedOrientation o) ℂ A V)
    (hZ : ∀ q ∈ s, ∀ W : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (F × ℝ),
      (W : Set (F × ℝ)) = Z q ×ˢ Icc (-1) 1 →
        z q.1 = SkeinModule.mk (thickenedOrientation o) ℂ A W) :
    IsFlatVector G loop H κ colour D s
      (PointStateSpace.mk p A ⟨⟨E, inferInstance⟩, H, T, hT⟩) := by
  classical
  convert hw
  -- the circles generate a commutative ring
  let R : Subalgebra ℂ (SkeinAlgebra o ℂ A) := Algebra.adjoin ℂ (range z)
  have : IsMulCommutative R := Algebra.isMulCommutative_adjoin ℂ (by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    rcases eq_or_ne i j with rfl | h
    · rfl
    · exact commute_of_isColouredSkein_single (hl.ne h) (hends i) (hends j) (hz i) (hz j))
  let z' : Fin g → R := fun i => ⟨z i, Algebra.subset_adjoin ⟨i, rfl⟩⟩
  -- the state of the flat vector
  obtain ⟨C₀, V₀, hC₀, hV₀⟩ : ∃ (C₀ : Set F) (V₀ : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (F × ℝ)),
      G.IsTangleState colour D C₀ ∧ (V₀ : Set (F × ℝ)) = C₀ ×ˢ Icc (-1) 1 := by
    obtain ⟨C', Z', l', T', K', hT', hC', hZ', hl', hK', hKC', hflat', -⟩ := hw
    obtain ⟨V', -, hV', -⟩ := exists_mk_eq_prod (p := p) (Φ := Φ) hκs hκi hκd hΦ hl'
      (fun q hq => (hZ' q hq).1) hT' (by simp [BandedPoints.strandCount, BandedPoints.empty])
      hK'.directed hKC' hflat'
    exact ⟨C', V', hC', hV'⟩
  rw [eq_of_isFlatVector hv hκs hκi hκd hΦ R.val.toRingHom (z := z') hz
    ((FurtherTheory.GraphPoints.isTangleState_iff_isState hv _ _ _).1 hC₀) hV₀ hw]
  -- the closed tangle
  have hsplit : κ '' K = (C ∪ ⋃ q ∈ s.filter (l · = 0), Z q) ×ˢ {0} ∪
      ⋃ q ∈ s.filter (l · ≠ 0), Z q ×ˢ {l q} := by
    rw [hKC]
    ext ⟨x, y⟩
    simp only [mem_union, mem_prod, mem_singleton_iff, mem_iUnion, Finset.mem_filter, exists_prop]
    constructor
    · rintro (h | ⟨q, hq, hx, rfl⟩)
      · exact Or.inl ⟨Or.inl h.1, h.2⟩
      · rcases eq_or_ne (l q) 0 with h | h
        · exact Or.inl ⟨Or.inr ⟨q, ⟨hq, h⟩, hx⟩, h⟩
        · exact Or.inr ⟨q, ⟨hq, h⟩, hx, rfl⟩
    · rintro (⟨h | ⟨q, ⟨hq, h⟩, hx⟩, rfl⟩ | ⟨q, ⟨hq, h⟩, hx, rfl⟩)
      · exact Or.inl ⟨h, rfl⟩
      · exact Or.inr ⟨q, hq, hx, h.symm⟩
      · exact Or.inr ⟨q, hq, hx, rfl⟩
  obtain ⟨V, W, hV, hW, hmk⟩ := exists_mk_eq_prod (p := p) (Φ := Φ) hκs hκi hκd hΦ
    (s := s.filter (l · ≠ 0)) (l := l) (by simpa using hli)
    (fun q hq => lt_of_le_of_ne (hl0 q (Finset.mem_filter.1 hq).1) (Finset.mem_filter.1 hq).2.symm)
    hT hk hK hsplit (hflat.trans (prod_mono le_rfl (by
      rintro _ (rfl | ⟨q, hq, rfl⟩)
      · exact mem_insert _ _
      · rcases eq_or_ne (l q) 0 with h | h
        · exact Or.inl h
        · exact Or.inr ⟨q, by simp [Finset.mem_coe.1 hq, h], rfl⟩)))
  rw [hmk R.val.toRingHom (fun q => z' q.1) fun q hq => hZ q (Finset.mem_filter.1 hq).1 _ (hW q hq)]
  obtain ⟨V', hV', he⟩ := exists_mk_eq_prod_of_disjoint R.val.toRingHom
    (z := fun q : Σ i, Fin (n i) => z' q.1)
    (s.filter (l · = 0)) (fun q hq => hZc q (Finset.mem_filter.1 hq).1 (Finset.mem_filter.1 hq).2)
    hCc (by simpa using hZZ)
    (fun q hq => hZC q (Finset.mem_filter.1 hq).1 (Finset.mem_filter.1 hq).2)
    (fun q hq => hZ q (Finset.mem_filter.1 hq).1) hV
  rw [he, hC C₀ hC₀ V₀ V' hV₀ hV', ← mul_assoc, ← map_mul, mul_comm (∏ q ∈ _, _),
    Finset.prod_filter_mul_prod_filter_not]

end FurtherTheorems.GraphLikeBasis
