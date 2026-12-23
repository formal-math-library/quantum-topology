/-
Discs in a tetrahedron and arcs in its faces, for surfaces in normal position.
-/
import Canon.Lemmas.Checks.NormalSurface.OctagonBoundary
import Canon.Lemmas.NormalSurface.Tetrahedron
import Canon.Manifold3.EssentialDisc
import Canon.Published2.NormalArc

/-!
# Discs in a tetrahedron and arcs in its faces

Triangles, squares and octagons are properly embedded discs in the tetrahedron, and they meet its
faces in normal arcs.  Tubed pieces are no discs.
-/

open Set Topology NormalSurface

namespace Published2.NormalPosition

variable {X Y : Type*} [TopologicalSpace Y]

/-- The components of a finite disjoint union of compact connected sets are these sets. -/
theorem connectedComponentIn_mem [T2Space Y] {A : Set Y} {F : Set (Set Y)} (hF : F.Finite)
    (hd : F.PairwiseDisjoint id) (hc : ∀ C ∈ F, IsCompact C ∧ IsPreconnected C) (hu : ⋃₀ F = A)
    {x : Y} (hx : x ∈ A) : connectedComponentIn A x ∈ F := by
  subst hu
  obtain ⟨C, hC, hxC⟩ := hx
  rw [connectedComponentIn_sUnion_eq hF (fun C hC => (hc C hC).1.isClosed) (fun C hC => (hc C hC).2)
    (fun C hC D hD h => hd.eq hC hD (not_disjoint_iff_nonempty_inter.2 h)) hC hxC]
  exact hC

/-- There are finitely many components of a finite disjoint union of compact connected sets. -/
theorem finite_components [T2Space Y] {A : Set Y} {F : Set (Set Y)} (hF : F.Finite)
    (hd : F.PairwiseDisjoint id) (hc : ∀ C ∈ F, IsCompact C ∧ IsPreconnected C) (hu : ⋃₀ F = A) :
    {C | ∃ x ∈ A, C = connectedComponentIn A x}.Finite := by
  refine hF.subset ?_
  rintro _ ⟨x, hx, rfl⟩
  exact connectedComponentIn_mem hF hd hc hu hx

/-- A properly embedded disc is compact and connected. -/
theorem isCompact_and_isPreconnected {D : Set Y} (h : Manifold3.IsProperDisc D) :
    IsCompact D ∧ IsPreconnected D := by
  obtain ⟨f, hf, rfl, -⟩ := h
  have hK : CompactSpace (Metric.closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  have hP : PreconnectedSpace (Metric.closedBall (0 : ℂ) 1) :=
    isPreconnected_iff_preconnectedSpace.1 (convex_closedBall (0 : ℂ) 1).isPreconnected
  exact ⟨isCompact_range hf.continuous, isPreconnected_range hf.continuous⟩

/-- A set that is a finite disjoint union of normal arcs in the triangle meets it in normal arcs. -/
theorem meetsInNormalArcs_of_sUnion {τ : stdSimplex ℝ (Fin 3) → X} {S : Set X}
    {F : Set (Set (stdSimplex ℝ (Fin 3)))} (hF : F.Finite) (hd : F.PairwiseDisjoint id)
    (h : ∀ A ∈ F, NormalArc.IsNormalArc A) (hu : ⋃₀ F = τ ⁻¹' S) :
    NormalArc.MeetsInNormalArcs τ S := by
  have hc : ∀ A ∈ F, IsCompact A ∧ IsPreconnected A := fun A hA => by
    obtain ⟨γ, hγ, rfl, -⟩ := h A hA
    exact ⟨isCompact_range hγ.continuous, isPreconnected_range hγ.continuous⟩
  exact ⟨finite_components hF hd hc hu, fun _ hx => h _ (connectedComponentIn_mem hF hd hc hu hx)⟩

/-- A disc of the tetrahedron whose boundary circle consists of its points on the faces is properly
embedded. -/
theorem isProperDisc_of_isBallPair {D : Set (stdSimplex ℝ (Fin 4))}
    (h : BallCut.IsBallPair ℂ D simplexBoundary) : Manifold3.IsProperDisc D := by
  obtain ⟨a, ha⟩ := h
  refine ⟨fun z => a.symm z, IsEmbedding.subtypeVal.comp a.symm.isEmbedding, ?_, ?_⟩
  · rw [show (fun z => (a.symm z : stdSimplex ℝ (Fin 4))) = Subtype.val ∘ a.symm from rfl,
      range_comp, a.symm.surjective.range_eq, image_univ, Subtype.range_coe]
  · ext z
    rw [TopManifold.boundary_stdSimplex 3]
    refine (ha (a.symm z)).trans ?_
    rw [a.apply_symm_apply]
    rfl

/-- The coordinates of a point of a face of a simplex. -/
theorem map_apply {m n : ℕ} (f : Fin m ↪ Fin n) (x : stdSimplex ℝ (Fin m)) (k : Fin m) :
    stdSimplex.map f x (f k) = x k := by
  rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, Finset.sum_eq_single k] <;> simp

/-- The coordinate of a point of a face of a simplex at another vertex. -/
theorem map_apply_of_notMem {m n : ℕ} {f : Fin m ↪ Fin n} {a : Fin n} (ha : a ∉ range f)
    (x : stdSimplex ℝ (Fin m)) : stdSimplex.map f x a = 0 := by
  rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
  exact Finset.sum_eq_zero fun k hk => (ha ⟨k, (Finset.mem_filter.1 hk).2⟩).elim

/-- A vertex of the tetrahedron is a vertex of the face or the opposite vertex. -/
theorem mem_range_or_eq {f : Fin 3 ↪ Fin 4} {a : Fin 4} (ha : a ∉ range f) (i : Fin 4) :
    i ∈ range f ∨ i = a := by
  by_contra h
  rw [not_or] at h
  have h3 := Finset.card_le_card (s := insert i (insert a (Finset.univ.map f)))
    (t := Finset.univ) (Finset.subset_univ _)
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_map] at h3
  · simp at h3
  · simpa using fun k hk => ha ⟨k, hk⟩
  · simpa [h.2] using fun k hk => h.1 ⟨k, hk⟩

/-- A point of the tetrahedron lies on the face opposite `a` if its coordinate at `a` vanishes. -/
theorem exists_map_eq {f : Fin 3 ↪ Fin 4} {a : Fin 4} (ha : a ∉ range f)
    {y : stdSimplex ℝ (Fin 4)} (hy : y a = 0) : ∃ x, stdSimplex.map f x = y := by
  have hsum : ∑ k, y (f k) = 1 := by
    rw [← stdSimplex.sum_eq_one y, ← Finset.sum_map Finset.univ f y]
    exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi =>
      (mem_range_or_eq ha i).elim (fun ⟨k, hk⟩ => (hi (by simp [← hk])).elim) fun h => h ▸ hy
  refine ⟨⟨fun k => y (f k), fun k => stdSimplex.zero_le y _, hsum⟩, stdSimplex.ext (funext fun i =>
    ?_)⟩
  rcases mem_range_or_eq ha i with ⟨k, rfl⟩ | rfl
  · exact map_apply f _ k
  · exact (map_apply_of_notMem ha _).trans hy.symm

/-- The map of the triangle onto a face of the tetrahedron is injective. -/
theorem injective_map (f : Fin 3 ↪ Fin 4) : Function.Injective (stdSimplex.map (S := ℝ) f) :=
  fun x y h => stdSimplex.ext (funext fun k => by rw [← map_apply f, h, map_apply])

/-- The normal arcs in a face of the tetrahedron are normal arcs of the triangle. -/
theorem isNormalArc_preimage {f : Fin 3 ↪ Fin 4} {a : Fin 4} (ha : a ∉ range f)
    {A : Set (stdSimplex ℝ (Fin 4))} (h : Checks.NormalDisc.IsNormalArc a A) :
    NormalArc.IsNormalArc (stdSimplex.map f ⁻¹' A) := by
  have hsub := h.subset_faceSet
  obtain ⟨γ, hγ, rfl, hin, b, c, hba, hca, hbc, h0, h1⟩ := h
  choose δ hδ using fun t => exists_map_eq ha (hsub (mem_range_self t))
  have hval : ∀ t k, δ t k = γ t (f k) := fun t k => by rw [← hδ t, map_apply]
  have hfa : ∀ k, f k ≠ a := fun k hk => ha ⟨k, hk⟩
  have hcont : Continuous δ := continuous_induced_rng.2 (continuous_pi fun k => by
    refine ((continuous_apply (f k)).comp (continuous_subtype_val.comp γ.continuous)).congr ?_
    exact fun t => (hval t k).symm)
  have hinj : Function.Injective δ := fun s t hst => hγ (by rw [← hδ s, ← hδ t, hst])
  obtain ⟨i, rfl⟩ := (mem_range_or_eq ha b).resolve_right hba
  obtain ⟨j, rfl⟩ := (mem_range_or_eq ha c).resolve_right hca
  have e0 : ∀ k, δ 0 k = 0 ↔ k = i := fun k => by
    rw [hval]
    exact (h0 (f k)).trans (by simp [hfa k])
  have e1 : ∀ k, δ 1 k = 0 ↔ k = j := fun k => by
    rw [hval]
    exact (h1 (f k)).trans (by simp [hfa k])
  refine ⟨δ, (hcont.isClosedEmbedding hinj).isEmbedding, ?_, fun t => ⟨fun ⟨k, hk⟩ => ?_, ?_⟩, i, j,
    fun hij => hbc (congrArg f hij), e0, e1⟩
  · ext x
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨t, (hδ t).symm⟩
    · rintro ⟨t, ht⟩
      exact ⟨t, injective_map f ((hδ t).trans ht)⟩
  · by_contra ht
    rw [not_or] at ht
    rw [hval] at hk
    exact hfa k ((hin t ht.1 ht.2 (f k)).1 hk)
  · rintro (rfl | rfl)
    exacts [⟨i, (e0 i).2 rfl⟩, ⟨j, (e1 j).2 rfl⟩]

/-- Triangles, squares and octagons are properly embedded discs of the tetrahedron. -/
theorem isProperDisc_of_piece {D : Set (stdSimplex ℝ (Fin 4))} (h : IsNormalDisc D ∨ IsOctagon D) :
    Manifold3.IsProperDisc D := by
  rcases h with h | h <;> obtain ⟨A, B, hcut, -⟩ := h.isGoodCut <;>
    exact isProperDisc_of_isBallPair hcut.disc

/-- A set that is cut into finitely many disjoint triangles, squares and octagons in the tetrahedron
meets its faces in normal arcs. -/
theorem meetsInNormalArcs_of_pieces {τ : stdSimplex ℝ (Fin 4) → X} {S : Set X}
    {F : Set (Set (stdSimplex ℝ (Fin 4)))} (hF : F.Finite) (hd : F.PairwiseDisjoint id)
    (h : ∀ D ∈ F, IsNormalDisc D ∨ IsOctagon D) (hu : ⋃₀ F = τ ⁻¹' S) (f : Fin 3 ↪ Fin 4) :
    NormalArc.MeetsInNormalArcs (τ ∘ stdSimplex.map f) S := by
  obtain ⟨a, ha⟩ : ∃ a, a ∉ range f := by
    by_contra hs
    push Not at hs
    simpa using Fintype.card_le_of_surjective f hs
  have htype : ∀ D ∈ F, ∃ k, IsPieceOfType k D := fun D hD => by
    rcases h D hD with h | h
    · exact ⟨_, h.exists_isPieceOfType.choose_spec⟩
    · exact ⟨_, h.exists_isPieceOfType.choose_spec⟩
  choose! k hk using htype
  choose! A hA hA0 hAd hAu using fun D hD => (hk D hD).exists_trace a
  let G : Set (Set (stdSimplex ℝ (Fin 3))) :=
    (fun p : Set (stdSimplex ℝ (Fin 4)) × Fin 4 => stdSimplex.map f ⁻¹' A p.1 p.2) ''
      {p | p.1 ∈ F ∧ arcNumber (k p.1) a p.2 = 1}
  refine meetsInNormalArcs_of_sUnion (F := G) ?_ ?_ ?_ ?_
  · exact ((hF.prod finite_univ).subset fun p hp => ⟨hp.1, mem_univ _⟩).image _
  · rintro _ ⟨⟨D, b⟩, ⟨hD, -⟩, rfl⟩ _ ⟨⟨D', b'⟩, ⟨hD', -⟩, rfl⟩ hne
    refine Disjoint.preimage _ ?_
    by_cases hDD : D = D'
    · subst hDD
      exact hAd D hD fun hb => hne (congrArg (fun c => stdSimplex.map f ⁻¹' A D c) hb)
    · have hsub : ∀ D ∈ F, ∀ b, A D b ⊆ D := fun D hD b =>
        (subset_iUnion (A D) b).trans ((hAu D hD).symm.subset.trans inter_subset_left)
      exact (hd hD hD' hDD).mono (hsub D hD b) (hsub D' hD' b')
  · rintro _ ⟨⟨D, b⟩, ⟨hD, hb⟩, rfl⟩
    exact isNormalArc_preimage ha (Checks.NormalDisc.isNormalArc_of_isCornerArc (hA D hD b hb))
  · rw [preimage_comp, ← hu]
    ext x
    constructor
    · rintro ⟨_, ⟨⟨D, b⟩, ⟨hD, -⟩, rfl⟩, hx⟩
      exact ⟨D, hD, ((hAu D hD).symm.subset (mem_iUnion.2 ⟨b, hx⟩)).1⟩
    · rintro ⟨D, hD, hx⟩
      obtain ⟨b, hb⟩ := mem_iUnion.1 ((hAu D hD).subset ⟨hx, map_apply_of_notMem ha x⟩)
      refine ⟨_, ⟨(D, b), ⟨hD, ?_⟩, rfl⟩, hb⟩
      by_contra h1
      rw [hA0 D hD b h1] at hb
      exact hb

/-- The points of the tetrahedron with a given coordinate at a vertex form a triangle that cuts off
this vertex. -/
theorem isNormalDisc_level (i : Fin 4) {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    IsNormalDisc {x | x i = t} := by
  refine ⟨Homeomorph.refl _, fun j => t - if j = i then 1 else 0, fun _ _ => Iff.rfl, fun j => ?_,
    ⟨i, by simpa⟩, ?_, ?_⟩
  · dsimp only
    split_ifs
    exacts [(sub_neg.2 h1).ne, by simpa using h0.ne']
  · obtain ⟨j, hj⟩ := exists_ne i
    exact ⟨j, by simpa [hj]⟩
  · rw [show (⇑(Homeomorph.refl (stdSimplex ℝ (Fin 4)))) = id from rfl, image_id]
    ext x
    have hx : affineValue (fun j => t - if j = i then 1 else 0) x = t - x i := by
      have hs : ∑ j, t * x j = t := by rw [← Finset.mul_sum, stdSimplex.sum_eq_one, mul_one]
      simp only [affineValue, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, if_true]
      exact congrArg (· - x i) hs
    change x i = t ↔ affineValue _ x = 0
    rw [hx, sub_eq_zero, eq_comm]

/-- The pieces of the tetrahedron in countably many parallel planes are the parts of these
planes. -/
theorem connectedComponentIn_planes {V : Set ℝ} (hV : V.Countable) (h01 : V ⊆ Ioo 0 1) {i : Fin 4}
    {x : stdSimplex ℝ (Fin 4)} (hx : x i ∈ V) :
    connectedComponentIn {y : stdSimplex ℝ (Fin 4) | y i ∈ V} x = {y | y i = x i} := by
  have hc : Continuous fun y : stdSimplex ℝ (Fin 4) => y i :=
    (continuous_apply i).comp continuous_subtype_val
  refine Subset.antisymm (fun y hy => ?_) ?_
  · exact Set.Countable.isTotallyDisconnected hV _
      (image_subset_iff.2 (connectedComponentIn_subset {y : stdSimplex ℝ (Fin 4) | y i ∈ V} x))
      (isPreconnected_connectedComponentIn.image _ hc.continuousOn) (mem_image_of_mem _ hy)
      (mem_image_of_mem _ (mem_connectedComponentIn hx))
  · exact (isCompact_and_isPreconnected (isProperDisc_of_piece (Or.inl (isNormalDisc_level i
      (h01 hx).1 (h01 hx).2)))).2.subset_connectedComponentIn rfl
      fun y (hy : y i = x i) => show y i ∈ V from hy ▸ hx

/-- The boundary circle of a properly embedded disc is connected. -/
theorem isPreconnected_inter_simplexBoundary {D : Set (stdSimplex ℝ (Fin 4))}
    (h : Manifold3.IsProperDisc D) : IsPreconnected (D ∩ simplexBoundary) := by
  obtain ⟨f, hf, rfl, hb⟩ := h
  rw [TopManifold.boundary_stdSimplex 3] at hb
  rw [show simplexBoundary = {x : stdSimplex ℝ (Fin 4) | ∃ a, x.1 a = 0} from rfl,
    ← image_preimage_eq_range_inter, hb]
  refine IsPreconnected.image ?_ f hf.continuous.continuousOn
  have hs : IsPreconnected (Metric.sphere (0 : ℂ) 1) :=
    isPreconnected_sphere (by rw [Complex.rank_real_complex]; exact_mod_cast Nat.one_lt_two) 0 1
  refine IsInducing.subtypeVal.isPreconnected_image.1 ?_
  convert hs
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact mem_sphere_zero_iff_norm.2 hw
  · exact fun hz => ⟨⟨z, Metric.sphere_subset_closedBall hz⟩, mem_sphere_zero_iff_norm.1 hz, rfl⟩

/-- A tubed piece is an annulus: its boundary consists of the boundaries of two normal discs, so it
is no disc. -/
theorem not_isProperDisc_of_isTubedPiece {A : Set (stdSimplex ℝ (Fin 4))} (h : IsTubedPiece A) :
    ¬ Manifold3.IsProperDisc A := fun hA => by
  have hconn := isPreconnected_inter_simplexBoundary hA
  obtain ⟨φ, π, c, d, r, hφ, ⟨hcd, hc0, hc1, hd0, hd1, hdisj, hr, -, hin⟩, rfl⟩ := h
  have hab : π 0 ≠ π 1 := π.injective.ne (by decide)
  have hρ : ∀ x ∈ edgeOf (π 0) (π 1), r ^ 2 ≤ tubeRadiusSq π r x := fun x hx => by
    rw [tubeRadiusSq, hx (π 2) (π.injective.ne (by decide)) (π.injective.ne (by decide)),
      hx (π 3) (π.injective.ne (by decide)) (π.injective.ne (by decide))]
    nlinarith
  have hedge : ∀ x ∈ edgeOf (π 0) (π 1), φ x ∈ simplexBoundary := fun x hx =>
    ⟨π 2, (hφ x _).2 (hx _ (π.injective.ne (by decide)) (π.injective.ne (by decide)))⟩
  obtain ⟨x, hx, hxe⟩ := (zero_inter_edgeOf_nonempty_iff (fun i => (hcd i).1) hab).2
    (mul_neg_of_neg_of_pos hc0 hc1)
  obtain ⟨y, hy, hye⟩ := (zero_inter_edgeOf_nonempty_iff (fun i => (hcd i).2) hab).2
    (mul_neg_of_neg_of_pos hd0 hd1)
  have hcover : φ '' tubedModel π c d r ∩ simplexBoundary ⊆
      φ '' {x | affineValue c x = 0} ∪ φ '' {x | affineValue d x = 0} := by
    rintro _ ⟨⟨u, ⟨hu, -⟩ | ⟨hu, hu0⟩, rfl⟩, a, ha⟩
    · exact hu.imp (fun h => ⟨u, h, rfl⟩) fun h => ⟨u, h, rfl⟩
    · have ha' := (hφ u a).1 ha
      obtain ⟨k, rfl⟩ := π.surjective a
      have h0 := hin u hu.le
      fin_cases k
      · exact absurd (mul_pos (h0.1 ha').1 (h0.1 ha').2) hu0.not_gt
      · exact absurd (mul_pos_of_neg_of_neg (h0.2 ha').1 (h0.2 ha').2) hu0.not_gt
      · rw [tubeRadiusSq, show (u : Fin 4 → ℝ) (π 2) = 0 from ha'] at hu
        nlinarith [sq_nonneg ((u : Fin 4 → ℝ) (π 3) - 2 * r)]
      · rw [tubeRadiusSq, show (u : Fin 4 → ℝ) (π 3) = 0 from ha'] at hu
        nlinarith [sq_nonneg ((u : Fin 4 → ℝ) (π 2) - 2 * r)]
  obtain ⟨_, -, ⟨z, hz, rfl⟩, w, hw, hwz⟩ := isPreconnected_closed_iff.1 hconn _ _
    (φ.isClosedMap _ (isClosed_eq (continuous_affineValue c) continuous_const))
    (φ.isClosedMap _ (isClosed_eq (continuous_affineValue d) continuous_const)) hcover
    ⟨φ x, ⟨⟨x, Or.inl ⟨Or.inl hx, hρ x hxe⟩, rfl⟩, hedge x hxe⟩, x, hx, rfl⟩
    ⟨φ y, ⟨⟨y, Or.inl ⟨Or.inr hy, hρ y hye⟩, rfl⟩, hedge y hye⟩, y, hy, rfl⟩
  exact hdisj z hz (φ.injective hwz ▸ hw)

end Published2.NormalPosition
