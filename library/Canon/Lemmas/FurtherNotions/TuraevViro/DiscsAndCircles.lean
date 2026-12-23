/-
The discs of a triangulated surface correspond to its boundary circles.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.BordismTriangulation.RelativeFields.Circles

/-!
# One disc on every circle

The sides of the discs of a triangulated surface cover its boundary circles.  The sides of one disc
follow one another and sides of different discs are disjoint, so every circle carries exactly one
disc and, with it, exactly one marked point.

## Main results

* `FurtherNotions.SurfaceCircles.bijective_mk_marked`: every boundary circle carries exactly one marked
  point.
-/

open Set Function Topology BordismB TuraevViro
open PreAbstractSimplicialComplex AbstractSimplicialComplex ShortProofs.TuraevViroExtended
open scoped Manifold

noncomputable section

namespace FurtherNotions.SurfaceCircles

variable {N : ClosedOrientedManifold 1} {reversed : Bool} {ι : Type} {p : ι → N.carrier}
  {S : BordismB (ClosedOrientedManifold.empty 1) N} (T : SurfaceTriangulation reversed S p)

/-- The inclusion of the outgoing end is an embedding. -/
theorem isClosedEmbedding_outEnd (S : BordismB (ClosedOrientedManifold.empty 1) N) :
    IsClosedEmbedding fun y : N.carrier =>
      S.outCollar ((⟨0, le_rfl⟩ : EuclideanHalfSpace 1), y) :=
  (S.isLocalDiffeomorph_outCollar.contMDiff.continuous.comp
    (continuous_const.prodMk continuous_id)).isClosedEmbedding
      fun _ _ h => (Prod.ext_iff.1 (S.injective_outCollar h)).2

/-- The points of the circles on an edge. -/
def edgePoints (d : T.triangulation.complex.toPreAbstractSimplicialComplex.Dart) :
    Set N.carrier :=
  (fun y => S.outCollar ((⟨0, le_rfl⟩ : EuclideanHalfSpace 1), y)) ⁻¹'
    T.triangulation.simplex {d.1.1, d.1.2}

/-- The points of the circles on an edge form a closed set. -/
theorem isClosed_edgePoints (d) : IsClosed (edgePoints T d) :=
  (T.triangulation.toHomeomorph.isClosedMap _
    ((isClosed_closedFace _).preimage continuous_subtype_val)).preimage
      (isClosedEmbedding_outEnd S).continuous

/-- A side of a disc is an arc of the circles. -/
theorem isPreconnected_edgePoints {d} {j : ι} (hd : T.closure.face d = Sum.inr j) :
    IsPreconnected (edgePoints T d) := by
  classical
  have hsub : closedFace {d.1.1, d.1.2} ⊆ T.triangulation.complex.stdRealization :=
    fun x hx => mem_iUnion₂.2 ⟨_, d.2.2, hx⟩
  rw [← (isClosedEmbedding_outEnd S).isInducing.isPreconnected_image, edgePoints,
    image_preimage_eq_of_subset]
  · refine IsPreconnected.image ?_ _ T.triangulation.toHomeomorph.continuous.continuousOn
    rw [← IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe,
      inter_eq_right.2 hsub]
    exact (convex_closedFace _).isPreconnected
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, _, hy⟩ := exists_isCirclePoint_of_onCircles
      ((onCircles_pair_iff d).2 (Or.inl ⟨j, hd⟩)) ⟨x.1, hx.1⟩ hx.2
    exact ⟨y, hy.symm⟩

section Sides

variable {n : ℕ} {κ : Type} {K : PreAbstractSimplicialComplex (Fin n)} {P : Set (Fin 3 → Fin n)}
  {v : κ → Fin n} (D : DiscClosure K P v)

/-- The next side of a 2-cell starts where a side ends. -/
theorem next_side_start (d : K.Dart) : ((D.rot⁻¹ * Dart.flip K) d).1.1 = d.1.2 :=
  (D.vert_eq_iff _ d.swap).2 ⟨1, by simp [Dart.flip_apply]⟩

/-- The next side belongs to the same 2-cell. -/
theorem face_next_side (d : K.Dart) : D.face ((D.rot⁻¹ * Dart.flip K) d) = D.face d :=
  ((D.face_eq_iff _ _).2 ⟨1, by simp⟩).symm

/-- Every vertex of a side of a disc starts a side of it. -/
theorem exists_side_start {d : K.Dart} {w : Fin n} (hw : w = d.1.1 ∨ w = d.1.2) :
    ∃ e, D.face e = D.face d ∧ e.1.1 = w := by
  rcases hw with rfl | rfl
  exacts [⟨d, rfl, rfl⟩, ⟨_, face_next_side D d, next_side_start D d⟩]

end Sides

/-- Sides of different discs have no point in common. -/
theorem eq_of_mem_edgePoints {d d'} {i j : ι} (hd : T.closure.face d = Sum.inr i)
    (hd' : T.closure.face d' = Sum.inr j) {y : N.carrier} (hy : y ∈ edgePoints T d)
    (hy' : y ∈ edgePoints T d') : i = j := by
  obtain ⟨x, hx, he⟩ := hy
  obtain ⟨x', hx', he'⟩ := hy'
  obtain rfl := T.triangulation.toHomeomorph.injective (he.trans he'.symm)
  obtain ⟨w, hw⟩ : ∃ w, x.1 w ≠ 0 := by
    by_contra! h
    exact one_ne_zero (hx.1.2.symm.trans (Finset.sum_eq_zero fun w _ => h w))
  have h1 : w = d.1.1 ∨ w = d.1.2 := by
    by_contra h
    exact hw (hx.2 w (by simpa using h))
  have h2 : w = d'.1.1 ∨ w = d'.1.2 := by
    by_contra h
    exact hw (hx'.2 w (by simpa using h))
  obtain ⟨e, he, hew⟩ := exists_side_start T.closure h1
  obtain ⟨e', he', hew'⟩ := exists_side_start T.closure h2
  obtain rfl := T.closure.disc_vertex_inj e e' i j (he.trans hd) (he'.trans hd')
    (hew.trans hew'.symm)
  exact Sum.inr_injective ((he.trans hd).symm.trans (he'.trans hd'))

/-- Every point of the circles lies on a side of a disc. -/
theorem exists_mem_edgePoints (y : N.carrier) :
    ∃ j d, T.closure.face d = Sum.inr j ∧ y ∈ edgePoints T d := by
  classical
  obtain ⟨x, hx⟩ := T.exists_isCirclePoint y
  set a := Finset.univ.filter fun w => 0 < (x : Fin T.triangulation.numVertices → ℝ) w
  have ha : ∀ w, w ∉ a → (x : Fin T.triangulation.numVertices → ℝ) w = 0 := fun w hw =>
    le_antisymm (not_lt.1 fun h => hw (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)) (x.2.1 w)
  have hc : T.OnCircles a := ⟨x, y, hx, fun w hw => (Finset.mem_filter.1 hw).2⟩
  have hf : a ∈ T.triangulation.faces := by
    obtain ⟨hm, -⟩ := hx
    obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.1 hm
    refine T.triangulation.down_closed s hs a (fun w hw => ?_) ?_
    · by_contra h
      exact (Finset.mem_filter.1 hw).2.ne' (hxs.2 w h)
    · by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      exact one_ne_zero (x.2.2.symm.trans (Finset.sum_eq_zero fun w _ => ha w (by simp [h])))
  obtain ⟨j, d, hd, hsub⟩ := exists_discDart_of_onCircles hf hc
  obtain ⟨hm, he⟩ := hx
  exact ⟨j, d, hd, ⟨_, hm⟩, ⟨x.2, fun w hw => ha w fun h => hw (hsub h)⟩, he⟩

/-- The marked point of a disc lies on its first side. -/
theorem marked_mem_edgePoints (j : ι) : p j ∈ edgePoints T (T.closure.discBase j) := by
  obtain ⟨x, hx, he⟩ := (T.simplex_marked j).symm.subset (mem_singleton _)
  exact ⟨x, ⟨hx.1, fun w hw => hx.2 w fun h => hw (Finset.mem_insert.2
    (Or.inl ((Finset.mem_singleton.1 h).trans (T.closure.vert_discBase j).symm)))⟩, he⟩

/-- Consecutive sides of a disc have a point of the circles in common. -/
theorem exists_mem_edgePoints_next
    {d : T.triangulation.complex.toPreAbstractSimplicialComplex.Dart} {j : ι}
    (hd : T.closure.face d = Sum.inr j) : ∃ y, y ∈ edgePoints T d ∧
      y ∈ edgePoints T ((T.closure.rot⁻¹ *
        Dart.flip T.triangulation.complex.toPreAbstractSimplicialComplex) d) := by
  classical
  have hc : T.OnCircles {d.1.1, d.1.2} := (onCircles_pair_iff d).2 (Or.inl ⟨j, hd⟩)
  obtain ⟨y, hm, he⟩ := exists_isCirclePoint_of_onCircles hc (stdSimplex.vertex d.1.2)
    fun w hw => Pi.single_eq_of_ne (fun h => hw (by simp [h])) _
  have hv : ∀ a : Finset (Fin T.triangulation.numVertices), d.1.2 ∈ a →
      ((stdSimplex.vertex d.1.2 : stdSimplex ℝ (Fin T.triangulation.numVertices)) :
        Fin T.triangulation.numVertices → ℝ) ∈ closedFace a := fun a ha =>
    ⟨(stdSimplex.vertex d.1.2 : stdSimplex ℝ (Fin T.triangulation.numVertices)).2,
      fun w hw => Pi.single_eq_of_ne (fun h => hw (by rwa [h])) _⟩
  exact ⟨y, ⟨⟨_, hm⟩, hv _ (by simp), he⟩,
    ⟨⟨_, hm⟩, hv _ (Finset.mem_insert.2 (Or.inl (next_side_start T.closure d).symm)), he⟩⟩

include T in
/-- **The discs are in bijection with the circles**: every connected component of the outgoing end
carries exactly one marked point. -/
theorem bijective_mk_marked : Bijective fun j : ι => ConnectedComponents.mk (p j) := by
  classical
  have : Finite ι := Finite.of_injective T.closure.discBase fun i j h => Sum.inr_injective
    ((T.closure.face_discBase i).symm.trans ((congrArg _ h).trans (T.closure.face_discBase j)))
  constructor
  · intro i j hij
    -- the points on the sides of one disc are open and closed
    let A : ι → Set N.carrier := fun j => ⋃ d ∈ {d | T.closure.face d = Sum.inr j}, edgePoints T d
    have hA : ∀ j, IsClosed (A j) := fun j =>
      (toFinite _).isClosed_biUnion fun d _ => isClosed_edgePoints T d
    have hcompl : (A i)ᶜ = ⋃ j ∈ {j | j ≠ i}, A j := by
      ext y
      simp only [A, mem_compl_iff, mem_iUnion₂, not_exists]
      refine ⟨fun h => ?_, ?_⟩
      · obtain ⟨j, d, hd, hy⟩ := exists_mem_edgePoints T y
        exact ⟨j, fun e => h d (hd.trans (congrArg _ e)) hy, d, hd, hy⟩
      · rintro ⟨j, hj, d, hd, hy⟩ d' hd' hy'
        exact hj (eq_of_mem_edgePoints T hd hd' hy hy')
    have hclopen : IsClopen (A i) :=
      ⟨hA i, isClosed_compl_iff.1 (hcompl ▸ (toFinite _).isClosed_biUnion fun j _ => hA j)⟩
    have hj : p j ∈ A i := hclopen.connectedComponent_subset
      (mem_iUnion₂.2 ⟨_, T.closure.face_discBase i, marked_mem_edgePoints T i⟩)
      (ConnectedComponents.coe_eq_coe'.1 hij.symm)
    obtain ⟨d, hd, hy⟩ := mem_iUnion₂.1 hj
    exact eq_of_mem_edgePoints T hd (T.closure.face_discBase j) hy (marked_mem_edgePoints T j)
  · intro c
    obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe c
    obtain ⟨j, d, hd, hy⟩ := exists_mem_edgePoints T y
    obtain ⟨k, rfl⟩ := ((T.closure.face_eq_iff _ _).1
      ((T.closure.face_discBase j).trans hd.symm)).exists_nat_pow_eq
    clear hd
    refine ⟨j, ?_⟩
    have hface : ∀ k : ℕ, T.closure.face (((T.closure.rot⁻¹ *
        Dart.flip T.triangulation.complex.toPreAbstractSimplicialComplex) ^ k)
          (T.closure.discBase j)) = Sum.inr j := by
      intro k
      induction k with
      | zero => exact T.closure.face_discBase j
      | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, face_next_side, ih]
    induction k generalizing y with
    | zero =>
      exact ConnectedComponents.coe_eq_coe'.2 ((isPreconnected_edgePoints T
        (T.closure.face_discBase j)).subset_connectedComponent hy (marked_mem_edgePoints T j))
    | succ k ih =>
      obtain ⟨z, hz, hz'⟩ := exists_mem_edgePoints_next T (hface k)
      refine (ih z hz).trans (ConnectedComponents.coe_eq_coe'.2
        ((isPreconnected_edgePoints T (hface (k + 1))).subset_connectedComponent hy ?_))
      rwa [pow_succ', Equiv.Perm.mul_apply]

end FurtherNotions.SurfaceCircles
