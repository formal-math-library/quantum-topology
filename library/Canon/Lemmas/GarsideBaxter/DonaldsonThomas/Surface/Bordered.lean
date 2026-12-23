/-
Ideal triangulations without self-folded faces of compact surfaces with boundary.
-/
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Surface.MarkedLift
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Surface.Polygon
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Surface.SelfFolded
import Canon.Lemmas.Manifold.BoundaryLocallyConnected
import Canon.Lemmas.Surface.DiscType
import Canon.Lemmas.Surface.IdealRealization.InteriorEuler
import Canon.Lemmas.Surface.IdealTriangulation.PuncturedBordered
import Canon.Lemmas.Surface.IdealVertex
import Canon.Lemmas.Surface.PlanarSubset
import Canon.Lemmas.Surface.Puncture
import Canon.Lemmas.Surface.TypeBoundary
import Canon.Lemmas.Surface.PuncturedBorderedType

/-!
# Surfaces with boundary and marked points

Let `W` be a compact oriented surface of genus `g` with `b ≥ 1` boundary circles and `P` a finite
set of points with one on every circle, such that `g` and the number of points have sum at least
three, or `W` is an annulus and `P` consists of two points of its boundary.  Then `W ∖ P` has an
ideal triangulation without self-folded faces.

It has some ideal triangulation: the polygons are one triangle subdivided at the other points of
the circle, and the other surfaces come from the classification with marked points.  A
self-folded face of it whose loop is a boundary edge would be the only face; the Euler
characteristic and the number of vertices then leave only the once punctured monogon and the
annulus, and the annulus has two boundary edges.  So the exchanges at the loops remove all the
self-folded faces.

## Main results

* `exists_idealTriangulation_compl_finite`: removing boundary points.
* `exists_idealTriangulation_of_boundary_nonempty`: some triangulation.
* `exists_injective_side_of_boundary_nonempty`: one without self-folded faces.
-/

open Set Topology TopologicalSpace Surface
open scoped Manifold ContDiff

namespace GarsideBaxter.DonaldsonThomas

/-- **Removing boundary points.**  If an open part `U` of a surface has an ideal triangulation,
so has `U` without finitely many boundary points of the surface: at each of them a triangle is
cut into two. -/
theorem exists_idealTriangulation_compl_finite {K : Type*} [TopologicalSpace K] [T2Space K]
    [ChartedSpace (EuclideanHalfSpace 2) K] {U : Opens K} {F E : Type}
    (T : IdealTriangulation U F E) {Z : Set K} (hZ : Z.Finite) (hZU : Z ⊆ U)
    (hZb : Z ⊆ (𝓡∂ 2).boundary K) (V : Opens K) (hV : (V : Set K) = (U : Set K) \ Z) :
    ∃ F₁ E₁ : Type, Nonempty (IdealTriangulation V F₁ E₁) := by
  induction Z, hZ using Set.Finite.induction_on generalizing V with
  | empty =>
    exact ⟨F, E, ⟨T.congr (Homeomorph.setCongr (by rw [hV, sdiff_empty]))⟩⟩
  | @insert z Z' hzZ' hZ' ih =>
    let U' : Opens K := ⟨U \ Z', U.2.sdiff hZ'.isClosed⟩
    obtain ⟨F', E', ⟨T'⟩⟩ := ih (fun x hx => hZU (mem_insert_of_mem z hx))
      (fun x hx => hZb (mem_insert_of_mem z hx)) U' rfl
    let z' : U' := ⟨z, hZU (mem_insert z Z'), hzZ'⟩
    obtain ⟨e, he, hze⟩ := (T'.coe_mem_boundary_iff z').1 (hZb (mem_insert z Z'))
    obtain ⟨⟨f₀, x₀⟩, hp, huniq⟩ := (T'.isBoundaryEdge_iff_existsUnique e).1 he z' hze
    have hx₀ : ∀ g y, T'.faceMap g y = T'.faceMap f₀ x₀ → g = f₀ ∧ y = x₀ := fun g y hgy => by
      have h1 := huniq ⟨g, y⟩ (hgy.trans hp)
      rw [Sigma.mk.injEq] at h1
      exact ⟨h1.1, eq_of_heq h1.2⟩
    let X : Opens U' := ⟨{T'.faceMap f₀ x₀}ᶜ, isOpen_compl_singleton⟩
    have himg : range (fun x : X => ((x : U') : K)) = (V : Set K) := by
      rw [hV]
      ext x
      constructor
      · rintro ⟨y, rfl⟩
        refine ⟨y.1.2.1, ?_⟩
        rintro (h | h)
        · exact y.2 ((Subtype.ext h : y.1 = z').trans hp.symm)
        · exact y.1.2.2 h
      · rintro ⟨hxU, hx⟩
        refine ⟨⟨⟨x, hxU, fun h => hx (mem_insert_of_mem z h)⟩, fun h => ?_⟩, rfl⟩
        exact hx (Or.inl (congrArg Subtype.val
          ((mem_singleton_iff.1 h).trans hp : (⟨x, _⟩ : U') = z')))
    exact ⟨_, _, ⟨(T'.starSubdivision f₀ x₀ hx₀ X rfl).congr
      ((IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal).toHomeomorph.trans
        (Homeomorph.setCongr himg))⟩⟩

variable {W : Type} [TopologicalSpace W] [T2Space W] [CompactSpace W] [ConnectedSpace W]
  [ChartedSpace (EuclideanHalfSpace 2) W] [IsManifold (𝓡∂ 2) ∞ W] {g b : ℕ} {P : Set W}

omit [T2Space W] [CompactSpace W] [ConnectedSpace W] [IsManifold (𝓡∂ 2) ∞ W] in
/-- A surface with boundary circles has a boundary point. -/
theorem boundary_nonempty_of_isOfType (hW : IsOfType W g b 0) (hb : 0 < b) :
    ((𝓡∂ 2).boundary W).Nonempty := by
  rw [nonempty_iff_ne_empty, ← TopManifold.boundary_eq_modelBoundary, Ne,
    hW.topManifold_boundary_eq_empty_iff]
  omega

omit [T2Space W] [CompactSpace W] [ConnectedSpace W] [IsManifold (𝓡∂ 2) ∞ W] in
/-- The interior of a surface of type `(g, b, 0)` without finitely many points is a surface of
genus `g` without boundary, with one puncture for every circle and every point. -/
theorem isOfType_interior_diff (hW : IsOfType W g b 0) (hfin : P.Finite) :
    IsOfType ↥((𝓡∂ 2).interior W \ P) g 0 (b + (P ∩ (𝓡∂ 2).interior W).ncard) := by
  classical
  have hC : (Subtype.val ⁻¹' P : Set ((𝓡∂ 2).interior W)).Finite :=
    hfin.preimage Subtype.val_injective.injOn
  have h := (hW.interior (𝓡∂ 2) finrank_euclideanSpace_fin).compl_finset hC.toFinset
  rw [← ncard_eq_toFinset_card _ hC, ← ncard_image_of_injective _ Subtype.val_injective,
    Subtype.image_preimage_coe, inter_comm, add_zero] at h
  refine h.of_homeomorph
    ((IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal).toHomeomorph.trans
      (Homeomorph.setCongr ?_))
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨y.1.2, fun hy => y.2 (hC.mem_toFinset.2 hy)⟩
  · rintro ⟨hx, hxP⟩
    exact ⟨⟨⟨x, hx⟩, fun h => hxP (hC.mem_toFinset.1 h)⟩, rfl⟩

/-- **Some triangulation.**  A compact surface with boundary, with finitely many points meeting
every circle and at least three of them for a disc with none inside, has an ideal triangulation
of the complement of the points. -/
theorem exists_idealTriangulation_of_boundary_nonempty
    (oW : Manifold.Orientation (𝓡∂ 2) W) (hW : IsOfType W g b 0) (hb : 0 < b) (hfin : P.Finite)
    (hP : ∀ y ∈ (𝓡∂ 2).boundary W,
      (connectedComponentIn ((𝓡∂ 2).boundary W) y ∩ P).Nonempty)
    (hdisc : P ⊆ (𝓡∂ 2).boundary W → g = 0 → b = 1 → 3 ≤ P.ncard) (U : Opens W)
    (hU : (U : Set W) = Pᶜ) :
    ∃ F E : Type, Nonempty (IdealTriangulation U F E) := by
  have hbd := boundary_nonempty_of_isOfType hW hb
  by_cases hPi : (P ∩ (𝓡∂ 2).interior W).Nonempty
  · obtain ⟨F, E, lam, -⟩ :=
      exists_idealTriangulation_isSmooth_compl_of_connected oW hfin hbd hP hPi U hU
    exact ⟨F, E, ⟨lam⟩⟩
  have hPb : P ⊆ (𝓡∂ 2).boundary W := fun x hx => by
    rw [← ModelWithCorners.compl_interior]
    exact fun h => hPi ⟨x, hx, h⟩
  by_cases hd : g = 0 ∧ b = 1
  · -- the polygon: one triangle, cut at the other points of the circle
    obtain ⟨rfl, rfl⟩ := hd
    obtain ⟨B, hBP, hBcard⟩ := exists_subset_card_eq (hdisc hPb rfl rfl)
    have hBfin : B.Finite := hfin.subset hBP
    have := hBfin.to_subtype
    let ι : Fin 3 ≃ B := (Finite.equivFinOfCardEq (by rw [Nat.card_coe_set_eq, hBcard])).symm
    have hp : Function.Injective fun i => (ι i : W) := Subtype.val_injective.comp ι.injective
    obtain ⟨e⟩ := nonempty_homeomorph_of_isOfType hW isOfType_closedBall_complex
    have hnorm : ∀ i, ‖(e (ι i) : ℂ)‖ = 1 := fun i => by
      refine le_antisymm (mem_closedBall_zero_iff.1 (e (ι i)).2) (not_lt.1 fun hlt => ?_)
      have hmem : (ι i : W) ∈ (𝓡∂ 2).boundary W := hPb (hBP (ι i).2)
      rw [boundary_eq_setOf_not_isPlanarAt (𝓡∂ 2) finrank_euclideanSpace_fin] at hmem
      apply hmem
      rw [← isPlanarAt_homeomorph_iff e]
      exact (isPlanarAt_complex _).of_mem_interior
        (mem_interior.2 ⟨_, Metric.ball_subset_closedBall, Metric.isOpen_ball,
          mem_ball_zero_iff.2 hlt⟩)
    obtain ⟨T⟩ := exists_idealTriangulation_compl_three e hp hnorm
    have hrange : range (fun i => (ι i : W)) = B := by
      change range (Subtype.val ∘ ι) = B
      rw [range_comp, ι.surjective.range_eq, image_univ, Subtype.range_coe]
    let U₀ : Opens W := ⟨Bᶜ, hBfin.isClosed.isOpen_compl⟩
    let T₀ : IdealTriangulation U₀ Unit (Fin 3) :=
      T.congr (Homeomorph.setCongr (by rw [hrange]; rfl))
    refine exists_idealTriangulation_compl_finite T₀ (hfin.sdiff (t := B))
      (fun x hx => hx.2) (fun x hx => hPb hx.1) U ?_
    rw [hU]
    ext x
    exact ⟨fun hx => ⟨fun h => hx (hBP h), fun h => hx h.1⟩, fun hx h => hx.2 ⟨h, hx.1⟩⟩
  · obtain ⟨B, hBP, hPB, hB⟩ := exists_marked_subset hP
    have hne : ¬ IsOfType ↥((𝓡∂ 2).interior W \ B) 0 0 1 := fun h => hd <| by
      have hBi : B ∩ (𝓡∂ 2).interior W = ∅ :=
        subset_empty_iff.1 fun x hx => hPi ⟨x, hBP hx.1, hx.2⟩
      have h1 := (isOfType_interior_diff hW (hfin.subset hBP)).eulerCharacteristic_eq_of_punctured
      rw [h.eulerCharacteristic_eq_of_punctured, hBi, ncard_empty] at h1
      push_cast at h1
      constructor <;> omega
    obtain ⟨F, E, lam, -⟩ := exists_idealTriangulation_isSmooth_compl_of_marked_subset oW hfin
      hbd hBP hPB hB hne U hU
    exact ⟨F, E, ⟨lam⟩⟩

/-- **No self-folded face with a boundary loop.** -/
theorem not_isBoundaryEdge_loop (oW : Manifold.Orientation (𝓡∂ 2) W) (hW : IsOfType W g b 0)
    (hb : 0 < b) (hfin : P.Finite)
    (hP : ∀ y ∈ (𝓡∂ 2).boundary W,
      (connectedComponentIn ((𝓡∂ 2).boundary W) y ∩ P).Nonempty)
    (hadm : 3 ≤ g + P.ncard ∨ (g = 0 ∧ b = 2 ∧ P.ncard = 2 ∧ P ⊆ (𝓡∂ 2).boundary W))
    {U : Opens W} (hU : (U : Set W) = Pᶜ) {F E : Type} (T : IdealTriangulation U F E) {f : F}
    {k : Fin 3} (hk : T.side f k = T.side f (k + 1)) :
    ¬ T.IsBoundaryEdge (T.side f (k + 2)) := by
  classical
  intro he
  have := T.finite_faces
  have := T.finite_edges
  have : Fact (SideLeTwo T.side) := ⟨T.side_le_two⟩
  have hint := isOfType_interior_diff hW hfin
  -- the triangulated part is connected
  have := DonaldsonThomas.connectedSpace_compl hW hfin
  have : ConnectedSpace U := (Homeomorph.setCongr hU.symm).surjective.connectedSpace
    (Homeomorph.setCongr hU.symm).continuous
  -- so there is one face, and two edges
  have hL : ∀ q : F × Fin 3, T.side q.1 q.2 = T.side f k → q.1 = f := fun q hq => by
    rcases T.side_le_two (f, k) (f, k + 1) q hk (hk.symm.trans hq.symm) with h | h | h
    · exact absurd (Prod.mk.inj h).2.symm (fin_three_add_one_ne k)
    · exact congrArg Prod.fst h.symm
    · exact congrArg Prod.fst h.symm
  have hstep : ∀ f', FaceLinked T.side f f' → f' = f := by
    rintro f' ⟨j, l, hjl⟩
    rcases fin_three_cases k j with rfl | rfl | rfl
    · exact hL (f', l) hjl.symm
    · exact hL (f', l) (hjl.symm.trans hk.symm)
    · exact congrArg Prod.fst (he.unique (y₁ := (f', l)) (y₂ := (f, k + 2)) hjl.symm rfl)
  have hF : ∀ f', f' = f := fun f' => by
    obtain ⟨s, hs⟩ := T.faceSet_nonempty f
    obtain ⟨t, ht⟩ := T.faceSet_nonempty f'
    have h := T.reflTransGen_faceLinked_of_inter_connectedComponent hs
      ⟨t, ht, by simp [PreconnectedSpace.connectedComponent_eq_univ]⟩
    clear ht
    induction h with
    | refl => rfl
    | tail _ h ih => exact hstep _ (ih ▸ h)
  have hcardF : Nat.card F = 1 := by
    have : Unique F := ⟨⟨f⟩, hF⟩
    exact Nat.card_unique
  have hEL : T.side f (k + 2) ≠ T.side f k := fun h => by
    rcases T.side_le_two (f, k) (f, k + 1) (f, k + 2) hk (hk.symm.trans h.symm) with h' | h' | h'
    · exact fin_three_add_one_ne k (Prod.mk.inj h').2.symm
    · exact fin_three_add_two_ne_add_one k (Prod.mk.inj h').2.symm
    · exact fin_three_add_two_ne k (Prod.mk.inj h').2.symm
  have hcardE : Nat.card E = 2 := by
    refine Nat.card_eq_two_iff.2 ⟨T.side f (k + 2), T.side f k, hEL, eq_univ_of_forall fun e => ?_⟩
    obtain ⟨f', j, rfl⟩ := T.side_surjective e
    obtain rfl := hF f'
    rcases fin_three_cases k j with rfl | rfl | rfl
    exacts [Or.inr rfl, Or.inr hk.symm, Or.inl rfl]
  -- the Euler characteristic
  have hbd : (𝓡∂ 2).boundary W ∩ U = Subtype.val '' T.edgeSet (T.side f (k + 2)) := by
    ext x
    constructor
    · rintro ⟨hx, hxU⟩
      obtain ⟨e, hbe, hxe⟩ := (T.coe_mem_boundary_iff ⟨x, hxU⟩).1 hx
      suffices e = T.side f (k + 2) from ⟨⟨x, hxU⟩, this ▸ hxe, rfl⟩
      obtain ⟨f', j, rfl⟩ := T.side_surjective e
      obtain rfl := hF f'
      rcases fin_three_cases k j with rfl | rfl | rfl
      · exact absurd (Prod.mk.inj (hbe.unique (y₁ := (f', j)) (y₂ := (f', j + 1)) rfl hk.symm)).2
          (fin_three_add_one_ne j).symm
      · exact absurd (Prod.mk.inj (hbe.unique (y₁ := (f', k)) (y₂ := (f', k + 1)) hk rfl)).2
          (fin_three_add_one_ne k).symm
      · rfl
    · rintro ⟨y, hy, rfl⟩
      exact ⟨(T.coe_mem_boundary_iff y).2 ⟨_, he, hy⟩, y.2⟩
  have hj : IsEmbedding fun z : (𝓡∂ 2).interior (IdealRealization T.side) =>
      ((T.toHomeomorph z : U) : W) :=
    IsEmbedding.subtypeVal.comp (T.toHomeomorph.isEmbedding.comp IsEmbedding.subtypeVal)
  have hjr : range (fun z : (𝓡∂ 2).interior (IdealRealization T.side) =>
      ((T.toHomeomorph z : U) : W)) = (𝓡∂ 2).interior W \ P := by
    have hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      have hz : IsPlanarAt z.1 := (isPlanarAt_iff_isInteriorPoint (𝓡∂ 2) hE).2 z.2
      refine ⟨(isPlanarAt_iff_isInteriorPoint (𝓡∂ 2) hE).1 ?_,
        fun hP' => (Set.ext_iff.1 hU _).1 (T.toHomeomorph z).2 hP'⟩
      exact hz.map (U.2.isOpenEmbedding_subtypeVal.comp T.toHomeomorph.isOpenEmbedding)
    · rintro ⟨hx, hxP⟩
      have hxU : x ∈ U := (Set.ext_iff.1 hU x).2 hxP
      refine ⟨⟨T.toHomeomorph.symm ⟨x, hxU⟩, ?_⟩, by simp⟩
      refine (isPlanarAt_iff_isInteriorPoint (𝓡∂ 2) hE).1 ?_
      rw [isPlanarAt_homeomorph_iff, ← isPlanarAt_subtype_iff U.2]
      exact (isPlanarAt_iff_isInteriorPoint (𝓡∂ 2) hE).2 hx
  have hcount := IdealRealization.two_mul_add_card_of_isOfType_interior T.side_surjective
    (hint.of_homeomorph (hj.toHomeomorph.trans (Homeomorph.setCongr hjr)).symm)
  rw [hcardF, hcardE] at hcount
  -- at most two vertices
  have hV : P.ncard ≤ 2 := by
    have hP' := IdealRealization.ncard_eq_card_quot_cornerGlued (side := T.side) T.side_le_two hfin
      (U.2.isOpenEmbedding_subtypeVal.comp T.toHomeomorph.isOpenEmbedding)
      (by
        rw [range_comp, T.toHomeomorph.surjective.range_eq, image_univ, Subtype.range_coe]
        exact hU)
    rw [hP']
    refine (Nat.card_le_card_of_surjective
      (fun c : Bool => Quot.mk (CornerGlued T.side) (f, if c then k else k + 1)) ?_).trans
      (by simp)
    rintro ⟨f', j⟩
    obtain rfl := hF f'
    rcases fin_three_cases k j with rfl | rfl | rfl
    · exact ⟨true, rfl⟩
    · exact ⟨false, rfl⟩
    · refine ⟨true, Quot.sound ⟨?_, ?_⟩⟩
      · intro h
        exact fin_three_add_one_ne k (((Prod.mk.inj h).2.trans (by fin_cases k <;> rfl)).symm)
      · exact hk.trans (congrArg (T.side f') (by fin_cases k <;> rfl))
  -- only the annulus is left, and it has two boundary edges
  obtain ⟨hg, hb2, hPi⟩ : g = 0 ∧ b = 2 ∧ (P ∩ (𝓡∂ 2).interior W).ncard = 0 := by
    rcases hadm with h | ⟨-, h, -, -⟩
    · omega
    · omega
  subst hg hb2
  obtain ⟨B, hBP, -, hB⟩ := exists_marked_subset hP
  have hBfin := hfin.subset hBP
  obtain ⟨g', hg'⟩ := exists_isOfType_interior_diff_of_marked oW hBfin hB
  have hBi : (B ∩ (𝓡∂ 2).interior W).ncard = 0 :=
    Nat.le_zero.1 (hPi ▸ ncard_le_ncard (inter_subset_inter_left _ hBP)
      (hfin.subset inter_subset_left))
  have h1 := hg'.eulerCharacteristic_eq_of_punctured
  rw [(isOfType_interior_diff hW hBfin).eulerCharacteristic_eq_of_punctured, hBi] at h1
  push_cast at h1
  obtain ⟨y, hy⟩ := boundary_nonempty_of_isOfType hW hb
  have hBpos : 0 < B.ncard := (ncard_pos hBfin).2 ⟨_, (hB y hy).exists.choose_spec.2⟩
  have hB2 : B.ncard = 2 := by omega
  obtain ⟨p, q, hpq, rfl⟩ := ncard_eq_two.1 hB2
  have hBb : ∀ x ∈ ({p, q} : Set W), x ∈ (𝓡∂ 2).boundary W := fun x hx => by
    rw [← ModelWithCorners.compl_interior]
    exact fun hi => (ncard_ne_zero_of_mem (s := P ∩ (𝓡∂ 2).interior W) ⟨hBP hx, hi⟩
      (hfin.subset inter_subset_left)) hPi
  -- the edge lies in one circle, and each circle has a point of it
  have hedge : IsPreconnected ((𝓡∂ 2).boundary W ∩ U) := by
    rw [hbd]
    exact ((T.isConnected_edgeSet _).image _ continuous_subtype_val.continuousOn).isPreconnected
  have hmeet : ∀ x ∈ (𝓡∂ 2).boundary W,
      ∃ z ∈ connectedComponentIn ((𝓡∂ 2).boundary W) x, z ∈ U := fun x hx => by
    by_contra h
    push Not at h
    obtain ⟨V, hVo, hxV, hV⟩ := mem_nhdsWithin.1
      (Manifold.connectedComponentIn_boundary_mem_nhdsWithin (mem_connectedComponentIn hx))
    have hinf := infinite_boundary_of_mem (K := (⟨V, hVo⟩ : Opens W)) (y := ⟨x, hxV⟩)
      (by rw [ModelWithCorners.boundary_open]; exact hx)
    refine ((hinf.image Subtype.val_injective.injOn).mono fun z hz' => ?_) hfin
    obtain ⟨w, hw, rfl⟩ := hz'
    rw [ModelWithCorners.boundary_open] at hw
    have hz := hV ⟨w.2, hw⟩
    by_contra hzP
    exact h _ hz (hU.symm ▸ hzP : _ ∈ (U : Set W))
  obtain ⟨z, hz, hzU⟩ := hmeet p (hBb p (mem_insert _ _))
  obtain ⟨z', hz', hzU'⟩ := hmeet q (hBb q (mem_insert_of_mem _ rfl))
  have hzz' : z' ∈ connectedComponentIn ((𝓡∂ 2).boundary W) z :=
    (hedge.subset_connectedComponentIn ⟨connectedComponentIn_subset _ _ hz, hzU⟩
      inter_subset_left) ⟨connectedComponentIn_subset _ _ hz', hzU'⟩
  have hsame : connectedComponentIn ((𝓡∂ 2).boundary W) q =
      connectedComponentIn ((𝓡∂ 2).boundary W) p := by
    rw [connectedComponentIn_eq hz', connectedComponentIn_eq hz, connectedComponentIn_eq hzz']
  exact hpq ((hB p (hBb p (mem_insert _ _))).unique
    ⟨mem_connectedComponentIn (hBb p (mem_insert _ _)), mem_insert _ _⟩
    ⟨hsame ▸ mem_connectedComponentIn (hBb q (mem_insert_of_mem _ rfl)), mem_insert_of_mem _ rfl⟩)

/-- **Triangulations without self-folded faces of surfaces with boundary.** -/
theorem exists_injective_side_of_boundary_nonempty
    (oW : Manifold.Orientation (𝓡∂ 2) W) (hW : IsOfType W g b 0) (hb : 0 < b) (hfin : P.Finite)
    (hP : ∀ y ∈ (𝓡∂ 2).boundary W,
      (connectedComponentIn ((𝓡∂ 2).boundary W) y ∩ P).Nonempty)
    (hadm : 3 ≤ g + P.ncard ∨ (g = 0 ∧ b = 2 ∧ P.ncard = 2 ∧ P ⊆ (𝓡∂ 2).boundary W))
    (U : Opens W) (hU : (U : Set W) = Pᶜ) :
    ∃ (F E : Type) (T : IdealTriangulation U F E), ∀ f, Function.Injective (T.side f) := by
  obtain ⟨F, E, ⟨T⟩⟩ := exists_idealTriangulation_of_boundary_nonempty oW hW hb hfin hP
    (fun _ hg hb1 => hadm.elim (fun h => by omega) fun h => by omega) U hU
  obtain ⟨T', hT'⟩ := exists_injective_side T
    fun T' f k hk => not_isBoundaryEdge_loop oW hW hb hfin hP hadm hU T' hk
  exact ⟨F, E, T', hT'⟩

end GarsideBaxter.DonaldsonThomas
