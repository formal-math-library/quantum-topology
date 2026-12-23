/-
Fine triangulations of cut-open surfaces.
-/
import Canon.Lemmas.HandleCalculus.LineField.Proofs.SheetChart
import Canon.Other.Proofs.Lemmas.Manifold.PL.SingularDisc
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Setting.Boundary
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Trees.Pieces

/-!
# Fine triangulations

A cut-open surface covered by finitely many sheet charts has a triangulation in which the faces
meeting the closed star of each vertex lie in one chart, with the coordinate in the sheet affine on
each of them, in which given interior points are vertices apart from each other and from the
boundary, and in which a face on boundary vertices is a boundary face.  An edge of a surface lies
in two triangles, or in one if it is a boundary edge.

## Main results

* `HandleCalculus.LineField.exists_fineTriangulation`: the triangulation.
* `HandleCalculus.LineField.ncard_triangles_boundary`,
  `HandleCalculus.LineField.ncard_triangles_interior`: the triangles at an edge.
-/

noncomputable section

open Set Metric Filter Topology Geometry Geometry.SimplicialComplex Canon Canon.Ends
open StandardSimplex (verts)

namespace HandleCalculus.LineField

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V] [DecidableEq V]
  [FiniteDimensional ℝ V]
  {W : SimplicialComplex ℝ E} {ω : W.Orientation 4} {X : Set E} {x₀ : E}
  {C : SimplicialComplex ℝ V} {f : V → E} {g : (Fin 4 → ℝ) → E} {κ : Fin 3} {O : Set E} {N : Set V}

/-- The coordinate in the sheet is piecewise affine. -/
theorem IsSheetChart.isPiecewiseAffineOn_param (hc : IsSheetChart ω X C f g κ O N)
    (h : IsCutSurface X (regionAt X x₀) C f) : IsPiecewiseAffineOn (sheetParam g f) N := by
  let P : (Fin 4 → ℝ) →L[ℝ] ℂ := Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp
    ((ContinuousLinearMap.proj (0 : Fin 4)).prod (ContinuousLinearMap.proj (1 : Fin 4)))
  have hP : ∀ q, P q = planeCoord q := fun q => by
    apply Complex.ext <;> simp [P, planeCoord]
  have hg := hc.patch.isPositive.1
  have hinv : IsPiecewiseAffineOn (cubeCoord g) (g '' Icc (-1) 1) :=
    Shadow.isPiecewiseAffineOn_invFunOn (isCompactPolyhedron_Icc _ _)
      (Shadow.isPiecewiseAffineOn_of_isPLEmbeddingOn hg) hg.1
  have hf : IsPiecewiseAffineOn f N :=
    (TetrahedralGluing.isPiecewiseAffineOn_of_isPLMap h.isPL fun _ => rfl).mono hc.subset
  refine ((Canon.isPiecewiseAffineOn_continuousAffineMap P.toContinuousAffineMap univ).comp
    (hinv.comp hf fun z hz => hc.patch.inter_subset_image
      ⟨(hc.mem z hz).1.1, hc.patch.subset (hc.mem z hz).1.2⟩) (mapsTo_univ _ _)).congr
    fun z _ => ?_
  simp [sheetParam, hP]

/-- The triangles at an edge are the edge with the points of its link. -/
theorem ncard_triangles_eq {K : SimplicialComplex ℝ V} (hK : K.IsCombinatorialManifoldWithBoundary 2)
    {e : Finset V} (he : e ∈ K.faces) (he2 : e.card = 2) :
    {w | w ∈ K.faces ∧ e ⊆ w ∧ w.card = 3}.ncard ∈ Icc 1 2 := by
  classical
  have hlink := isCombinatorialSphere_or_ball_link_face hK he (k := 0) (by omega)
  have hL := finite_link hK.1 e
  set A : Set V := {x | x ∉ e ∧ insert x e ∈ K.faces}
  have hAL : ∀ x ∈ A, x ∈ (K.link e).space := fun x hx => by
    refine (K.link e).convexHull_subset_space (s := {x})
      ⟨K.down_closed hx.2 (by simp) (Finset.singleton_nonempty x),
        Finset.disjoint_singleton_right.2 hx.1, ?_⟩ (subset_convexHull ℝ _ (by simp))
    rw [Finset.union_comm, ← Finset.insert_eq]
    exact hx.2
  have hA2 : A.Finite ∧ A.ncard ≤ 2 := by
    have key : ∀ {n : ℕ} (L : SimplicialComplex ℝ (Fin n → ℝ)) (f : V → Fin n → ℝ),
        IsPiecewiseAffineBijOn f (K.link e).space L.space →
        ∀ s : Finset (Fin n → ℝ), L.space ⊆ s → s.card ≤ 2 → A.Finite ∧ A.ncard ≤ 2 :=
      fun L f hf s hs hs2 => by
        have hmaps : MapsTo f A s := fun x hx => hs (hf.bijOn.mapsTo (hAL x hx))
        have hinj : InjOn f A := hf.bijOn.injOn.mono hAL
        exact ⟨Finite.of_injOn hmaps hinj s.finite_toSet,
          (ncard_le_ncard_of_injOn f hmaps hinj s.finite_toSet).trans
            ((ncard_coe_finset s).trans_le hs2)⟩
    rcases hlink with h | h
    · obtain ⟨φ, hφ⟩ := (isCombinatorialSphere_iff hL).1 h
      refine key _ φ hφ (verts 1) (iUnion₂_subset fun t ht => ?_) (card_verts 1).le
      obtain ⟨u, rfl⟩ := Finset.card_eq_one.1 (le_antisymm (Nat.le_of_lt_succ (lt_of_lt_of_le
        (Finset.card_lt_card (ht.2.1.ssubset_of_ne ht.2.2)) (card_verts 1).le)) ht.1.card_pos)
      simpa using Finset.singleton_subset_iff.1 ht.2.1
    · obtain ⟨φ, hφ⟩ := (isCombinatorialBall_iff hL).1 h
      refine key _ φ hφ (verts 0) (iUnion₂_subset fun t ht => ?_) ((card_verts 0).le.trans one_le_two)
      obtain ⟨u, rfl⟩ := Finset.card_eq_one.1 (le_antisymm
        ((Finset.card_le_card ht.2).trans (card_verts 0).le) ht.1.card_pos)
      simpa using Finset.singleton_subset_iff.1 ht.2
  have himg : {w | w ∈ K.faces ∧ e ⊆ w ∧ w.card = 3} = (fun x => insert x e) '' A := by
    ext w
    constructor
    · rintro ⟨hw, hew, hw3⟩
      obtain ⟨x, hxw, hxe⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (show e.card < w.card by omega)
      have heq : insert x e = w := Finset.eq_of_subset_of_card_le
        (Finset.insert_subset hxw hew) (by rw [Finset.card_insert_of_notMem hxe]; omega)
      exact ⟨x, ⟨hxe, heq ▸ hw⟩, heq⟩
    · rintro ⟨x, ⟨hxe, hx⟩, rfl⟩
      exact ⟨hx, Finset.subset_insert _ _, by rw [Finset.card_insert_of_notMem hxe]; omega⟩
  obtain ⟨t, ht, het, htc⟩ := exists_topFace (m := 1) hK he
  refine ⟨(ncard_pos (hK.1.subset fun w hw => hw.1)).2 ⟨t, ht, het, htc⟩, ?_⟩
  rw [himg]
  exact (ncard_image_le hA2.1).trans hA2.2

omit [DecidableEq V] [FiniteDimensional ℝ V] in
/-- A boundary edge is in one triangle. -/
theorem ncard_triangles_boundary {K : SimplicialComplex ℝ V} {e : Finset V} (he2 : e.card = 2)
    (he : e ∈ (K.boundary 2).faces) : {w | w ∈ K.faces ∧ e ⊆ w ∧ w.card = 3}.ncard = 1 := by
  obtain ⟨-, r, -, her, hr2, w, hw, huniq⟩ := he
  obtain rfl : e = r := Finset.eq_of_subset_of_card_le her (by omega)
  exact ncard_eq_one.2 ⟨w, eq_singleton_iff_unique_mem.2 ⟨hw, huniq⟩⟩

/-- Another edge is in two triangles. -/
theorem ncard_triangles_interior {K : SimplicialComplex ℝ V}
    (hK : K.IsCombinatorialManifoldWithBoundary 2) {e : Finset V} (he : e ∈ K.faces)
    (he2 : e.card = 2) (hb : e ∉ (K.boundary 2).faces) :
    {w | w ∈ K.faces ∧ e ⊆ w ∧ w.card = 3}.ncard = 2 := by
  obtain ⟨h1, h2⟩ := ncard_triangles_eq hK he he2
  refine le_antisymm h2 (h1.lt_of_ne fun h => hb ?_)
  obtain ⟨w, hw⟩ := ncard_eq_one.1 h.symm
  exact ⟨he, e, he, subset_rfl, he2, w, eq_singleton_iff_unique_mem.1 hw⟩

variable {ι : Type*} [Finite ι] {gs : ι → (Fin 4 → ℝ) → E} {κs : ι → Fin 3} {Os : ι → Set E}
  {Ns : ι → Set V}

/-- **Fine triangulations.**  A cut-open surface covered by finitely many sheet charts has a
triangulation in which given interior points are vertices apart, faces on boundary vertices are
boundary faces and, for each vertex, the faces meeting its closed star lie in one chart, with the
coordinate affine on them. -/
theorem exists_fineTriangulation (h : IsCutSurface X (regionAt X x₀) C f)
    (hc : ∀ i, IsSheetChart ω X C f (gs i) (κs i) (Os i) (Ns i)) (hcov : C.space ⊆ ⋃ i, Ns i)
    (S : Finset V) (hS : ↑S ⊆ C.space \ (C.boundary 2).space) :
    ∃ K : SimplicialComplex ℝ V, K.IsCombinatorialManifoldWithBoundary 2 ∧ IsSubdivision K C ∧
      (K.boundary 2).space = (C.boundary 2).space ∧ (∀ x ∈ S, {x} ∈ K.faces) ∧
      (∀ t ∈ K.faces, ∀ x ∈ t, x ∈ S → ∀ y ∈ t,
        (y ∈ S → y = x) ∧ y ∉ (C.boundary 2).space) ∧
      (∀ t ∈ K.faces, (∀ y ∈ t, y ∈ (C.boundary 2).space) → t ∈ (K.boundary 2).faces) ∧
      ∀ v, {v} ∈ K.faces → ∃ i, ∀ t ∈ K.faces, v ∈ t → ∀ w ∈ t, ∀ s ∈ K.faces, w ∈ s →
        convexHull ℝ (s : Set V) ⊆ Ns i ∧
          ∃ a : V →ᴬ[ℝ] ℂ, EqOn (sheetParam (gs i) f) a (convexHull ℝ (s : Set V)) := by
  classical
  -- charts round small balls
  have hpt : ∀ z : C.space, ∃ U : Set V, IsOpen U ∧ ↑z ∈ U ∧ ∃ i, U ∩ C.space ⊆ Ns i :=
    fun ⟨z, hz⟩ => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov hz)
      obtain ⟨U, hU, hzU, hsub⟩ := mem_nhdsWithin.1 ((hc i).mem_nhds z hi)
      exact ⟨U, hU, hzU, i, hsub⟩
  choose U hU hzU j hj using hpt
  obtain ⟨δ, hδ, hδU⟩ := lebesgue_number_lemma_of_metric h.isCompact_space hU
    fun z hz => mem_iUnion.2 ⟨⟨z, hz⟩, hzU _⟩
  obtain ⟨K₀, hK₀, hsub₀, hmesh⟩ := exists_isSubdivision_dist_le h.manifold.1
    (show (0 : ℝ) < δ / 4 by linarith)
  -- the parts of the complex in each chart
  let Q : ι → SimplicialComplex ℝ V := fun i =>
    { faces := {t | t ∈ K₀.faces ∧ convexHull ℝ (t : Set V) ⊆ Ns i}
      isRelLowerSet_faces := fun t ht => ⟨K₀.nonempty_of_mem_faces ht.1, fun u hut hu =>
        ⟨K₀.down_closed ht.1 hut hu, (convexHull_mono (Finset.coe_subset.2 hut)).trans ht.2⟩⟩
      indep := fun ht => K₀.indep ht.1
      inter_subset_convexHull := fun hs ht => K₀.inter_subset_convexHull hs.1 ht.1 }
  choose L hL hLaff using fun i => exists_eqOn_of_isSignFace (K := Q i)
    (hK₀.subset fun t ht => ht.1)
    (((hc i).isPiecewiseAffineOn_param h).mono (iUnion₂_subset fun t ht => ht.2))
  obtain ⟨L₀, hL₀⟩ := exists_isSignClosed_convexHull
    (hK₀.union (S.image fun x => ({x} : Finset V)).finite_toSet)
  have := Fintype.ofFinite ι
  set M := L₀ ∪ Finset.univ.biUnion L
  set K₁ := signComplex M K₀.space
  have hsub₁ : IsSubdivision K₁ K₀ := isSubdivision_signComplex
    (fun t ht => (hL₀ t (.inl ht)).mono Finset.subset_union_left) (isBounded_space hK₀)
  have hK₁ : K₁.faces.Finite := finite_faces_signComplex _ _
  have hsubC : IsSubdivision K₁ C := by
    refine ⟨hsub₁.space_eq.trans hsub₀.space_eq, fun s hs => ?_⟩
    obtain ⟨t, ht, hst⟩ := hsub₁.exists_face s hs
    obtain ⟨r, hr, htr⟩ := hsub₀.exists_face t ht
    exact ⟨r, hr, hst.trans (convexHull_min htr (convex_convexHull ℝ _))⟩
  have hSK₁ : ∀ x ∈ S, ({x} : Finset V) ∈ K₁.faces := fun x hx => by
    obtain ⟨s, hs, hxs⟩ := Canon.exists_face_mem_openFace K₁
      (hsubC.space_eq.symm ▸ (hS hx).1)
    have hcl : IsSignClosed M (convexHull ℝ (({x} : Finset V) : Set V)) :=
      (hL₀ _ (.inr (Finset.mem_image_of_mem _ hx))).mono Finset.subset_union_left
    have hsx : convexHull ℝ (s : Set V) ⊆ {x} := by
      simpa using convexHull_subset_of_openFace_inter hcl hs ⟨x, hxs, by simp⟩
    rwa [← (Finset.Nonempty.subset_singleton_iff (K₁.nonempty_of_mem_faces hs)).1 fun u hu =>
      Finset.mem_singleton.2 (hsx (subset_convexHull ℝ _ hu))]
  have hstar : ∀ v, {v} ∈ K₁.faces → ∃ i, ∀ q ∈ K₁.faces, v ∈ q → ∀ w ∈ q,
      ∀ t ∈ K₁.faces, w ∈ t → convexHull ℝ (t : Set V) ⊆ Ns i ∧
        ∃ a : V →ᴬ[ℝ] ℂ, EqOn (sheetParam (gs i) f) a (convexHull ℝ (t : Set V)) := by
    intro v hv
    have hvC : v ∈ C.space :=
      hsubC.space_eq ▸ K₁.convexHull_subset_space hv (subset_convexHull ℝ _ (by simp))
    obtain ⟨z, hz⟩ := hδU v hvC
    refine ⟨j z, fun q hq hvq w hwq t ht hwt => ?_⟩
    obtain ⟨r, hr, htr⟩ := hsub₁.exists_face t ht
    obtain ⟨r', hr', hqr⟩ := hsub₁.exists_face q hq
    have hwv : dist w v ≤ δ / 4 := hmesh r' hr' w (hqr hwq) v (hqr hvq)
    have hhull := convexHull_min htr (convex_convexHull ℝ (r : Set V))
    have hrN : convexHull ℝ (r : Set V) ⊆ Ns (j z) := fun p hp => hj z ⟨hz (mem_ball.2
      (by linarith [dist_triangle p w v, hmesh r hr p hp w (htr hwt)])),
      hsub₀.space_eq ▸ K₀.convexHull_subset_space hr hp⟩
    refine ⟨hhull.trans hrN, ?_⟩
    obtain ⟨y, hy, htop⟩ := exists_top_signComplex ht
    have hyQ : y ∈ (Q (j z)).space :=
      (Q (j z)).convexHull_subset_space (s := r) ⟨hr, hrN⟩ (htr hy)
    obtain ⟨a, ha⟩ := hLaff (j z) y hyQ
    exact ⟨a, fun p hp => ha p ((htop p hp).anti
      ((Finset.subset_biUnion_of_mem L (Finset.mem_univ _)).trans Finset.subset_union_right))⟩
  -- the derived subdivision
  choose c hc' using fun s : Finset V => show ∃ z, s ∈ K₁.faces → z ∈ openFace s from
    if hs : s ∈ K₁.faces then (openFace_nonempty (K₁.nonempty_of_mem_faces hs)).imp fun z hz _ => hz
    else ⟨0, fun h' => absurd h' hs⟩
  have hcm : IsCentreMap K₁ c := hc'
  have hid : ∀ {L : SimplicialComplex ℝ V}, L.space = C.space →
      IsPiecewiseAffineBijOn id L.space C.space := fun hL =>
    ⟨Canon.isPiecewiseAffineOn_continuousAffineMap (ContinuousAffineMap.id ℝ V) _,
      hL ▸ bijOn_id _⟩
  have hK₁m : K₁.IsCombinatorialManifoldWithBoundary 2 :=
    isCombinatorialManifoldWithBoundary_of_bijOn (m := 1) h.manifold hK₁ (hid hsubC.space_eq)
  have hsubK := isSubdivision_derived hcm
  have hKm : (derived K₁ c hcm).IsCombinatorialManifoldWithBoundary 2 :=
    isCombinatorialManifoldWithBoundary_of_bijOn (m := 1) h.manifold (finite_derived hK₁)
      (hid (hsubK.space_eq.trans hsubC.space_eq))
  have hb₁ := space_boundary_of_subdivision (m := 1) h.manifold hK₁m hsubC
  have hb : ((derived K₁ c hcm).boundary 2).space = (C.boundary 2).space :=
    (space_boundary_of_subdivision (m := 1) hK₁m hKm hsubK).trans hb₁
  -- a centre lies in the boundary exactly over a boundary face
  have hcB : ∀ s ∈ K₁.faces, c s ∈ (C.boundary 2).space ↔ s ∈ (K₁.boundary 2).faces := fun s hs => by
    rw [← hb₁]; exact mem_space_boundary_iff_of_mem_openFace hs (hc' s hs)
  -- a given point is the centre of itself alone
  have hSc : ∀ s ∈ K₁.faces, c s ∈ S → s = {c s} := fun s hs hx =>
    face_eq_of_mem_openFace hs (hSK₁ _ hx) (hc' s hs) (openFace_singleton (c s) ▸ mem_singleton _)
  refine ⟨_, hKm, ⟨hsubK.space_eq.trans hsubC.space_eq, fun s hs => ?_⟩, hb, fun x hx => ?_,
    fun t ht x hxt hxS y hyt => ?_, fun t ht htB => ?_, fun v hv => ?_⟩
  · obtain ⟨r, hr, hsr⟩ := hsubK.exists_face s hs
    obtain ⟨q, hq, hrq⟩ := hsubC.exists_face r hr
    exact ⟨q, hq, hsr.trans (convexHull_min hrq (convex_convexHull ℝ _))⟩
  · exact singleton_mem_derived.2 ⟨{x}, hSK₁ x hx, mem_singleton_iff.1
      (openFace_singleton x ▸ hc' _ (hSK₁ x hx) : c {x} ∈ ({x} : Set V))⟩
  · obtain ⟨D, hD, -, rfl⟩ := mem_derived.1 ht
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hxt
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hyt
    have hs' := hSc s (hD.1 s hs) hxS
    refine ⟨fun hyS => ?_, fun hyB => ?_⟩
    · have hr' := hSc r (hD.1 r hr) hyS
      rcases hD.2 r hr s hs with hsub | hsub <;>
        · rw [hs', hr', Finset.singleton_subset_singleton] at hsub
          exact hsub.symm ▸ rfl
    · refine (hS hxS).2 ((hcB s (hD.1 s hs)).2 ?_)
      have hrb := (hcB r (hD.1 r hr)).1 hyB
      refine (K₁.boundary 2).down_closed hrb ?_ (K₁.nonempty_of_mem_faces (hD.1 s hs))
      rcases hD.2 r hr s hs with hsub | hsub
      · rw [hs'] at hsub
        exact hs' ▸ ((Finset.Nonempty.subset_singleton_iff
          (K₁.nonempty_of_mem_faces (hD.1 r hr))).1 hsub).ge
      · exact hsub
  · obtain ⟨D, hD, hne, rfl⟩ := mem_derived.1 ht
    obtain ⟨τ, hτ, hle⟩ := hD.exists_top hne
    have hτb := (hcB τ (hD.1 τ hτ)).1 (htB _ (Finset.mem_image_of_mem c hτ))
    obtain ⟨z, hz⟩ := openFace_nonempty ((derived K₁ c hcm).nonempty_of_mem_faces ht)
    refine (mem_space_boundary_iff_of_mem_openFace ht hz).1 (hb ▸ hb₁ ▸
      (K₁.boundary 2).convexHull_subset_space hτb
        (convexHull_min ?_ (convex_convexHull ℝ _) (openFace_subset_convexHull _ hz)))
    rw [Finset.coe_image]
    rintro _ ⟨s, hs, rfl⟩
    exact convexHull_mono (Finset.coe_subset.2 (hle s hs))
      (openFace_subset_convexHull s (hc' s (hD.1 s hs)))
  · obtain ⟨σ, hσ, rfl⟩ := singleton_mem_derived.1 hv
    obtain ⟨u, hu⟩ := K₁.nonempty_of_mem_faces hσ
    obtain ⟨i, hi⟩ := hstar u
      (K₁.down_closed hσ (Finset.singleton_subset_iff.2 hu) (Finset.singleton_nonempty u))
    refine ⟨i, fun t ht hvt w hwt s₂ ht₂ hwt₂ => ?_⟩
    obtain ⟨D, hD, hne, rfl⟩ := mem_derived.1 ht
    obtain ⟨τ, hτ, hle⟩ := hD.exists_top hne
    obtain ⟨D₂, hD₂, hne₂, rfl⟩ := mem_derived.1 ht₂
    obtain ⟨τ₂, hτ₂, hle₂⟩ := hD₂.exists_top hne₂
    obtain ⟨s, hs, hse⟩ := Finset.mem_image.1 hvt
    obtain rfl := hcm.injOn (hD.1 s hs) hσ hse
    -- the two faces share the centre of a face, so their top faces share a vertex
    obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.1 hwt
    obtain ⟨ρ', hρ', he⟩ := Finset.mem_image.1 hwt₂
    obtain rfl := hcm.injOn (hD₂.1 ρ' hρ') (hD.1 ρ hρ) he
    obtain ⟨q, hq⟩ := K₁.nonempty_of_mem_faces (hD.1 _ hρ)
    obtain ⟨hτN, a, ha⟩ :=
      hi τ (hD.1 τ hτ) (hle _ hs hu) q (hle _ hρ hq) τ₂ (hD₂.1 τ₂ hτ₂) (hle₂ _ hρ' hq)
    have hsub : convexHull ℝ (D₂.image c : Set V) ⊆ convexHull ℝ (τ₂ : Set V) := by
      refine convexHull_min ?_ (convex_convexHull ℝ _)
      rw [Finset.coe_image]
      rintro _ ⟨r, hr, rfl⟩
      exact convexHull_mono (Finset.coe_subset.2 (hle₂ r hr))
        (openFace_subset_convexHull r (hc' r (hD₂.1 r hr)))
    exact ⟨hsub.trans hτN, a, ha.mono hsub⟩

end HandleCalculus.LineField

end
