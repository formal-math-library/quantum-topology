/-
Handle decompositions are kept by piecewise linear homeomorphisms.
-/
import Canon.Lemmas.SimplicialComplex.ImageBoundary
import Canon.Lemmas.Topology.PiecewiseLinear.DiscKind
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Setting.Boundary
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Trees.Descent

/-!
# Invariance of handle decompositions

A piecewise linear homeomorphism of two polyhedra in normed spaces carries a handle decomposition
of the first to one of the second with handles of the same indices.  So it does not matter in
which space a manifold is embedded, nor how it lies there.

## Main results

* `HandleCalculus.exists_isCombinatorialManifoldWithBoundary_image`: a PL embedding carries
  combinatorial manifolds to combinatorial manifolds, and boundary to boundary.
* `HandleCalculus.hasHandleDecomposition_iff_of_plEquiv`: the invariance.
-/

noncomputable section

open Set Geometry Geometry.SimplicialComplex

namespace HandleCalculus

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [DecidableEq F] {n : ℕ} {I : Set ℕ}

/-- A finite complex lies in the span of its vertices, a space of finite dimension. -/
theorem exists_imageOfInjOn_eq {K : SimplicialComplex ℝ E} (hK : K.faces.Finite) :
    ∃ (V : Submodule ℝ E) (_ : FiniteDimensional ℝ V) (K₀ : SimplicialComplex ℝ V),
      K₀.faces.Finite ∧ K₀.imageOfInjOn V.subtype V.injective_subtype.injOn = K := by
  classical
  let V : Submodule ℝ E := Submodule.span ℝ K.vertices
  have hVd : FiniteDimensional ℝ V := by
    refine FiniteDimensional.span_of_finite ℝ ?_
    rw [SimplicialComplex.vertices_eq]
    exact hK.biUnion fun s _ => s.finite_toSet
  have hKV : K.space ⊆ (V : Set E) := fun x hx => by
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.1 hx
    refine convexHull_min (fun v hv => Submodule.subset_span ?_) V.convex hxs
    exact K.down_closed hs (Finset.singleton_subset_iff.2 hv) (Finset.singleton_nonempty v)
  obtain ⟨π, hπ⟩ := V.subtype.exists_leftInverse_of_injective V.ker_subtype
  have hπx : ∀ x ∈ (V : Set E), ((π x : V) : E) = x := fun x hx =>
    congrArg Subtype.val (LinearMap.congr_fun hπ ⟨x, hx⟩)
  have hπi : InjOn π K.space := fun x hx y hy e => by
    rw [← hπx x (hKV hx), ← hπx y (hKV hy), e]
  refine ⟨V, hVd, K.imageOfInjOn π hπi, finite_faces_imageOfInjOn _ _ _ hK,
    SimplicialComplex.ext ?_⟩
  change (fun s : Finset V => s.image V.subtype) '' ((fun s : Finset E => s.image π) '' K.faces) =
    K.faces
  rw [image_image]
  refine (image_congr fun s hs => ?_).trans (image_id _)
  rw [Finset.image_image]
  exact (Finset.image_congr fun v hv =>
    hπx v (hKV (K.convexHull_subset_space hs (subset_convexHull ℝ _ hv)))).trans Finset.image_id

omit [DecidableEq E] in
/-- Manifolds of dimension zero have no boundary. -/
theorem space_boundary_zero (K : SimplicialComplex ℝ E) : (K.boundary 0).space = ∅ :=
  eq_empty_iff_forall_notMem.2 fun _ hx => by
    obtain ⟨s, ⟨-, u, hu, -, hu0, -⟩, -⟩ := mem_space_iff.1 hx
    exact (K.nonempty_of_mem_faces hu).ne_empty (Finset.card_eq_zero.1 hu0)

/-- **Copies of combinatorial manifolds.** The image of a combinatorial manifold with boundary under
a piecewise linear embedding is the space of another one, and boundary goes to boundary. -/
theorem exists_isCombinatorialManifoldWithBoundary_image {S : SimplicialComplex ℝ E} {f : E → F}
    (hf : IsPLEmbeddingOn S.space f) (hS : S.IsCombinatorialManifoldWithBoundary n) :
    ∃ S' : SimplicialComplex ℝ F, S'.IsCombinatorialManifoldWithBoundary n ∧
      S'.space = f '' S.space ∧ (S'.boundary n).space = f '' (S.boundary n).space := by
  classical
  cases n with
  | zero =>
    have hcard : ∀ s ∈ S.faces, ∃ v, s = {v} := fun s hs => by
      obtain ⟨v, hv⟩ := S.nonempty_of_mem_faces hs
      refine ⟨v, Finset.eq_singleton_iff_unique_mem.2 ⟨hv, fun w hw => by_contra fun hwv => ?_⟩⟩
      have hl : (S.link {v}).faces = ∅ := hS.2 v
        (S.down_closed hs (Finset.singleton_subset_iff.2 hv) (Finset.singleton_nonempty v))
      refine (hl ▸ notMem_empty {w}) ⟨?_, ?_, ?_⟩
      · exact S.down_closed hs (Finset.singleton_subset_iff.2 hw) (Finset.singleton_nonempty w)
      · exact Finset.disjoint_singleton.2 (Ne.symm hwv)
      · exact S.down_closed hs (Finset.union_subset (Finset.singleton_subset_iff.2 hv)
          (Finset.singleton_subset_iff.2 hw)) ⟨v, by simp⟩
    obtain ⟨img, himg, -⟩ := exists_imageComplex S f hf.1 fun s hs => by
      obtain ⟨v, rfl⟩ := hcard s hs
      exact ⟨AffineMap.const ℝ E (f v), fun x hx => by
        rw [Finset.coe_singleton, convexHull_singleton] at hx
        rw [mem_singleton_iff.1 hx, AffineMap.const_apply]⟩
    obtain ⟨hfaces, hspace⟩ := himg S subset_rfl
    refine ⟨img S, ⟨hfaces ▸ hS.1.image _, fun w hw => ?_⟩, hspace,
      by rw [space_boundary_zero, space_boundary_zero, image_empty]⟩
    refine eq_empty_iff_forall_notMem.2 fun t ⟨ht, hd, hu⟩ => ?_
    obtain ⟨s, hs, hsw⟩ : {w} ∪ t ∈ (fun s : Finset E => s.image f) '' S.faces := hfaces ▸ hu
    obtain ⟨v, rfl⟩ := hcard s hs
    obtain ⟨y, hy⟩ := (img S).nonempty_of_mem_faces ht
    have h1 : ∀ z ∈ {w} ∪ t, z = f v := fun z hz => by
      rw [← hsw] at hz
      simpa using hz
    refine Finset.disjoint_left.1 hd (Finset.mem_singleton_self w) ?_
    rwa [h1 w (by simp), ← h1 y (Finset.mem_union_right _ hy)]
  | succ m =>
    obtain ⟨hinj, T, hTS, -, T₁, hT₁, hT₁T, haff⟩ := id hf
    obtain ⟨img, himg, -⟩ := exists_imageComplex T₁ f (hinj.mono (hT₁T.trans hTS).subset)
      fun s hs => by
        obtain ⟨g, hg⟩ := haff s hs
        exact ⟨g, fun x hx => hg ⟨x, hT₁T ▸ T₁.convexHull_subset_space hs hx⟩ hx⟩
    obtain ⟨hfaces, hspace⟩ := himg T₁ subset_rfl
    rw [hT₁T, hTS] at hspace
    obtain ⟨V, hV, S₀, hS₀, rfl⟩ := exists_imageOfInjOn_eq hS.1
    obtain ⟨V', hV', S₁, hS₁, hS₁e⟩ := exists_imageOfInjOn_eq (hfaces ▸ hT₁.image _)
    rw [← hS₁e, space_imageOfInjOn, space_imageOfInjOn] at hspace
    obtain ⟨π, hπ⟩ := V'.subtype.exists_leftInverse_of_injective V'.ker_subtype
    have hπx (y : V') : π (V'.subtype y) = y := LinearMap.congr_fun hπ y
    -- the map in coordinates
    let g : V → V' := π ∘ f ∘ V.subtype
    have hg (x : V) (hx : x ∈ S₀.space) : V'.subtype (g x) = f (V.subtype x) := by
      obtain ⟨y, -, hy⟩ := hspace.symm.subset (mem_image_of_mem f (mem_image_of_mem V.subtype hx))
      change V'.subtype (π (f (V.subtype x))) = _
      rw [← hy, hπx]
    have hgE : IsPLEmbeddingOn S₀.space g := by
      have h1 : IsPLEmbeddingOn S₀.space V.subtype :=
        ⟨V.injective_subtype.injOn, S₀, rfl, isPLMap_of_linear hS₀ V.subtype fun _ => rfl⟩
      have h2 : IsPLEmbeddingOn (V'.subtype '' S₁.space) π := by
        refine ⟨?_, S₁.imageOfInjOn V'.subtype V'.injective_subtype.injOn, space_imageOfInjOn _ _ _,
          isPLMap_of_linear (finite_faces_imageOfInjOn _ _ _ hS₁) π fun _ => rfl⟩
        rintro _ ⟨x, -, rfl⟩ _ ⟨y, -, rfl⟩ h
        rw [hπx, hπx] at h
        rw [h]
      refine h2.comp (hf.comp h1 fun x hx => ?_) fun x hx => ?_
      · rw [space_imageOfInjOn]
        exact mem_image_of_mem _ hx
      · rw [hspace]
        exact mem_image_of_mem f (mem_image_of_mem _ hx)
    have himage : g '' S₀.space = S₁.space := by
      rw [image_comp, image_comp, ← hspace, image_image]
      exact (image_congr fun y _ => hπx y).trans (image_id _)
    have hbij : Canon.IsPiecewiseAffineBijOn g S₀.space S₁.space := by
      obtain ⟨hgi, R, hR, hRg⟩ := hgE
      exact ⟨hR ▸ TetrahedralGluing.isPiecewiseAffineOn_of_isPLMap hRg fun _ => rfl,
        himage ▸ hgi.bijOn_image⟩
    -- manifold and boundary in coordinates
    have hS₀m := Shadow.isCombinatorialManifoldWithBoundary_of_imageOfInjOn V.subtype
      V.injective_subtype hS₀ hS
    obtain ⟨g', hg', -⟩ := Canon.Ends.exists_symm_space hS₀ hbij
    have hS₁m := isCombinatorialManifoldWithBoundary_of_bijOn hS₀m hS₁ hg'
    have hb := image_space_boundary hS₀m hS₁m hbij
    refine ⟨_, hS₁m.imageOfInjOn V'.subtype V'.injective_subtype, ?_, ?_⟩
    · rw [space_imageOfInjOn, space_imageOfInjOn, hspace]
    · rw [boundary_imageOfInjOn _ _ V'.injective_subtype,
        boundary_imageOfInjOn _ _ V.injective_subtype, space_imageOfInjOn, space_imageOfInjOn, ← hb,
        image_image, image_image]
      refine image_congr fun x hx => hg x ?_
      obtain ⟨s, hs, hxs⟩ := mem_space_iff.1 hx
      exact S₀.convexHull_subset_space hs.1 hxs

/-- A PL homeomorphism carries a handle decomposition to one with the same indices. -/
theorem hasHandleDecomposition_of_plEquiv {W : SimplicialComplex ℝ E} {W' : SimplicialComplex ℝ F}
    (e : PLEquiv W W') (h : HasHandleDecomposition W n I) : HasHandleDecomposition W' n I := by
  classical
  let f : E → F := fun x => if hx : x ∈ W.space then (e.toFun ⟨x, hx⟩ : F) else 0
  have hfe (x : W.space) : f x = (e.toFun x : F) := dif_pos x.2
  have hf : IsPLEmbeddingOn W.space f :=
    ⟨fun x hx y hy he => congrArg Subtype.val (e.toEquiv.injective (Subtype.ext
      ((hfe ⟨x, hx⟩).symm.trans (he.trans (hfe ⟨y, hy⟩))))), W, rfl,
      (funext hfe : (fun x : W.space => f x) = _) ▸ e.isPLMap_toFun⟩
  have hW' : f '' W.space = W'.space := by
    ext y
    refine ⟨?_, fun hy => ⟨e.invFun ⟨y, hy⟩, (e.invFun ⟨y, hy⟩).2, ?_⟩⟩
    · rintro ⟨x, hx, rfl⟩
      exact hfe ⟨x, hx⟩ ▸ (e.toFun ⟨x, hx⟩).2
    · rw [hfe]
      exact congrArg Subtype.val (e.right_inv ⟨y, hy⟩)
  obtain ⟨m, S, h0, hl, hS, hstep⟩ := h
  have hsub (j : Fin (m + 1)) : (S j).space ⊆ W.space := by
    induction j using Fin.reverseInduction with
    | last => exact hl.subset
    | cast j ih =>
      obtain ⟨i, -, -, φ, -, hun, -, -⟩ := hstep j
      exact (hun ▸ subset_union_left).trans ih
  choose T hT hTs hTb using fun j => exists_isCombinatorialManifoldWithBoundary_image
    (hf.comp (X := (S j).space) (f := id) ⟨injOn_id _, S j, rfl,
      isPLMap_of_linear (hS j).1 LinearMap.id fun _ => rfl⟩ fun x hx => hsub j hx) (hS j)
  rw [Function.comp_id] at hTs hTb
  refine ⟨m, T, by rw [hTs, h0, image_empty], by rw [hTs, hl, hW'], hT, fun j => ?_⟩
  obtain ⟨i, hi, hin, φ, hφ, hun, hint, hbd⟩ := hstep j
  have hφW : MapsTo φ (Icc (-1) 1) W.space := fun x hx =>
    hsub j.succ (hun ▸ Or.inr (mem_image_of_mem φ hx))
  refine ⟨i, hi, hin, f ∘ φ, hf.comp hφ hφW, ?_, ?_, ?_⟩
  · rw [hTs, hTs, image_comp, ← image_union, hun]
  · rw [hTs, image_comp, image_comp, ← hint,
      hf.1.image_inter (hsub _) (image_subset_iff.2 hφW)]
  · rw [image_comp, hTb]
    exact image_mono hbd

/-- **Handle decompositions do not depend on the embedding**: of two polyhedra that are PL
homeomorphic, in whatever spaces they lie, one has a handle decomposition with indices in a given
set exactly when the other has. -/
theorem hasHandleDecomposition_iff_of_plEquiv {W : SimplicialComplex ℝ E}
    {W' : SimplicialComplex ℝ F} (e : PLEquiv W W') :
    HasHandleDecomposition W n I ↔ HasHandleDecomposition W' n I :=
  ⟨hasHandleDecomposition_of_plEquiv e, hasHandleDecomposition_of_plEquiv e.symm⟩

end HandleCalculus
