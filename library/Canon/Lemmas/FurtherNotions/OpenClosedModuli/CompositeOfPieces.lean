/-
Families of surfaces with closed boundaries on a surface that is covered by two others.
-/
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.GluedCarrier
import Canon.Lemmas.StatementNotions.OpenModuli.CompositeOfPieces
import Canon.Lemmas.StatementNotions.OpenModuli.OpenClosed.Isomorphisms
import Canon.Lemmas.StatementNotions.OpenModuli.OpenClosed.ThinAnnulus

/-!
# Gluing families of surfaces from pieces

A surface that is covered by the members of two families of surfaces, which overlap exactly in the
collars that are to be glued, carries the family glued from them.

## Main results

* `FurtherNotions.OpenClosedModuli.exists_isComposite_of_pieces`
-/

open Set Filter Topology Function Manifold TopologicalSpace ChainFactorization
open StatementNotions.OpenModuli
open scoped Manifold ContDiff

universe u

noncomputable section

namespace FurtherNotions.OpenClosedModuli

section Collars

variable {c o : ℕ}

theorem continuous_radius (k : Fin c ⊕ Fin o) : Continuous fun z : collar k => collarRadius k z.1 :=
  (continuous_collarRadius k).comp continuous_subtype_val

/-- The annulus of a closed boundary has no boundary points. -/
theorem isEmpty_boundary_collar (k : Fin c) :
    IsEmpty ((𝓡∂ 2).boundary (collar (.inl k : Fin c ⊕ Fin o))) := ThinAnnulus.isEmpty_boundary

variable {n : ℕ} {M W : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 2) W]

/-- Collars are sent to collars by holomorphic open embeddings. -/
theorem isCollar_map {U : Opens (EuclideanHalfSpace 2)} {i : ExtendedSimplex n → M → W}
    {J : ExtendedSimplex n → ∀ x : M, TangentSpace (𝓡∂ 2) x →L[ℝ] TangentSpace (𝓡∂ 2) x}
    {T : ExtendedSimplex n → ∀ x : W, TangentSpace (𝓡∂ 2) x →L[ℝ] TangentSpace (𝓡∂ 2) x}
    {c : ExtendedSimplex n → U → M} {E E' : Set U} (hc : IsCollar J c E)
    (hi : IsEmbeddingFamily i)
    (hT : ∀ b x v, mfderiv (𝓡∂ 2) (𝓡∂ 2) (i b) x (J b x v) =
      T b (i b x) (mfderiv (𝓡∂ 2) (𝓡∂ 2) (i b) x v))
    (h : ∀ b b', ∀ z ∈ E', i b (c b z) = i b' (c b' z)) : IsCollar T (fun b => i b ∘ c b) E' := by
  refine ⟨hi.comp hc.1, fun b z v => ?_, h⟩
  rw [mfderiv_comp z (hi.mdifferentiableAt b _) (hc.1.mdifferentiableAt b z)]
  exact (congrArg _ (hc.2.1 b z v)).trans (hT b _ _)

end Collars

variable {L : Type u} {α β γ : OpenClosedBoundary L} {n : ℕ}

/-- The outer parts of the outgoing collars are closed. -/
theorem isClosed_outgoing (X : OpenClosedFamily α β n) (k : Fin β.numClosed ⊕ Fin β.numOpen) {r : ℝ}
    (hr : 1 < r) : IsClosed {q : ExtendedSimplex n × X.carrier |
      ∃ z ∈ {z : collar k | r ≤ collarRadius k z.1}, X.outgoing k q.1 z = q.2} := by
  refine isClosed_exists_eq (l := comap (fun z => collarRadius k z.1) (𝓝[<] 8))
    (X.isCollar_outgoing k).1.contMDiff_uncurry.continuous
    (isClosed_le continuous_const (continuous_radius k)) (fun S hS => ?_) ?_ (X.tendsto_outgoing k)
  · obtain ⟨T, hT, hTS⟩ := hS
    obtain ⟨s, hs, hsT⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 hT
    refine mem_inf_principal.2
      (mem_of_superset (isCompact_collarRadius_mem_Icc k hr hs).compl_mem_cocompact ?_)
    exact fun z hz hrz => hTS (hsT ⟨not_le.1 fun h => hz ⟨hrz, h⟩, z.2.2⟩)
  · exact ⟨_, Ioo_mem_nhdsLT (show (4 : ℝ) < 8 by norm_num), fun z hz b b' =>
      (X.isCollar_outgoing k).2.2 b' b z hz.1⟩

/-- The outer parts of the incoming collars are closed. -/
theorem isClosed_incoming (X : OpenClosedFamily α β n) (k : Fin α.numClosed ⊕ Fin α.numOpen) {r : ℝ}
    (hr : r < 8) : IsClosed {q : ExtendedSimplex n × X.carrier |
      ∃ z ∈ {z : collar k | collarRadius k z.1 ≤ r}, X.incoming k q.1 z = q.2} := by
  refine isClosed_exists_eq (l := comap (fun z => collarRadius k z.1) (𝓝[>] 1))
    (X.isCollar_incoming k).1.contMDiff_uncurry.continuous
    (isClosed_le (continuous_radius k) continuous_const) (fun S hS => ?_) ?_ (X.tendsto_incoming k)
  · obtain ⟨T, hT, hTS⟩ := hS
    obtain ⟨s, hs, hsT⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hT
    refine mem_inf_principal.2
      (mem_of_superset (isCompact_collarRadius_mem_Icc k hs hr).compl_mem_cocompact ?_)
    exact fun z hz hrz => hTS (hsT ⟨z.2.1, not_le.1 fun h => hz ⟨h, hrz⟩⟩)
  · exact ⟨_, Ioo_mem_nhdsGT (show (1 : ℝ) < 2 by norm_num), fun z hz b b' =>
      (X.isCollar_incoming k).2.2 b' b z hz.2⟩

variable {X : OpenClosedFamily α β n}
  {Y : OpenClosedFamily β γ n} {W : Type} [TopologicalSpace W]
  [ChartedSpace (EuclideanHalfSpace 2) W] [IsManifold (𝓡∂ 2) ∞ W] [T2Space W]
  {i : ExtendedSimplex n → X.carrier → W} {j : ExtendedSimplex n → Y.carrier → W}

omit [T2Space W] in
/-- A surface covered by the members of two families that overlap in their collars carries the
complex structures of both. -/
theorem exists_isComplexFamily_of_pieces (hi : IsEmbeddingFamily i) (hj : IsEmbeddingFamily j)
    (hij : ∀ b w, w ∈ range (i b) ∨ w ∈ range (j b))
    (h : ∀ b x y, i b x = j b y ↔ ∃ k z, X.outgoing k b z = x ∧ Y.incoming k b z = y) :
    ∃ T : ExtendedSimplex n → ∀ x : W, TangentSpace (𝓡∂ 2) x →L[ℝ] TangentSpace (𝓡∂ 2) x,
      IsComplexFamily T ∧
      (∀ b x v, mfderiv (𝓡∂ 2) (𝓡∂ 2) (i b) x (X.J b x v) =
        T b (i b x) (mfderiv (𝓡∂ 2) (𝓡∂ 2) (i b) x v)) ∧
      ∀ b y v, mfderiv (𝓡∂ 2) (𝓡∂ 2) (j b) y (Y.J b y v) =
        T b (j b y) (mfderiv (𝓡∂ 2) (𝓡∂ 2) (j b) y v) := by
  refine X.isComplexFamily.exists_desc hi hj hij Y.isComplexFamily fun b x y hxy v w hvw => ?_
  obtain ⟨k, z, rfl, rfl⟩ := (h b x y).1 hxy
  have hc := X.isCollar_outgoing k
  have hd := Y.isCollar_incoming k
  have hcd : i b ∘ X.outgoing k b = j b ∘ Y.incoming k b :=
    funext fun z => (h b _ _).2 ⟨k, z, rfl, rfl⟩
  have h1 := mfderiv_comp z (hi.mdifferentiableAt b _) (hc.1.mdifferentiableAt b z)
  have h2 := mfderiv_comp z (hj.mdifferentiableAt b _) (hd.1.mdifferentiableAt b z)
  have h3 : ∀ u : Plane, (mfderiv (𝓡∂ 2) (𝓡∂ 2) (i b) (X.outgoing k b z)
      (mfderiv (𝓡∂ 2) (𝓡∂ 2) (X.outgoing k b) z u) : Plane) =
      mfderiv (𝓡∂ 2) (𝓡∂ 2) (j b) (Y.incoming k b z)
        (mfderiv (𝓡∂ 2) (𝓡∂ 2) (Y.incoming k b) z u) := fun u => by
    have h4 : (mfderiv (𝓡∂ 2) (𝓡∂ 2) (i b ∘ X.outgoing k b) z u : Plane) =
        mfderiv (𝓡∂ 2) (𝓡∂ 2) (j b ∘ Y.incoming k b) z u := by rw [hcd]
    exact ((DFunLike.congr_fun h1 u).symm.trans h4).trans (DFunLike.congr_fun h2 u)
  obtain ⟨u, rfl⟩ := hc.1.surjective_mfderiv b z v
  obtain rfl := (hj.isInvertible_mfderiv b _).injective (hvw.symm.trans (h3 u))
  exact ((congrArg (mfderiv (𝓡∂ 2) (𝓡∂ 2) (i b) (X.outgoing k b z))
    (hc.2.1 b z u)).symm.trans (h3 (planeI u))).trans
      (congrArg (mfderiv (𝓡∂ 2) (𝓡∂ 2) (j b) (Y.incoming k b z)) (hd.2.1 b z u))

omit [IsManifold (𝓡∂ 2) ∞ W] [T2Space W] in
/-- A surface covered by the members of two families that overlap in their collars carries the
labels of both. -/
theorem exists_label_of_pieces (hi : IsEmbeddingFamily i) (hj : IsEmbeddingFamily j)
    (hij : ∀ b w, w ∈ range (i b) ∨ w ∈ range (j b))
    (h : ∀ b x y, i b x = j b y ↔ ∃ k z, X.outgoing k b z = x ∧ Y.incoming k b z = y) :
    ∃ l : (𝓡∂ 2).boundary W → L, IsLocallyConstant l ∧
      (∀ b (x : (𝓡∂ 2).boundary X.carrier) (w : (𝓡∂ 2).boundary W), i b x = w →
        l w = X.label x) ∧
      ∀ b (y : (𝓡∂ 2).boundary Y.carrier) (w : (𝓡∂ 2).boundary W), j b y = w →
        l w = Y.label y := by
  have b₀ : ExtendedSimplex n := Classical.arbitrary _
  have key : ∀ w : (𝓡∂ 2).boundary W, ∃ l : L,
      (∀ x : (𝓡∂ 2).boundary X.carrier, i b₀ x = w → X.label x = l) ∧
      ∀ y : (𝓡∂ 2).boundary Y.carrier, j b₀ y = w → Y.label y = l := by
    have h1 : ∀ (x : (𝓡∂ 2).boundary X.carrier) (y : (𝓡∂ 2).boundary Y.carrier),
        i b₀ x = j b₀ y → X.label x = Y.label y := fun x y hxy => by
      obtain ⟨k | k, z, hx, hy⟩ := (h b₀ x y).1 hxy
      · have h2 := ((X.isCollar_outgoing (.inl k)).1.mem_boundary_iff b₀).1 (hx ▸ x.2)
        exact (isEmpty_boundary_collar k).elim ⟨z, h2⟩
      · rw [X.label_outgoing k b₀ z x hx.symm, Y.label_incoming k b₀ z y hy.symm]
    rintro ⟨w, hw⟩
    rcases hij b₀ w with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · exact ⟨X.label ⟨x, (hi.mem_boundary_iff b₀).1 hw⟩,
        fun x' hx => congrArg X.label (Subtype.ext (hi.injective b₀ hx)),
        fun y hy => (h1 ⟨x, _⟩ y hy.symm).symm⟩
    · exact ⟨Y.label ⟨y, (hj.mem_boundary_iff b₀).1 hw⟩, fun x hx => h1 x ⟨y, _⟩ hx,
        fun y' hy => congrArg Y.label (Subtype.ext (hj.injective b₀ hy))⟩
  choose l hli hlj using key
  have hi' : ∀ b x, i b x ∈ (𝓡∂ 2).boundary W → x ∈ (𝓡∂ 2).boundary X.carrier := fun b x =>
    (hi.mem_boundary_iff b).1
  have hj' : ∀ b x, j b x ∈ (𝓡∂ 2).boundary W → x ∈ (𝓡∂ 2).boundary Y.carrier := fun b x =>
    (hj.mem_boundary_iff b).1
  have hl : IsLocallyConstant l := by
    refine IsLocallyConstant.iff_eventually_eq _ |>.2 ?_
    rintro ⟨w, hw⟩
    rcases hij b₀ w with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · exact eventually_label_eq (hi.isOpenEmbedding b₀) (hi' b₀) X.isLocallyConstant_label
        (fun x w h => (hli w x h).symm) hw
    · exact eventually_label_eq (hj.isOpenEmbedding b₀) (hj' b₀) Y.isLocallyConstant_label
        (fun x w h => (hlj w x h).symm) hw
  refine ⟨l, hl, fun b x w hw => ?_, fun b y w hw => ?_⟩
  · have hb : ∀ b, i b x ∈ (𝓡∂ 2).boundary W := fun b => (hi.mem_boundary_iff b).2 x.2
    have hc : Continuous fun b => (⟨i b x, hb b⟩ : (𝓡∂ 2).boundary W) :=
      (hi.contMDiff_uncurry.continuous.comp (Continuous.prodMk_left x.1)).subtype_mk hb
    exact (congrArg l (Subtype.ext hw.symm)).trans
      (((hl.comp_continuous hc).apply_eq_of_preconnectedSpace b b₀).trans
        (hli ⟨i b₀ x, hb b₀⟩ x rfl).symm)
  · have hb : ∀ b, j b y ∈ (𝓡∂ 2).boundary W := fun b => (hj.mem_boundary_iff b).2 y.2
    have hc : Continuous fun b => (⟨j b y, hb b⟩ : (𝓡∂ 2).boundary W) :=
      (hj.contMDiff_uncurry.continuous.comp (Continuous.prodMk_left y.1)).subtype_mk hb
    exact (congrArg l (Subtype.ext hw.symm)).trans
      (((hl.comp_continuous hc).apply_eq_of_preconnectedSpace b b₀).trans
        (hlj ⟨j b₀ y, hb b₀⟩ y rfl).symm)

omit [IsManifold (𝓡∂ 2) ∞ W] [T2Space W] in
/-- The incoming collars of the first piece run out of the surface. -/
theorem tendsto_incoming_of_pieces (hi : IsEmbeddingFamily i) (hj : IsEmbeddingFamily j)
    (hij : ∀ b w, w ∈ range (i b) ∨ w ∈ range (j b))
    (h : ∀ b x y, i b x = j b y ↔ ∃ k z, X.outgoing k b z = x ∧ Y.incoming k b z = y)
    (k : Fin α.numClosed ⊕ Fin α.numOpen) (b : ExtendedSimplex n) :
    Tendsto (fun z => i b (X.incoming k b z)) (comap (fun z => collarRadius k z.1) (𝓝[>] 1))
      (cocompact W) := by
  have ho : ∀ m, IsOpenEmbedding (X.outgoing m b) := fun m =>
    (X.isCollar_outgoing m).1.isOpenEmbedding b
  refine tendsto_cocompact_of_pieces (hi.isOpenEmbedding b) (hj.isOpenEmbedding b) (hij b)
    (C := (⋃ m, X.outgoing m b '' {z | 2 < collarRadius m z.1})ᶜ) ?_ ?_ (X.tendsto_incoming k b) ?_
  · exact (isOpen_iUnion fun m => (ho m).isOpenMap _
      (isOpen_lt continuous_const (continuous_radius m))).isClosed_compl
  · have hcl : IsClosed (⋃ m, {y | ∃ z ∈ {z : collar m | collarRadius m z.1 ≤ 2},
        Y.incoming m b z = y}) :=
      isClosed_iUnion_of_finite fun m => (isClosed_incoming Y m (by norm_num)).preimage
        (Continuous.prodMk_right b)
    convert hcl using 1
    ext y
    simp only [mem_preimage, mem_image, mem_compl_iff, mem_iUnion, not_exists, not_and]
    constructor
    · rintro ⟨x, hx, e⟩
      obtain ⟨m, z, rfl, rfl⟩ := (h b x y).1 e
      exact ⟨m, z, show collarRadius m z.1 ≤ 2 from not_lt.1 fun hz => hx m z hz rfl, rfl⟩
    · rintro ⟨m, z, hz, rfl⟩
      refine ⟨X.outgoing m b z, fun m' z' hz' e => ?_, (h b _ _).2 ⟨m, z, rfl, rfl⟩⟩
      obtain rfl : m' = m := by_contra fun hm => X.outgoing_ne m' m hm b _ _ e
      obtain rfl := (ho m').injective e
      exact (show collarRadius m' z'.1 ≤ 2 from hz).not_gt hz'
  · refine ⟨_, Ioo_mem_nhdsGT (show (1 : ℝ) < 2 by norm_num), fun z hz hx => ?_⟩
    obtain ⟨m, u, hu, e⟩ := mem_iUnion.1 hx
    exact absurd (X.radius_le_radius k m b z u e.symm) (not_le.2 (hz.2.trans hu))

omit [IsManifold (𝓡∂ 2) ∞ W] [T2Space W] in
/-- The outgoing collars of the second piece run out of the surface. -/
theorem tendsto_outgoing_of_pieces (hi : IsEmbeddingFamily i) (hj : IsEmbeddingFamily j)
    (hij : ∀ b w, w ∈ range (i b) ∨ w ∈ range (j b))
    (h : ∀ b x y, i b x = j b y ↔ ∃ k z, X.outgoing k b z = x ∧ Y.incoming k b z = y)
    (k : Fin γ.numClosed ⊕ Fin γ.numOpen) (b : ExtendedSimplex n) :
    Tendsto (fun z => j b (Y.outgoing k b z)) (comap (fun z => collarRadius k z.1) (𝓝[<] 8))
      (cocompact W) := by
  have ho : ∀ m, IsOpenEmbedding (Y.incoming m b) := fun m =>
    (Y.isCollar_incoming m).1.isOpenEmbedding b
  refine tendsto_cocompact_of_pieces (hj.isOpenEmbedding b) (hi.isOpenEmbedding b)
    (fun w => (hij b w).symm) (C := (⋃ m, Y.incoming m b '' {z | collarRadius m z.1 < 4})ᶜ) ?_ ?_
    (Y.tendsto_outgoing k b) ?_
  · exact (isOpen_iUnion fun m => (ho m).isOpenMap _
      (isOpen_lt (continuous_radius m) continuous_const)).isClosed_compl
  · have hcl : IsClosed (⋃ m, {x | ∃ z ∈ {z : collar m | 4 ≤ collarRadius m z.1},
        X.outgoing m b z = x}) :=
      isClosed_iUnion_of_finite fun m => (isClosed_outgoing X m (by norm_num)).preimage
        (Continuous.prodMk_right b)
    convert hcl using 1
    ext x
    simp only [mem_preimage, mem_image, mem_compl_iff, mem_iUnion, not_exists, not_and]
    constructor
    · rintro ⟨y, hy, e⟩
      obtain ⟨m, z, rfl, rfl⟩ := (h b x y).1 e.symm
      exact ⟨m, z, show 4 ≤ collarRadius m z.1 from not_lt.1 fun hz => hy m z hz rfl, rfl⟩
    · rintro ⟨m, z, hz, rfl⟩
      refine ⟨Y.incoming m b z, fun m' z' hz' e => ?_, ((h b _ _).2 ⟨m, z, rfl, rfl⟩).symm⟩
      obtain rfl : m' = m := by_contra fun hm => Y.incoming_ne m' m hm b _ _ e
      obtain rfl := (ho m').injective e
      exact (show 4 ≤ collarRadius m' z'.1 from hz).not_gt hz'
  · refine ⟨_, Ioo_mem_nhdsLT (show (4 : ℝ) < 8 by norm_num), fun z hz hx => ?_⟩
    obtain ⟨m, u, hu, e⟩ := mem_iUnion.1 hx
    exact absurd (Y.radius_le_radius m k b u z e) (not_le.2 (hu.trans hz.1))

omit [IsManifold (𝓡∂ 2) ∞ W] [T2Space W] in
/-- The surface is compact apart from the free ends of its collars. -/
theorem isCompact_core_of_pieces (hi : IsEmbeddingFamily i) (hj : IsEmbeddingFamily j)
    (hij : ∀ b w, w ∈ range (i b) ∨ w ∈ range (j b))
    (h : ∀ b x y, i b x = j b y ↔ ∃ k z, X.outgoing k b z = x ∧ Y.incoming k b z = y)
    (b : ExtendedSimplex n) :
    IsCompact ((⋃ k, (fun z => i b (X.incoming k b z)) '' {z | collarRadius k z.1 < 2}) ∪
      ⋃ k, (fun z => j b (Y.outgoing k b z)) '' {z | 4 < collarRadius k z.1})ᶜ := by
  refine (((X.isCompact_core b).image (hi.isOpenEmbedding b).continuous).union
    ((Y.isCompact_core b).image (hj.isOpenEmbedding b).continuous)).of_isClosed_subset ?_ ?_
  · refine ((isOpen_iUnion fun k => ?_).union (isOpen_iUnion fun k => ?_)).isClosed_compl
    · exact ((hi.isOpenEmbedding b).comp ((X.isCollar_incoming k).1.isOpenEmbedding
        b)).isOpenMap _ (isOpen_lt (continuous_radius k) continuous_const)
    · exact ((hj.isOpenEmbedding b).comp ((Y.isCollar_outgoing k).1.isOpenEmbedding
        b)).isOpenMap _ (isOpen_lt continuous_const (continuous_radius k))
  · have hX : ∀ x, (∀ k z, collarRadius k z.1 < 2 → X.incoming k b z ≠ x) →
        (∀ k z, 4 < collarRadius k z.1 → X.outgoing k b z ≠ x) →
        i b x ∈ i b '' ((⋃ k, X.incoming k b '' {z | collarRadius k z.1 < 2}) ∪
          ⋃ k, X.outgoing k b '' {z | 4 < collarRadius k z.1})ᶜ := fun x h1 h2 => by
      refine mem_image_of_mem _ ?_
      simp only [mem_compl_iff, mem_union, mem_iUnion, mem_image, not_or, not_exists, not_and]
      exact ⟨h1, h2⟩
    have hY : ∀ y, (∀ k z, collarRadius k z.1 < 2 → Y.incoming k b z ≠ y) →
        (∀ k z, 4 < collarRadius k z.1 → Y.outgoing k b z ≠ y) →
        j b y ∈ j b '' ((⋃ k, Y.incoming k b '' {z | collarRadius k z.1 < 2}) ∪
          ⋃ k, Y.outgoing k b '' {z | 4 < collarRadius k z.1})ᶜ := fun x h1 h2 => by
      refine mem_image_of_mem _ ?_
      simp only [mem_compl_iff, mem_union, mem_iUnion, mem_image, not_or, not_exists, not_and]
      exact ⟨h1, h2⟩
    intro w hw
    simp only [mem_compl_iff, mem_union, mem_iUnion, mem_image, not_or, not_exists, not_and] at hw
    rcases hij b w with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · have h1 : ∀ k z, collarRadius k z.1 < 2 → X.incoming k b z ≠ x := fun k z hz e =>
        hw.1 k z hz (e ▸ rfl)
      by_cases h2 : ∀ k z, 4 < collarRadius k z.1 → X.outgoing k b z ≠ x
      · exact .inl (hX x h1 h2)
      · push Not at h2
        obtain ⟨k, z, hz, rfl⟩ := h2
        have e := (h b _ _).2 ⟨k, z, rfl, rfl⟩
        rw [e] at hw ⊢
        refine .inr (hY _ (fun m u hu e' => ?_) fun m u hu e' => hw.2 m u hu (e' ▸ rfl))
        obtain rfl : m = k := by_contra fun hm => Y.incoming_ne m k hm b _ _ e'
        obtain rfl := (Y.isCollar_incoming m).1.injective b e'
        linarith
    · have h1 : ∀ k z, 4 < collarRadius k z.1 → Y.outgoing k b z ≠ y := fun k z hz e =>
        hw.2 k z hz (e ▸ rfl)
      by_cases h2 : ∀ k z, collarRadius k z.1 < 2 → Y.incoming k b z ≠ y
      · exact .inr (hY y h2 h1)
      · push Not at h2
        obtain ⟨k, z, hz, rfl⟩ := h2
        have e := (h b _ _).2 ⟨k, z, rfl, rfl⟩
        rw [← e] at hw ⊢
        refine .inl (hX _ (fun m u hu e' => hw.1 m u hu (e' ▸ rfl)) fun m u hu e' => ?_)
        obtain rfl : m = k := by_contra fun hm => X.outgoing_ne m k hm b _ _ e'
        obtain rfl := (X.isCollar_outgoing m).1.injective b e'
        linarith

omit [IsManifold (𝓡∂ 2) ∞ W] [T2Space W] in
/-- Every component of the surface has a free or an incoming closed boundary. -/
theorem nonempty_boundary_of_pieces (hi : IsEmbeddingFamily i) (hj : IsEmbeddingFamily j)
    (hij : ∀ b w, w ∈ range (i b) ∨ w ∈ range (j b))
    (h : ∀ b x y, i b x = j b y ↔ ∃ k z, X.outgoing k b z = x ∧ Y.incoming k b z = y)
    (b : ExtendedSimplex n) (w : W) : (connectedComponent w ∩ (𝓡∂ 2).boundary W).Nonempty ∨
      ∃ k z, i b (X.incoming (.inl k) b z) ∈ connectedComponent w := by
  have hX : ∀ x, (connectedComponent (i b x) ∩ (𝓡∂ 2).boundary W).Nonempty ∨
      ∃ k z, i b (X.incoming (.inl k) b z) ∈ connectedComponent (i b x) := fun x => by
    have hc := (hi.isOpenEmbedding b).continuous.image_connectedComponent_subset x
    obtain ⟨x', hx, hx'⟩ | ⟨k, z, hz⟩ := X.nonempty_boundary b x
    · exact .inl ⟨i b x', hc (mem_image_of_mem _ hx), (hi.mem_boundary_iff b).2 hx'⟩
    · exact .inr ⟨k, z, hc (mem_image_of_mem _ hz)⟩
  rcases hij b w with ⟨x, rfl⟩ | ⟨y, rfl⟩
  · exact hX x
  · have hc := (hj.isOpenEmbedding b).continuous.image_connectedComponent_subset y
    obtain ⟨y', hy, hy'⟩ | ⟨k, z, hz⟩ := Y.nonempty_boundary b y
    · exact .inl ⟨j b y', hc (mem_image_of_mem _ hy), (hj.mem_boundary_iff b).2 hy'⟩
    · have e : i b (X.outgoing (.inl k) b z) = j b (Y.incoming (.inl k) b z) :=
        (h b _ _).2 ⟨.inl k, z, rfl, rfl⟩
      have h1 := hc (mem_image_of_mem _ hz)
      rw [← e] at h1
      rw [connectedComponent_eq h1]
      exact hX _

/-- A surface covered by the members of two families that overlap in their collars is glued from
them, if the remaining collars are fixed where they run out of the surface. -/
theorem exists_isComposite_of_pieces (hi : IsEmbeddingFamily i) (hj : IsEmbeddingFamily j)
    (hij : ∀ b w, w ∈ range (i b) ∨ w ∈ range (j b))
    (h : ∀ b x y, i b x = j b y ↔ ∃ k z, X.outgoing k b z = x ∧ Y.incoming k b z = y)
    (hin : ∀ k b b' z, collarRadius k z.1 < 2 → i b (X.incoming k b z) = i b' (X.incoming k b' z))
    (hout : ∀ k b b' z, 4 < collarRadius k z.1 →
      j b (Y.outgoing k b z) = j b' (Y.outgoing k b' z)) :
    ∃ Z : OpenClosedFamily α γ n, Z.carrier = W ∧ ∃ f : W → Z.carrier,
      OpenClosedFamily.IsComposite X Y Z (fun b => f ∘ i b) fun b => f ∘ j b := by
  obtain ⟨J, hJ, hJi, hJj⟩ := exists_isComplexFamily_of_pieces hi hj hij h
  obtain ⟨l, hl, hli, hlj⟩ := exists_label_of_pieces hi hj hij h
  let Z : OpenClosedFamily α γ n :=
    { carrier := W
      J := J
      isComplexFamily := hJ
      incoming := fun k b z => i b (X.incoming k b z)
      isCollar_incoming := fun k => isCollar_map (X.isCollar_incoming k) hi hJi fun b b' z =>
        hin k b b' z
      tendsto_incoming := tendsto_incoming_of_pieces hi hj hij h
      incoming_ne := fun k k' hk b z z' e => X.incoming_ne k k' hk b z z' (hi.injective b e)
      outgoing := fun k b z => j b (Y.outgoing k b z)
      isCollar_outgoing := fun k => isCollar_map (Y.isCollar_outgoing k) hj hJj fun b b' z =>
        hout k b b' z
      tendsto_outgoing := tendsto_outgoing_of_pieces hi hj hij h
      outgoing_ne := fun k k' hk b z z' e => Y.outgoing_ne k k' hk b z z' (hj.injective b e)
      radius_le_radius := fun k k' b z w e => by
        obtain ⟨m, u, h1, h2⟩ := (h b _ _).1 e
        exact (Y.radius_le_radius m k' b u w h2).trans (X.radius_le_radius k m b z u h1.symm)
      isCompact_core := isCompact_core_of_pieces hi hj hij h
      nonempty_boundary := nonempty_boundary_of_pieces hi hj hij h
      label := l
      isLocallyConstant_label := hl
      label_incoming := fun k b z w hw => by
        have hz := (hi.mem_boundary_iff b).1 (hw ▸ w.2)
        rw [hli b ⟨_, hz⟩ w hw.symm, X.label_incoming k b z ⟨_, hz⟩ rfl]
      label_outgoing := fun k b z w hw => by
        have hz := (hj.mem_boundary_iff b).1 (hw ▸ w.2)
        rw [hlj b ⟨_, hz⟩ w hw.symm, Y.label_outgoing k b z ⟨_, hz⟩ rfl] }
  refine ⟨Z, rfl, id, ⟨⟨⟨hi, fun b x v => ⟨0, 1, one_pos, ?_⟩, fun b x w hw => hli b x w hw⟩,
    fun b x v => hJi b x v⟩, ⟨⟨hj, fun b y v => ⟨0, 1, one_pos, ?_⟩, fun b y w hw => hlj b y w hw⟩,
    fun b y v => hJj b y v⟩, hij, h, fun _ _ _ => rfl, fun _ _ _ => rfl⟩⟩
  · rw [zero_smul, one_smul, zero_add]
    exact hJi b x v
  · rw [zero_smul, one_smul, zero_add]
    exact hJj b y v

end FurtherNotions.OpenClosedModuli

end
