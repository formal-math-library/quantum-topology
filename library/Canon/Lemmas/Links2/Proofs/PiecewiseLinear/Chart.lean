/-
Two descriptions of the charts of a piecewise-linear submanifold of a vector space.
-/
import Canon.Lemmas.Links2.PiecewiseLinear.Chart
import Canon.Lemmas.Topology.PiecewiseLinear.PolytopeCut
import Canon.Other.Proofs.Lemmas.Manifold.PL.ManifoldAtlas
import Mathlib.Analysis.LocallyConvex.HahnBanach

/-!
# Piecewise-affine embeddings and piecewise-linear charts

The charts of `Canon.IsPLChartOn` are piecewise-affine embeddings of an open part of a subset `X`
onto an open part of the half-space; nothing is asked of their inverses.  A piecewise-linear chart
`Published2.PiecewiseLinear.Chart` has a piecewise-linear inverse.  This is so exactly where `X` is
polyhedral, that is, near each point a finite simplicial complex.  On finite complexes the notions
agree, and on the parabola they do not.

## Main results

* `Published2.Links.PLChart.exists_chart_iff`: the charts.
* `Published2.Links.PLChart.isManifold_iff`, `isManifold_space_iff`: the manifolds.
* `Published2.Links.PLChart.mem_boundary_iff`, `boundary_space`: the boundaries.
* `Published2.Links.PLChart.exists_isPLManifoldSet_not_isManifold`: the parabola.
-/

open Set Filter Topology Geometry Published2.PiecewiseLinear

namespace Published2.Links.PLChart

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W]

/-- The subset `X` of a vector space is **polyhedral at** `x`: it contains a finite simplicial
complex which is a neighbourhood of `x` in `X`. -/
def IsPolyhedralAt (X : Set V) (x : V) : Prop :=
  ∃ K : SimplicialComplex ℝ V, K.faces.Finite ∧ K.space ⊆ X ∧ K.space ∈ 𝓝[X] x

/-! ### Finite complexes and finite-dimensional subspaces -/

/-- The image of a finite complex under an injective affine map is a finite complex. -/
theorem exists_complex_image {K : SimplicialComplex ℝ V} (hK : K.faces.Finite) (g : V →ᴬ[ℝ] W)
    (hg : InjOn g K.space) :
    ∃ L : SimplicialComplex ℝ W, L.faces.Finite ∧ L.space = g '' K.space := by
  classical
  obtain ⟨L, -, hL, h⟩ := Canon.exists_imageComplex hK (fun s _ => ⟨g, fun _ _ => rfl⟩)
    (fun s hs => hg.mono (K.convexHull_subset_space hs)) fun s hs t ht x hx y hy h =>
      ⟨t, ht, rfl, hg (K.convexHull_subset_space hs hx) (K.convexHull_subset_space ht hy) h ▸ hy⟩
  exact ⟨L, hL, h⟩

/-- A finite complex lies in a finite-dimensional subspace. -/
theorem exists_finiteDimensional {K : SimplicialComplex ℝ V} (hK : K.faces.Finite) :
    ∃ S : Submodule ℝ V, FiniteDimensional ℝ S ∧ K.space ⊆ S := by
  refine ⟨Submodule.span ℝ (⋃ s ∈ K.faces, (s : Set V)),
    FiniteDimensional.span_of_finite ℝ (hK.biUnion fun s _ => s.finite_toSet), fun x hx => ?_⟩
  obtain ⟨s, hs, hx⟩ := SimplicialComplex.mem_space_iff.1 hx
  exact convexHull_min ((subset_biUnion_of_mem (u := fun s : Finset V => (s : Set V)) hs).trans
    Submodule.subset_span) (Submodule.convex _) hx

/-- A finite complex inside a finite-dimensional subspace is a finite complex of the subspace. -/
theorem exists_complex_subspace {K : SimplicialComplex ℝ V} (hK : K.faces.Finite)
    {S : Submodule ℝ V} [FiniteDimensional ℝ S] (hS : K.space ⊆ S) :
    ∃ L : SimplicialComplex ℝ S, L.faces.Finite ∧ L.space = (↑) ⁻¹' K.space := by
  obtain ⟨π, hπ⟩ := Submodule.ClosedComplemented.of_finiteDimensional S
  have hπ' : ∀ x ∈ K.space, (π x : V) = x := fun x hx => congrArg Subtype.val (hπ ⟨x, hS hx⟩)
  obtain ⟨L, hL, h⟩ := exists_complex_image hK π.toContinuousAffineMap fun x hx y hy h => by
    rw [← hπ' x hx, ← hπ' y hy]
    exact congrArg Subtype.val h
  refine ⟨L, hL, h.trans (Set.ext fun s => ⟨?_, fun hs => ⟨s, hs, hπ s⟩⟩)⟩
  rintro ⟨x, hx, rfl⟩
  exact mem_preimage.2 (mem_of_eq_of_mem (hπ' x hx) hx)

/-- A set that is polyhedral at a point contains there arbitrarily small finite complexes. -/
theorem IsPolyhedralAt.exists_subset {X : Set V} {x : V} (h : IsPolyhedralAt X x) (hx : x ∈ X)
    {U : Set V} (hU : IsOpen U) (hxU : x ∈ U) :
    ∃ K : SimplicialComplex ℝ V, K.faces.Finite ∧ K.space ⊆ X ∩ U ∧ K.space ∈ 𝓝[X] x := by
  obtain ⟨K, hK, hKX, hKx⟩ := h
  obtain ⟨S, hfin, hS⟩ := exists_finiteDimensional hK
  obtain ⟨L, hL, hLK⟩ := exists_complex_subspace hK hS
  have hxK : x ∈ K.space := mem_of_mem_nhdsWithin hx hKx
  obtain ⟨L', hL', hsub, O, hO, hxO, hOL⟩ := Canon.exists_complex_nhds hL
    (hU.preimage continuous_subtype_val) (x := ⟨x, hS hxK⟩) ⟨hLK ▸ hxK, hxU⟩
  obtain ⟨K', hK', hKL⟩ := exists_complex_image hL' S.subtypeL.toContinuousAffineMap
    Subtype.val_injective.injOn
  obtain ⟨O', hO', rfl⟩ := isOpen_induced_iff.1 hO
  refine ⟨K', hK', ?_, ?_⟩
  · rw [hKL]
    rintro _ ⟨y, hy, rfl⟩
    have := hsub hy
    rw [hLK] at this
    exact ⟨hKX this.1, this.2⟩
  · filter_upwards [hKx, mem_nhdsWithin_of_mem_nhds (hO'.mem_nhds hxO)] with y hy hyO
    rw [hKL]
    exact ⟨⟨y, hS hy⟩, hOL ⟨hLK ▸ hy, hyO⟩, rfl⟩

/-! ### Piecewise-affine and piecewise-linear maps -/

/-- A piecewise-affine map is piecewise linear. -/
theorem isPL_of_isPiecewiseAffineOn {P : Set V} {Q : Set W} {f : P → Q} {g : V → W}
    (h : ∀ x : P, (f x : W) = g x) (hg : Canon.IsPiecewiseAffineOn g P) : PLBlob.IsPL f := by
  classical
  refine PLBlob.isPL_iff.2 ⟨continuous_induced_rng.2 ?_, fun x => ?_⟩
  · exact (continuousOn_iff_continuous_domRestrict.1 hg.1).congr fun x => (h x).symm
  · obtain ⟨U, hU, A, hA, hUA⟩ := hg.2 x x.2
    refine ⟨(↑) ⁻¹' U, preimage_coe_mem_nhds_subtype.2 hU,
      hA.toFinset.image ContinuousAffineMap.toAffineMap, fun y hy => ?_⟩
    obtain ⟨a, ha, hya⟩ := hUA y hy
    exact ⟨a, Finset.mem_image_of_mem _ (hA.mem_toFinset.2 ha), (h y).trans hya⟩

/-- A piecewise-linear map of a set that lies locally in finite-dimensional subspaces is piecewise
affine. -/
theorem isPiecewiseAffineOn_of_isPL {P : Set V} {Q : Set W} {f : P → Q} {g : V → W}
    (h : ∀ x : P, (f x : W) = g x) (hf : PLBlob.IsPL f)
    (hP : ∀ x ∈ P, ∃ S : Submodule ℝ V, FiniteDimensional ℝ S ∧ (S : Set V) ∈ 𝓝[P] x) :
    Canon.IsPiecewiseAffineOn g P := by
  obtain ⟨hc, hsel⟩ := PLBlob.isPL_iff.1 hf
  refine ⟨continuousOn_iff_continuous_domRestrict.2
    ((continuous_subtype_val.comp hc).congr fun x => h x), fun x hx => ?_⟩
  obtain ⟨S, hfin, hS⟩ := hP x hx
  obtain ⟨π, hπ⟩ := Submodule.ClosedComplemented.of_finiteDimensional S
  obtain ⟨u, hu, A, hA⟩ := hsel ⟨x, hx⟩
  let c : (V →ᵃ[ℝ] W) → (V →ᴬ[ℝ] W) := fun a =>
    ContinuousAffineMap.comp ⟨a.comp S.subtype.toAffineMap,
      AffineMap.continuous_of_finiteDimensional _⟩ π.toContinuousAffineMap
  refine ⟨S ∩ (↑) '' u, inter_mem hS (mem_nhdsWithin_iff_exists_mem_nhds_inter.2 ?_), c '' A,
    A.finite_toSet.image c, ?_⟩
  · obtain ⟨v, hv, hvu⟩ := mem_nhds_subtype P ⟨x, hx⟩ u |>.1 hu
    exact ⟨v, hv, fun y hy => ⟨⟨y, hy.2⟩, hvu hy.1, rfl⟩⟩
  · rintro _ ⟨hyS, y, hy, rfl⟩
    obtain ⟨a, ha, hya⟩ := hA y hy
    refine ⟨c a, mem_image_of_mem c ha, (h y).symm.trans (hya.trans ?_)⟩
    exact congrArg a (congrArg Subtype.val (hπ ⟨y, hyS⟩)).symm

/-! ### Charts -/

variable {n : ℕ}

/-- In a finite-dimensional space the piecewise-linear maps are the piecewise-affine ones. -/
theorem isPiecewiseAffineOn_iff_isPL [FiniteDimensional ℝ V] {P : Set V} {Q : Set W} {f : P → Q}
    {g : V → W} (h : ∀ x : P, (f x : W) = g x) :
    Canon.IsPiecewiseAffineOn g P ↔ PLBlob.IsPL f :=
  ⟨isPL_of_isPiecewiseAffineOn h, fun hf => isPiecewiseAffineOn_of_isPL h hf fun _ _ =>
    ⟨⊤, inferInstance, univ_mem⟩⟩

/-- The half-space is polyhedral. -/
theorem isPolyhedralAt_halfSpace {y : Fin n → ℝ} (hy : ∀ i : Fin n, i.val = 0 → 0 ≤ y i) :
    IsPolyhedralAt {z : Fin n → ℝ | ∀ i : Fin n, i.val = 0 → 0 ≤ z i} y := by
  obtain ⟨a, b, -, -, hsub, hnhds, -⟩ := exists_box_halfSpace hy
  obtain ⟨T, hT, hTs, -⟩ := SimplicialComplex.exists_space_eq_Icc a b finite_empty
  exact ⟨T, hT, hTs ▸ hsub, hTs ▸ hnhds⟩

/-- A subset is polyhedral at each point of a chart. -/
theorem isPolyhedralAt_of_chart {X : Set V} (c : Chart n X) {x : V} (hx : x ∈ X ∩ c.source) :
    IsPolyhedralAt X x := by
  classical
  set e := c.toPLHomeo
  obtain ⟨hc, hsel⟩ := PLBlob.isPL_iff.1 e.symm.isPL
  obtain ⟨u, hu, A, hA⟩ := hsel (e ⟨x, hx⟩)
  let S : Submodule ℝ V := A.sup fun a => a.linear.range ⊔ Submodule.span ℝ {a 0}
  have hS : ∀ a ∈ A, ∀ z, a z ∈ S := fun a ha z => by
    refine Finset.le_sup (f := fun a : (Fin n → ℝ) →ᵃ[ℝ] V =>
      a.linear.range ⊔ Submodule.span ℝ {a 0}) ha ?_
    rw [show a z = a.linear z + a 0 by simpa using a.map_vadd 0 z]
    exact Submodule.add_mem_sup ⟨z, rfl⟩ (Submodule.mem_span_singleton_self _)
  have : FiniteDimensional ℝ S := Submodule.finiteDimensional_finset_sup A _
  obtain ⟨π, hπ⟩ := Submodule.ClosedComplemented.of_finiteDimensional S
  obtain ⟨O, hO, hOu⟩ := mem_nhds_subtype _ (e ⟨x, hx⟩) u |>.1 hu
  obtain ⟨O, hOsub, hO, hyO⟩ := mem_nhds_iff.1 hO
  obtain ⟨L, hL, hLsub, hLy⟩ := (isPolyhedralAt_halfSpace (e ⟨x, hx⟩).2.1).exists_subset
    (e ⟨x, hx⟩).2.1 (hO.inter c.isOpen_target) ⟨hyO, (e ⟨x, hx⟩).2.2⟩
  let g : (Fin n → ℝ) → V := fun z => if h : z ∈ _ ∩ c.target then (e.symm ⟨z, h⟩ : V) else 0
  have hg : ∀ z, (e.symm z : V) = g z := fun z => by rw [show g z = _ from dif_pos z.2]
  have hLt : L.space ⊆ _ ∩ c.target := fun z hz => ⟨(hLsub hz).1, (hLsub hz).2.2⟩
  have hLg : ∀ z ∈ L.space, (π (g z) : V) = g z := fun z hz => by
    obtain ⟨a, ha, haz⟩ := hA ⟨z, hLt hz⟩ (hOu (hOsub (hLsub hz).2.1))
    rw [← hg ⟨z, hLt hz⟩, show (e.symm ⟨z, hLt hz⟩ : V) = a z from haz]
    exact congrArg Subtype.val (hπ ⟨_, hS a ha z⟩)
  have hpw : Canon.IsPiecewiseAffineOn (π ∘ g) L.space :=
    (Canon.isPiecewiseAffineOn_continuousAffineMap π.toContinuousAffineMap univ).comp
      (((isPiecewiseAffineOn_iff_isPL hg).2 e.symm.isPL).mono hLt) (mapsTo_univ _ _)
  have hinj : InjOn (π ∘ g) L.space := fun z hz w hw h => by
    have := (hLg z hz).symm.trans ((congrArg Subtype.val h).trans (hLg w hw))
    rw [← hg ⟨z, hLt hz⟩, ← hg ⟨w, hLt hw⟩] at this
    exact congrArg Subtype.val (e.symm.toHomeomorph.injective (Subtype.ext this))
  obtain ⟨K₁, -, hK₁, hK₁s, -, -⟩ := Canon.exists_inverse_of_injOn hL hpw hinj
  obtain ⟨K, hK, hKs⟩ := exists_complex_image hK₁ S.subtypeL.toContinuousAffineMap
    Subtype.val_injective.injOn
  have hKg : K.space = g '' L.space := by
    rw [hKs, hK₁s, image_image]
    exact image_congr hLg
  refine ⟨K, hK, ?_, ?_⟩
  · rw [hKg]
    rintro _ ⟨z, hz, rfl⟩
    rw [← hg ⟨z, hLt hz⟩]
    exact (e.symm _).2.1
  · rw [← nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds (c.isOpen_source.mem_nhds hx.2)),
      ← preimage_coe_mem_nhds_subtype (a := ⟨x, hx⟩)]
    filter_upwards [e.toHomeomorph.continuous.continuousAt.preimage_mem_nhds
      (preimage_coe_mem_nhds_subtype.2 (nhdsWithin_mono _ inter_subset_left hLy))] with v hv
    rw [mem_preimage, hKg]
    exact ⟨e v, hv, by rw [← hg, PLBlob.PLHomeo.symm_apply_apply]⟩

/-- A piecewise-affine injection of a finite complex has a piecewise-affine inverse. -/
theorem exists_inverse [FiniteDimensional ℝ W] {K : SimplicialComplex ℝ V} (hK : K.faces.Finite)
    {f : V → W} (hf : Canon.IsPiecewiseAffineOn f K.space) (hinj : InjOn f K.space) :
    ∃ g : W → V, Canon.IsPiecewiseAffineOn g (f '' K.space) ∧ LeftInvOn g f K.space := by
  obtain ⟨S, hfin, hS⟩ := exists_finiteDimensional hK
  obtain ⟨L, hL, hLK⟩ := exists_complex_subspace hK hS
  obtain ⟨-, g, -, -, hg, hinv⟩ := Canon.exists_inverse_of_injOn hL (f := f ∘ S.subtypeL)
    (hf.comp (Canon.isPiecewiseAffineOn_continuousAffineMap S.subtypeL.toContinuousAffineMap _)
      hLK.subset) fun x hx y hy h =>
        Subtype.ext (hinj (hLK.subset hx) (hLK.subset hy) h)
  refine ⟨S.subtypeL ∘ g, ((Canon.isPiecewiseAffineOn_continuousAffineMap
    S.subtypeL.toContinuousAffineMap univ).comp hg (mapsTo_univ _ _)).mono ?_, fun x hx => ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨⟨x, hS hx⟩, hLK ▸ hx, rfl⟩
  · exact congrArg Subtype.val (hinv (x := ⟨x, hS hx⟩) (hLK ▸ hx))

variable [NeZero n]

/-- The half-space by its first coordinate. -/
theorem halfSpace_eq :
    {y : Fin n → ℝ | ∀ i : Fin n, i.val = 0 → 0 ≤ y i} = {y | 0 ≤ y 0} :=
  Set.ext fun _ => ⟨fun h => h 0 rfl, fun h i hi => (Fin.ext hi : i = 0) ▸ h⟩

/-- Where a subset is polyhedral, its charts have piecewise-affine inverses. -/
theorem isPiecewiseAffineOn_invFunOn {X U : Set V} {f : V → Fin n → ℝ}
    (hf : Canon.IsPLChartOn n X U f) (hX : ∀ x ∈ X ∩ U, IsPolyhedralAt X x) :
    Canon.IsPiecewiseAffineOn (Function.invFunOn f (X ∩ U)) (f '' (X ∩ U)) := by
  refine Canon.isPiecewiseAffineOn_of_locally ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨K, hK, hKsub, hKx⟩ := (hX x hx).exists_subset hx.1 hf.isOpen hx.2
  obtain ⟨O, hO, hxO, hOK⟩ := mem_nhdsWithin.1 hKx
  obtain ⟨h, hh, hinv⟩ := exists_inverse hK (hf.isPiecewiseAffineOn.mono hKsub)
    (hf.injOn.mono hKsub)
  obtain ⟨W, hW, hWeq⟩ := (hf.mono (hO.inter hf.isOpen) inter_subset_right).exists_isOpen
  refine ⟨W, hW, (hWeq.subset (mem_image_of_mem f ⟨hx.1, hxO, hx.2⟩)).1, ?_⟩
  have hmem : ∀ z ∈ f '' (X ∩ U) ∩ W, ∃ y ∈ K.space, f y = z := by
    rintro _ ⟨⟨y, hy, rfl⟩, hzW⟩
    obtain ⟨y', hy', he⟩ := hWeq.superset ⟨hzW, hf.nonneg hy⟩
    exact ⟨y', hOK ⟨hy'.2.1, hy'.1⟩, he⟩
  refine (hh.mono fun z hz => ?_).congr fun z hz => ?_
  · obtain ⟨y, hy, rfl⟩ := hmem z hz
    exact mem_image_of_mem f hy
  · obtain ⟨y, hy, rfl⟩ := hmem z hz
    rw [hinv hy, hf.injOn.leftInvOn_invFunOn (hKsub hy)]

/-- **The charts.** A map is a piecewise-linear chart of a subset if and only if it is a
piecewise-affine embedding onto an open part of the half-space and the subset is polyhedral at the
points of the chart. -/
theorem exists_chart_iff {X U : Set V} {f : V → Fin n → ℝ} :
    (∃ c : Chart n X, c.source = U ∧ ∀ x, (c.toPLHomeo x : Fin n → ℝ) = f x) ↔
      Canon.IsPLChartOn n X U f ∧ ∀ x ∈ X ∩ U, IsPolyhedralAt X x := by
  constructor
  · rintro ⟨c, rfl, hf⟩
    have hX : ∀ x ∈ X ∩ c.source, IsPolyhedralAt X x := fun x hx => isPolyhedralAt_of_chart c hx
    refine ⟨⟨c.isOpen_source, isPiecewiseAffineOn_of_isPL hf c.toPLHomeo.isPL fun x hx => ?_,
      ?_, c.target, c.isOpen_target, ?_⟩, hX⟩
    · obtain ⟨K, hK, -, hKx⟩ := hX x hx
      obtain ⟨S, hfin, hS⟩ := exists_finiteDimensional hK
      exact ⟨S, hfin, mem_of_superset (nhdsWithin_mono x inter_subset_left hKx) hS⟩
    · rw [show (X ∩ c.source).domRestrict f = Subtype.val ∘ c.toPLHomeo from
        funext fun x => (hf x).symm]
      exact IsEmbedding.subtypeVal.comp c.toPLHomeo.toHomeomorph.isEmbedding
    · rw [inter_comm c.target, ← halfSpace_eq]
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact hf ⟨x, hx⟩ ▸ (c.toPLHomeo ⟨x, hx⟩).2
      · intro hy
        refine ⟨c.toPLHomeo.symm ⟨y, hy⟩, (c.toPLHomeo.symm ⟨y, hy⟩).2, ?_⟩
        rw [← hf, PLBlob.PLHomeo.apply_symm_apply]
  · rintro ⟨hf, hX⟩
    obtain ⟨O, hO, hfO⟩ := hf.exists_isOpen
    rw [inter_comm O, ← halfSpace_eq] at hfO
    have hinv := hf.injOn.leftInvOn_invFunOn
    have hmem : ∀ y : ↥({y : Fin n → ℝ | ∀ i : Fin n, i.val = 0 → 0 ≤ y i} ∩ O),
        ∃ x, x ∈ X ∩ U ∧ f x = y := fun y => hfO.superset y.2
    have hpl := isPiecewiseAffineOn_invFunOn hf hX
    rw [hfO] at hpl
    refine ⟨⟨U, hf.isOpen, O, hO, {
      toFun := fun x => ⟨f x, hfO.subset (mem_image_of_mem f x.2)⟩
      invFun := fun y => ⟨Function.invFunOn f (X ∩ U) y, Function.invFunOn_mem (hmem y)⟩
      left_inv := fun x => Subtype.ext (hinv x.2)
      right_inv := fun y => Subtype.ext (Function.invFunOn_eq (hmem y))
      continuous_toFun := hf.isEmbedding.continuous.subtype_mk _
      continuous_invFun := (continuousOn_iff_continuous_domRestrict.1 hpl.1).subtype_mk _
      isPL_toFun := isPL_of_isPiecewiseAffineOn (fun _ => rfl) hf.isPiecewiseAffineOn
      isPL_invFun := isPL_of_isPiecewiseAffineOn (fun _ => rfl) hpl }⟩, rfl, fun _ => rfl⟩

/-- A chart is given by a map of the ambient space. -/
theorem exists_isPLChartOn {X : Set V} (c : Chart n X) :
    ∃ f : V → Fin n → ℝ, (∀ x, (c.toPLHomeo x : Fin n → ℝ) = f x) ∧
      Canon.IsPLChartOn n X c.source f := by
  classical
  let f : V → Fin n → ℝ := fun x => if h : x ∈ X ∩ c.source then c.toPLHomeo ⟨x, h⟩ else 0
  have hf : ∀ x, (c.toPLHomeo x : Fin n → ℝ) = f x := fun x => by rw [show f x = _ from dif_pos x.2]
  exact ⟨f, hf, (exists_chart_iff.1 ⟨c, rfl, hf⟩).1⟩

/-- Where a subset is polyhedral, its piecewise-affine charts restrict to piecewise-linear ones. -/
theorem exists_chart_of_isPLChartOn {X U : Set V} {f : V → Fin n → ℝ} {x : V} (hx : x ∈ X ∩ U)
    (hf : Canon.IsPLChartOn n X U f) (h : IsPolyhedralAt X x) :
    ∃ (c : Chart n X) (hx : x ∈ X ∩ c.source), (c.toPLHomeo ⟨x, hx⟩ : Fin n → ℝ) = f x := by
  obtain ⟨K, hK, hKX, hKx⟩ := h
  obtain ⟨O, hO, hxO, hOK⟩ := mem_nhdsWithin.1 hKx
  obtain ⟨c, hc, hcf⟩ := exists_chart_iff.2 ⟨hf.mono (hO.inter hf.isOpen) inter_subset_right,
    fun y hy => ⟨K, hK, hKX, mem_nhdsWithin.2 ⟨O, hO, hy.2.1, hOK⟩⟩⟩
  exact ⟨c, ⟨hx.1, hc ▸ ⟨hxO, hx.2⟩⟩, hcf _⟩

/-- **The manifolds.** A subset is a piecewise-linear manifold if and only if it has
piecewise-affine charts and is polyhedral at each of its points. -/
theorem isManifold_iff {X : Set V} :
    IsManifold n X ↔ Canon.IsPLManifoldSet n X ∧ ∀ x ∈ X, IsPolyhedralAt X x := by
  constructor
  · intro h
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩ <;> obtain ⟨c, hc⟩ := h x hx
    · obtain ⟨f, -, hf⟩ := exists_isPLChartOn c
      exact ⟨_, f, hf, hc⟩
    · exact isPolyhedralAt_of_chart c ⟨hx, hc⟩
  · rintro ⟨h, hX⟩ x hx
    obtain ⟨U, f, hf, hxU⟩ := h x hx
    obtain ⟨c, hc, -⟩ := exists_chart_of_isPLChartOn ⟨hx, hxU⟩ hf (hX x hx)
    exact ⟨c, hc.2⟩

/-- **The boundary points.** -/
theorem mem_boundary_iff {X : Set V} {x : V} :
    x ∈ boundary n X ↔ x ∈ Canon.plBoundary n X ∧ IsPolyhedralAt X x := by
  constructor
  · rintro ⟨c, hx, i, hi, h0⟩
    obtain rfl : i = 0 := Fin.ext hi
    obtain ⟨f, hcf, hf⟩ := exists_isPLChartOn c
    exact ⟨⟨hx.1, _, f, hf, hx.2, by rw [← h0, hcf]⟩, isPolyhedralAt_of_chart c hx⟩
  · rintro ⟨⟨hx, U, f, hf, hxU, h0⟩, hX⟩
    obtain ⟨c, hc, hcf⟩ := exists_chart_of_isPLChartOn ⟨hx, hxU⟩ hf hX
    exact ⟨c, hc, 0, rfl, hcf ▸ h0⟩

/-- The two notions of a manifold agree on finite complexes. -/
theorem isManifold_space_iff {K : SimplicialComplex ℝ V} (hK : K.faces.Finite) :
    IsManifold n K.space ↔ Canon.IsPLManifoldSet n K.space :=
  isManifold_iff.trans (and_iff_left fun _ _ => ⟨K, hK, subset_rfl, self_mem_nhdsWithin⟩)

/-- The two notions of the boundary agree on finite complexes. -/
theorem boundary_space {K : SimplicialComplex ℝ V} (hK : K.faces.Finite) :
    boundary n K.space = Canon.plBoundary n K.space :=
  Set.ext fun _ => mem_boundary_iff.trans
    (and_iff_left ⟨K, hK, subset_rfl, self_mem_nhdsWithin⟩)

/-! ### The parabola -/

/-- **The parabola** has piecewise-affine charts, but it is not a piecewise-linear manifold. -/
theorem exists_isPLManifoldSet_not_isManifold :
    ∃ X : Set (ℝ × ℝ), Canon.IsPLManifoldSet 1 X ∧ ¬ IsManifold 1 X := by
  let X : Set (ℝ × ℝ) := {p | p.2 = p.1 ^ 2}
  refine ⟨X, fun x _ => ?_, fun h => ?_⟩
  · let f : ℝ × ℝ →ᴬ[ℝ] Fin 1 → ℝ := ContinuousAffineMap.comp
      ⟨AffineMap.pi fun _ => AffineMap.id ℝ ℝ - AffineMap.const ℝ ℝ (x.1 - 1),
        AffineMap.continuous_of_finiteDimensional _⟩
          (ContinuousLinearMap.fst ℝ ℝ ℝ).toContinuousAffineMap
    have hf : ∀ p i, f p i = p.1 - (x.1 - 1) := fun p i => rfl
    let g : (Fin 1 → ℝ) → ℝ × ℝ := fun y => (y 0 + (x.1 - 1), (y 0 + (x.1 - 1)) ^ 2)
    have hgf : ∀ p ∈ X, g (f p) = p := fun p hp => by
      simp only [g, hf, sub_add_cancel]
      exact Prod.ext rfl hp.symm
    refine ⟨{p | x.1 - 1 < p.1}, f, ⟨isOpen_lt continuous_const continuous_fst,
      Canon.isPiecewiseAffineOn_continuousAffineMap f _, ?_, {y | 0 < y 0},
      isOpen_lt continuous_const (continuous_apply 0), ?_⟩, sub_one_lt x.1⟩
    · have : g ∘ (X ∩ {p | x.1 - 1 < p.1}).domRestrict f = Subtype.val :=
        funext fun p => hgf p p.2.1
      exact IsEmbedding.of_comp (g := g) (f.continuous.comp continuous_subtype_val) (by fun_prop)
        (this ▸ IsEmbedding.subtypeVal)
    · ext y
      constructor
      · rintro ⟨p, ⟨-, hp⟩, rfl⟩
        have : 0 < f p 0 := sub_pos.2 hp
        exact ⟨this, this.le⟩
      · rintro ⟨hy, -⟩
        refine ⟨g y, ⟨rfl, show x.1 - 1 < y 0 + (x.1 - 1) from lt_add_of_pos_left _ hy⟩,
          funext fun i => ?_⟩
        rw [hf, Subsingleton.elim i 0]
        exact add_sub_cancel_right _ _
  · obtain ⟨K, hK, hKX, hK0⟩ := (isManifold_iff.1 h).2 0 (show (0 : ℝ) = 0 ^ 2 by simp)
    have hsub : ∀ s ∈ K.faces, (s : Set (ℝ × ℝ)).Subsingleton := fun s hs u hu v hv => by
      have key : ∀ p ∈ convexHull ℝ (s : Set (ℝ × ℝ)), p.2 = p.1 ^ 2 := fun p hp =>
        hKX (K.convexHull_subset_space hs hp)
      have hu' := subset_convexHull ℝ _ hu
      have hv' := subset_convexHull ℝ _ hv
      have h1 := key _ hu'
      have h2 := key _ hv'
      have h3 := key _ (convex_convexHull ℝ _ hu' hv' one_half_pos.le one_half_pos.le
        (add_halves (1 : ℝ)))
      simp only [Prod.snd_add, Prod.smul_snd, Prod.fst_add, Prod.smul_fst, smul_eq_mul, h1,
        h2] at h3
      have h4 : u.1 = v.1 := sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
        (show (u.1 - v.1) ^ 2 = 0 by linear_combination 4 * h3))
      exact Prod.ext h4 (by rw [h1, h2, h4])
    have hfin : K.space.Finite := (hK.biUnion fun s _ => s.finite_toSet).subset fun p hp => by
      obtain ⟨s, hs, hps⟩ := SimplicialComplex.mem_space_iff.1 hp
      rw [(hsub s hs).convex.convexHull_eq] at hps
      exact mem_biUnion hs hps
    let γ : ℝ → ℝ × ℝ := fun t => (t, t ^ 2)
    have hγ : Continuous γ := by fun_prop
    have h0 : γ ⁻¹' K.space ∈ 𝓝 0 := by
      have : Tendsto γ (𝓝 0) (𝓝[X] 0) := tendsto_nhdsWithin_iff.2
        ⟨hγ.tendsto' 0 0 (by simp [γ]), .of_forall fun t => rfl⟩
      exact this hK0
    exact infinite_of_mem_nhds 0 h0 (hfin.preimage fun s _ t _ h => congrArg Prod.fst h)

end Published2.Links.PLChart
