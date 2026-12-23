import Canon.Bridge.Proofs.Pachner.PLEquiv
import Canon.Lemmas.SimplicialComplex.BasisRealization
import Canon.Lemmas.SimplicialComplex.PiecewiseAffine
import Canon.Other.Proofs.Lemmas.Manifold.PL.Cells

/-!
# Piecewise linear homeomorphisms of finite complexes in two versions

A finite complex with vertex set `V` has its standard realisation once in `V →₀ ℝ`, as a geometric
complex of Mathlib, and once in `V → ℝ`, as the set `Canon.geometricRealization`. This file shows
that the piecewise linear homeomorphisms of the first are those of the second.

## Main results

* `Published2.Links.PiecewiseLinear.coe_mem_geometricRealization_iff`: the realisations agree.
* `Published2.Links.PiecewiseLinear.isPiecewiseAffineOn_iff_isPLMap`: the piecewise linear maps
  agree.
* `Published2.Links.PiecewiseLinear.exists_plHomeomorph_iff_exists_plEquiv`: the piecewise linear
  homeomorphisms agree.
-/

open Set Geometry Geometry.SimplicialComplex

noncomputable section

namespace Published2.Links.PiecewiseLinear

variable {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V]

/-- **The two realisations agree.** A finitely supported function on the vertices lies in the
polyhedron of the standard realisation of `K` exactly when, read as a function, it lies in
`Canon.geometricRealization K`. -/
theorem coe_mem_geometricRealization_iff (K : AbstractSimplicialComplex V) (x : V →₀ ℝ) :
    ⇑x ∈ Canon.geometricRealization K ↔
      x ∈ (onFinsupp (𝕜 := ℝ) K.toPreAbstractSimplicialComplex).space := by
  rw [mem_space_onFinsupp]
  simp only [Canon.geometricRealization, mem_iUnion, exists_prop]
  refine exists_congr fun s => and_congr_right fun _ => ?_
  constructor
  · rintro ⟨⟨h0, h1⟩, h2⟩
    exact ⟨h0, (Finset.sum_subset (Finset.subset_univ s) fun i _ hi => h2 i hi).trans h1, h2⟩
  · rintro ⟨h0, h1, h2⟩
    exact ⟨⟨h0, (Finset.sum_subset (Finset.subset_univ s) fun i _ hi => h2 i hi).symm.trans h1⟩, h2⟩

/-- The polyhedron of the standard realisation, carried to `V → ℝ`. -/
theorem image_space_onFinsupp (K : AbstractSimplicialComplex V) :
    Finsupp.linearEquivFunOnFinite ℝ ℝ V ''
      (onFinsupp (𝕜 := ℝ) K.toPreAbstractSimplicialComplex).space =
      Canon.geometricRealization K := by
  ext x
  obtain ⟨y, rfl⟩ := (Finsupp.linearEquivFunOnFinite ℝ ℝ V).surjective x
  rw [(Finsupp.linearEquivFunOnFinite ℝ ℝ V).injective.mem_set_image]
  exact (coe_mem_geometricRealization_iff K y).symm

/-- **The piecewise linear maps agree.** A map on `V → ℝ` is piecewise affine on
`Canon.geometricRealization K` exactly when it is a piecewise linear map on the polyhedron of the
standard realisation of `K`. -/
theorem isPiecewiseAffineOn_iff_isPLMap (K : AbstractSimplicialComplex V)
    (f : (V → ℝ) → W → ℝ) :
    Canon.IsPiecewiseAffineOn f (Canon.geometricRealization K) ↔
      (onFinsupp (𝕜 := ℝ) K.toPreAbstractSimplicialComplex).IsPLMap fun x => f x := by
  set P := onFinsupp (𝕜 := ℝ) K.toPreAbstractSimplicialComplex with hP
  have hfin : P.faces.Finite :=
    PreAbstractSimplicialComplex.finite_faces_realisation (Set.toFinite _)
  set Φ := Finsupp.linearEquivFunOnFinite ℝ ℝ V with hΦ
  have himg : Φ '' P.space = Canon.geometricRealization K := image_space_onFinsupp K
  constructor
  · intro hf
    let Q := P.imageOfInjOn Φ.toLinearMap Φ.injective.injOn
    have hQ : Q.faces.Finite := finite_faces_imageOfInjOn _ _ _ hfin
    have hQs : Q.space = Canon.geometricRealization K := (space_imageOfInjOn _ _ _).trans himg
    obtain ⟨A, hA, hsel⟩ := hf.exists_finite_selection
      (hQs ▸ isCompact_space_of_finite_faces hQ)
    have hfQ : Q.IsPLMap fun x => f x := by
      refine isPLMap_of_forall_exists_mem hQ (by rw [hQs]; exact hf.1)
        (A := (hA.image fun g => g.toAffineMap).toFinset) fun x hx => ?_
      obtain ⟨g, hg, hgx⟩ := hsel x (hQs ▸ hx)
      exact ⟨g.toAffineMap, by simpa using ⟨g, hg, rfl⟩, hgx⟩
    let e : PLEquiv P Q := PLEquiv.ofLinearBijOn hfin hQ Φ.toLinearMap (by
      rw [space_imageOfInjOn]
      exact Φ.injective.injOn.bijOn_image)
    exact hfQ.comp e.isPLMap_toFun
  · rintro ⟨-, T, hT, hTP, hg⟩
    choose g hg using hg
    have := hT.to_subtype
    have hU : Canon.geometricRealization K =
        ⋃ t : T.faces, Φ '' convexHull ℝ ((t : Finset (V →₀ ℝ)) : Set (V →₀ ℝ)) := by
      rw [← himg, ← hTP, space, image_iUnion₂, biUnion_eq_iUnion]
    rw [hU]
    refine PreAbstractSimplicialComplex.isPiecewiseAffineOn_of_finite_cover _ (fun t => ?_)
      (fun t => (g t t.2).comp Φ.symm.toLinearMap.toAffineMap) ?_
    · show IsClosed (Φ.toLinearMap '' _)
      rw [LinearMap.image_convexHull]
      exact ((t.1.finite_toSet.image _).isCompact_convexHull ℝ).isClosed
    · rintro t _ ⟨y, hy, rfl⟩
      have hyP : y ∈ P.space := hTP ▸ T.convexHull_subset_space t.2 hy
      refine (hg t t.2 ⟨y, hyP⟩ hy).trans ?_
      show g t t.2 y = g t t.2 (Φ.symm (Φ y))
      rw [Φ.symm_apply_apply]

/-- A piecewise linear map followed by a linear map is piecewise linear. -/
theorem isPLMap_linear_comp {E F G : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F]
    [Module ℝ F] [AddCommGroup G] [Module ℝ G] {K : SimplicialComplex ℝ E} {f : K.space → F}
    (hf : K.IsPLMap f) (Φ : F →ₗ[ℝ] G) : K.IsPLMap fun x => Φ (f x) := by
  obtain ⟨hK, T, hT, hTK, h⟩ := hf
  refine ⟨hK, T, hT, hTK, fun s hs => ?_⟩
  obtain ⟨g, hg⟩ := h s hs
  exact ⟨Φ.toAffineMap.comp g, fun x hx => congrArg Φ (hg x hx)⟩

variable [DecidableEq W]

/-- **The piecewise linear homeomorphisms agree.** Two maps between `V → ℝ` and `W → ℝ` are the
map and the inverse of a `Canon.PLHomeomorph` from `K` to `L` exactly when they restrict to a
piecewise linear homeomorphism from the standard realisation of `K` to that of `L` and to its
inverse. -/
theorem exists_plHomeomorph_iff_exists_plEquiv (K : AbstractSimplicialComplex V)
    (L : AbstractSimplicialComplex W) (f : (V → ℝ) → W → ℝ) (g : (W → ℝ) → V → ℝ) :
    (∃ h : Canon.PLHomeomorph K L, h.toFun = f ∧ h.invFun = g) ↔
      ∃ e : PLEquiv (onFinsupp (𝕜 := ℝ) K.toPreAbstractSimplicialComplex)
          (onFinsupp (𝕜 := ℝ) L.toPreAbstractSimplicialComplex),
        (∀ x, ⇑(e.toFun x : W →₀ ℝ) = f x) ∧ ∀ y, ⇑(e.invFun y : V →₀ ℝ) = g y := by
  constructor
  · rintro ⟨h, rfl, rfl⟩
    have hK := fun x => coe_mem_geometricRealization_iff K x
    have hL := fun y => coe_mem_geometricRealization_iff L y
    refine ⟨⟨⟨fun x => ⟨Finsupp.equivFunOnFinite.symm (h.toFun x),
          (hL _).1 (h.mapsTo ((hK _).2 x.2))⟩,
        fun y => ⟨Finsupp.equivFunOnFinite.symm (h.invFun y),
          (hK _).1 (h.mapsTo_inv ((hL _).2 y.2))⟩,
        fun x => Subtype.ext (DFunLike.coe_injective (h.leftInvOn ((hK _).2 x.2))),
        fun y => Subtype.ext (DFunLike.coe_injective (h.rightInvOn ((hL _).2 y.2)))⟩,
      isPLMap_linear_comp ((isPiecewiseAffineOn_iff_isPLMap K _).1 h.isPiecewiseAffineOn)
        (Finsupp.linearEquivFunOnFinite ℝ ℝ W).symm.toLinearMap,
      isPLMap_linear_comp ((isPiecewiseAffineOn_iff_isPLMap L _).1 h.isPiecewiseAffineOn_inv)
        (Finsupp.linearEquivFunOnFinite ℝ ℝ V).symm.toLinearMap⟩, fun _ => rfl, fun _ => rfl⟩
  · rintro ⟨e, hf, hg⟩
    have hK : ∀ x ∈ Canon.geometricRealization K, ∃ x' : (onFinsupp (𝕜 := ℝ)
        K.toPreAbstractSimplicialComplex).space, ⇑(x' : V →₀ ℝ) = x := fun x hx =>
      ⟨⟨Finsupp.equivFunOnFinite.symm x, (coe_mem_geometricRealization_iff K _).1 hx⟩, rfl⟩
    have hL : ∀ y ∈ Canon.geometricRealization L, ∃ y' : (onFinsupp (𝕜 := ℝ)
        L.toPreAbstractSimplicialComplex).space, ⇑(y' : W →₀ ℝ) = y := fun y hy =>
      ⟨⟨Finsupp.equivFunOnFinite.symm y, (coe_mem_geometricRealization_iff L _).1 hy⟩, rfl⟩
    refine ⟨⟨f, g, fun x hx => ?_, fun y hy => ?_, fun x hx => ?_, fun y hy => ?_,
      (isPiecewiseAffineOn_iff_isPLMap K f).2 ?_, (isPiecewiseAffineOn_iff_isPLMap L g).2 ?_⟩,
      rfl, rfl⟩
    · obtain ⟨x, rfl⟩ := hK x hx
      exact hf x ▸ (coe_mem_geometricRealization_iff L _).2 (e.toFun x).2
    · obtain ⟨y, rfl⟩ := hL y hy
      exact hg y ▸ (coe_mem_geometricRealization_iff K _).2 (e.invFun y).2
    · obtain ⟨x, rfl⟩ := hK x hx
      rw [← hf x, ← hg (e.toFun x)]
      exact congrArg DFunLike.coe (congrArg Subtype.val (e.left_inv x))
    · obtain ⟨y, rfl⟩ := hL y hy
      rw [← hg y, ← hf (e.invFun y)]
      exact congrArg DFunLike.coe (congrArg Subtype.val (e.right_inv y))
    · exact (funext hf : (fun x => ⇑(e.toFun x : W →₀ ℝ)) = _) ▸
        isPLMap_linear_comp e.isPLMap_toFun (Finsupp.linearEquivFunOnFinite ℝ ℝ W).toLinearMap
    · exact (funext hg : (fun y => ⇑(e.invFun y : V →₀ ℝ)) = _) ▸
        isPLMap_linear_comp e.isPLMap_invFun (Finsupp.linearEquivFunOnFinite ℝ ℝ V).toLinearMap

/-- Every piecewise linear homeomorphism of the standard realisations is the restriction of a
`Canon.PLHomeomorph`. -/
theorem exists_plHomeomorph_of_plEquiv {K : AbstractSimplicialComplex V}
    {L : AbstractSimplicialComplex W}
    (e : PLEquiv (onFinsupp (𝕜 := ℝ) K.toPreAbstractSimplicialComplex)
      (onFinsupp (𝕜 := ℝ) L.toPreAbstractSimplicialComplex)) :
    ∃ h : Canon.PLHomeomorph K L,
      (∀ x, ⇑(e.toFun x : W →₀ ℝ) = h.toFun x) ∧ ∀ y, ⇑(e.invFun y : V →₀ ℝ) = h.invFun y := by
  have hf := fun x => (((DFunLike.coe_injective (F := V →₀ ℝ)).comp
    Subtype.val_injective).extend_apply (fun x => ⇑(e.toFun x : W →₀ ℝ)) 0 x).symm
  have hg := fun y => (((DFunLike.coe_injective (F := W →₀ ℝ)).comp
    Subtype.val_injective).extend_apply (fun y => ⇑(e.invFun y : V →₀ ℝ)) 0 y).symm
  obtain ⟨h, h1, h2⟩ := (exists_plHomeomorph_iff_exists_plEquiv K L _ _).2 ⟨e, hf, hg⟩
  exact ⟨h, fun x => h1 ▸ hf x, fun y => h2 ▸ hg y⟩

/-- Two finite complexes are piecewise linearly homeomorphic in one version exactly when they are
in the other. -/
theorem nonempty_plHomeomorph_iff (K : AbstractSimplicialComplex V)
    (L : AbstractSimplicialComplex W) :
    Nonempty (Canon.PLHomeomorph K L) ↔
      Nonempty (PLEquiv (onFinsupp (𝕜 := ℝ) K.toPreAbstractSimplicialComplex)
        (onFinsupp (𝕜 := ℝ) L.toPreAbstractSimplicialComplex)) :=
  ⟨fun ⟨h⟩ => ((exists_plHomeomorph_iff_exists_plEquiv K L _ _).1 ⟨h, rfl, rfl⟩).nonempty,
    fun ⟨e⟩ => (exists_plHomeomorph_of_plEquiv e).nonempty⟩

end Published2.Links.PiecewiseLinear
