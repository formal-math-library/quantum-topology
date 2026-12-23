/-
The vectors of the skeins inside a filling of a connected surface.
-/
import Canon.Lemmas.Bordism.BoundarylessEnds
import Canon.Lemmas.Bordism.ClosedBordism
import Canon.Lemmas.FurtherNotions.ColouredCylinder.Inside
import Canon.Lemmas.FurtherNotions.ColouredCylinder.LinkLift
import Canon.Lemmas.FurtherNotions.ColouredCylinder.Proofs.SeparatingTest
import Canon.Lemmas.FurtherNotions.QuantumAction.Proofs.RadicalKernel
import Canon.Lemmas.Skein.BallExistence

/-!
# The vectors of skeins inside a filling

Let `P` be the inside of a connected 3-manifold `H` with connected boundary `T`, and suppose that
`P` embeds into `ℝ³`.  The vectors of `H` with framed links give a linear map from the skein module
of `P` onto `V_p(T)`, and its kernel is the radical: the skeins that vanish in every embedding into
`ℝ³`.  So the skeins of the radical also vanish in every closed 3-manifold.

## Main results

* `FurtherNotions.ColouredCylinder.mem_radical_of_eq_zero`, `eq_zero_of_mem_radical`: the kernel.
* `FurtherNotions.ColouredCylinder.surjective_of_connectedSpace`: the map is onto.
* `FurtherNotions.ColouredCylinder.value_unionRight_eq_zero`: the radical vanishes in every
  closed 3-manifold.
-/

open scoped Manifold ContDiff
open BordismB Function Set Skein WRT FurtherNotions.QuantumAction

noncomputable section

namespace FurtherNotions.ColouredCylinder

/-- The inclusion of `ℝ³` into the 3-sphere is a local diffeomorphism. -/
theorem isLocalDiffeomorph_spaceSphere :
    IsLocalDiffeomorph (𝓡 3) (𝓡∂ (2 + 1)) ∞ spaceSphere :=
  CGP.UnitBall.isLocalDiffeomorphAt_stereoInv

/-- Only the pole of the 3-sphere is not a point of `ℝ³`. -/
theorem range_spaceSphere : range spaceSphere = {CGP.UnitBall.s3Diffeo Knot.spherePole}ᶜ := by
  rw [show spaceSphere = CGP.UnitBall.s3Diffeo ∘ Knot.stereoInv from rfl, range_comp,
    Knot.range_stereoInv_eq_compl_pole]
  exact (image_compl_eq (f := ⇑CGP.UnitBall.s3Diffeo) CGP.UnitBall.s3Diffeo.bijective).trans
    (by rw [image_singleton])

variable {p : ℕ} (hp : 3 ≤ p) {A : ℂˣ} (hA : orderOf A = 2 * p)
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Type*} [TopologicalSpace K]
  {I : ModelWithCorners ℝ E K} {P : Type*} [TopologicalSpace P] [ChartedSpace K P]
  [IsManifold I ∞ P] {o : Manifold.Orientation I P}

section Filling

variable {E₀ T E' : ExtendedSurface} [IsEmpty E₀.surface.carrier] {H : ExtendedBordismB E₀ T}
  {ι : P → H.toBordismB.carrier} (h : IsInside o H.toBordismB ι)
  {Φ : SkeinModule o ℂ A →ₗ[ℂ] StateSpace p A T}
  (hΦ : ∀ L, Φ (SkeinModule.mk o ℂ A L) = StateSpace.mk p A H (L.map ι))
  {X : ExtendedBordismB E₀ E'}
  {q : SkeinModule X.toBordismB.orientation ℂ A →ₗ[ℂ] StateSpace p A E'}
  (hq : ∀ L, q (SkeinModule.mk X.toBordismB.orientation ℂ A L) = StateSpace.mk p A X L)
include hp hA h hΦ hq

/-- When a 3-manifold `X` is glued from `H` and another piece, the other piece with a framed link
sends the vector of a skein inside `H` to the vector of `X` with the skein and the link. -/
theorem linkMap_eq_unionRight {N : ExtendedBordismB T E'}
    {i : H.toBordismB.carrier → X.toBordismB.carrier}
    {j : N.toBordismB.carrier → X.toBordismB.carrier} (hij : H.IsGluing N X i j)
    {c : P → X.toBordismB.carrier} (hi : ∀ y, i (ι y) = c y) (hc : ContMDiff I (𝓡∂ (2 + 1)) ∞ c)
    (hci : Injective c) (hco : o.Preserves X.toBordismB.orientation c)
    {L : FramedLink (𝓡∂ (2 + 1)) N.toBordismB.carrier}
    {J : FramedLink (𝓡∂ (2 + 1)) X.toBordismB.carrier}
    (hL : (J : Set X.toBordismB.carrier) = j '' (L : Set N.toBordismB.carrier))
    (x : SkeinModule o ℂ A) : (theory hp hA).linkMap N L (Φ x) =
      q (SkeinModule.unionRight o X.toBordismB.orientation ℂ A c J x) := by
  have hd : Disjoint (range c) (J : Set X.toBordismB.carrier) := by
    rw [hL, disjoint_left]
    rintro _ ⟨y, rfl⟩ ⟨w, -, hw⟩
    exact h.apply_ne hij.1 y w ((hi y).trans hw.symm)
  suffices hmap : ((theory hp hA).linkMap N L).comp Φ =
      q.comp (SkeinModule.unionRight o X.toBordismB.orientation ℂ A c J) from
    LinearMap.congr_fun hmap x
  refine SkeinModule.hom_ext _ ℂ A fun K => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, SkeinModule.unionRight_mk hc hci hco hd, hq, hΦ]
  refine theory_linkMap_mk hp hA hij ?_
  rw [FramedLink.coe_map_union hc hci hco K hd, hL,
    FramedLink.coe_map h.isLocalDiffeomorph.contMDiff h.injective h.preserves, image_image]
  exact congrArg (· ∪ _) (image_congr fun y _ => (hi y).symm)

/-- **Skeins with vector zero.**  A skein inside `H` whose vector in `V_p(T)` is zero vanishes in
every embedding into a closed 3-manifold, together with every framed link off it. -/
theorem unionRight_eq_zero_of_eq_zero [FiniteDimensional ℝ E] [Nonempty P]
    [IsEmpty E'.surface.carrier] {x : SkeinModule o ℂ A} (hx : Φ x = 0)
    {c : P → X.toBordismB.carrier} (hc : ContMDiff I (𝓡∂ (2 + 1)) ∞ c) (hci : Injective c)
    (hco : o.Preserves X.toBordismB.orientation c)
    {J : FramedLink (𝓡∂ (2 + 1)) X.toBordismB.carrier}
    (hd : Disjoint (range c) (J : Set X.toBordismB.carrier)) :
    q (SkeinModule.unionRight o X.toBordismB.orientation ℂ A c J x) = 0 := by
  obtain ⟨a, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1
    (SkeinModule.span_range_mk o ℂ A ▸ Submodule.mem_top :
      x ∈ Submodule.span ℂ (range (SkeinModule.mk o ℂ A)))
  obtain ⟨N, i, j, κ, hij, hi, hir, hκC, hκ, hκi, hκo⟩ := h.exists_exterior X hc hci hco
    (C := ⋃ L ∈ a.support, (L : Set P)) (a.support.finite_toSet.isCompact_biUnion
      fun L _ => L.isCompact_coe)
  have hoff : ∀ w, i w ∉ J := fun w hw => hd.le_bot ⟨hir (mem_range_self w), hw⟩
  obtain ⟨L₁, L, hL⟩ := exists_links_of_isGluing hij.1 J fun y hy =>
    hoff _ ((hij.1.eq_iff _ _).2 ⟨y, rfl, rfl⟩ ▸ hy)
  replace hL : (J : Set X.toBordismB.carrier) = j '' L := by
    refine hL.trans (union_eq_right.2 ?_)
    rintro _ ⟨w, hw, rfl⟩
    exact (hoff w (hL.ge (Or.inl ⟨w, hw, rfl⟩))).elim
  have hcκ : ContMDiff I (𝓡∂ (2 + 1)) ∞ (c ∘ κ) := hc.comp hκ
  have hcκi : Injective (c ∘ κ) := hci.comp hκi
  have hcκo : o.Preserves X.toBordismB.orientation (c ∘ κ) := fun y =>
    (hco _).comp (hκo y) (hc.mdifferentiable (by simp) _) (hκ.mdifferentiable (by simp) _)
  refine Eq.trans (congrArg q ?_) ((linkMap_eq_unionRight hp hA h hΦ hq hij (c := c ∘ κ) hi hcκ
    hcκi hcκo hL _).symm.trans (by rw [hx, map_zero]))
  rw [Finsupp.sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun K hK => ?_
  have hdκ := hd.mono_left (range_comp_subset_range κ c)
  rw [map_smul, map_smul, SkeinModule.unionRight_mk hc hci hco hd,
    SkeinModule.unionRight_mk hcκ hcκi hcκo hdκ]
  refine congrArg _ (congrArg _ (FramedLink.ext ?_))
  rw [FramedLink.coe_map_union hc hci hco K hd, FramedLink.coe_map_union hcκ hcκi hcκo K hdκ]
  exact congrArg (· ∪ _) (image_congr fun y hy => congrArg c (hκC y (mem_biUnion hK hy)).symm)

end Filling

/-- An embedding into `ℝ³` followed by the inclusion into the 3-sphere. -/
theorem spaceSphere_comp {f : P → EuclideanSpace ℝ (Fin 3)} (hf : ContMDiff I (𝓡 3) ∞ f)
    (hfi : Injective f) (hfo : o.Preserves (Manifold.Orientation.euclidean 3) f) :
    ContMDiff I (𝓡∂ (2 + 1)) ∞ (spaceSphere ∘ f) ∧ Injective (spaceSphere ∘ f) ∧
      o.Preserves (BordismB.sphere 2).orientation (spaceSphere ∘ f) :=
  ⟨contMDiff_spaceSphere.comp hf, injective_spaceSphere.comp hfi, fun y =>
    (preserves_spaceSphere _).comp (hfo y) (contMDiff_spaceSphere.mdifferentiable (by simp) _)
      (hf.mdifferentiable (by simp) _)⟩

/-- The skeins of an embedding into `ℝ³`, put into the 3-sphere. -/
theorem map_spaceSphere_unionRight {f : P → EuclideanSpace ℝ (Fin 3)} (hf : ContMDiff I (𝓡 3) ∞ f)
    (hfi : Injective f) (hfo : o.Preserves (Manifold.Orientation.euclidean 3) f)
    {L : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))}
    (hd : Disjoint (range f) (L : Set (EuclideanSpace ℝ (Fin 3)))) (x : SkeinModule o ℂ A) :
    SkeinModule.map _ (BordismB.sphere 2).orientation ℂ A spaceSphere
        (SkeinModule.unionRight o (Manifold.Orientation.euclidean 3) ℂ A f L x) =
      SkeinModule.unionRight o (BordismB.sphere 2).orientation ℂ A (spaceSphere ∘ f)
        (L.map spaceSphere) x := by
  obtain ⟨hs, hsi, hso⟩ := spaceSphere_comp hf hfi hfo
  have hL := FramedLink.coe_map contMDiff_spaceSphere injective_spaceSphere preserves_spaceSphere L
  have hds : Disjoint (range (spaceSphere ∘ f)) ((L.map spaceSphere :
      FramedLink (𝓡∂ (2 + 1)) (BordismB.sphere 2).carrier) : Set (BordismB.sphere 2).carrier) := by
    rw [hL, range_comp]
    exact (disjoint_image_iff injective_spaceSphere).2 hd
  suffices hmap : (SkeinModule.map _ (BordismB.sphere 2).orientation ℂ A spaceSphere).comp
      (SkeinModule.unionRight o (Manifold.Orientation.euclidean 3) ℂ A f L) =
      SkeinModule.unionRight o (BordismB.sphere 2).orientation ℂ A (spaceSphere ∘ f)
        (L.map spaceSphere) from LinearMap.congr_fun hmap x
  refine SkeinModule.hom_ext _ ℂ A fun K => ?_
  rw [LinearMap.comp_apply, SkeinModule.unionRight_mk hf hfi hfo hd,
    SkeinModule.unionRight_mk hs hsi hso hds, SkeinModule.map_mk contMDiff_spaceSphere
      injective_spaceSphere preserves_spaceSphere]
  refine congrArg _ (FramedLink.ext ?_)
  rw [FramedLink.coe_map contMDiff_spaceSphere injective_spaceSphere preserves_spaceSphere,
    FramedLink.coe_map_union hf hfi hfo K hd, FramedLink.coe_map_union hs hsi hso K hds, hL,
    image_union, image_comp]

section Space

variable {T : ExtendedSurface} {H : ExtendedBordismB ExtendedSurface.empty T}
  {ι : P → H.toBordismB.carrier} (h : IsInside o H.toBordismB ι)
  {Φ : SkeinModule o ℂ A →ₗ[ℂ] StateSpace p A T}
  (hΦ : ∀ L, Φ (SkeinModule.mk o ℂ A L) = StateSpace.mk p A H (L.map ι))
include hp hA h hΦ

/-- **Skeins with vector zero** lie in the radical. -/
theorem mem_radical_of_eq_zero [FiniteDimensional ℝ E] [Nonempty P] {x : SkeinModule o ℂ A}
    (hx : Φ x = 0) : x ∈ QuantumRep.radical o A := by
  refine QuantumRep.mem_radical_iff.2 fun f L hf hfi hfo hd => ?_
  obtain ⟨hs, hsi, hso⟩ := spaceSphere_comp hf hfi hfo
  obtain ⟨q, hq⟩ := Export.exists_skeinModule_toStateSpace hp
    (IsPrimitiveRoot.coe_units_iff.2 (hA ▸ IsPrimitiveRoot.orderOf A))
    (⟨BordismB.sphere 2, 0⟩ : ExtendedBordismB ExtendedSurface.empty ExtendedSurface.empty)
  refine injective_sphereVector hp hA hq ((congrArg q (map_spaceSphere_unionRight hf hfi hfo hd
    x)).trans (unionRight_eq_zero_of_eq_zero hp hA h hΦ hq hx hs hsi hso ?_))
  rw [FramedLink.coe_map contMDiff_spaceSphere injective_spaceSphere preserves_spaceSphere,
    range_comp]
  exact (disjoint_image_iff injective_spaceSphere).2 hd

variable [ConnectedSpace T.surface.carrier]

/-- **Skeins of the radical have vector zero**, when the boundary is connected and the inside
embeds into `ℝ³`. -/
theorem eq_zero_of_mem_radical [FiniteDimensional ℝ E] [Nonempty P]
    {f : P → EuclideanSpace ℝ (Fin 3)} (hf : ContMDiff I (𝓡 3) ∞ f) (hfi : Injective f)
    (hfo : o.Preserves (Manifold.Orientation.euclidean 3) f) {x : SkeinModule o ℂ A}
    (hx : x ∈ QuantumRep.radical o A) : Φ x = 0 := by
  obtain ⟨hs, hsi, hso⟩ := spaceSphere_comp hf hfi hfo
  let X : ExtendedBordismB ExtendedSurface.empty ExtendedSurface.empty := ⟨BordismB.sphere 2, 0⟩
  obtain ⟨q, hq⟩ := Export.exists_skeinModule_toStateSpace hp
    (IsPrimitiveRoot.coe_units_iff.2 (hA ▸ IsPrimitiveRoot.orderOf A)) X
  obtain ⟨N, i, j, κ, hij, hi, hir, -, hκ, hκi, hκo⟩ := h.exists_exterior X hs hsi hso
    isCompact_empty
  have hfκ : ContMDiff I (𝓡 3) ∞ (f ∘ κ) := hf.comp hκ
  have hfκo : o.Preserves (Manifold.Orientation.euclidean 3) (f ∘ κ) := fun y =>
    (hfo _).comp (hκo y) (hf.mdifferentiable (by simp) _) (hκ.mdifferentiable (by simp) _)
  have : Nonempty H.toBordismB.carrier := ⟨ι (Classical.arbitrary P)⟩
  have : SimplyConnectedSpace X.toBordismB.carrier :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have : ConnectedSpace N.toBordismB.carrier := connectedSpace_right hij.1
  obtain ⟨z₀, hz₀⟩ : CGP.UnitBall.s3Diffeo Knot.spherePole ∈ range j :=
    (hij.1.range_union.ge (mem_univ _)).resolve_left fun hz =>
      range_spaceSphere.le (range_comp_subset_range f spaceSphere (hir hz)) rfl
  refine eq_zero_of_linkMap_eq_zero hp hA N z₀ fun L hL => ?_
  have hLj := FramedLink.coe_map hij.1.contMDiff_right hij.1.injective_right hij.1.preserves_right L
  obtain ⟨L', -, hL'⟩ := exists_image_eq (f := spaceSphere) isOpen_univ
    (fun x _ => isLocalDiffeomorph_spaceSphere x) injective_spaceSphere.injOn (L.map j) (by
      rw [image_univ, range_spaceSphere, hLj]
      rintro _ ⟨w, hw, rfl⟩ hwz
      exact hL (hij.1.injective_right (hz₀.trans hwz.symm) ▸ hw))
  have hd : Disjoint (range (f ∘ κ)) (L' : Set (EuclideanSpace ℝ (Fin 3))) := by
    rw [disjoint_left]
    rintro _ ⟨y, rfl⟩ hy
    obtain ⟨w, -, hw⟩ : spaceSphere (f (κ y)) ∈ j '' (L : Set N.toBordismB.carrier) :=
      (hL'.trans hLj).le (mem_image_of_mem _ hy)
    exact h.apply_ne hij.1 y w ((hi y).trans hw.symm)
  obtain ⟨ht, hti, hto⟩ := spaceSphere_comp hfκ (hfi.comp hκi) hfκo
  rw [linkMap_eq_unionRight hp hA h hΦ hq hij (c := spaceSphere ∘ f ∘ κ) hi ht hti hto
      ((FramedLink.coe_map contMDiff_spaceSphere injective_spaceSphere preserves_spaceSphere
        L').trans (hL'.trans hLj)) x,
    ← map_spaceSphere_unionRight hfκ (hfi.comp hκi) hfκo hd,
    QuantumRep.mem_radical_iff.1 hx _ L' hfκ (hfi.comp hκi) hfκo hd, map_zero, map_zero]

/-- **All vectors are vectors of skeins**, when the filling is connected. -/
theorem surjective_of_connectedSpace [T2Space P] [ConnectedSpace H.toBordismB.carrier] :
    Surjective Φ := fun v => by
  obtain ⟨w₀⟩ := (inferInstance : Nonempty H.toBordismB.carrier)
  refine (Submodule.span_le (p := LinearMap.range Φ)).2 ?_ (Export.mem_span_mk_notMem hp
    (IsPrimitiveRoot.coe_units_iff.2 (hA ▸ IsPrimitiveRoot.orderOf A)) H w₀ v)
  rintro _ ⟨L, -, rfl⟩
  obtain ⟨n, b, -, hb, hi⟩ := H.toBordismB.exists_bands_interior L
  obtain ⟨K, -, hK⟩ := exists_image_eq (f := ι) isOpen_univ
    (fun x _ => h.isLocalDiffeomorph x) h.injective.injOn L (by
      rw [image_univ, h.range_eq, hb]
      rintro _ ⟨i, s, t, -, rfl⟩
      exact hi i (s, t))
  refine ⟨SkeinModule.mk o ℂ A K, (hΦ K).trans (congrArg _ (FramedLink.ext ?_))⟩
  rw [FramedLink.coe_map h.isLocalDiffeomorph.contMDiff h.injective h.preserves, hK]

end Space

include hp hA in
/-- **The radical vanishes in every closed 3-manifold.**  Let `P` embed into `ℝ³` and be the inside
of a 3-manifold with connected boundary.  In every embedding of `P` into a closed 3-manifold, and
with every framed link off it, the skeins of the radical have the value zero. -/
theorem value_unionRight_eq_zero [FiniteDimensional ℝ E] [Nonempty P] {T : ExtendedSurface}
    [ConnectedSpace T.surface.carrier] {H : ExtendedBordismB ExtendedSurface.empty T}
    {ι : P → H.toBordismB.carrier} (h : IsInside o H.toBordismB ι)
    {f : P → EuclideanSpace ℝ (Fin 3)} (hf : ContMDiff I (𝓡 3) ∞ f) (hfi : Injective f)
    (hfo : o.Preserves (Manifold.Orientation.euclidean 3) f) {x : SkeinModule o ℂ A}
    (hx : x ∈ QuantumRep.radical o A) {E₀ E' : ExtendedSurface} [IsEmpty E₀.surface.carrier]
    [IsEmpty E'.surface.carrier] {X : ExtendedBordismB E₀ E'}
    {φ : SkeinModule X.toBordismB.orientation ℂ A →ₗ[ℂ] ℂ}
    (hφ : ∀ L, IsExtendedValue p A X L (φ (SkeinModule.mk X.toBordismB.orientation ℂ A L)))
    {c : P → X.toBordismB.carrier} (hc : ContMDiff I (𝓡∂ (2 + 1)) ∞ c) (hci : Injective c)
    (hco : o.Preserves X.toBordismB.orientation c)
    {J : FramedLink (𝓡∂ (2 + 1)) X.toBordismB.carrier}
    (hd : Disjoint (range c) (J : Set X.toBordismB.carrier)) :
    φ (SkeinModule.unionRight o X.toBordismB.orientation ℂ A c J x) = 0 := by
  have hA' : IsPrimitiveRoot (A : ℂ) (2 * p) :=
    IsPrimitiveRoot.coe_units_iff.2 (hA ▸ IsPrimitiveRoot.orderOf A)
  let X' : ExtendedBordismB ExtendedSurface.empty ExtendedSurface.empty :=
    ⟨ofClosed X.toBordismB.carrier X.toBordismB.orientation, X.weight⟩
  obtain ⟨r, hr⟩ := Export.exists_skeinModule_toStateSpace hp hA' H
  obtain ⟨q, hq⟩ := Export.exists_skeinModule_toStateSpace hp hA' X'
  have hΦ : ∀ L, (r.comp (SkeinModule.map o H.toBordismB.orientation ℂ A ι))
      (SkeinModule.mk o ℂ A L) = StateSpace.mk p A H (L.map ι) := fun L => by
    rw [LinearMap.comp_apply, SkeinModule.map_mk h.isLocalDiffeomorph.contMDiff h.injective
      h.preserves, hr]
  have hφq : φ = (theory hp hA).unit.toLinearMap.comp q := SkeinModule.hom_ext _ ℂ A fun L => by
    obtain ⟨-, -, hv⟩ := hφ L
    exact ((congrArg (theory hp hA).unit (hq L)).trans
      (theory_unit_mk hp hA (X := X') ⟨inferInstance, inferInstance, hv⟩)).symm
  exact (LinearMap.congr_fun hφq _).trans ((congrArg (theory hp hA).unit
    (unionRight_eq_zero_of_eq_zero hp hA h hΦ hq
      (eq_zero_of_mem_radical hp hA h hΦ hf hfi hfo hx) hc hci hco hd)).trans (map_zero _))

end FurtherNotions.ColouredCylinder
