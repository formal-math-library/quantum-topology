/-
Skeins with vector zero.
-/
import Canon.Lemmas.FurtherNotions.ColouredCylinder.Inside
import Canon.Lemmas.FurtherNotions.QuantumAction.Proofs.RadicalKernel

/-!
# Skeins with vector zero

A skein inside a filling whose vector is zero vanishes in every embedding into a closed 3-manifold,
so it lies in the radical.

## Main results

* `FurtherNotions.ColouredCylinder.unionRight_eq_zero_of_eq_zero`: such a skein vanishes together with
  every framed link off it.
* `FurtherNotions.ColouredCylinder.mem_radical_of_eq_zero`: it lies in the radical.
-/

open scoped Manifold ContDiff
open BordismB Function Set Skein WRT FurtherNotions.QuantumAction

noncomputable section

namespace FurtherNotions.ColouredCylinder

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

end Space

end FurtherNotions.ColouredCylinder
