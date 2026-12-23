/-
The exact sequence of fundamental groups of a fibred knot.
-/
import Canon.Lemmas.Knot.FibreGroup
import Canon.Lemmas.Surface.GenusReduction
import Canon.Lemmas.Topology.CircleBundleTransport

/-!
# The exact sequence of a fibred knot

Let `F` be a fibre surface of the knot `K` in a 3-manifold `M` (`Knot.IsFibreSurface`):
the part `F \ K` is a fibre of a fibration `p : M \ K → S¹` (`Knot.IsFibration`).  The homotopy
exact sequence of the fibration reads `1 → π₁(F \ K) → π₁(M \ K) → π₁(S¹) → 1`.  Its injectivity
on the left is `Knot.IsFibreSurface.injective_fundamentalGroup_map_inclusion`; this file proves
the exactness in the middle and on the right, and the geometric form of the injectivity.

## Main results

* `Knot.IsSeifertSurface.exists_homeomorph_diff`: a Seifert surface without the knot is
  homeomorphic to the complement of a closed disc in a standard closed surface.
* `Knot.IsSeifertSurface.isPathConnected_diff`: it is path-connected.
* `Knot.IsFibration.isPathConnected_fibre`: the fibres of a fibration of a knot complement are
  path-connected.
* `Knot.IsFibreSurface.exists_disc`: fibre surfaces are incompressible, in the form that a disc
  in the complement of the knot with boundary on the surface can be replaced by a disc in the
  surface with the same boundary.
* `Knot.IsFibreSurface.exists_surjective_ker_eq_range`: the group of the knot maps onto the
  integers with kernel the image of the fundamental group of `F \ K`.
-/

open Set Metric Topology
open scoped Manifold ContDiff

namespace Knot

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {K : Link (𝓡 3) M 1} {p : ↥(K.carrierᶜ) → Circle} {F : Set M}

/-! ### The interior of a Seifert surface -/

/-- **A Seifert surface without the knot is a closed surface without a closed disc.**  If `F` is
a Seifert surface of the knot `K`, of genus `g`, then `F \ K` is homeomorphic to the complement,
in the standard closed surface of genus `g`, of the image of the closed unit disc under an open
embedding of the plane: the knot is the set of the points of `F` that are not planar. -/
theorem IsSeifertSurface.exists_homeomorph_diff (hF : IsSeifertSurface K F) :
    ∃ (g : ℕ) (D : EuclideanSpace ℝ (Fin 2) → Surface.standard g), IsOpenEmbedding D ∧
      Surface.IsOfType F g 1 0 ∧ Nonempty (↥(F \ K.carrier) ≃ₜ ↥(D '' closedBall 0 1)ᶜ) := by
  obtain ⟨g, hg⟩ := hF.1
  obtain ⟨D, P, hD, -, -, hP, ⟨e⟩⟩ := id hg
  have hP0 : ∀ y : Surface.standard g, y ∉ (P : Set (Surface.standard g)) := by
    rw [Finset.card_eq_zero.1 hP]
    simp
  have hpl : ∀ y : Surface.standard g, Surface.IsPlanarAt y := fun y =>
    Surface.StandardModel.exists_chart g y
  have hDc : ∀ j, Continuous (D j) := fun j => (hD j).continuous
  -- the points of the model off the closed disc are its planar points
  have hiff := Surface.isPlanarAt_compl_discs_iff D (P : Set (Surface.standard g)) hpl hDc
    P.finite_toSet
  have hmemA : ∀ z : ↥(D 0 '' closedBall 0 1)ᶜ,
      (z : Surface.standard g) ∈ ((⋃ j, D j '' ball 0 1) ∪ (P : Set (Surface.standard g)))ᶜ := by
    rintro z (h | h)
    · obtain ⟨j, hj⟩ := mem_iUnion.1 h
      rw [Subsingleton.elim j 0] at hj
      exact z.2 (image_mono ball_subset_closedBall hj)
    · exact hP0 _ h
  have hto : ∀ p : ↥(F \ K.carrier),
      (e ⟨p.1, p.2.1⟩ : Surface.standard g) ∉ D 0 '' closedBall 0 1 := by
    intro p
    have h1 : Surface.IsPlanarAt (e ⟨p.1, p.2.1⟩) :=
      (Surface.isPlanarAt_homeomorph_iff e).2 ((hF.isPlanarAt_iff ⟨p.1, p.2.1⟩).2 p.2.2)
    exact fun h => (hiff _).1 h1 (Or.inl (mem_iUnion.2 ⟨0, h⟩))
  have hback : ∀ z : ↥(D 0 '' closedBall 0 1)ᶜ,
      ((e.symm ⟨z.1, hmemA z⟩ : F) : M) ∈ F \ K.carrier := by
    intro z
    refine ⟨(e.symm ⟨z.1, hmemA z⟩).2, ?_⟩
    rw [← hF.isPlanarAt_iff, ← Surface.isPlanarAt_homeomorph_iff e, e.apply_symm_apply, hiff]
    rintro (h | h)
    · obtain ⟨j, hj⟩ := mem_iUnion.1 h
      rw [Subsingleton.elim j 0] at hj
      exact z.2 hj
    · exact hP0 _ h
  exact ⟨g, D 0, hD 0, hg, ⟨
    { toFun := fun p => ⟨(e ⟨p.1, p.2.1⟩ : Surface.standard g), hto p⟩
      invFun := fun z => ⟨((e.symm ⟨z.1, hmemA z⟩ : F) : M), hback z⟩
      left_inv := fun p => Subtype.ext (by
        change ((e.symm ⟨(e ⟨p.1, p.2.1⟩ : Surface.standard g), _⟩ : F) : M) = p.1
        rw [Subtype.coe_eta, e.symm_apply_apply])
      right_inv := fun z => Subtype.ext (by
        change (e ⟨((e.symm ⟨z.1, hmemA z⟩ : F) : M), _⟩ : Surface.standard g) = z.1
        rw [Subtype.coe_eta, e.apply_symm_apply])
      continuous_toFun := (continuous_subtype_val.comp (e.continuous.comp
        (continuous_subtype_val.subtype_mk _))).subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp (e.symm.continuous.comp
        (continuous_subtype_val.subtype_mk _))).subtype_mk _ }⟩⟩

/-- A Seifert surface without the knot is locally path-connected: it is homeomorphic to an open
subset of a closed surface. -/
theorem IsSeifertSurface.locallyPathConnectedSpace_diff (hF : IsSeifertSurface K F) :
    LocallyPathConnectedSpace ↥(F \ K.carrier) := by
  obtain ⟨g, D, hD, -, ⟨Φ⟩⟩ := hF.exists_homeomorph_diff
  have hN : LocallyPathConnectedSpace (Surface.standard g) :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) (Surface.standard g)
  have hU : LocallyPathConnectedSpace ↥(D '' closedBall 0 1)ᶜ :=
    ((isCompact_closedBall 0 1).image hD.continuous).isClosed.isOpen_compl.locallyPathConnectedSpace
  exact Φ.isOpenEmbedding.locallyPathConnectedSpace

/-- **A Seifert surface without the knot is path-connected**: it is connected, locally
path-connected and not empty. -/
theorem IsSeifertSurface.isPathConnected_diff (hF : IsSeifertSurface K F) :
    IsPathConnected (F \ K.carrier) := by
  have hl := hF.locallyPathConnectedSpace_diff
  obtain ⟨g, D, hD, -, ⟨Φ⟩⟩ := hF.exists_homeomorph_diff
  have hw : D (EuclideanSpace.single 0 2) ∈ (D '' closedBall 0 1)ᶜ := by
    rintro ⟨v, hv, hvw⟩
    rw [hD.injective hvw, mem_closedBall_zero_iff, PiLp.norm_single] at hv
    norm_num at hv
  have hc : ConnectedSpace ↥(F \ K.carrier) :=
    isConnected_iff_connectedSpace.1 ⟨⟨_, (Φ.symm ⟨_, hw⟩).2⟩, hF.isPreconnected_diff⟩
  exact isPathConnected_iff_pathConnectedSpace.2 (pathConnectedSpace_iff_connectedSpace.2 hc)

/-! ### The exact sequence -/

/-- The fibres of a fibration of a knot complement are path-connected: each is a Seifert
surface without its boundary. -/
theorem IsFibration.isPathConnected_fibre (h : IsFibration K p) (z : Circle) :
    IsPathConnected (p ⁻¹' {z}) := by
  have h1 := (h.2 z).isPathConnected_diff
  rw [h.closure_fibre z, union_sdiff_right, (disjoint_image_fibre p z).sdiff_eq_left] at h1
  exact Topology.IsInducing.subtypeVal.isPathConnected_iff.2 h1

/-- A fibre surface of a knot, without the knot, is path-connected. -/
theorem IsFibreSurface.isPathConnected_diff (h : IsFibreSurface K F) :
    IsPathConnected (F \ K.carrier) :=
  h.isSeifertSurface.isPathConnected_diff

/-- **Fibre surfaces are incompressible.**  Let `F` be a fibre surface of the knot `K`.  A disc
in the complement of `K` whose boundary circle lies on `F` can be replaced by a disc in `F \ K`
with the same boundary. -/
theorem IsFibreSurface.exists_disc (h : IsFibreSurface K F) (D : C(closedBall (0 : ℂ) 1, M))
    (hDK : ∀ u, D u ∉ K.carrier) (hD : ∀ u : closedBall (0 : ℂ) 1, ‖(u : ℂ)‖ = 1 → D u ∈ F) :
    ∃ D' : C(closedBall (0 : ℂ) 1, M), (∀ u, D' u ∈ F \ K.carrier) ∧
      ∀ u : closedBall (0 : ℂ) 1, ‖(u : ℂ)‖ = 1 → D' u = D u := by
  obtain ⟨-, p, hp, z, hz⟩ := h
  let D₁ : C(closedBall (0 : ℂ) 1, ↥(K.carrierᶜ)) :=
    ⟨fun u => ⟨D u, hDK u⟩, D.continuous.subtype_mk _⟩
  have hD₁ : ∀ u : closedBall (0 : ℂ) 1, ‖(u : ℂ)‖ = 1 → p (D₁ u) = z := fun u hu => by
    have hy : D u ∈ Subtype.val '' (p ⁻¹' {z}) := hz.symm.subset ⟨hD u hu, hDK u⟩
    obtain ⟨w, hw, hwy⟩ := hy
    rwa [show D₁ u = w from Subtype.ext hwy.symm]
  obtain ⟨D', hD'⟩ := Bundle.exists_disc_in_fiber hp.1 z D₁ hD₁
  refine ⟨⟨fun u => ((D' u : ↥(K.carrierᶜ)) : M),
    continuous_subtype_val.comp (continuous_subtype_val.comp D'.continuous)⟩, fun u => ?_,
    fun u hu => ?_⟩
  · exact hz.subset (mem_image_of_mem Subtype.val (D' u).2)
  · exact congrArg Subtype.val (hD' u hu)

/-- **The exact sequence of a fibred knot.**  Let `F` be a fibre surface of the knot `K`.  There
is a homomorphism from the group of the knot onto the integers whose kernel is the image of the
fundamental group of `F \ K`: the fibration of the complement by the parallel copies of `F`,
followed by the winding number around the circle. -/
theorem IsFibreSurface.exists_surjective_ker_eq_range (h : IsFibreSurface K F)
    (x : ↥(F \ K.carrier)) :
    ∃ φ : FundamentalGroup ↥(K.carrierᶜ) (Set.inclusion (sdiff_subset_compl F K.carrier) x) →*
        Multiplicative ℤ,
      Function.Surjective φ ∧
        φ.ker = (FundamentalGroup.map
          (⟨Set.inclusion (sdiff_subset_compl F K.carrier), continuous_inclusion _⟩ :
            C(↥(F \ K.carrier), ↥(K.carrierᶜ))) x).range := by
  obtain ⟨-, p, hp, z, hz⟩ := h
  have hmem : ∀ y : ↥(F \ K.carrier), (⟨(y : M), y.2.2⟩ : ↥(K.carrierᶜ)) ∈ p ⁻¹' {z} := by
    intro y
    have hy : (y : M) ∈ Subtype.val '' (p ⁻¹' {z}) := hz.symm.subset y.2
    obtain ⟨w, hw, hwy⟩ := hy
    rwa [show (⟨(y : M), y.2.2⟩ : ↥(K.carrierᶜ)) = w from Subtype.ext hwy.symm]
  have hback : ∀ w : ↥(p ⁻¹' {z}), ((w : ↥(K.carrierᶜ)) : M) ∈ F \ K.carrier := fun w =>
    hz.subset (mem_image_of_mem Subtype.val w.2)
  have hcont : Continuous fun y : ↥(F \ K.carrier) =>
      (⟨⟨(y : M), y.2.2⟩, hmem y⟩ : ↥(p ⁻¹' {z})) :=
    (continuous_subtype_val.subtype_mk _).subtype_mk _
  have hcont' : Continuous fun w : ↥(p ⁻¹' {z}) =>
      (⟨((w : ↥(K.carrierᶜ)) : M), hback w⟩ : ↥(F \ K.carrier)) :=
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  set a : ↥(p ⁻¹' {z}) := ⟨⟨(x : M), x.2.2⟩, hmem x⟩ with ha
  set P : C(↥(K.carrierᶜ), Circle) := ⟨p, Bundle.continuous_of_trivialization hp.1⟩ with hP
  refine ⟨(Circle.fundamentalGroupEquiv (P (a : ↥(K.carrierᶜ)))).toMonoidHom.comp
    (FundamentalGroup.map P (a : ↥(K.carrierᶜ))), ?_, ?_⟩
  · exact (Circle.fundamentalGroupEquiv _).surjective.comp
      (Bundle.surjective_fundamentalGroup_map hp.1 z (hp.isPathConnected_fibre z) a)
  · have hker : ((Circle.fundamentalGroupEquiv (P (a : ↥(K.carrierᶜ)))).toMonoidHom.comp
        (FundamentalGroup.map P (a : ↥(K.carrierᶜ)))).ker =
        (FundamentalGroup.map P (a : ↥(K.carrierᶜ))).ker := by
      ext α
      simp only [MonoidHom.mem_ker, MonoidHom.comp_apply, MulEquiv.toMonoidHom_eq_coe,
        MonoidHom.coe_coe, map_eq_one_iff _ (Circle.fundamentalGroupEquiv _).injective]
    rw [hker, Bundle.ker_fundamentalGroup_map_eq_range_map_val hp.1 z a]
    ext α
    simp only [MonoidHom.mem_range]
    constructor
    · rintro ⟨β, rfl⟩
      induction β using Quotient.inductionOn with
      | _ γ' => exact ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (γ'.map hcont')), rfl⟩
    · rintro ⟨β, rfl⟩
      induction β using Quotient.inductionOn with
      | _ γ => exact ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (γ.map hcont)), rfl⟩

end Knot
