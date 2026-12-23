/-
Chart tubes of a flat subset of codimension two that carry the first homology of its complement.
-/
import Canon.Lemmas.SingularHomology.CarriedNear
import Canon.Lemmas.FoxMilnor.Meridian
import Canon.Lemmas.FoxMilnor.Ball.DiscComplement
import Canon.Lemmas.TopManifold.CollarDouble.Consumers
import Canon.Lemmas.TopManifold.CollarDouble.Tubes

/-!
# Chart tubes that carry the first homology of a complement

Let `Z` be a subset of a space `S` with a flat chart of codimension two at a point `z`.  A
*chart tube* at `z` is the preimage under the chart of a product box `T₀ × ball 0 δ` in the
coordinates `FoxMilnor.flatCoord`, with `T₀` an open convex subset of the model plane; its
*punctured* part is the preimage of the box minus the plane, a subset of the complement of `Z`.

This file passes between two ways of saying that the meridians of `Z` at `z` generate the
homology of the complement of `Z`:

* the homology is carried near `z` off `Z` (`SingularHomology.IsCarriedNear`): every subset of
  the complement that contains a punctured neighbourhood of `z` maps onto it;
* the punctured part of a chart tube at `z` maps onto it.

## Main results

* `SingularHomology.isCarriedNear_of_surjective_chart`: if the punctured parts of all the open
  neighbourhoods of `z` in one flat chart map onto the homology of the complement, then the
  homology is carried near `z`.
* `FoxMilnor.exists_flat_tube_of_isCarriedNear`: if the first integral homology of the
  complement is carried near `z`, then `z` has a chart tube whose punctured part maps onto it.
* `TopManifold.IsSliceDisc.exists_hasFlatChartAt_notMem_boundary`: a slice disc has a point
  off the boundary of the ambient space, with a flat chart.
* `TopManifold.IsSliceDisc.forall_exists_tube_lift`: for the lift `Σ` of a slice disc `D` of
  `X` to the double of `X` along its boundary, every point of `Σ` has a chart tube whose
  punctured part maps onto the first homology of the complement of `Σ`, as soon as the first
  homology of the complement of `D` in `X` is carried near one point of `D`
  (`TopManifold.CollarDouble.isCarriedNear_compl_lift`).
* `FoxMilnor.exists_isCarriedNear_of_isSliceDisc`: in an acyclic `4`-manifold with boundary, the
  first homology of the complement of a slice disc is carried near a point of the disc.
* `FoxMilnor.forall_exists_tube_lift_of_isAcyclic`: the chart tubes of `Σ` for a slice disc in
  an acyclic manifold.
-/

open Set Metric Topology CategoryTheory AlgebraicTopology

namespace SingularHomology

variable {R : Type} [CommRing R] {M : ModuleCat.{0} R} {S : Type} [TopologicalSpace S]

/-- **From chart neighbourhoods to punctured neighbourhoods.**  Let `Φ` be a flat chart for `Z`
at `z`.  If for every open neighbourhood `T` of `Φ z` in the image of the chart the part of
`Φ⁻¹ T` off `Z` maps onto the homology of the complement of `Z`, then that homology is carried
near `z` off `Z`. -/
theorem isCarriedNear_of_surjective_chart {m k n : ℕ} {Z : Set S} {z : S}
    (Φ : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin m)))
    (hΦ : Φ '' (Φ.source ∩ Z) = Φ.target ∩ TopManifold.coordPlane m k) (hz : z ∈ Φ.source)
    (h : ∀ T : Set (EuclideanSpace ℝ (Fin m)), IsOpen T → Φ z ∈ T → T ⊆ Φ.target →
      ∀ hsub : Φ.symm '' (T \ TopManifold.coordPlane m k) ⊆ Zᶜ,
        Function.Surjective (subspaceHomologyIncl M hsub n)) :
    IsCarriedNear M n Z Zᶜ z := by
  rintro A ⟨N, hN, hNA⟩ hAZ
  have hT : IsOpen (Φ.target ∩ Φ.symm ⁻¹' interior N) :=
    Φ.isOpen_inter_preimage_symm isOpen_interior
  have hzT : Φ z ∈ Φ.target ∩ Φ.symm ⁻¹' interior N :=
    ⟨Φ.map_source hz, by rw [mem_preimage, Φ.left_inv hz]; exact mem_interior_iff_mem_nhds.2 hN⟩
  have hTA : Φ.symm '' ((Φ.target ∩ Φ.symm ⁻¹' interior N) \ TopManifold.coordPlane m k) ⊆ A := by
    rintro _ ⟨y, ⟨⟨hy, hyN⟩, hyP⟩, rfl⟩
    refine hNA ⟨interior_subset hyN, fun hZ => hyP ?_⟩
    have := (TopManifold.mem_iff_of_image_source_inter_eq Φ hΦ (Φ.map_target hy)).1 hZ
    rwa [Φ.right_inv hy] at this
  exact surjective_subspaceHomologyIncl_of_subset M hTA hAZ n
    (h _ hT hzT inter_subset_left (hTA.trans hAZ))

end SingularHomology

namespace FoxMilnor

variable {k : ℕ} {S : Type} [TopologicalSpace S] {Z : Set S}

/-- **A chart tube that carries the first homology of the complement.**  Let `Z` have a flat
chart of codimension two at its point `z`, and suppose that the first integral homology of the
complement of `Z` is carried near `z`.  Then there are a flat chart `Φ` at `z` and a product box
`T₀ × ball 0 δ` around `Φ z` in the image of the chart, with `T₀` open and convex, such that the
first homology of the punctured chart tube `Φ⁻¹ (T₀ × (ball 0 δ ∖ 0))` maps onto that of the
complement of `Z`. -/
theorem exists_flat_tube_of_isCarriedNear {z : S} (hz : z ∈ Z)
    (hflat : TopManifold.HasFlatChartAt (k + 2) k Z z)
    (h : SingularHomology.IsCarriedNear (ModuleCat.of ℤ ℤ) 1 Z Zᶜ z) :
    ∃ Φ : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin (k + 2))), z ∈ Φ.source ∧
      Φ '' (Φ.source ∩ Z) = Φ.target ∩ TopManifold.coordPlane (k + 2) k ∧
      ∃ (T₀ : Set (EuclideanSpace ℝ (Fin k))) (δ : ℝ), IsOpen T₀ ∧ Convex ℝ T₀ ∧
        Φ z ∈ flatCoord k '' (T₀ ×ˢ ball (0 : ℂ) δ) ∧
        flatCoord k '' (T₀ ×ˢ ball (0 : ℂ) δ) ⊆ Φ.target ∧
        ∃ hsub : Φ.symm '' (flatCoord k '' (T₀ ×ˢ ball (0 : ℂ) δ) \
            TopManifold.coordPlane (k + 2) k) ⊆ Zᶜ,
          Function.Surjective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
            (ModuleCat.of ℤ ℤ)).map (SingularHomology.subspaceInclusion hsub)).hom := by
  obtain ⟨Φ, hzΦ, hΦ⟩ := hflat
  -- the coordinates of `Φ z`: a point `b` of the plane, and `0`
  obtain ⟨⟨b, w⟩, hbw⟩ := (flatCoord k).surjective (Φ z)
  have hw : w = 0 := by
    have h1 := (TopManifold.mem_iff_of_image_source_inter_eq Φ hΦ hzΦ).1 hz
    rw [← hbw] at h1
    exact flatCoord_mem_coordPlane.1 h1
  subst hw
  -- a product box around it in the image of the chart
  have hopen : IsOpen (flatCoord k ⁻¹' Φ.target) := Φ.open_target.preimage (flatCoord k).continuous
  have hmem : (b, (0 : ℂ)) ∈ flatCoord k ⁻¹' Φ.target := by
    rw [mem_preimage, hbw]
    exact Φ.map_source hzΦ
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hopen _ hmem
  rw [← ball_prod_same] at hball
  have hbox : flatCoord k '' (ball b r ×ˢ ball (0 : ℂ) r) ⊆ Φ.target := image_subset_iff.2 hball
  have hzbox : Φ z ∈ flatCoord k '' (ball b r ×ˢ ball (0 : ℂ) r) :=
    ⟨(b, 0), ⟨mem_ball_self hr, mem_ball_self hr⟩, hbw⟩
  have hboxo : IsOpen (flatCoord k '' (ball b r ×ˢ ball (0 : ℂ) r)) :=
    (flatCoord k).isOpenMap _ (isOpen_ball.prod isOpen_ball)
  have hsub : Φ.symm '' (flatCoord k '' (ball b r ×ˢ ball (0 : ℂ) r) \
      TopManifold.coordPlane (k + 2) k) ⊆ Zᶜ := by
    rintro _ ⟨y, ⟨hy, hyP⟩, rfl⟩ hZ
    have := (TopManifold.mem_iff_of_image_source_inter_eq Φ hΦ (Φ.map_target (hbox hy))).1 hZ
    rw [Φ.right_inv (hbox hy)] at this
    exact hyP this
  refine ⟨Φ, hzΦ, hΦ, ball b r, r, isOpen_ball, convex_ball b r, hzbox, hbox, hsub, ?_⟩
  refine h _ ⟨Φ.source ∩ Φ ⁻¹' (flatCoord k '' (ball b r ×ˢ ball (0 : ℂ) r)),
    (Φ.isOpen_inter_preimage hboxo).mem_nhds ⟨hzΦ, hzbox⟩, ?_⟩ hsub
  rintro x ⟨⟨hx, hxT⟩, hxZ⟩
  exact ⟨Φ x, ⟨hxT, fun hP => hxZ ((TopManifold.mem_iff_of_image_source_inter_eq Φ hΦ hx).2 hP)⟩,
    Φ.left_inv hx⟩

end FoxMilnor

namespace TopManifold

variable {X : Type*} [TopologicalSpace X]

/-- A slice disc has a point that is not on the boundary of the ambient space, and it has a flat
chart there: any point of the disc off its boundary circle. -/
theorem IsSliceDisc.exists_hasFlatChartAt_notMem_boundary {D K : Set X} (h : IsSliceDisc D K) :
    ∃ x ∈ D, x ∉ boundary 4 X ∧ HasFlatChartAt 4 2 D x := by
  obtain ⟨x, hxD, hxK⟩ := exists_of_ssubset h.ssubset
  refine ⟨x, hxD, fun hb => hxK ?_, (h.notMem_boundary_iff_hasFlatChartAt hxD).1 hxK⟩
  rw [h.boundary_eq_inter_boundary]
  exact ⟨hxD, hb⟩

/-! ### The lift of a slice disc to the double -/

section Double

open SingularHomology

variable {X : Type} [TopologicalSpace X] {Y D K : Set X} [PathConnectedSpace ↥Dᶜ]
  [PathConnectedSpace ↥(Subtype.val ⁻¹' D : Set ↥Y)ᶜ]

/-- **Chart tubes of the lift of a slice disc.**  Let `D` be a slice disc in `X`, and suppose
that the complements of `D` in `X` and in the boundary `Y` are path connected with infinite
cyclic first integral homology, that the second carries the first homology of the first, and
that the first homology of the complement of `D` in `X` is carried near one point of `D`.  Then
every point `z` of the lift `Σ` of `D` to the double has a flat chart `Θ` and a product box
`T₀ × ball 0 δ` around `Θ z` in the image of the chart, with `T₀` open and convex, such that the
first homology of the punctured chart tube `Θ⁻¹ (T₀ × (ball 0 δ ∖ 0))` maps onto that of the
complement of `Σ`: the first homology of the complement of `Σ` is carried near every point of
`Σ` (`TopManifold.CollarDouble.isCarriedNear_compl_lift`). -/
theorem IsSliceDisc.forall_exists_tube_lift (hY : Y = boundary 4 X) (hDK : IsSliceDisc D K)
    (hD : Nonempty (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of ↥Dᶜ) ≃+ ℤ))
    (hC : Nonempty (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of ↥(Subtype.val ⁻¹' D : Set ↥Y)ᶜ) ≃+ ℤ))
    (hsurj : Function.Surjective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom (CollarDouble.complInclusion Y D))).hom)
    {x : X} (hx : x ∈ D) (h : IsCarriedNear (ModuleCat.of ℤ ℤ) 1 D Dᶜ x) :
    ∀ z ∈ CollarDouble.lift Y D,
      ∃ Θ : OpenPartialHomeomorph ↥(collarDouble Y) (EuclideanSpace ℝ (Fin (2 + 2))),
        z ∈ Θ.source ∧
        Θ '' (Θ.source ∩ CollarDouble.lift Y D) = Θ.target ∩ coordPlane (2 + 2) 2 ∧
        ∃ (T₀ : Set (EuclideanSpace ℝ (Fin 2))) (δ : ℝ), IsOpen T₀ ∧ Convex ℝ T₀ ∧
          Θ z ∈ FoxMilnor.flatCoord 2 '' (T₀ ×ˢ ball (0 : ℂ) δ) ∧
          FoxMilnor.flatCoord 2 '' (T₀ ×ˢ ball (0 : ℂ) δ) ⊆ Θ.target ∧
          ∃ hsub : Θ.symm '' (FoxMilnor.flatCoord 2 '' (T₀ ×ˢ ball (0 : ℂ) δ) \
              coordPlane (2 + 2) 2) ⊆ (CollarDouble.lift Y D)ᶜ,
            Function.Surjective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
              (ModuleCat.of ℤ ℤ)).map (SingularHomology.subspaceInclusion hsub)).hom :=
  fun _ hz => FoxMilnor.exists_flat_tube_of_isCarriedNear hz (hDK.hasFlatChartAt_lift hY hz)
    (CollarDouble.isCarriedNear_compl_lift hD hC hsurj hx h
      (hDK.isPathConnected_lift hY).isConnected.isPreconnected
      (fun _ hz' => hDK.hasFlatChartAt_lift hY hz') hz)

end Double

end TopManifold

/-! ### Slice discs in acyclic manifolds -/

namespace FoxMilnor

open SingularHomology TopManifold

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace (EuclideanHalfSpace 4) X]
  {Y D K : Set X}

/-- **A slice disc in an acyclic manifold has a point whose meridians generate.**  Let `D` be a
slice disc in an acyclic Hausdorff `4`-manifold with boundary `X`.  Then `D` has a point off the
boundary of `X` near which the first integral homology of the complement of `D` is carried. -/
theorem exists_isCarriedNear_of_isSliceDisc
    (hX : IsAcyclic (ModuleCat.of ℤ ℤ) (Set.univ : Set X)) (hD : IsSliceDisc D K) :
    ∃ x ∈ D, x ∉ boundary 4 X ∧ IsCarriedNear (ModuleCat.of ℤ ℤ) 1 D Dᶜ x := by
  obtain ⟨x, hxD, hxb, Φ, hxΦ, hΦ⟩ := hD.exists_hasFlatChartAt_notMem_boundary
  exact ⟨x, hxD, hxb, isCarriedNear_of_surjective_chart Φ hΦ hxΦ fun T hT hxT hTΦ hsub =>
    surjective_homology_one_tube_of_isSliceDisc hX hD Φ hΦ hxΦ hxD hT hxT hTΦ hsub⟩

/-- **Chart tubes of the lift of a slice disc in an acyclic manifold.**  Let `D` be a slice
disc in an acyclic Hausdorff `4`-manifold with boundary `X`, and suppose that the complement of
`D` in the boundary `Y` of `X` is path connected, with infinite cyclic first integral homology
that maps onto that of the complement of `D` in `X`.  Then every point `z` of the lift `Σ` of
`D` to the double of `X` has a flat chart `Θ` and a product box `T₀ × ball 0 δ` around `Θ z` in
the image of the chart, with `T₀` open and convex, such that the first homology of the punctured
chart tube `Θ⁻¹ (T₀ × (ball 0 δ ∖ 0))` maps onto that of the complement of `Σ`. -/
theorem forall_exists_tube_lift_of_isAcyclic
    (hX : IsAcyclic (ModuleCat.of ℤ ℤ) (Set.univ : Set X)) (hY : Y = boundary 4 X)
    (hD : IsSliceDisc D K) [PathConnectedSpace ↥(Subtype.val ⁻¹' D : Set ↥Y)ᶜ]
    (hC : Nonempty (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of ↥(Subtype.val ⁻¹' D : Set ↥Y)ᶜ) ≃+ ℤ))
    (hsurj : Function.Surjective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom (CollarDouble.complInclusion Y D))).hom) :
    ∀ z ∈ CollarDouble.lift Y D,
      ∃ Θ : OpenPartialHomeomorph ↥(collarDouble Y) (EuclideanSpace ℝ (Fin (2 + 2))),
        z ∈ Θ.source ∧
        Θ '' (Θ.source ∩ CollarDouble.lift Y D) = Θ.target ∩ coordPlane (2 + 2) 2 ∧
        ∃ (T₀ : Set (EuclideanSpace ℝ (Fin 2))) (δ : ℝ), IsOpen T₀ ∧ Convex ℝ T₀ ∧
          Θ z ∈ flatCoord 2 '' (T₀ ×ˢ ball (0 : ℂ) δ) ∧
          flatCoord 2 '' (T₀ ×ˢ ball (0 : ℂ) δ) ⊆ Θ.target ∧
          ∃ hsub : Θ.symm '' (flatCoord 2 '' (T₀ ×ˢ ball (0 : ℂ) δ) \
              coordPlane (2 + 2) 2) ⊆ (CollarDouble.lift Y D)ᶜ,
            Function.Surjective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
              (ModuleCat.of ℤ ℤ)).map (SingularHomology.subspaceInclusion hsub)).hom := by
  have := isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_compl_of_isSliceDisc hX hD)
  obtain ⟨x, hxD, -, hx⟩ := exists_isCarriedNear_of_isSliceDisc hX hD
  exact hD.forall_exists_tube_lift hY (nonempty_homology_one_compl_addEquiv_of_isSliceDisc hX hD)
    hC hsurj hxD hx

end FoxMilnor
