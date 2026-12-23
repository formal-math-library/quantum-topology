/-
Trivialisations over the complement of a set of codimension two.
-/
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CompositeIsometry
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.IndependentSections
import Canon.Lemmas.FurtherProofs.Orbifold.Slight.Sections
import Canon.Lemmas.FurtherProofs.Orbifold.Twin.Part

/-!
# Existence of trivialisations

If the singular points of an orbifold of dimension three have codimension two, then finitely many
bundles have smooth trivialisations over a common full part, where the orbifold has a smooth
orthonormal frame.

## Main results

* `FurtherProofs.Orbifold.RegularPart.isFull_of_isSlight`: full parts of the regular part.
* `FurtherProofs.Orbifold.exists_trivialization_notMem`: trivialisations away from given points.
* `FurtherProofs.Orbifold.exists_trivialization`: the trivialisations.
-/

open Set Module TopologicalSpace
open scoped Manifold ContDiff Topology Quaternion
open InstantonFloer.Closed (OrientedFrame)

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {X : Type*} [TopologicalSpace X] [OrbifoldSpace (𝓡 3) X] {T : MetricFrame (𝓡 3) X 3}

/-- Parts of the regular part whose complement there has codimension two are full. -/
theorem RegularPart.isFull_of_isSlight
    (hX : IsSlight (𝓡 3) (regular : Set (Cover (𝓡 3) X))ᶜ) {U : Opens (RegularPart (𝓡 3) X)}
    (hU : IsSlight (𝓡 3) (U : Set (RegularPart (𝓡 3) X))ᶜ) : IsFull U := by
  set S : Set (Cover (𝓡 3) X) := {y | ∀ h : y ∈ regular, below y h ∉ U}
  have hS {y : Cover (𝓡 3) X} {x : RegularPart (𝓡 3) X} (h : proj y = x.1) : y ∈ S ↔ x ∉ U := by
    have hy : y ∈ regular := by
      rw [← lift_mem_regular_iff, h]
      exact x.2
    obtain rfl : below y hy = x := Subtype.ext h
    exact forall_prop_of_true hy
  have h1 : S = (proj ⁻¹' (val '' (U : Set (RegularPart (𝓡 3) X))))ᶜ := by
    ext y
    rw [mem_compl_iff, mem_preimage, mem_image, not_exists]
    exact ⟨fun hy x hx => (hS hx.2.symm).1 hy hx.1, fun hy h hU => hy _ ⟨hU, rfl⟩⟩
  have h2 : ∀ z ∈ S ∩ regular, ∃ W ∈ 𝓝 z, ∃ (O D : Set (EuclideanSpace ℝ (Fin 3)))
      (g : EuclideanSpace ℝ (Fin 3) → Cover (𝓡 3) X), IsOpen O ∧ D ⊆ O ∧
        ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) 1 g O ∧ W ∩ (S ∩ regular) ⊆ g '' D ∧
          dimH D + 2 ≤ finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    rintro z ⟨-, hz⟩
    obtain ⟨e, he, hx, hez⟩ := exists_isSheet (x := below z hz) (u := z) rfl
    set x := below z hz
    have hz' : e.symm z = x := by rw [← hez, e.left_inv hx]
    refine ⟨e.target ∩ e.symm ⁻¹' (extChartAt (𝓡 3) x).source,
      (e.isOpen_inter_preimage_symm (isOpen_extChartAt_source x)).mem_nhds
        ⟨hez ▸ e.map_source hx, by rw [mem_preimage, hz']; exact mem_extChartAt_source x⟩,
      (extChartAt (𝓡 3) x).target ∩ (extChartAt (𝓡 3) x).symm ⁻¹' e.source,
      extChartAt (𝓡 3) x '' ((extChartAt (𝓡 3) x).source ∩ Uᶜ) ∩ (extChartAt (𝓡 3) x).symm ⁻¹'
        e.source, e ∘ (extChartAt (𝓡 3) x).symm,
      (continuousOn_extChartAt_symm x).isOpen_inter_preimage (isOpen_extChartAt_target x)
        e.open_source, inter_subset_inter_left _ (image_subset_iff.2 fun w hw =>
          (extChartAt (𝓡 3) x).map_source hw.1),
      (he.contMDiffOn.comp ((contMDiffOn_extChartAt_symm x).mono inter_subset_left)
        inter_subset_right).of_le (by simp), ?_,
      (add_le_add_left (dimH_mono inter_subset_left) _).trans (hU.dimH_add_two_le x)⟩
    rintro w ⟨⟨hw, hw'⟩, hwS, -⟩
    have h3 := (extChartAt (𝓡 3) x).left_inv hw'
    exact ⟨_, ⟨⟨_, ⟨hw', (hS ((congrArg proj (e.right_inv hw)).symm.trans
      (he _ (e.map_target hw)))).1 hwS⟩, rfl⟩, by rw [mem_preimage, h3]; exact e.map_target hw⟩,
        by rw [Function.comp_apply, h3, e.right_inv hw]⟩
  refine ⟨?_, fun y => ?_⟩
  · show IsClosed S
    rw [h1, isClosed_compl_iff]
    exact (isOpenEmbedding_val.isOpenMap _ U.isOpen).preimage continuous_proj
  · have h3 : S ⊆ regularᶜ ∪ S ∩ regular := fun z hz => by
      by_cases h : z ∈ regular
      exacts [.inr ⟨hz, h⟩, .inl h]
    refine (add_le_add_left (dimH_mono (image_mono (inter_subset_inter_right _ h3))) 2).trans ?_
    rw [inter_union_distrib_left, image_union, dimH_union, ← max_add_add_right]
    exact max_le (hX.dimH_add_two_le y) (dimH_image_add_two_le (by simp) h2 y)

/-- **Trivialisations** of finitely many bundles over a full part without the points of `Z`. -/
theorem exists_trivialization_notMem [T2Space X] [Nonempty X]
    (hX : IsSlight (𝓡 3) (regular : Set (Cover (𝓡 3) X))ᶜ) {Z : Set X} (hZ : Z.Finite) {ι : Type*}
    [Finite ι] (F : ι → QuaternionBundle T) :
    ∃ (U : Opens (RegularPart (𝓡 3) X)) (o : Manifold.Orientation (𝓡 3) U) (e : OrientedFrame o),
      RegularPart.IsFull U ∧ (∀ y : U, y.1.1 ∉ Z) ∧ ∀ k, Nonempty ((F k).Trivialization e) := by
  obtain ⟨s, t, hs, ht, -, -, h0⟩ := exists_isSlight_setOf_not_linearIndependent
    (InstantonKnot.MetricBundle.trivial T.onRegular ℝ).forms (W := ⊤) (by simp) (by simp)
    fun _ _ _ _ => trivial
  have him : 3 ≤ finrank ℝ InstantonKnot.imaginary := by
    let f : ℍ[ℝ] →ₗ[ℝ] ℝ := QuaternionAlgebra.reₗ (-1) 0 (-1)
    have h1 := f.finrank_range_add_finrank_ker
    have h2 := (Submodule.finrank_le f.range).trans_eq (finrank_self ℝ)
    rw [Quaternion.finrank_eq_four] at h1
    show 3 ≤ finrank ℝ f.ker
    omega
  choose u v hu hv hu' hv' h1 using fun k => exists_isSlight_setOf_not_linearIndependent
    (F k).onRegular.toMetricBundle (by simp) him fun i x _ =>
      (F k).onRegular.isInvariant_imaginary.turn_mem i x
  have hZ' : (RegularPart.val ⁻¹' Z : Set (RegularPart (𝓡 3) X)).Finite :=
    hZ.preimage Subtype.val_injective.injOn
  have h3 : IsSlight (𝓡 3) (RegularPart.val ⁻¹' Z : Set (RegularPart (𝓡 3) X)) := by
    refine ⟨hZ'.isClosed, fun x => ?_⟩
    rw [((hZ'.inter_of_right _).image _).dimH_zero]
    norm_num
  let S (i : Option ι) : Set (RegularPart (𝓡 3) X) := i.elim
    ({x | ¬LinearIndependent ℝ ![s x, t x]} ∪ RegularPart.val ⁻¹' Z)
      fun k => {x | ¬LinearIndependent ℝ ![u k x, v k x]}
  have h2 : IsSlight (𝓡 3) (⋃ i, S i) := .iUnion (Option.rec (h0.union h3) h1)
  let U : Opens (RegularPart (𝓡 3) X) := ⟨(⋃ i, S i)ᶜ, h2.isClosed.isOpen_compl⟩
  have hU (x : U) (i : Option ι) : x.1 ∉ S i := fun h => x.2 (mem_iUnion_of_mem i h)
  have hne : Nonempty U := by
    obtain ⟨x⟩ := ‹Nonempty X›
    have : Nonempty (Cover (𝓡 3) X) := ⟨lift x⟩
    obtain ⟨y, hy⟩ := hX.dense_compl.nonempty
    have : Nonempty (RegularPart (𝓡 3) X) := ⟨.below y (not_not.1 hy)⟩
    exact h2.dense_compl.nonempty.to_subtype
  have hval := Manifold.isLocalDiffeomorph_subtype_val (I := 𝓡 3) (n := ∞) U
  obtain ⟨o, e, he, ho, hi⟩ :=
    (T.onRegular.pull hval).exists_isIsometry_ofFrame_of_linearIndependent (s := fun x => s x.1)
      (t := fun x => t x.1) finrank_euclideanSpace_fin
      (fun k => (hs k).comp hval.contMDiff.contMDiffOn fun _ hx => hx)
      (fun k => (ht k).comp hval.contMDiff.contMDiffOn fun _ hx => hx)
      fun x => not_not.1 fun h => hU x none (.inl h)
  let j := U.openPartialHomeomorphSubtypeCoe hne
  have hj : (InstantonKnot.MetricFrame.ofFrame he).IsIsometry T.onRegular j := by
    have h := hi.symm.trans (T.onRegular.isIdentification_pull hval (e := j)
      fun _ _ => rfl).isIsometry
    rwa [OpenPartialHomeomorph.refl_symm, OpenPartialHomeomorph.refl_trans] at h
  refine ⟨U, o, ⟨e, he, (InstantonKnot.MetricFrame.isOriented_ofFrame_iff he
    finrank_euclideanSpace_fin).1 ho⟩, RegularPart.isFull_of_isSlight hX (by simpa [U] using h2),
      fun y hy => hU y none (.inr hy), fun k => ?_⟩
  obtain ⟨Φ, hΦ, hΦ'⟩ := (F k).onRegular.exists_isCovered_of_linearIndependent (j := j)
    hj.contMDiffOn (hu k) (hv k) (hu' k) (hv' k)
    (fun y hy => not_not.1 (hU ⟨y, by simpa [j] using hy⟩ (some k)))
    (InstantonKnot.MetricFrame.ofFrame he)
  obtain ⟨B, b, hb⟩ := InstantonKnot.QuaternionBundle.exists_isBundleMap hj.isPositive hΦ hΦ'
  exact ⟨⟨hne, Φ, B, fun x => hb.mem_specialOrthogonalGroup hj trivial, b, hb⟩⟩

/-- **Trivialisations** of finitely many bundles over a full part. -/
theorem exists_trivialization [T2Space X] [Nonempty X]
    (hX : IsSlight (𝓡 3) (regular : Set (Cover (𝓡 3) X))ᶜ) {ι : Type*} [Finite ι]
    (F : ι → QuaternionBundle T) :
    ∃ (U : Opens (RegularPart (𝓡 3) X)) (o : Manifold.Orientation (𝓡 3) U) (e : OrientedFrame o),
      RegularPart.IsFull U ∧ ∀ k, Nonempty ((F k).Trivialization e) := by
  obtain ⟨U, o, e, hU, -, h⟩ := exists_trivialization_notMem hX finite_empty F
  exact ⟨U, o, e, hU, h⟩

end FurtherProofs.Orbifold
