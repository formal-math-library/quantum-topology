/-
The closure of a homology cylinder near an interior point of the cylinder.
-/
import Canon.Lemmas.HomologyCylinder.ClosureClass
import Canon.Lemmas.TopManifold.CollarInterior
import Canon.Lemmas.TopManifold.RelativeFundamentalClass
import Canon.Lemmas.TopManifold.RelativeFundamentalClassInterval

/-!
# The closure near an interior point

The quotient map `M → M̂` is an open embedding of the interior of `M`, so it carries the local
classes of the fundamental class to free generators: the image of the fundamental class of `M` in
`H₃(M̂, S')` is torsion free.

## Main results

* `HomologyCylinder.isOpenEmbedding_toClosure_interior`.
* `HomologyCylinder.eq_zero_of_smul_map_fundamentalClass`.
-/

open CategoryTheory AlgebraicTopology TopManifold Set Topology

noncomputable section

namespace HomologyCylinder

variable {g : ℕ} {S : Surface.OneBoundary g} (M : HomologyCylinder S)

/-- The boundary of a homology cylinder is closed. -/
theorem isClosed_manifoldBoundary : IsClosed (manifoldBoundary 3 M.carrier) := by
  have := M.isTopologicalManifold.t2Space
  have := S.isOfType.compactSpace
  rw [← M.range_union_range]
  exact (isCompact_range M.plus.continuous).isClosed.union
    (isCompact_range M.minus.continuous).isClosed

/-- An interior point is the only point over its image. -/
theorem eq_of_toClosure_eq {a b : M.carrier} (ha : a ∉ manifoldBoundary 3 M.carrier)
    (h : M.toClosure a = M.toClosure b) : b = a := by
  rcases toClosure_eq_iff.1 h with h | ⟨x, ⟨rfl, -⟩ | ⟨-, rfl⟩⟩
  · exact h.symm
  · exact absurd (M.plus_mem_boundary x) ha
  · exact absurd (M.minus_mem_boundary x) ha

/-- The interior, as a map into the closure. -/
def interiorToClosure : C(↥(manifoldBoundary 3 M.carrier)ᶜ, M.Closure) :=
  M.toClosure.comp ⟨Subtype.val, continuous_subtype_val⟩

/-- The quotient map is an open embedding of the interior. -/
theorem isOpenEmbedding_toClosure_interior : IsOpenEmbedding M.interiorToClosure := by
  have hsat : ∀ U : Set M.carrier, U ⊆ (manifoldBoundary 3 M.carrier)ᶜ →
      M.toClosure ⁻¹' (M.toClosure '' U) = U := fun U hU => by
    refine Subset.antisymm ?_ (subset_preimage_image _ _)
    rintro b ⟨a, ha, hab⟩
    exact M.eq_of_toClosure_eq (hU ha) hab ▸ ha
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap M.interiorToClosure.continuous
    (fun a b h => Subtype.ext (M.eq_of_toClosure_eq a.2 h).symm) fun U hU => ?_
  rw [← M.isQuotientMap_toClosure.isOpen_preimage, show M.interiorToClosure '' U =
    M.toClosure '' (Subtype.val '' U) from (image_image M.toClosure Subtype.val U).symm,
    hsat _ (fun a => by rintro ⟨b, -, rfl⟩; exact b.2)]
  exact M.isClosed_manifoldBoundary.isOpen_compl.isOpenMap_subtype_val U hU

/-- The image of the fundamental class in the pair of the closure and the image of the boundary
is torsion free. -/
theorem eq_zero_of_smul_map_fundamentalClass (c : ℤ)
    (h : c • (relativeHomology.map ℤ M.toClosure (subset_univ _) (subset_univ _) (mapsTo_univ _ _)
      (mapsTo_image _ _) 3).hom M.fundamentalClass = 0) : c = 0 := by
  have := M.isTopologicalManifold.t2Space
  have := M.t2Space_closure
  have := M.compactSpace
  obtain ⟨μ, hμ⟩ := M.exists_orientation
  obtain ⟨G, -, hG, -⟩ := exists_push_off_boundary M.isTopologicalManifold
  let x : ↥(manifoldBoundary 3 M.carrier)ᶜ := ⟨G (M.plus S.basepoint, 1), hG _⟩
  -- a chart of the interior at `x`
  obtain ⟨e, he⟩ : ∃ e : OpenPartialHomeomorph ↥(manifoldBoundary 3 M.carrier)ᶜ
      (EuclideanSpace ℝ (Fin 3)), x ∈ e.source := by
    rcases M.isTopologicalManifold.exists_chart (x : M.carrier) with ⟨Φ, hΦ⟩ | ⟨Φ, hΦ, h0⟩
    · refine ⟨Φ.subtypeRestr (s := ⟨_, M.isClosed_manifoldBoundary.isOpen_compl⟩) ⟨x⟩, ?_⟩
      rw [OpenPartialHomeomorph.subtypeRestr_source]
      exact hΦ
    · exact (x.2 ⟨Φ, hΦ, h0⟩).elim
  set q : M.Closure := M.interiorToClosure x with hq
  have hmS : MapsTo (ContinuousMap.id M.Closure)
      (M.toClosure '' manifoldBoundary 3 M.carrier) ({q}ᶜ : Set M.Closure) := by
    rintro _ ⟨b, hb, rfl⟩ hbq
    exact x.2 (M.eq_of_toClosure_eq x.2 (hbq : M.toClosure b = q).symm ▸ hb)
  have hmq : MapsTo M.toClosure ({(x : M.carrier)}ᶜ : Set M.carrier) ({q}ᶜ : Set M.Closure) :=
    fun b hb hbq => hb (M.eq_of_toClosure_eq x.2 (hbq : M.toClosure b = q).symm)
  have hsq : relativeHomology.map ℤ M.toClosure (subset_univ (manifoldBoundary 3 M.carrier))
        (subset_univ (M.toClosure '' manifoldBoundary 3 M.carrier)) (mapsTo_univ _ _)
        (mapsTo_image _ _) 3 ≫
      relativeHomology.map ℤ (ContinuousMap.id M.Closure) (subset_univ _)
        (subset_univ ({q}ᶜ : Set M.Closure)) (mapsTo_univ _ _) hmS 3 =
      relativeHomology.map ℤ (ContinuousMap.id M.carrier) (subset_univ _)
        (subset_univ ({(x : M.carrier)}ᶜ : Set M.carrier)) (mapsTo_univ _ _)
        (fun _ hy hyx => x.2 (mem_singleton_iff.1 hyx ▸ hy)) 3 ≫
      relativeHomology.map ℤ M.toClosure (subset_univ ({(x : M.carrier)}ᶜ : Set M.carrier))
        (subset_univ ({q}ᶜ : Set M.Closure)) (mapsTo_univ _ _) hmq 3 := by
    refine (relativeHomology.map_comp ℤ _ _ _ _ _ _ _ _ _ 3).symm.trans
      (Eq.trans ?_ (relativeHomology.map_comp ℤ _ _ _ _ _ _ _ _ _ 3))
    exact relativeHomology.map_congr ℤ rfl _ _ _ _ _ _ 3
  have hcomp : relativeHomology.map ℤ
        (⟨Subtype.val, continuous_subtype_val⟩ :
          C(↥(manifoldBoundary 3 M.carrier)ᶜ, M.carrier))
        (subset_univ ({x}ᶜ : Set ↥(manifoldBoundary 3 M.carrier)ᶜ))
        (subset_univ ({(x : M.carrier)}ᶜ : Set M.carrier)) (mapsTo_univ _ _)
        (fun _ hy hyx => hy (Subtype.ext hyx)) 3 ≫
      relativeHomology.map ℤ M.toClosure (subset_univ ({(x : M.carrier)}ᶜ : Set M.carrier))
        (subset_univ ({q}ᶜ : Set M.Closure)) (mapsTo_univ _ _) hmq 3 =
      relativeHomology.map ℤ M.interiorToClosure
        (subset_univ ({x}ᶜ : Set ↥(manifoldBoundary 3 M.carrier)ᶜ))
        (subset_univ ({q}ᶜ : Set M.Closure)) (mapsTo_univ _ _)
        (fun _ hy hyx => hy (M.isOpenEmbedding_toClosure_interior.injective hyx)) 3 := by
    exact (relativeHomology.map_comp ℤ _ _ _ _ _ _ _ _ _ 3).symm
  have hz := congrArg (relativeHomology.map ℤ (ContinuousMap.id M.Closure) (subset_univ _)
    (subset_univ ({q}ᶜ : Set M.Closure)) (mapsTo_univ _ _) hmS 3).hom h
  rw [map_zero, map_zsmul, ← LinearMap.comp_apply, ← ModuleCat.hom_comp, hsq, ModuleCat.hom_comp,
    LinearMap.comp_apply, hμ x, ← LinearMap.comp_apply, ← ModuleCat.hom_comp, hcomp,
    ← map_zsmul] at hz
  have hb := homologyAlong.bijective_map_singleton_of_isOpenEmbedding ℤ M.interiorToClosure
    M.isOpenEmbedding_toClosure_interior x isClosed_singleton
    (fun _ hy hyx => hy (M.isOpenEmbedding_toClosure_interior.injective hyx)) 3
  have h0 : c • (μ.toFun x).val = 0 := hb.1 (hz.trans (map_zero _).symm)
  refine (LocalOrientation.bijective_smul_val e he (μ.toFun x)).1 ?_
  exact ((int_smul_eq_zsmul _ _ _).trans h0).trans
    ((int_smul_eq_zsmul _ _ _).trans (zero_zsmul _)).symm

end HomologyCylinder
