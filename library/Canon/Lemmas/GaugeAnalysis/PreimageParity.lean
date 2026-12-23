/-
The parity of a regular preimage of a map from a closed surface to the plane.
-/
import Canon.Lemmas.TopManifold.DegreeCovering
import Canon.Lemmas.TopManifold.DoubleOrientation
import Canon.Lemmas.TopManifold.FundamentalClassClosed

/-!
# Regular preimages in a closed surface are even

A closed surface has a fundamental class modulo two.  Its image in the local homology of the plane
at a point is zero, as the surface cannot cover the plane, and it is the number of preimages when
the map is an open embedding near each of them.

## Main results

* `TopManifold.even_ncard_preimage_singleton`: the number of preimages is even.
-/

open AlgebraicTopology CategoryTheory Set Topology

namespace TopManifold

/-- In a module over `ℤ/2` of rank one there is only one element other than zero. -/
theorem eq_of_ne_zero_of_bijective_smul {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] {v w : V}
    (h : Function.Bijective fun r : ZMod 2 => r • v) (hw : w ≠ 0) : w = v := by
  obtain ⟨r, rfl⟩ := h.2 w
  rcases (show ∀ a : ZMod 2, a = 0 ∨ a = 1 by decide) r with rfl | rfl
  · exact absurd (zero_smul _ v) hw
  · exact one_smul _ v

/-- A map from a compact surface without boundary to the plane which is an open embedding near
every preimage of a point takes that value an even number of times. -/
theorem even_ncard_preimage_singleton {F : Type} [TopologicalSpace F]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [CompactSpace F] [T2Space F]
    (g : C(F, EuclideanSpace ℝ (Fin 2))) (q : EuclideanSpace ℝ (Fin 2))
    (hg : ∀ x ∈ g ⁻¹' {q}, ∃ W : Set F, IsOpen W ∧ x ∈ W ∧ IsOpenEmbedding (W.domRestrict g)) :
    Even (g ⁻¹' {q}).ncard := by
  classical
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) F
  have hM : IsTopologicalManifold 2 F := .of_chartedSpace_euclideanSpace
  have hsub : Subsingleton (ZMod 2)ˣ := ⟨by decide⟩
  obtain ⟨μ⟩ := ROrientation.nonempty_of_subsingleton_units (R := ZMod 2) (n := 2) (M := F)
    fun x => ⟨chartAt (EuclideanSpace ℝ (Fin 2)) x, mem_chart_source _ x⟩
  obtain ⟨z, hz⟩ := exists_homologyAlong_univ_restrict_eq (n := 1) hM μ
  set S : Set F := g ⁻¹' {q}
  have hScl : IsClosed S := isClosed_singleton.preimage g.continuous
  choose W hW hxW hemb using hg
  have hinj : ∀ x (hx : x ∈ S), ∀ y ∈ W x hx, y ∈ S → y = x := fun x hx y hy hyS =>
    congrArg Subtype.val ((hemb x hx).injective (a₁ := ⟨y, hy⟩) (a₂ := ⟨x, hxW x hx⟩)
      ((show g y = q from hyS).trans (show g x = q from hx).symm))
  have hSfin : S.Finite := by
    obtain ⟨t, ht⟩ := hScl.isCompact.elim_finite_subcover (fun x : S => W x x.2) (fun x => hW x x.2)
      fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, hxW x hx⟩
    refine (t.finite_toSet.image Subtype.val).subset fun y hy => ?_
    obtain ⟨x, hxt, hyx⟩ := mem_iUnion₂.1 (ht hy)
    exact ⟨x, hxt, (hinj x x.2 y hyx hy).symm⟩
  have hgS : MapsTo g Sᶜ ({q}ᶜ : Set (EuclideanSpace ℝ (Fin 2))) := fun x hx => hx
  have hgu : MapsTo g ((univ : Set F)ᶜ) ({q}ᶜ : Set (EuclideanSpace ℝ (Fin 2))) :=
    fun x hx => absurd (mem_univ x) hx
  let push : homologyAlong (ZMod 2) S 2 →ₗ[ZMod 2]
      homologyAlong (ZMod 2) ({q} : Set (EuclideanSpace ℝ (Fin 2))) 2 :=
    (relativeHomology.map (ZMod 2) g (subset_univ Sᶜ) (subset_univ _) (mapsTo_univ _ _) hgS 2).hom
  -- the image of the fundamental class is zero, as the surface cannot cover the plane
  have hzero : (relativeHomology.map (ZMod 2) g (subset_univ ((univ : Set F)ᶜ)) (subset_univ _)
      (mapsTo_univ _ _) hgu 2).hom z = 0 := by
    by_contra h
    have hO := relativeHomology.subset_range_of_map_ne_zero g
      (fun y _ => ⟨OpenPartialHomeomorph.refl _, mem_univ y⟩) (by simp) isPreconnected_univ
      (by simp) z (mem_univ q) hgu h
    exact noncompact_univ (EuclideanSpace ℝ (Fin 2))
      (by rw [univ_subset_iff.1 hO |>.symm]; exact isCompact_range g.continuous)
  -- the class at each preimage
  obtain ⟨γ, hγ⟩ := homologyAlong.exists_bijective_smul_singleton_of_mem_source (ZMod 2)
    (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin 2))) (x := q) (mem_univ q)
    finrank_euclideanSpace_fin
  have hpiece : ∀ x (hx : x ∈ S), ∃ δ : homologyAlong (ZMod 2) S 2,
      (∀ y (hy : y ∈ S), (homologyAlong.restrict (ZMod 2) (singleton_subset_iff.2 hy) 2).hom δ =
        if y = x then (μ.toFun y).val else 0) ∧ push δ = γ := by
    intro x hx
    let ι : C(W x hx, F) := ⟨Subtype.val, continuous_subtype_val⟩
    have hι : IsOpenEmbedding ι := (hW x hx).isOpenEmbedding_subtypeVal
    let p : W x hx := ⟨x, hxW x hx⟩
    have hm : MapsTo ι ({p}ᶜ : Set (W x hx)) ({x}ᶜ : Set F) := fun w hw h => hw (Subtype.ext h)
    have hmS : MapsTo ι ({p}ᶜ : Set (W x hx)) Sᶜ := fun w hw h =>
      hw (Subtype.ext (hinj x hx w w.2 h))
    obtain ⟨w, hw⟩ := (homologyAlong.bijective_map_singleton_of_isOpenEmbedding (ZMod 2) ι hι p
      isClosed_singleton hm 2).2 (μ.toFun x).val
    let δ : homologyAlong (ZMod 2) S 2 := (relativeHomology.map (ZMod 2) ι (subset_univ _)
      (subset_univ Sᶜ) (mapsTo_univ _ _) hmS 2).hom w
    have hδ : ∀ y (hy : y ∈ S) (hmy : MapsTo ι ({p}ᶜ : Set (W x hx)) ({y}ᶜ : Set F)),
        (homologyAlong.restrict (ZMod 2) (singleton_subset_iff.2 hy) 2).hom δ =
          (relativeHomology.map (ZMod 2) ι (subset_univ _) (subset_univ _) (mapsTo_univ _ _)
            hmy 2).hom w := fun y hy hmy =>
      (congrArg (fun φ => φ.hom w) (relativeHomology.map_comp (ZMod 2) ι (ContinuousMap.id F)
        (subset_univ _) (subset_univ Sᶜ) (subset_univ ({y}ᶜ : Set F)) (mapsTo_univ _ _) hmS
        (mapsTo_univ _ _) (fun _ hv => compl_subset_compl.2 (singleton_subset_iff.2 hy) hv)
          2)).symm
    refine ⟨δ, fun y hy => ?_, ?_⟩
    · split_ifs with hyx
      · subst hyx
        rw [hδ y hy hm, hw]
      · have hall : ∀ v : W x hx, ι v ≠ y := fun v h => hyx (hinj x hx y (h ▸ v.2) hy)
        have hmid : MapsTo ι (univ : Set (W x hx)) ({y}ᶜ : Set F) := fun v _ => hall v
        rw [hδ y hy (hmid.mono_left (subset_univ _))]
        have := relativeHomology.subsingleton_of_subset (R := ZMod 2)
          (Subset.refl (univ : Set (W x hx))) (Subset.refl _) 2
        have e := congrArg (fun φ => φ.hom w) (relativeHomology.map_comp (ZMod 2)
          (ContinuousMap.id (W x hx)) ι (subset_univ ({p}ᶜ : Set (W x hx))) (Subset.refl _)
          (subset_univ ({y}ᶜ : Set F)) (mapsTo_univ _ _) (mapsTo_univ _ _) (mapsTo_univ _ _)
          hmid 2)
        simp only [ContinuousMap.comp_id, ModuleCat.hom_comp, LinearMap.comp_apply] at e
        rw [e, Subsingleton.elim ((relativeHomology.map (ZMod 2) (ContinuousMap.id (W x hx))
          (subset_univ ({p}ᶜ : Set (W x hx))) (Subset.refl _) (mapsTo_univ _ _) (mapsTo_univ _ _)
          2).hom w) 0, map_zero]
    · obtain rfl : g x = q := hx
      refine eq_of_ne_zero_of_bijective_smul hγ fun h0 => ?_
      have e := congrArg (fun φ => φ.hom w) (relativeHomology.map_comp (ZMod 2) ι g
        (subset_univ ({p}ᶜ : Set (W x rfl))) (subset_univ Sᶜ)
        (subset_univ ({g x}ᶜ : Set (EuclideanSpace ℝ (Fin 2)))) (mapsTo_univ _ _) hmS
        (mapsTo_univ _ _) hgS 2)
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at e
      have hb := homologyAlong.bijective_map_singleton_of_isOpenEmbedding (ZMod 2) (g.comp ι)
        (hemb x rfl) p isClosed_singleton
        (fun v hv h => hv ((hemb x rfl).injective (show g v = g x from h))) 2
      have hw0 : w = 0 := hb.1 ((e.trans h0).trans (map_zero _).symm)
      have hμ0 : (μ.toFun x).val = 0 := hw.symm.trans (by rw [hw0, map_zero])
      obtain ⟨μ₀, hμ₀⟩ := homologyAlong.exists_bijective_smul_singleton_of_mem_source (ZMod 2)
        (chartAt (EuclideanSpace ℝ (Fin 2)) x) (mem_chart_source _ x) finrank_euclideanSpace_fin
      have hspan := (μ.toFun x).span_eq_top
      rw [hμ0, Submodule.span_zero_singleton] at hspan
      have h1 : μ₀ = 0 := (Submodule.mem_bot (ZMod 2)).1 (hspan ▸ Submodule.mem_top)
      exact zero_ne_one (hμ₀.1 (a₁ := (0 : ZMod 2)) (a₂ := 1) (by simp [h1]))
  choose! δ hδ hδγ using hpiece
  -- the fundamental class is their sum along the fibre
  have hdec : (homologyAlong.restrict (ZMod 2) (subset_univ S) 2).hom z =
      ∑ x ∈ hSfin.toFinset, δ x := by
    refine sub_eq_zero.1 ((vanishesAlongAbove_and_isDetectedAlong_of_isCompact_of_charts (ZMod 2)
      (fun y => ?_) hScl.isCompact).2 _ fun y hy => ?_)
    · obtain ⟨Φ, hΦ⟩ := hM.exists_halfSpace_chart y
      exact ⟨Φ.source, fun v => Φ v, Φ.open_source, hΦ, Φ.isOpenEmbedding_restrict⟩
    rw [map_sub, map_sum, homologyAlong.restrict_restrict, hz y,
      Finset.sum_congr rfl fun x hx => hδ x (hSfin.mem_toFinset.1 hx) y hy, Finset.sum_ite_eq,
      if_pos (hSfin.mem_toFinset.2 hy), sub_self]
  have hfactor := congrArg (fun φ => φ.hom z) (relativeHomology.map_comp (ZMod 2)
    (ContinuousMap.id F) g (subset_univ ((univ : Set F)ᶜ)) (subset_univ Sᶜ)
    (subset_univ ({q}ᶜ : Set (EuclideanSpace ℝ (Fin 2)))) (mapsTo_univ _ _)
    (fun _ hv => compl_subset_compl.2 (subset_univ S) hv) (mapsTo_univ _ _) hgS 2)
  have h2 : push ((homologyAlong.restrict (ZMod 2) (subset_univ S) 2).hom z) = 0 :=
    hfactor.symm.trans hzero
  rw [hdec, map_sum, Finset.sum_congr rfl fun x hx => hδγ x (hSfin.mem_toFinset.1 hx),
    Finset.sum_const, ← Nat.cast_smul_eq_nsmul (ZMod 2)] at h2
  rw [← ZMod.natCast_eq_zero_iff_even, ncard_eq_toFinset_card S hSfin]
  exact hγ.1 (h2.trans (zero_smul (ZMod 2) γ).symm)

end TopManifold
