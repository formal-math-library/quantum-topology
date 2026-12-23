/-
Solutions extended by homology products.
-/
import Canon.Knot.Solvable
import Canon.Lemmas.Knot.Solvable.CobordismSpin
import Canon.Lemmas.Knot.Solvable.H1Bordism
import Canon.Lemmas.Knot.Solvable.LagrangianPieces
import Canon.Lemmas.SingularHomology.GluedSpace
import Canon.Lemmas.TopManifold.GlueCobordism
import Canon.Lemmas.TopManifold.OrientationCriterion

/-!
# Solutions are carried along homology products

Gluing a compact connected 4-manifold `V`, a homology product between `M₀` and `M₁`, onto an
`H₁`-bordism for `M₀` gives one for `M₁`: the inclusion of the old manifold keeps the homology, and
the new one is again spin.  So solutions go along.

## Main results

* `TopManifold.IsH1Bordism.exists_of_cobordism`: the glued manifold.
* `TopManifold.IsSolution.exists_of_cobordism`: solutions.
-/

open CategoryTheory AlgebraicTopology Function Set Topology Supplements

noncomputable section

namespace TopManifold

variable {M₀ M₁ W V : Type} [TopologicalSpace M₀] [TopologicalSpace M₁] [TopologicalSpace W]
  [TopologicalSpace V]

/-- A map which is surjective on zeroth homology into a nonempty space has a nonempty domain. -/
theorem nonempty_of_surjective_homology_zero [Nonempty V] {j : C(M₀, V)}
    (hs : Surjective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 0).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom j))) : Nonempty M₀ := by
  by_contra h
  rw [not_nonempty_iff] at h
  have hsub : Subsingleton ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 0).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M₀))) :=
    (singularHomologyZeroLinearEquivOfTotallyDisconnected
      (ModuleCat.of ℤ (ULift.{0} ℤ)) M₀).toEquiv.subsingleton
  have hsub' := hs.subsingleton
  obtain ⟨s, hs'⟩ := SingularHomology.exists_section_singularHomology₀ε
    (ModuleCat.of ℤ (ULift.{0} ℤ)) V
  have h1 := congrArg (fun φ => φ.hom (ULift.up 1)) hs'
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id, LinearMap.id_apply]
    at h1
  rw [Subsingleton.elim (s.hom (ULift.up 1)) 0, map_zero] at h1
  exact absurd (congrArg ULift.down h1) (by simp)

/-- **An `H₁`-bordism extends over a homology product.** If `V` is a compact connected 4-manifold
with boundary `M₀ ⊔ M₁` into which both ends are bijective on homology, an `H₁`-bordism for `M₀`
lies in one for `M₁` that has the same second homology. -/
theorem IsH1Bordism.exists_of_cobordism {i : C(M₀, W)} (h : IsH1Bordism i)
    {j₀ : C(M₀, V)} {j₁ : C(M₁, V)} (hV : IsTopologicalManifold 4 V)
    [CompactSpace V] [ConnectedSpace V] (h₀ : IsEmbedding j₀) (h₁ : IsEmbedding j₁)
    (hdisj : Disjoint (Set.range j₀) (Set.range j₁))
    (hb : Set.range j₀ ∪ Set.range j₁ = boundary 4 V)
    (hH₀ : ∀ k, Bijective (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom j₀)))
    (hH₁ : ∀ k, Bijective (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom j₁))) :
    ∃ (W' : Type) (_ : TopologicalSpace W') (i' : C(M₁, W')) (f : C(W, W')), IsH1Bordism i' ∧
      IsOpenEmbedding ((manifoldInterior 4 W).domRestrict f) ∧
      Bijective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom f)) := by
  obtain ⟨⟨hW, hWc, hor, hspin⟩, hWconn, hi, hib, hHi⟩ := h
  have := hW.t2Space
  have := hV.t2Space
  have := compactSpace_of_range_eq_boundary hW hi hib
  have := nonempty_of_surjective_homology_zero (hH₀ 0).2
  have hic : IsClosedEmbedding i := hi.continuous.isClosedEmbedding hi.injective
  have hjc : IsClosedEmbedding j₀ := h₀.continuous.isClosedEmbedding h₀.injective
  obtain ⟨c₁, c₂, hc₁, hc₂, hc₁0, hc₂0, -⟩ := exists_seamCollars hW hi hib hV h₀ hdisj hb
  have hconn : ConnectedSpace (GluedSpace i j₀) := connectedSpace_gluedSpace
  let f : C(W, GluedSpace i j₀) := ⟨GluedSpace.inl i j₀, GluedSpace.continuous_inl⟩
  let g : C(V, GluedSpace i j₀) := ⟨GluedSpace.inr i j₀, GluedSpace.continuous_inr⟩
  -- homology
  have hf : ∀ j, Bijective (((singularHomologyFunctor (ModuleCat.{0} ℤ) j).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom f)) :=
    GluedSpace.bijective_homology_inl _ hic hjc hc₁ hc₂ hc₁0 hc₂0 hH₀
  have hg : Bijective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom g)) := by
    have e : TopCat.ofHom i ≫ TopCat.ofHom f = TopCat.ofHom j₀ ≫ TopCat.ofHom g := by
      ext y
      exact GluedSpace.inl_seam y
    have h := (hf 1).comp hHi
    rw [← ConcreteCategory.coe_comp, ← Functor.map_comp, e, Functor.map_comp,
      ConcreteCategory.coe_comp, Bijective.of_comp_iff _ (hH₀ 1)] at h
    exact h
  have hH' : Bijective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom (g.comp j₁))) := by
    rw [show TopCat.ofHom (g.comp j₁) = TopCat.ofHom j₁ ≫ TopCat.ofHom g from rfl,
      Functor.map_comp, ConcreteCategory.coe_comp]
    exact hg.comp (hH₁ 1)
  -- manifold, boundary, spin
  have hX := isTopologicalManifold_gluedSpace (n := 3) hW hi hib hV h₀ hdisj hb
  have hbd : boundary 4 (GluedSpace i j₀) = range (GluedSpace.inr i j₀ ∘ j₁) :=
    boundary_gluedSpace hW hi hib hV h₀ hdisj hb
  have hfU : IsOpenEmbedding ((boundary 4 W)ᶜ.domRestrict f) :=
    (GluedSpace.isOpenEmbedding_inl_compl hic hjc).comp
      (Homeomorph.setCongr (congrArg compl hib).symm).isOpenEmbedding
  refine ⟨GluedSpace i j₀, inferInstance, g.comp j₁, f, ⟨⟨hX, inferInstance, ?_, fun φ hφ => ?_⟩,
    hconn, isEmbedding_inr_comp hW hi hib hV h₀ h₁, hbd.symm, hH'⟩, ?_, hf 2⟩
  · obtain ⟨o⟩ := hor
    exact nonempty_orientation_of_surjective_homology hX hW o f hfU (hf 1).2
  · rw [hbd] at hφ ⊢
    exact GluedSpace.cochainCup_self_mem_relativeCoboundaries _ hic hjc hc₁ hc₂ hc₁0 hc₂0 h₁
      hH₁ (by rw [hib]; exact hspin) hφ
  · rwa [show manifoldInterior 4 W = (boundary 4 W)ᶜ from
      Set.ext fun x => ⟨fun h => h, fun h _ => h⟩]

/-- **A solution extends over a homology product.** If `V` is a compact connected 4-manifold with
boundary `M₀ ⊔ M₁` into which both ends are bijective on homology, every solution for `M₀` gives
one of the same level for `M₁`. -/
theorem IsSolution.exists_of_cobordism {m : ℕ} {i : C(M₀, W)} (h : IsSolution m i)
    {j₀ : C(M₀, V)} {j₁ : C(M₁, V)} (hV : IsTopologicalManifold 4 V)
    [CompactSpace V] [ConnectedSpace V] (h₀ : IsEmbedding j₀) (h₁ : IsEmbedding j₁)
    (hdisj : Disjoint (Set.range j₀) (Set.range j₁))
    (hb : Set.range j₀ ∪ Set.range j₁ = boundary 4 V)
    (hH₀ : ∀ k, Bijective (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom j₀)))
    (hH₁ : ∀ k, Bijective (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom j₁))) :
    ∃ (W' : Type) (_ : TopologicalSpace W') (i' : C(M₁, W')), IsSolution m i' := by
  have hi := h.isH1Bordism
  obtain ⟨W', _, i', f, h', hf, hH⟩ := hi.exists_of_cobordism hV h₀ h₁ hdisj hb hH₀ hH₁
  let e := LinearEquiv.ofBijective _ hH
  have := hi.1.2.1
  have := h'.1.2.1
  have := h'.2.1
  have := isTorsionFree_of_isSolution h
  have := isTorsionFree_of_linearEquiv e
  exact ⟨W', _, i', ((hasDualClasses_of_isSolution h).of_piece hi.1.1 h'.1.1 h'.1.2.2.1 hf
    e.rank_eq.symm (by omega) le_rfl le_rfl).isSolution h'⟩

end TopManifold
