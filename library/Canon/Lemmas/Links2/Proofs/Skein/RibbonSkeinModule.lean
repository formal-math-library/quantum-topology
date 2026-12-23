import Canon.Bridge.Proofs.Skein.Ribbon.Relations

/-!
# The skein module of a ribbon category

A closed ribbon graph in a closed oriented three-manifold is given by framed curves and squares,
or by its picture: the set of its points with directions, normals and colours.  For a ribbon
category linear over a commutative ring, both kinds of graphs have a skein module.  Taking
pictures is a linear map of the first skein module onto the second.

## Main results

* `Published2.Links.RibbonSkein.existsUnique_linearMap`: taking pictures is a linear map of the
  skein modules, and it is onto.
-/

universe w v u

open CategoryTheory MonoidalCategory
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.RibbonSkein

open Canon (ClosedEmbeddedRibbonGraph CouponColour RibbonSkeinModule)
open _root_.RibbonSkein _root_.RibbonSkein.OtherBridge

variable {k : Type w} [CommRing k] {V : Type u} [Category.{v} V] [MonoidalCategory V]
  [RightRigidCategory V] [BraidedCategory V] [Preadditive V] [Linear k V]
  [MonoidalPreadditive V] [MonoidalLinear k V]
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M]

omit [BraidedCategory V] [Preadditive V] [MonoidalPreadditive V] in
/-- Pictures of isotopic graphs are isotopic. -/
theorem isotopic_of_isIsotopic {o : Manifold.Orientation (𝓡 3) M} [Nonempty M]
    {T₁ T₂ : ClosedEmbeddedRibbonGraph V (CouponColour V) (𝓡 3) M}
    {T₁' T₂' : RibbonGraphB.InManifold V o} (h : ClosedEmbeddedRibbonGraph.IsIsotopic T₁ T₂)
    (h₁ : IsPictureOf T₁ T₁') (h₂ : IsPictureOf T₂ T₂') :
    EmbeddedRibbonGraph.Isotopic T₁' T₂' :=
  rel_of_isIsotopic (Relation.EqvGen.is_equivalence _)
    (fun P P' F hn hc h0 h1 hF => (EmbeddedRibbonGraph.isDrawnIsotopy_iff.2
      ⟨P, P', F, hn, hc, h0, h1, hF, rfl, rfl⟩).isotopic) (exists_isUprightIn o) h h₁ h₂

omit [BraidedCategory V] [Preadditive V] [MonoidalPreadditive V] in
/-- Taking pictures, from the isotopy classes of closed ribbon graphs to those of pictures. -/
private theorem exists_classMap [Nonempty M] (o : Manifold.Orientation (𝓡 3) M) :
    ∃ f : Quotient (ClosedEmbeddedRibbonGraph.isotopySetoid V (CouponColour V) (𝓡 3) M) →
        EmbeddedRibbonGraph.Class V o,
      ∀ {T : ClosedEmbeddedRibbonGraph V (CouponColour V) (𝓡 3) M}
        {T' : RibbonGraphB.InManifold V o}, IsPictureOf T T' →
          f ⟦T⟧ = EmbeddedRibbonGraph.Class.mk T' := by
  choose φ hφ using exists_isUprightIn (V := V) o
  choose pic hpic using fun T => exists_isPictureOf (o := o) (hφ T)
  exact ⟨Quotient.lift (fun T => EmbeddedRibbonGraph.Class.mk (pic T))
    fun T₁ T₂ h => Quotient.sound (isotopic_of_isIsotopic h (hpic T₁) (hpic T₂)),
    fun {T _} h => Quotient.sound (isotopic_of_isIsotopic (.refl T) (hpic T) h)⟩

/-- **Taking pictures is a linear map of the skein modules, and it is onto.**  For a ribbon
category `V`, linear over a commutative ring `k`, and a closed oriented three-manifold `M`, there
is exactly one linear map of the skein module on closed graphs, given by framed curves and
squares, to the skein module on their pictures that carries the class of a graph to the class of
every picture of it.  This map is onto. -/
theorem existsUnique_linearMap [Nonempty M] {θ : 𝟭 V ≅ 𝟭 V} (hθ : TensorCat.IsRibbon θ)
    (o : Manifold.Orientation (𝓡 3) M) :
    letI := TensorCat.toOtherRibbonCategory θ hθ
    ∃! F : RibbonSkeinModule o.toOther k V →ₗ[k] skeinModule k θ o,
      Function.Surjective F ∧
        ∀ (T : ClosedEmbeddedRibbonGraph V (CouponColour V) (𝓡 3) M)
          (T' : RibbonGraphB.InManifold V o), IsPictureOf T T' →
            F (RibbonSkeinModule.mk o.toOther k T) = skeinModule.mk k θ T' := by
  let := TensorCat.toOtherRibbonCategory θ hθ
  obtain ⟨f, hf⟩ := exists_classMap (V := V) o
  let g := Finsupp.linearCombination k fun q =>
    (Submodule.Quotient.mk (Finsupp.single (f q) 1) : skeinModule k θ o)
  have hg : Canon.Skein.ribbonRelations o.toOther k V ≤ LinearMap.ker g := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨φ, K, n, s, t, d, P, T, c, hφ, hT, hc, rfl⟩
    choose T' hT' using fun i => (exists_isUprightIn o (T i)).elim fun _ h => exists_isPictureOf h
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sum]
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_)
      (sum_smul_mk_eq_zero_of_drawings hθ hφ hT hc hT')
    refine (Finsupp.linearCombination_single k (c i) _).trans ?_
    exact congrArg (fun x => c i • (Submodule.Quotient.mk (Finsupp.single x 1) :
      skeinModule k θ o)) (hf (hT' i))
  let F : RibbonSkeinModule o.toOther k V →ₗ[k] skeinModule k θ o :=
    (Canon.Skein.ribbonRelations o.toOther k V).liftQ g hg
  have hF : ∀ (T : ClosedEmbeddedRibbonGraph V (CouponColour V) (𝓡 3) M)
      (T' : RibbonGraphB.InManifold V o), IsPictureOf T T' →
        F (RibbonSkeinModule.mk o.toOther k T) = skeinModule.mk k θ T' := fun T T' h => by
    refine (Finsupp.linearCombination_single k 1 _).trans ((one_smul k _).trans ?_)
    exact congrArg (fun x => (Submodule.Quotient.mk (Finsupp.single x 1) : skeinModule k θ o))
      (hf h)
  have hspan : ∀ x : RibbonSkeinModule o.toOther k V,
      x ∈ Submodule.span k (Set.range (RibbonSkeinModule.mk o.toOther k)) := fun x => by
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ x
    induction x using Finsupp.induction_linear with
    | zero =>
      rw [map_zero]
      exact Submodule.zero_mem _
    | add a b ha hb =>
      rw [map_add]
      exact Submodule.add_mem _ ha hb
    | single q r =>
      induction q using Quotient.ind with
      | _ T =>
        rw [← mul_one r, ← smul_eq_mul, ← Finsupp.smul_single, map_smul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨T, rfl⟩)
  refine ⟨F, ⟨?_, hF⟩, fun G hG => LinearMap.ext fun x => ?_⟩
  · refine LinearMap.range_eq_top.1 (top_le_iff.1 (skeinModule.span_range_mk.symm.trans_le ?_))
    refine Submodule.span_le.2 ?_
    rintro _ ⟨T', rfl⟩
    obtain ⟨T, hT⟩ := exists_graph_isPictureOf T'
    exact ⟨_, hF T T' hT⟩
  · refine Submodule.span_induction ?_ ?_ ?_ ?_ (hspan x)
    · rintro _ ⟨T, rfl⟩
      obtain ⟨φ, hφ⟩ := exists_isUprightIn o T
      obtain ⟨T', hT'⟩ := exists_isPictureOf hφ
      rw [hF T T' hT', hG.2 T T' hT']
    · rw [map_zero, map_zero]
    · intro x y _ _ hx hy
      rw [map_add, map_add, hx, hy]
    · intro a x _ hx
      rw [map_smul, map_smul, hx]

end Published2.Links.RibbonSkein
