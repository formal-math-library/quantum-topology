/-
The closure class of a homology cylinder is the fundamental class of its oriented closure.
-/
import Canon.Lemmas.HomologyCylinder.ClosureFundamentalClass
import Canon.Lemmas.SingularHomology.LocalMap

/-!
# The closure class as a fundamental class

The quotient map embeds the interior of a homology cylinder `M` as a dense open subset of the
closure `M̂`, a closed connected manifold.  So exactly one orientation of `M̂` agrees with that of
`M`, and the closure class is the fundamental class of `M̂` for this orientation.

## Main definitions

* `HomologyCylinder.IsInducedOrientation M μ ν`: the orientation `ν` of the closure agrees with
  the orientation `μ` of `M`.

## Main results

* `HomologyCylinder.existsUnique_isInducedOrientation_closure`: there is exactly one such
  orientation.
* `HomologyCylinder.isClosureClass_iff_isRelativeFundamentalClass`: the closure class is the
  fundamental class of the closure for it.
-/

open CategoryTheory AlgebraicTopology TopManifold Set Topology

noncomputable section

namespace HomologyCylinder

variable {g : ℕ} {S : Surface.OneBoundary g} (M : HomologyCylinder S)

/-- The closure has no boundary. -/
theorem manifoldBoundary_closure : manifoldBoundary 3 M.Closure = ∅ :=
  (isClosedManifold_iff_isTopologicalManifold.1 M.isClosedManifold_closure).2.2

/-- The quotient map from the interior of the cylinder `M` to the interior of the closure, which
is the whole closure. -/
def interiorMap (x : ↥(manifoldBoundary 3 M.carrier)ᶜ) : ↥(manifoldBoundary 3 M.Closure)ᶜ :=
  ⟨M.toClosure x, M.manifoldBoundary_closure ▸ notMem_empty _⟩

/-- The quotient map is an open embedding of the interior. -/
theorem isOpenEmbedding_interiorMap : IsOpenEmbedding M.interiorMap := by
  have h : IsOpenEmbedding (Subtype.val : ↥(manifoldBoundary 3 M.Closure)ᶜ → M.Closure) := by
    refine IsOpen.isOpenEmbedding_subtypeVal ?_
    rw [M.manifoldBoundary_closure, compl_empty]
    exact isOpen_univ
  exact (h.of_comp_iff M.interiorMap).1 M.isOpenEmbedding_toClosure_interior

/-- The image of the interior is dense in the closure. -/
theorem denseRange_interiorMap : DenseRange M.interiorMap := by
  have hd : Dense (boundary 3 M.carrier)ᶜ := dense_compl_boundary_of_forall_exists_chart
    fun w => M.isTopologicalManifold.exists_halfSpace_chart w
  let f : M.carrier → ↥(manifoldBoundary 3 M.Closure)ᶜ := fun x =>
    ⟨M.toClosure x, M.manifoldBoundary_closure ▸ notMem_empty _⟩
  have hf : Function.Surjective f := fun y =>
    (M.toClosure_surjective y).imp fun x hx => Subtype.ext hx
  exact hf.denseRange.comp hd.denseRange_val (M.toClosure.continuous.subtype_mk _)

/-- The orientation `ν` of the closure `M̂`, a manifold without boundary, is **induced** by the
orientation `μ` of the cylinder `M`: the quotient map carries `μ_x` to `ν_[x]` for every interior
point `x` of `M`. -/
def IsInducedOrientation (μ : ROrientation ℤ 3 ↥(manifoldBoundary 3 M.carrier)ᶜ)
    (ν : ROrientation ℤ 3 ↥(manifoldBoundary 3 M.Closure)ᶜ) : Prop :=
  ∀ x, (homologyAlong.map ℤ M.interiorMap M.isOpenEmbedding_interiorMap.continuous
    M.isOpenEmbedding_interiorMap.injective x 3).hom (μ.toFun x).val =
      (ν.toFun (M.interiorMap x)).val

variable {M} {μ : ROrientation ℤ 3 ↥(manifoldBoundary 3 M.carrier)ᶜ}

/-- Two orientations of the closure induced by the same orientation are equal. -/
theorem IsInducedOrientation.eq {ν ν' : ROrientation ℤ 3 ↥(manifoldBoundary 3 M.Closure)ᶜ}
    (h : M.IsInducedOrientation μ ν) (h' : M.IsInducedOrientation μ ν') : ν = ν' := by
  have := M.t2Space_closure
  have hc := isClosedManifold_iff_isTopologicalManifold.1 M.isClosedManifold_closure
  have hB : IsClosed (boundary 3 M.Closure) := hc.2.2 ▸ isClosed_empty
  have hcons : ∀ ν : ROrientation ℤ 3 ↥(manifoldBoundary 3 M.Closure)ᶜ,
      IsLocallyConsistent ℤ 3 fun y => (ν.toFun y).val := fun ν y => by
    obtain ⟨U, hU, hy, z, -, hz⟩ := ν.locally_consistent y
    exact ⟨U, hU, hy, z, hz⟩
  have key : ∀ y, (ν.toFun y).val = (ν'.toFun y).val :=
    (hcons ν).eq_of_eqOn_dense (fun y => exists_chart_compl_boundary (n := 3) hB y
      (hc.1.exists_halfSpace_chart y)) (hcons ν') M.denseRange_interiorMap (by
        rintro _ ⟨x, rfl⟩
        exact (h x).symm.trans (h' x))
  obtain ⟨f, hf⟩ := ν
  obtain ⟨f', hf'⟩ := ν'
  obtain rfl : f = f' := funext fun y => by
    have := key y
    rcases e : f y with ⟨a, ha⟩
    rcases e' : f' y with ⟨a', ha'⟩
    simp_all
  rfl

/-- The class of `H₃(M̂, ∂M̂; ℤ)` of a class of `H₃(M̂; ℤ)` has the same image in the local
homology. -/
theorem map_id_fromAbsolute_closure
    (u : (singularChainComplexB ℤ (univ : Set M.Closure)).homology 3)
    (y : ↥(manifoldBoundary 3 M.Closure)ᶜ) :
    (relativeHomology.map ℤ (ContinuousMap.id M.Closure)
      (subset_univ (manifoldBoundary 3 M.Closure))
      (subset_univ ({(y : M.Closure)}ᶜ : Set M.Closure)) (mapsTo_univ _ _)
      (mapsTo_id_compl_singleton_val y) 3).hom
      ((relativeHomology.fromAbsolute ℤ univ (manifoldBoundary 3 M.Closure) (subset_univ _) 3).hom
        u) =
      (relativeHomology.fromAbsolute ℤ univ ({(y : M.Closure)}ᶜ : Set M.Closure)
        (subset_univ _) 3).hom u :=
  congrArg (fun F => F.hom u) (relativeHomology.fromAbsolute_comp_map_id ℤ
    (subset_univ (manifoldBoundary 3 M.Closure)) (subset_univ ({(y : M.Closure)}ᶜ : Set M.Closure))
    (mapsTo_univ _ _) (mapsTo_id_compl_singleton_val y) 3)

/-- A closure class is a fundamental class for an orientation induced by that of the cylinder. -/
theorem IsClosureClass.exists_isInducedOrientation
    (hμ : IsRelativeFundamentalClass μ M.fundamentalClass)
    {w : (singularHomologyB ℤ 3).obj (TopCat.of M.Closure)} (hw : M.IsClosureClass w) :
    ∃ ν, M.IsInducedOrientation μ ν ∧ IsRelativeFundamentalClass ν
      ((relativeHomology.fromAbsolute ℤ univ (manifoldBoundary 3 M.Closure) (subset_univ _) 3).hom
        ((HomologicalComplex.homologyMap (singularChainMap ℤ
          (⟨fun y => ⟨y, mem_univ y⟩, by fun_prop⟩ : C(M.Closure, (univ : Set M.Closure)))) 3).hom
            w)) := by
  have := M.t2Space_closure
  have := M.compactSpace_closure
  have hB : IsClosed (manifoldBoundary 3 M.Closure) := M.manifoldBoundary_closure ▸ isClosed_empty
  obtain ⟨ν, hν⟩ := exists_rOrientation_of_span_map_eq_top (R := ℤ) hB _ fun y =>
    (congrArg (fun v => Submodule.span ℤ {v}) (map_id_fromAbsolute_closure _ y)).trans
      (hw.span_restrict_eq_top y)
  refine ⟨ν, fun x => (relativeHomology.bijective_map_val_compl_singleton ℤ hB (M.interiorMap x)
    isClosed_singleton 3).1 ?_, fun y => (hν y).symm⟩
  refine Eq.trans ?_ (((map_id_fromAbsolute_closure _ (M.interiorMap x)).trans
    (hw.restrict_eq_of_interior hμ x)).symm.trans (hν _).symm)
  exact (congrArg (fun F => F.hom (μ.toFun x).val) (relativeHomology.map_comp ℤ
    (⟨M.interiorMap, M.isOpenEmbedding_interiorMap.continuous⟩ :
      C(↥(manifoldBoundary 3 M.carrier)ᶜ, ↥(manifoldBoundary 3 M.Closure)ᶜ))
    (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(manifoldBoundary 3 M.Closure)ᶜ, M.Closure))
    (subset_univ ({x}ᶜ : Set ↥(manifoldBoundary 3 M.carrier)ᶜ))
    (subset_univ ({M.interiorMap x}ᶜ : Set ↥(manifoldBoundary 3 M.Closure)ᶜ))
    (subset_univ ({M.toClosure x}ᶜ : Set M.Closure)) (mapsTo_univ _ _)
    (fun _ hb h => hb (M.isOpenEmbedding_interiorMap.injective h)) (mapsTo_univ _ _)
    (mapsTo_val_compl_singleton (M.interiorMap x)) 3)).symm

/-- **The orientation of the closure.**  Exactly one orientation of the closure is induced by the
orientation of the cylinder. -/
theorem existsUnique_isInducedOrientation_closure
    (hμ : IsRelativeFundamentalClass μ M.fundamentalClass) :
    ∃! ν, M.IsInducedOrientation μ ν := by
  obtain ⟨w, hw, -⟩ := M.existsUnique_isClosureClass
  obtain ⟨ν, hν, -⟩ := hw.exists_isInducedOrientation hμ
  exact ⟨ν, hν, fun ν' hν' => hν'.eq hν⟩

/-- **The closure class is the fundamental class of the closed oriented manifold `M̂`.**  Let `μ`
be the orientation of the cylinder `M` and `ν` the orientation of `M̂` that it induces.  A class
`w` of `H₃(M̂; ℤ)` is the closure class of `M` exactly when it is the fundamental class of `M̂`
for `ν`: at every point `y` it restricts to the generator `ν_y` of `H₃(M̂, M̂ ∖ y; ℤ)`.  As `M̂` has
no boundary, `H₃(M̂, ∂M̂; ℤ)` is `H₃(M̂; ℤ)`. -/
theorem isClosureClass_iff_isRelativeFundamentalClass
    (hμ : IsRelativeFundamentalClass μ M.fundamentalClass)
    {ν : ROrientation ℤ 3 ↥(manifoldBoundary 3 M.Closure)ᶜ} (hν : M.IsInducedOrientation μ ν)
    (w : (singularHomologyB ℤ 3).obj (TopCat.of M.Closure)) :
    M.IsClosureClass w ↔ IsRelativeFundamentalClass ν
      ((relativeHomology.fromAbsolute ℤ univ (manifoldBoundary 3 M.Closure) (subset_univ _) 3).hom
        ((HomologicalComplex.homologyMap (singularChainMap ℤ
          (⟨fun y => ⟨y, mem_univ y⟩, by fun_prop⟩ : C(M.Closure, (univ : Set M.Closure)))) 3).hom
            w)) := by
  constructor
  · intro hw
    obtain ⟨ν', hν', h⟩ := hw.exists_isInducedOrientation hμ
    exact hν.eq hν' ▸ h
  · intro h
    have := M.t2Space_closure
    have := M.compactSpace_closure
    have := M.pathConnectedSpace_carrier
    have := M.toClosure_surjective.connectedSpace M.toClosure.continuous
    have hc := isClosedManifold_iff_isTopologicalManifold.1 M.isClosedManifold_closure
    obtain ⟨w₀, hw₀, -⟩ := M.existsUnique_isClosureClass
    obtain ⟨ν', hν', h₀⟩ := hw₀.exists_isInducedOrientation hμ
    obtain rfl := hν.eq hν'
    suffices w = w₀ from this ▸ hw₀
    refine (bijective_homologyMap_toUniv M.Closure 3).1 (sub_eq_zero.1 ?_)
    refine eq_zero_of_fromAbsolute_compl_singleton_eq_zero ℤ
      (fun y => exists_halfSpace_embedding hc.1 y) (M.toClosure (M.plus S.basepoint)) _ ?_
    have hy : M.toClosure (M.plus S.basepoint) ∈ (manifoldBoundary 3 M.Closure)ᶜ :=
      M.manifoldBoundary_closure ▸ notMem_empty _
    rw [map_sub, sub_eq_zero]
    exact ((map_id_fromAbsolute_closure _ ⟨_, hy⟩).symm.trans ((h ⟨_, hy⟩).trans
      (h₀ ⟨_, hy⟩).symm)).trans (map_id_fromAbsolute_closure _ ⟨_, hy⟩)

end HomologyCylinder
