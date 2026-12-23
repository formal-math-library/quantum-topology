import Canon.Lemmas.InfinityCat.Operators.TensorTriple
import Canon.Lemmas.InfinityCat.TensorOfUnit
import Canon.Lemmas.InfinityCat.UnitVertexObject
import Canon.Lemmas.InfinityCat.InvertibleClass
import Canon.Lemmas.DerivedGeometry.PerfectStacks.LineBundleDual

/-!
# Tensor products in the monoidal homotopy category

An object is a tensor product of two objects, given by coCartesian edges, exactly when its class
is isomorphic to the tensor product of their classes in the monoidal homotopy category.  So
calculations with tensor products of objects are calculations in a symmetric monoidal category.

See more: Lurie, *Higher algebra*, Remark 2.1.2.20.

## Main results

* `InfinityCat.IsTensorOf.of_isInvertibleEdge`: invariance under equivalence of the product.
* `InfinityCat.Operators.isTensorOf_pair_iff`: the criterion for two factors.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Opposite

namespace InfinityCat

/-- An object with an invertible edge of the fibre over `{*, 1}` from a tensor product of a
family is a tensor product of it. -/
theorem IsTensorOf.of_isInvertibleEdge {V : SSet.{u}} {p : V ⟶ NFin.{u}} (hp : InnerFibration p)
    {n : ℕ} {a : Fin n → V _⦋0⦌} {x y : (underlying p : SSet.{u}) _⦋0⦌}
    (h : IsTensorOf p a x.1) {g₀ : Edge x y} (hg₀ : IsInvertibleEdge g₀) :
    IsTensorOf p a y.1 := by
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have : Quasicategory (underlying p : SSet.{u}) := inferInstance
  obtain ⟨w, hw, e, hc, he⟩ := h
  let g : Edge x.1 y.1 := g₀.map (underlying p).ι
  have hg : p.app _ g.edge = NFin.{u}.σ 0 (NFin.pt.{u} 1) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app (fibre_ι_comp p (NFin.pt.{u} 1)) _)
      g₀.edge).trans (const_app_one _ _)
  obtain ⟨σ, hσ₂, hσ₀, hσp⟩ := exists_triangle_over (q := p) e.edge g.edge
    (e.tgt_eq.trans g.src_eq.symm) (NFin.{u}.σ 1 (NFin.fold.{u} n).edge)
    ((δ_comp_σ_succ_apply (1 : Fin 2) _).trans he.symm)
    (by
      refine Eq.trans ?_ hg.symm
      exact (ConcreteCategory.congr_hom
        (SimplicialObject.δ_comp_σ_of_le NFin.{u} (i := (0 : Fin 2)) (j := (0 : Fin 1)) le_rfl)
          (NFin.fold.{u} n).edge).trans (congrArg (NFin.{u}.σ 0) (NFin.fold.{u} n).tgt_eq))
  have hs : V.δ 1 (V.δ 1 σ) = w := (ConcreteCategory.congr_hom
      (SimplicialObject.δ_comp_δ V (i := (1 : Fin 2)) (j := (1 : Fin 2)) le_rfl) σ).symm.trans
        (((congrArg (fun b => V.δ 1 b) hσ₂).trans e.src_eq))
  have ht : V.δ 0 (V.δ 1 σ) = y.1 := (ConcreteCategory.congr_hom
      (SimplicialObject.δ_comp_δ V (i := (0 : Fin 2)) (j := (0 : Fin 2)) le_rfl) σ).trans
        (((congrArg (fun b => V.δ 0 b) hσ₀).trans g.tgt_eq))
  refine ⟨w, hw, Edge.mk (V.δ 1 σ) hs ht,
    IsCoCartesianEdge.long_of_triangle hp σ (by rwa [hσ₂]) ?_, ?_⟩
  · rw [hσ₀]
    obtain ⟨I⟩ := hg₀.nonempty_invStruct
    exact isCoCartesianEdge_of_isInvertibleEdge hp g ⟨(I.map (underlying p).ι).ofEq rfl⟩
  · refine (SSet.δ_naturality_apply p 1 σ).trans ((congrArg (NFin.{u}.δ 1) hσp).trans ?_)
    exact δ_comp_σ_self_apply (1 : Fin 2) _

namespace Operators

variable {C : SymmetricMonoidalInfinityCategory.{u}}

/-- Isomorphic objects of the underlying homotopy category are joined by an invertible edge. -/
theorem exists_isInvertibleEdge_of_iso {x y : (underlying C.proj : SSet.{u}) _⦋0⦌}
    (i : hoObj x ≅ hoObj y) : ∃ g : Edge x y, IsInvertibleEdge g := by
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have := C.isSymmetricMonoidal.isCoCartesianFibration.1
  have : Quasicategory (underlying C.proj : SSet.{u}) := quasicategory_fibre C.proj (NFin.pt 1)
  obtain ⟨g, hg⟩ := TwoCells.exists_homMk_eq i.hom
  exact ⟨g, (isInvertibleEdge_iff_isIso_class g).2 (hg ▸ i.isIso_hom)⟩

/-- A family of objects and a tensor product of it may be replaced by an isomorphic product. -/
theorem isTensorOf_of_iso {n : ℕ} {a : Fin n → C.total _⦋0⦌}
    {x y : (underlying C.proj : SSet.{u}) _⦋0⦌} (h : IsTensorOf C.proj a x.1)
    (i : hoObj x ≅ hoObj y) : IsTensorOf C.proj a y.1 := by
  obtain ⟨g, hg⟩ := exists_isInvertibleEdge_of_iso i
  exact h.of_isInvertibleEdge C.isSymmetricMonoidal.isCoCartesianFibration.1 hg

/-- **The tensor product in the monoidal homotopy category**: `t` is a tensor product of `x` and
`y` exactly when its class is isomorphic to the tensor product of their classes. -/
theorem isTensorOf_pair_iff {x y t : (underlying C.proj : SSet.{u}) _⦋0⦌} :
    IsTensorOf C.proj ![x.1, y.1] t.1 ↔
      Nonempty (underlyingColour t ≅ underlyingColour x ⊗ underlyingColour y) := by
  refine ⟨fun h => nonempty_iso_tensor_of_isTensorOf h (underlyingColour t).2, fun ⟨e⟩ => ?_⟩
  obtain ⟨s, w, r₀, r₁, r, ⟨hr₀, cr₀⟩, ⟨hr₁, cr₁⟩, hr, cr⟩ := exists_isTensorTriple (C := C) x y
  have hw : IsTensorOf C.proj ![x.1, y.1] w.1 :=
    ⟨s, Fin.forall_fin_two.2 ⟨⟨r₀, cr₀, hr₀⟩, ⟨r₁, cr₁, hr₁⟩⟩, r, cr, hr⟩
  obtain ⟨e'⟩ := nonempty_iso_tensor_of_isTensorOf hw (underlyingColour w).2
  have := isEquivalence_underlyingToColours (C := C)
  exact isTensorOf_of_iso hw ((underlyingToColours C).preimageIso (e' ≪≫ e.symm))

end Operators

end InfinityCat
