/-
Left Kan extensions along the inclusion of a full simplicial subset, with values in the nerve
of a category: the objects of the subset.
-/
import Canon.Lemmas.InfinityCat.ColimitIso
import Canon.Lemmas.InfinityCat.LeftKanExtensionAlong
import Canon.Lemmas.InfinityCat.NerveFinalLeg
import Canon.Lemmas.InfinityCat.OverSliceCone

/-!
# Left Kan extensions with values in the nerve of a category, at the objects of the subset

Let `p : P ⟶ N(Fin_*)` be a map to the nerve of pointed finite sets, `D` a simplicial subset
of `P` that contains every edge between two of its vertices, and `m` an object of the
underlying ∞-category of `p` that lies in `D`.  The degenerate edge at `m` is a vertex of the
part of `D` over `m`, and every vertex of this part has an edge to it.  So every map from the
underlying ∞-category of `p` to a simplicial set isomorphic to the nerve of a category makes a
colimit cocone on the part of `D` over `m`: the value at an object of `D` is the colimit over
the objects of `D` over it (Lurie, *Higher Topos Theory*, Remark 4.3.2.3).

* `InfinityCat.subcomplexOver.nonempty_edge_last`: every vertex of the part of `D` over `m`
  has an edge to the vertex given by the degenerate edge at `m`.
* `InfinityCat.isColimitCocone_subcomplexOverCocone_comp_of_mem`: the colimit cocone.
* `InfinityCat.isLeftKanExtendedAt_of_mem`: a map over the nerve of pointed finite sets whose
  target has the nerve of a category as underlying ∞-category is, at every object of `D`, a
  left Kan extension of its restriction to `D`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Opposite

namespace InfinityCat

variable {P : SSet.{u + 1}} {p : P ⟶ NFin.{u + 1}} {D : P.Subcomplex}

namespace subcomplexOver

/-- The vertex of the part of `D` over an object `m` of `D` given by the degenerate edge at
`m`: the identity of `m`. -/
noncomputable def last (m : (underlying p : SSet.{u + 1}) _⦋0⦌)
    (hm : m.1 ∈ D.obj (op ⦋0⦌)) : (subcomplexOver p D m : SSet.{u + 1}) _⦋0⦌ :=
  ⟨altSliceOver.coneVertex m ((underlying p : SSet.{u + 1}).σ 0 m) (δ_comp_σ_self_apply 0 m), by
    change (underlying p).ι.app _ ((altSliceOver.forget (yonedaEquiv.symm m)).app _
      (altSliceOver.coneVertex m ((underlying p : SSet.{u + 1}).σ 0 m)
        (δ_comp_σ_self_apply 0 m))) ∈ D.obj (op ⦋0⦌)
    have h : (underlying p : SSet.{u + 1}).δ 1 ((underlying p : SSet.{u + 1}).σ 0 m) = m :=
      δ_comp_σ_succ_apply 0 m
    rw [altSliceOver.forget_app_coneVertex, h]
    exact hm⟩

/-- The edge of the tautological cocone at the vertex given by the degenerate edge at `m` is
this degenerate edge. -/
theorem subcomplexOverCocone_app_last (m : (underlying p : SSet.{u + 1}) _⦋0⦌)
    (hm : m.1 ∈ D.obj (op ⦋0⦌)) :
    (subcomplexOverCocone p D m).app _
      (((subcomplexOver p D m : SSet.{u + 1}).σ 0 (last m hm), yonedaEquiv (𝟙 Δ[1])) :
        ((subcomplexOver p D m : SSet.{u + 1}) ⊗ Δ[1]) _⦋1⦌) =
      (underlying p : SSet.{u + 1}).σ 0 m := by
  have e : ((subcomplexOver p D m).ι ▷ Δ[1]).app _
      (((subcomplexOver p D m : SSet.{u + 1}).σ 0 (last m hm), yonedaEquiv (𝟙 Δ[1])) :
        ((subcomplexOver p D m : SSet.{u + 1}) ⊗ Δ[1]) _⦋1⦌) =
      (((altSliceOver (yonedaEquiv.symm m)).σ 0 (last m hm).1, yonedaEquiv (𝟙 Δ[1])) :
        (altSliceOver (yonedaEquiv.symm m) ⊗ Δ[1]) _⦋1⦌) :=
    Prod.ext (σ_naturality_apply (subcomplexOver p D m).ι (n := 0) 0 (last m hm)) rfl
  exact (congrArg ((altSliceOver.cocone m).app _) e).trans
    (altSliceOver.cocone_app_coneVertex m _ (δ_comp_σ_self_apply 0 m))

/-- Every vertex of the part of `D` over an object `m` of `D` has an edge to the vertex given
by the degenerate edge at `m`, when `D` contains the edges between its vertices. -/
theorem nonempty_edge_last
    (hfull : ∀ x : P _⦋1⦌, P.δ 1 x ∈ D.obj (op ⦋0⦌) → P.δ 0 x ∈ D.obj (op ⦋0⦌) →
      x ∈ D.obj (op ⦋1⦌))
    (m : (underlying p : SSet.{u + 1}) _⦋0⦌) (hm : m.1 ∈ D.obj (op ⦋0⦌))
    (k : (subcomplexOver p D m : SSet.{u + 1}) _⦋0⦌) : Nonempty (Edge k (last m hm)) := by
  obtain ⟨s, hs⟩ := k
  obtain ⟨hε, hs'⟩ := altSliceOver.exists_eq_coneVertex m s
  generalize (altSliceOver.cocone m).app _
    (((altSliceOver (yonedaEquiv.symm m)).σ 0 s, yonedaEquiv (𝟙 Δ[1])) :
      (altSliceOver (yonedaEquiv.symm m) ⊗ Δ[1]) _⦋1⦌) = ε at hε hs'
  subst hs'
  let W : SSet.{u + 1} := (underlying p : SSet.{u + 1})
  have h₂ : W.δ 2 (W.σ 1 ε) = ε := δ_comp_σ_succ_apply 1 ε
  have h₁ : W.δ 1 (W.σ 1 ε) = ε := δ_comp_σ_self_apply 1 ε
  have h₀ : W.δ 0 (W.σ 1 ε) = W.σ 0 m :=
    (δ_comp_σ_of_le_apply (S := W) (n := 0) (i := 0) (j := 0) le_rfl ε).trans
      (congrArg (W.σ 0) hε)
  have hθ : W.δ 0 (W.δ 0 (W.σ 1 ε)) = m := by
    rw [h₀]
    exact δ_comp_σ_self_apply 0 m
  have hθ' : W.δ 0 (W.δ 1 (W.σ 1 ε)) = m := by
    rw [h₁]
    exact hε
  have hsrc : (W.δ 1 ε).1 ∈ D.obj (op ⦋0⦌) := by
    have h3 : (underlying p).ι.app _ ((altSliceOver.forget (yonedaEquiv.symm m)).app _
        (altSliceOver.coneVertex m ε hε)) ∈ D.obj (op ⦋0⦌) := hs
    rw [altSliceOver.forget_app_coneVertex] at h3
    exact h3
  have hmem : altSliceOver.coneEdge m (W.σ 1 ε) hθ ∈ (subcomplexOver p D m).obj (op ⦋1⦌) := by
    change (underlying p).ι.app _ ((altSliceOver.forget (yonedaEquiv.symm m)).app _
      (altSliceOver.coneEdge m (W.σ 1 ε) hθ)) ∈ D.obj (op ⦋1⦌)
    have htgt : (W.δ 0 ε).1 ∈ D.obj (op ⦋0⦌) := by
      rw [hε]
      exact hm
    rw [altSliceOver.forget_app_coneEdge, h₂]
    exact hfull ε.1 hsrc htgt
  refine ⟨Edge.mk ⟨altSliceOver.coneEdge m (W.σ 1 ε) hθ, hmem⟩ (Subtype.ext ?_)
    (Subtype.ext ?_)⟩
  · exact (altSliceOver.δ_one_coneEdge _ _ hθ hθ').trans
      (altSliceOver.coneVertex_congr h₁ _ hε)
  · exact (altSliceOver.δ_zero_coneEdge _ _ hθ).trans
      (altSliceOver.coneVertex_congr h₀ _ (δ_comp_σ_self_apply 0 m))

end subcomplexOver

/-- The value at an object of `D` is the colimit over the objects of `D` over it, for values
in the nerve of a category: a map `G` from the underlying ∞-category of `p` to a simplicial set
isomorphic to the nerve of a category makes a colimit cocone on the part of `D` over an object
`m` of `D`, when `D` contains the edges between its vertices. -/
theorem isColimitCocone_subcomplexOverCocone_comp_of_mem
    (hfull : ∀ x : P _⦋1⦌, P.δ 1 x ∈ D.obj (op ⦋0⦌) → P.δ 0 x ∈ D.obj (op ⦋0⦌) →
      x ∈ D.obj (op ⦋1⦌))
    {W : SSet.{u + 1}} {C : Type (u + 1)} [Category.{u} C] (e : nerve C ≅ W)
    (G : (underlying p : SSet.{u + 1}) ⟶ W) (m : (underlying p : SSet.{u + 1}) _⦋0⦌)
    (hm : m.1 ∈ D.obj (op ⦋0⦌)) :
    IsColimitCocone (subcomplexOverCocone p D m ≫ G) (G.app _ m) := by
  have hx : ι₁ ≫ subcomplexOverCocone p D m ≫ G = const (G.app _ m) := by
    rw [← Category.assoc, ι₁_subcomplexOverCocone, const_comp]
  refine (isColimitCocone_comp_iso_iff e.inv _ _).1 ?_
  obtain ⟨a, α, ha, hα, -⟩ := exists_legs_of_cocone.{u, u + 1}
    ((subcomplexOverCocone p D m ≫ G) ≫ e.inv) rfl (e.inv.app _ (G.app _ m))
    (ι₁_comp_comp_eq_const e.inv hx)
  rw [ha]
  refine isColimitCocone_nerve_of_isIso_leg.{u, u + 1}
    ((subcomplexOverCocone p D m ≫ G) ≫ e.inv) rfl (ha ▸ ι₁_comp_comp_eq_const e.inv hx) hα
    (subcomplexOver.last m hm) ?_ (subcomplexOver.nonempty_edge_last hfull m hm)
  have hdeg : (subcomplexOverCocone p D m ≫ G).app _
      (((subcomplexOver p D m : SSet.{u + 1}).σ 0 (subcomplexOver.last m hm),
        yonedaEquiv (𝟙 Δ[1])) : ((subcomplexOver p D m : SSet.{u + 1}) ⊗ Δ[1]) _⦋1⦌) =
      W.σ 0 (G.app _ m) :=
    (congrArg (G.app _) (subcomplexOver.subcomplexOverCocone_app_last m hm)).trans
      (σ_naturality_apply G (n := 0) 0 m)
  exact isIso_of_mk₁_eq_σ_zero _ (e.inv.app _ (G.app _ m)) ((hα _).symm.trans
    ((congrArg (e.inv.app _) hdeg).trans (σ_naturality_apply e.inv (n := 0) 0 (G.app _ m))))

/-- **Lurie, *Higher Topos Theory*, Remark 4.3.2.3, for values in the nerve of a category.**
A map `F` over the nerve of pointed finite sets, to a target whose underlying ∞-category is
isomorphic to the nerve of a category, is at every object `m` of `D` a left Kan extension of
its restriction to `D`, when `D` contains the edges between its vertices. -/
theorem isLeftKanExtendedAt_of_mem {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}}
    (hfull : ∀ x : P _⦋1⦌, P.δ 1 x ∈ D.obj (op ⦋0⦌) → P.δ 0 x ∈ D.obj (op ⦋0⦌) →
      x ∈ D.obj (op ⦋1⦌))
    {C : Type (u + 1)} [Category.{u} C] (e : nerve C ≅ (underlying q : SSet.{u + 1}))
    (F : P ⟶ V) (hF : F ≫ q = p) (m : (underlying p : SSet.{u + 1}) _⦋0⦌)
    (hm : m.1 ∈ D.obj (op ⦋0⦌)) : IsLeftKanExtendedAt q p D F m :=
  (isColimitCocone_subcomplexOverCocone_underlyingMap_iff m F hF).1
    (isColimitCocone_subcomplexOverCocone_comp_of_mem hfull e (underlyingMap F hF) m hm)

end InfinityCat
