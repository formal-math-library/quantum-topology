import Canon.Lemmas.InfinityCat.LocalObjects.UnderObjects
import Canon.Lemmas.InfinityCat.StructuredArrowDescent

/-!
# The morphisms of arrows out of an object

## Main results

* `InfinityCat.altSliceUnder.exists_arrows`: over the nerve of a category the arrows out of an
  object are read as morphisms out of its image.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial SSet

noncomputable section

namespace InfinityCat.altSliceUnder

variable {K : Type u} [Category.{0} K] {O : SSet.{u}} (p : O ⟶ nerve K) {X : O _⦋0⦌}

/-- An arrow out of `X` starts at `X`. -/
theorem δ_one_edge (v : (altSliceUnder X) _⦋0⦌) : O.δ 1 (SSet.yonedaEquiv (edge v)) = X :=
  ((δ_naturality_apply (edge v) 1 (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))).symm.trans
    (congrArg ((edge v).app _) stdSimplex_δ_one_id)).trans (edge_app_zero v)

/-- An arrow out of `X` ends at its object. -/
theorem δ_zero_edge (v : (altSliceUnder X) _⦋0⦌) :
    O.δ 0 (SSet.yonedaEquiv (edge v)) = (altSlice.forget _).app _ v :=
  ((δ_naturality_apply (edge v) 0 (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))).symm.trans
    (congrArg ((edge v).app _) stdSimplex_δ_zero_id)).trans (forget_app v).symm

/-- The trivial arrow ends at `X`. -/
theorem forget_id : (altSlice.forget _).app (op ⦋0⦌) (id X) = X := by
  rw [forget_app, edge_id]
  exact SSet.const_app_vertex (Z := Δ[1]) X _

/-- A degenerate edge over a vertex of the nerve of a category is an identity there. -/
theorem app_edge_id {T : SSet.{u}} (π : T ⟶ nerve K) {t : T _⦋0⦌} {a : K}
    (h : π.app (op ⦋0⦌) t = nerveEquiv.symm a) :
    π.app (op ⦋1⦌) (Edge.id t).edge = ComposableArrows.mk₁ (𝟙 a) :=
  ((congrArg (π.app (op ⦋1⦌)) (Edge.id_edge t)).trans (σ_naturality_apply π 0 t)).trans
    ((congrArg ((nerve K).σ 0) h).trans (nerve.σ₀_mk₀_eq a))

/-- An edge over the nerve of a category is its morphism. -/
theorem app_edge {T : SSet.{u}} (π : T ⟶ nerve K) {t t' : T _⦋0⦌} (l : Edge t t') :
    π.app (op ⦋1⦌) l.edge = ComposableArrows.mk₁ (nerve.homEquiv (l.map π)) :=
  ((nerve.mk₁_homEquiv_apply (l.map π)).trans (ComposableArrows.mk₁_hom _)).symm

/-- Each arrow out of `X` receives an edge from the trivial one, which is the arrow itself on
objects. -/
theorem exists_edge_from_id (v : (altSliceUnder X) _⦋0⦌) :
    ∃ l : Edge (id X) v, (altSlice.forget _).app _ l.edge = SSet.yonedaEquiv (edge v) := by
  obtain ⟨φ, h₀, h₁, -, hφ⟩ := exists_contraction X
  refine ⟨Edge.mk (SSet.yonedaEquiv (lift (SSet.const v) (𝟙 Δ[1]) ≫ φ)) ?_ ?_, ?_⟩
  · refine (δ_naturality_apply (lift (SSet.const v) (𝟙 Δ[1]) ≫ φ) 1
      (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))).symm.trans ?_
    rw [stdSimplex_δ_one_id]
    refine Eq.trans ?_ (congrArg (fun ψ => ψ.app (op ⦋0⦌) v) h₀)
    exact congrArg (fun w => φ.app (op ⦋0⦌) (w, stdSimplex.obj₀Equiv.symm 0))
      (SSet.const_app_vertex (Z := Δ[1]) v (stdSimplex.obj₀Equiv.symm 0))
  · refine (δ_naturality_apply (lift (SSet.const v) (𝟙 Δ[1]) ≫ φ) 0
      (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))).symm.trans ?_
    rw [stdSimplex_δ_zero_id]
    refine Eq.trans ?_ (congrArg (fun ψ => ψ.app (op ⦋0⦌) v) h₁)
    exact congrArg (fun w => φ.app (op ⦋0⦌) (w, stdSimplex.obj₀Equiv.symm 1))
      (SSet.const_app_vertex (Z := Δ[1]) v (stdSimplex.obj₀Equiv.symm 1))
  · exact (congrArg SSet.yonedaEquiv (hφ v) :)

/-- Morphisms out of one object with one chain are one structured arrow. -/
theorem structuredArrow_ext {a : K} (f g : StructuredArrow a (𝟭 K))
    (h : ComposableArrows.mk₁ f.hom = ComposableArrows.mk₁ g.hom) : f = g := by
  obtain ⟨⟨⟨⟩⟩, b, f⟩ := f
  obtain ⟨⟨⟨⟩⟩, b', g⟩ := g
  obtain rfl : b = b' := congrArg (fun w : ComposableArrows K 1 => w.obj 1) h
  obtain rfl : f = g :=
    eq_of_heq (congr_arg_heq (fun w : ComposableArrows K 1 => ComposableArrows.hom w) h)
  rfl

variable (X) in
/-- Over the nerve of a category `K` the arrows out of an object map to the morphisms of `K` out
of its image, an arrow to its own image and the trivial arrow to the identity. -/
theorem exists_arrows :
    ∃ j : altSliceUnder X ⟶ nerve (StructuredArrow (nerveEquiv (p.app _ X)) (𝟭 K)),
      j ≫ nerveMap (StructuredArrow.proj _ _) = altSlice.forget _ ≫ p ∧
        (∀ v, ComposableArrows.mk₁ (nerveEquiv (j.app _ v)).hom =
          p.app _ (SSet.yonedaEquiv (edge v))) ∧
        nerveEquiv (j.app _ (id X)) =
          StructuredArrow.mk (T := 𝟭 K) (Y := nerveEquiv (p.app _ X)) (𝟙 _) := by
  obtain ⟨G, h, hG⟩ := exists_mk_eq (𝟙 (altSliceUnder X))
  have hf : ι₁ ≫ G = altSlice.forget _ := by
    rw [← mk_forget G h, hG, Category.id_comp]
  obtain ⟨j, hj, hjG⟩ := exists_lift_structuredArrow (nerveEquiv (p.app _ X)) (𝟭 K)
    (altSlice.forget _ ≫ p) (G ≫ p) (by
      rw [← Category.assoc, h, const_comp]
      exact congrArg SSet.const (nerveEquiv.symm_apply_apply _).symm) (by
      rw [← Category.assoc, hf]
      rfl)
  have hjv : ∀ v, ComposableArrows.mk₁ (nerveEquiv (j.app _ v)).hom =
      p.app _ (SSet.yonedaEquiv (edge v)) := fun v => ?_
  · refine ⟨j, hj, hjv, structuredArrow_ext _ _ ((hjv _).trans ?_)⟩
    rw [edge_id]
    refine (congrArg (p.app _) (congrArg (fun α : (⦋1⦌ : SimplexCategory) ⟶ ⦋0⦌ => O.map α.op X)
      (Subsingleton.elim _ (SimplexCategory.σ 0)))).trans ((σ_naturality_apply p 0 X).trans ?_)
    exact (congrArg ((nerve K).σ 0) (nerveEquiv.symm_apply_apply _).symm).trans
      (nerve.σ₀_mk₀_eq (nerveEquiv (p.app _ X)))
  have he : edge v = lift (SSet.const v) (𝟙 Δ[1]) ≫ G := by
    rw [← edge_mk G h v, hG]
    rfl
  refine (component_nerveHomotopy (structuredArrowHom _ (𝟭 K)) (nerveEquiv (j.app _ v))).symm.trans
    ?_
  rw [show nerveEquiv.symm (nerveEquiv (j.app _ v)) = j.app _ v from nerveEquiv.symm_apply_apply _,
    ← SSet.const_comp, ← Category.id_comp (𝟙 Δ[1]), ← lift_whiskerRight, Category.assoc, hjG,
      ← Category.assoc, Category.id_comp, ← he]
  rfl

end InfinityCat.altSliceUnder
