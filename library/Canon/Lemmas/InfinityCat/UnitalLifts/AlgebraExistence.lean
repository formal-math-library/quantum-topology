import Canon.Lemmas.InfinityCat.UnitalLifts.AlgebrasWithUnit
import Canon.Lemmas.SSet.ConstantMaps
import Canon.Lemmas.SSet.FunctorComplexHo

/-!
# Algebras from a contractible space of algebras with unit

A contractible simplicial set has a vertex, so if the algebras with unit `η` form a contractible
space some algebra has unit equivalent to `η`.

## Main results

* `SSet.IsContractible.nonempty_vertex`
* `InfinityCat.exists_algebra_of_isContractible`
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace SSet

/-- A contractible simplicial set has a vertex. -/
theorem IsContractible.nonempty_vertex {X : SSet.{u}} (h : X.IsContractible) :
    Nonempty (X _⦋0⦌) := by
  by_contra hX
  rw [not_nonempty_iff] at hX
  let c : Bool → ((Δ[0] : SSet.{u}) ⟶ (Functor.const SimplexCategoryᵒᵖ).obj (ULift.{u} Bool)) :=
    fun b => { app := fun _ => ↾fun _ => ⟨b⟩ }
  have e : c true = c false := (comp_const_bijective_of_isWeakEquivalence _ h _).1
    (hom_const_ext fun v => isEmptyElim (SSet.yonedaEquiv v))
  have := congrArg (fun k => (k.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)).down) e
  exact Bool.noConfusion this

end SSet

namespace InfinityCat

open SSet

variable {P : SSet.{u}} (q : P ⟶ NFin.{u})

/-- If the algebras with unit `η` form a contractible space, some algebra has unit equivalent to
`η`. -/
theorem exists_algebra_of_isContractible [Quasicategory (nullaryOperations q : SSet.{u})]
    {η : (nullaryOperations q : SSet.{u}) _⦋0⦌} (h : (algebrasWithUnit q η).IsContractible) :
    ∃ A : (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) _⦋0⦌,
      SSet.VertexIso _ η ((algebraUnit q).app (op ⦋0⦌) A) := by
  obtain ⟨z⟩ := h.nonempty_vertex
  let f := SSet.yonedaEquiv.symm z
  let φ := f ≫ (pullback.fst _ _ : algebrasWithUnit q η ⟶ _)
  obtain ⟨G, v, hG₀, hG₁, hψ⟩ := altSlice.exists_lift_eq
    (f ≫ (pullback.snd _ _ : algebrasWithUnit q η ⟶ _))
  have hv : v = φ ≫ coreMap (algebraUnit q) := by
    rw [← altSlice.lift_forget' G v hG₀ hG₁, hψ]
    exact (Category.assoc _ _ _).trans
      ((congrArg (f ≫ ·) pullback.condition.symm).trans (Category.assoc _ _ _).symm)
  let pt : (Δ[1] : SSet.{u}) ⟶ (Δ[0] : SSet.{u}) ⊗ Δ[0] :=
    lift (stdSimplex.isTerminalObj₀.from _) (stdSimplex.isTerminalObj₀.from _)
  let k := lift pt (𝟙 _) ≫ G
  let o : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  let d : Edge (X := (Δ[1] : SSet.{u})) (stdSimplex.obj₀Equiv.symm 0)
      (stdSimplex.obj₀Equiv.symm 1) :=
    Edge.mk (stdSimplex.edge 1 0 1 zero_le_one)
      (by ext i; fin_cases i; rfl) (by ext i; fin_cases i; rfl)
  let ε := d.map k
  refine ⟨(φ.app _ o).1, ?_⟩
  have hz : ∀ x : (Δ[0] : SSet.{u}) _⦋0⦌, x = o := fun x =>
    stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)
  have h₀ : (k.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)).1 = η := by
    have := congrArg (fun t : (Δ[0] : SSet.{u}) ⊗ Δ[0] ⟶
        (core (nullaryOperations q : SSet.{u}) : SSet.{u}) => (t.app (op ⦋0⦌) (o, o)).1) hG₀
    refine Eq.trans ?_ (this.trans ?_)
    · exact congrArg (fun x => (G.app (op ⦋0⦌) x).1)
        (Prod.ext (Prod.ext (hz _) (hz _)) rfl)
    · change (nullaryOperations q : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op η = η
      rw [Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _), op_id,
        CategoryTheory.Functor.map_id_apply]
  have h₁ : (k.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)).1 =
      (algebraUnit q).app (op ⦋0⦌) (φ.app _ o).1 := by
    have := congrArg (fun t : (Δ[0] : SSet.{u}) ⊗ Δ[0] ⟶
        (core (nullaryOperations q : SSet.{u}) : SSet.{u}) => (t.app (op ⦋0⦌) (o, o)).1) hG₁
    refine Eq.trans ?_ (this.trans (by rw [hv]; rfl))
    exact congrArg (fun x => (G.app (op ⦋0⦌) x).1)
      (Prod.ext (Prod.ext (hz _) (hz _)) rfl)
  exact nonempty_hoIso_of_edge (X := (nullaryOperations q : SSet.{u}))
    (Edge.mk ε.edge.1 ((congrArg Subtype.val ε.src_eq).trans h₀)
      ((congrArg Subtype.val ε.tgt_eq).trans h₁))
    ((isInvertibleEdge_iff_edge _).2 (isInvertibleEdge_app_core (𝟙 _) ε.edge))

end InfinityCat
