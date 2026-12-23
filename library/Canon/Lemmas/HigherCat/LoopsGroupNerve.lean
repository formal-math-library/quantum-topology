import Canon.Lemmas.HigherCat.GroupNerveArrows
import Mathlib.AlgebraicTopology.SimplicialSet.Boundary

/-!
# The space of loops in the nerve of a group has no higher homotopy

A family of loops in the nerve of a group over a simplicial set carries one element of the group
at each vertex, the same at both ends of every edge, and is determined by these elements. So a
family over the boundary of a simplex of dimension at least `2` is constant and extends to the
simplex.

## Main results

* `HigherCat.GroupNerve.hom_ext`: maps into the nerve of a group are determined by the elements
  of the edges.
* `HigherCat.GroupNerve.exists_boundary_ι_comp_eq_loops`: the boundaries of simplices of
  dimension at least `2` in the space of loops can be filled.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace HigherCat

namespace GroupNerve

variable {G : Type u} [Group G] {Y : SSet.{u}}

/-- Maps into the nerve of a group are determined by the elements of the edges. -/
theorem hom_ext {U V : Y ⟶ nerve (SingleObj G)}
    (h : ∀ α : Y _⦋1⦌, elt (U.app _ α) = elt (V.app _ α)) : U = V := by
  ext ⟨m⟩ s
  induction m using SimplexCategory.rec with | _ m
  refine CategoryTheory.Functor.ext (fun _ => rfl) fun a b hab => ?_
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  have key := h (Y.map (SimplexCategory.mkOfLe a b (leOfHom hab)).op s)
  rw [NatTrans.naturality_apply U, NatTrans.naturality_apply V] at key
  exact key

variable {U : (Δ[1] : SSet.{u}) ⊗ Y ⟶ nerve (SingleObj G)}
  (h₀ : ∀ α, elt ((pathSpace.incl Y 0 ≫ U).app (op ⦋1⦌) α) = 1)
  (h₁ : ∀ α, elt ((pathSpace.incl Y 1 ≫ U).app (op ⦋1⦌) α) = 1)

include h₀ h₁ in
/-- The loops over the two ends of an edge carry the same element. -/
theorem pathElt_eq_of_incl (α : Y _⦋1⦌) : pathElt U (Y.δ 1 α) = pathElt U (Y.δ 0 α) := by
  have h := pathElt_mul_incl U α
  rwa [h₀ α, h₁ α, one_mul, mul_one] at h

include h₁ in
/-- A family of loops is determined by the elements that it carries at the vertices. -/
theorem elt_app_intervalEdge (α : Y _⦋1⦌) :
    elt (U.app (op ⦋1⦌) (intervalEdge, α)) = pathElt U (Y.δ 1 α) := by
  have n : ∀ (i : Fin 3) (x : ((Δ[1] : SSet.{u}) ⊗ Y) _⦋2⦌),
      (nerve (SingleObj G)).δ i (U.app (op ⦋2⦌) x) =
        U.app (op ⦋1⦌) ((Δ[1] : SSet.{u}).δ i x.1, Y.δ i x.2) :=
    fun i x => (U.naturality_apply (SimplexCategory.δ i).op x).symm
  have face : ∀ x : ((Δ[1] : SSet.{u}) ⊗ Y) _⦋2⦌,
      elt (U.app (op ⦋1⦌) ((Δ[1] : SSet.{u}).δ 1 x.1, Y.δ 1 x.2)) =
        elt (U.app (op ⦋1⦌) ((Δ[1] : SSet.{u}).δ 0 x.1, Y.δ 0 x.2)) *
          elt (U.app (op ⦋1⦌) ((Δ[1] : SSet.{u}).δ 2 x.1, Y.δ 2 x.2)) := fun x =>
    (congrArg elt (n 1 x)).symm.trans ((elt_δ_one (U.app (op ⦋2⦌) x)).trans
      (congrArg₂ (· * ·) (congrArg elt (n 0 x)) (congrArg elt (n 2 x))))
  have key := face ((Δ[1] : SSet.{u}).σ 1 intervalEdge, Y.σ 0 α)
  dsimp only at key
  have a₁ : (Δ[1] : SSet.{u}).δ 0 ((Δ[1] : SSet.{u}).σ 1 intervalEdge) =
      (Δ[1] : SSet.{u}).σ 0 ((Δ[1] : SSet.{u}).δ 0 intervalEdge) :=
    SSet.δ_comp_σ_of_le_apply (i := 0) (j := 0) le_rfl intervalEdge
  have a₂ : Y.δ 2 (Y.σ 0 α) = Y.σ 0 (Y.δ 1 α) :=
    SSet.δ_comp_σ_of_gt_apply (i := 1) (j := 0) (by decide) α
  rw [SSet.δ_comp_σ_self'_apply (by rfl), SSet.δ_comp_σ_succ'_apply (by rfl), a₁,
    SSet.δ_comp_σ_self'_apply (by rfl), SSet.δ_comp_σ_succ'_apply (by rfl), a₂,
    intervalEdge_δ_zero] at key
  rw [key]
  exact (congrArg (· * _) (h₁ α)).trans (one_mul _)

/-- The edges of the interval are the two constant ones and the identity. -/
theorem interval_edge_cases (e : (Δ[1] : SSet.{u}) _⦋1⦌) :
    (∃ i : Fin 2, e = (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i) :
      (Δ[1] : SSet.{u}) ⟶ Δ[1]).app _ intervalEdge) ∨ e = intervalEdge := by
  have key : ∀ a b : Fin 2, a ≤ b → (a = b) ∨ (a = 0 ∧ b = 1) := by decide
  rcases key _ _ ((SSet.stdSimplex.asOrderHom e).monotone (show (0 : Fin 2) ≤ 1 by decide))
    with h | ⟨h, h'⟩
  · refine Or.inl ⟨SSet.stdSimplex.asOrderHom e 0, ?_⟩
    ext t
    fin_cases t
    · rfl
    · exact congrArg Fin.val h.symm
  · refine Or.inr ?_
    ext t
    fin_cases t
    · exact congrArg Fin.val h
    · exact congrArg Fin.val h'

variable (a b : (Δ[0] : SSet.{u}) ⟶ nerve (SingleObj G))

/-- The boundaries of simplices of dimension at least `2` in the space of loops in the nerve of a
group can be filled. -/
theorem exists_boundary_ι_comp_eq_loops {k : ℕ} (hk : 2 ≤ k)
    (f : (∂Δ[k] : SSet.{u}) ⟶ hoPullback a b) :
    ∃ g : Δ[k] ⟶ hoPullback a b, (∂Δ[k]).ι ≫ g = f := by
  have h0 : ∀ s : (Δ[k] : SSet.{u}) _⦋0⦌,
      s ∈ (∂Δ[k] : (Δ[k] : SSet.{u}).Subcomplex).obj (op ⦋0⦌) := fun s =>
    SSet.boundary_obj_eq_univ 0 k (by omega) ▸ Set.mem_univ s
  have h1 : ∀ s : (Δ[k] : SSet.{u}) _⦋1⦌,
      s ∈ (∂Δ[k] : (Δ[k] : SSet.{u}).Subcomplex).obj (op ⦋1⦌) := fun s =>
    SSet.boundary_obj_eq_univ 1 k (by omega) ▸ Set.mem_univ s
  let U := MonoidalClosed.uncurry (f ≫ hoPullback.path a b)
  have hU₀ : ∀ α, elt ((pathSpace.incl _ 0 ≫ U).app (op ⦋1⦌) α) = 1 := by
    rw [show pathSpace.incl _ 0 ≫ U = (f ≫ hoPullback.fst a b) ≫ a by
      rw [← pathSpace.comp_ev, Category.assoc, Category.assoc, hoPullback.condition₀]]
    exact elt_app_of_factors _ _
  have hU₁ : ∀ α, elt ((pathSpace.incl _ 1 ≫ U).app (op ⦋1⦌) α) = 1 := by
    rw [show pathSpace.incl _ 1 ≫ U = (f ≫ hoPullback.snd a b) ≫ b by
      rw [← pathSpace.comp_ev, Category.assoc, Category.assoc, hoPullback.condition₁]]
    exact elt_app_of_factors _ _
  let v : Fin (k + 1) → (∂Δ[k] : SSet.{u}) _⦋0⦌ := fun i =>
    ⟨SSet.stdSimplex.obj₀Equiv.symm i, h0 _⟩
  have hv : ∀ x, pathElt U x = pathElt U (v 0) := by
    rintro ⟨x, hx⟩
    obtain ⟨i, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective x
    let e : (∂Δ[k] : SSet.{u}) _⦋1⦌ :=
      ⟨SSet.stdSimplex.edge k 0 i (Fin.zero_le i), h1 _⟩
    refine Eq.trans ?_ ((pathElt_eq_of_incl hU₀ hU₁ e).symm.trans ?_) <;>
      refine congrArg (pathElt U) (Subtype.ext ?_) <;>
      ext t <;> fin_cases t <;> rfl
  let γ : (Δ[1] : SSet.{u}) ⟶ nerve (SingleObj G) := SSet.yonedaEquiv.symm
    (ComposableArrows.mk₁ (X₀ := SingleObj.star G) (X₁ := SingleObj.star G) (pathElt U (v 0)))
  let c : (Δ[0] : SSet.{u}) ⟶ hoPullback a b :=
    hoPullback.mk (𝟙 _) (𝟙 _) (pathSpace.ofHom γ) (hom_point_ext _ _) (hom_point_ext _ _)
  refine ⟨SSet.stdSimplex.isTerminalObj₀.from _ ≫ c,
    hoPullback.hom_ext (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
      (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_⟩
  apply MonoidalClosed.uncurry_injective
  rw [Category.assoc, Category.assoc, hoPullback.mk_path, ← Category.assoc,
    MonoidalClosed.uncurry_natural_left, pathSpace.ofHom, MonoidalClosed.uncurry_curry,
    whiskerLeft_fst_assoc]
  refine hom_ext fun α => ?_
  obtain ⟨e, α⟩ := α
  change elt (γ.app _ e) = elt (U.app _ (e, α))
  rcases interval_edge_cases e with ⟨i, rfl⟩ | rfl
  · have hl : elt (γ.app _ ((SSet.const (SSet.stdSimplex.obj₀Equiv.symm i) :
        (Δ[1] : SSet.{u}) ⟶ Δ[1]).app _ intervalEdge)) = 1 := by
      have e₂ : SSet.const (SSet.stdSimplex.obj₀Equiv.symm i) ≫ γ =
          SSet.stdSimplex.isTerminalObj₀.from Δ[1] ≫ intervalVertex i ≫ γ := by
        rw [← Category.assoc, SSet.comp_const]
      exact (congrArg (fun t => elt (t.app (op ⦋1⦌) intervalEdge)) e₂).trans
        (elt_app_of_factors _ _ _)
    refine hl.trans (Eq.symm ?_)
    fin_cases i
    · exact hU₀ α
    · exact hU₁ α
  · rw [elt_app_intervalEdge hU₁, hv]
    exact (congrArg elt (Equiv.apply_symm_apply SSet.yonedaEquiv _)).trans (elt_mk₁ _)

end GroupNerve

end HigherCat
