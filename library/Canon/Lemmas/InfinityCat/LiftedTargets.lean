import Canon.Lemmas.InfinityCat.CoCartesianCancel
import Canon.Lemmas.InfinityCat.CoCartesianInvertibleBase
import Canon.Lemmas.InfinityCat.ElementsSymmetry

/-!
# Edges with lifts to every lift of their target

An edge of the base of a coCartesian fibration may have a lift with each prescribed target.  Such
edges are closed under composition, and the second of two edges is one if the composite is.  For the
forgetful functor of pointed spaces they are the maps of spaces that are onto on components.

## Main results

* `InfinityCat.LiftsToTarget.comp`, `InfinityCat.LiftsToTarget.of_comp`
* `InfinityCat.LiftsToTarget.of_isCoCartesianEdge`
-/

universe u

open CategoryTheory SSet Simplicial Opposite

namespace InfinityCat

variable {X S : SSet.{u}}

/-- Every vertex over the target of the edge `f` is the target of an edge over `f`. -/
def LiftsToTarget (p : X ⟶ S) (f : S _⦋1⦌) : Prop :=
  ∀ o : X _⦋0⦌, p.app _ o = S.δ 0 f → ∃ e : X _⦋1⦌, p.app _ e = f ∧ X.δ 0 e = o

variable {p : X ⟶ S}

/-- Degenerate edges lift to every lift of their target. -/
theorem liftsToTarget_σ (x : S _⦋0⦌) : LiftsToTarget p (S.σ 0 x) := fun o ho =>
  ⟨X.σ 0 o, (σ_naturality_apply p 0 o).trans
    (congrArg (S.σ 0) (ho.trans (δ_comp_σ_self_apply (i := (0 : Fin 1)) x))),
      δ_comp_σ_self_apply (i := (0 : Fin 1)) o⟩

/-- An edge over the second of two edges gives one with the same target over their composite, if the
first edge lifts to every lift of its target. -/
theorem LiftsToTarget.exists_lift_comp (hp : InnerFibration p) {τ : S _⦋2⦌}
    (h₂ : LiftsToTarget p (S.δ 2 τ)) {e' : X _⦋1⦌} (he' : p.app _ e' = S.δ 0 τ) :
    ∃ e : X _⦋1⦌, p.app _ e = S.δ 1 τ ∧ X.δ 0 e = X.δ 0 e' := by
  obtain ⟨e, he, hs⟩ := h₂ (X.δ 1 e') ((δ_naturality_apply p 1 e').trans
    ((congrArg (S.δ 1) he').trans (δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (by decide) τ).symm))
  obtain ⟨σ, -, hσ₀, hσ⟩ := exists_two_simplex_of_innerFibration hp e e' hs τ he.symm he'.symm
  exact ⟨X.δ 1 σ, (δ_naturality_apply p 1 σ).trans (congrArg (S.δ 1) hσ),
    (δ_comp_δ_apply (i := (0 : Fin 2)) (j := 0) le_rfl σ).trans (congrArg (X.δ 0) hσ₀)⟩

/-- A composite of edges that lift to every lift of their target does so. -/
theorem LiftsToTarget.comp (hp : InnerFibration p) {τ : S _⦋2⦌} (h₂ : LiftsToTarget p (S.δ 2 τ))
    (h₀ : LiftsToTarget p (S.δ 0 τ)) : LiftsToTarget p (S.δ 1 τ) := by
  intro o ho
  obtain ⟨e', he', rfl⟩ := h₀ o (ho.trans (δ_comp_δ_apply (i := (0 : Fin 2)) (j := 0) le_rfl τ))
  exact h₂.exists_lift_comp hp he'

/-- An edge over a composite of two edges gives one with the same target over the second. -/
theorem IsCoCartesianFibration.exists_lift_of_comp (hp : IsCoCartesianFibration p) {τ : S _⦋2⦌}
    {e' : X _⦋1⦌} (he' : p.app _ e' = S.δ 1 τ) :
    ∃ e : X _⦋1⦌, p.app _ e = S.δ 0 τ ∧ X.δ 0 e = X.δ 0 e' := by
  obtain ⟨e, hs, he, hec⟩ := hp.2 (X.δ 1 e') (S.δ 2 τ)
    ((δ_comp_δ_apply (i := (1 : Fin 2)) (j := 1) le_rfl τ).trans
      ((congrArg (S.δ 1) he'.symm).trans (δ_naturality_apply p 1 e').symm))
  obtain ⟨σ, -, hσ₁, hσ⟩ := hec.exists_two_simplex e' hs.symm τ he.symm he'.symm
  exact ⟨X.δ 0 σ, (δ_naturality_apply p 0 σ).trans (congrArg (S.δ 0) hσ),
    (δ_comp_δ_apply (i := (0 : Fin 2)) (j := 0) le_rfl σ).symm.trans (congrArg (X.δ 0) hσ₁)⟩

/-- The second of two edges lifts to every lift of its target if their composite does. -/
theorem LiftsToTarget.of_comp (hp : IsCoCartesianFibration p) {τ : S _⦋2⦌}
    (h₁ : LiftsToTarget p (S.δ 1 τ)) : LiftsToTarget p (S.δ 0 τ) := by
  intro o ho
  obtain ⟨e', he', rfl⟩ := h₁ o
    (ho.trans (δ_comp_δ_apply (i := (0 : Fin 2)) (j := 0) le_rfl τ).symm)
  exact hp.exists_lift_of_comp he'

/-- An edge with a right inverse up to homotopy lifts to every lift of its target. -/
theorem liftsToTarget_of_compStruct (hp : IsCoCartesianFibration p) {x y : S _⦋0⦌} {f : Edge x y}
    {l : Edge y x} (c : Edge.CompStruct l f (Edge.id y)) : LiftsToTarget p f.edge := by
  rw [← c.d₀]
  refine .of_comp hp (τ := c.simplex) ?_
  rw [c.d₁]
  exact liftsToTarget_σ y

/-- Of two coCartesian edges with one source over one arrow, if the first lifts to every lift of its
target, so does the second. -/
theorem LiftsToTarget.of_isCoCartesianEdge (hp : IsCoCartesianFibration p) {D : Type u}
    [Category.{0} D] {q : S ⟶ nerve D} (hq : InnerFibration q) {f g : S _⦋1⦌}
    (hf : IsCoCartesianEdge q f) (hg : IsCoCartesianEdge q g) (hs : S.δ 1 g = S.δ 1 f)
    (hfg : q.app _ g = q.app _ f) (h : LiftsToTarget p f) : LiftsToTarget p g := by
  obtain ⟨t, ht₂, ht₁, ht⟩ := hf.exists_two_simplex g hs ((nerve D).σ 1 (q.app _ f))
    (δ_comp_σ_succ_apply (i := (1 : Fin 2)) _)
    ((δ_comp_σ_self_apply (i := (1 : Fin 2)) _).trans hfg.symm)
  have hw : IsCoCartesianEdge q (S.δ 0 t) := .of_triangle hq t (ht₂ ▸ hf) (ht₁ ▸ hg)
  have hwq : q.app _ (S.δ 0 t) = (Edge.id ((nerve D).δ 0 (q.app _ f))).edge := by
    rw [δ_naturality_apply, ht]
    exact δ_comp_σ_of_le_apply (i := (0 : Fin 2)) (j := (0 : Fin 1)) le_rfl _
  obtain ⟨I⟩ := hw.isInvertibleEdge_of_base hq (Edge.mk' (S.δ 0 t))
    (hwq ▸ ⟨(Edge.InvStruct.invStructId _).ofEq rfl⟩)
  rw [← ht₁]
  exact .comp hp.1 (ht₂.symm ▸ h) (liftsToTarget_of_compStruct hp I.invHomId)

end InfinityCat
