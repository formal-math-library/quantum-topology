import Canon.Lemmas.InfinityCat.BaseChange
import Canon.Lemmas.InfinityCat.CodiscreteNerveProduct
import Canon.Lemmas.InfinityCat.PrLDuality.InvertibleExtension

/-!
# Edges of the product of the nerve of a preorder with a base

For a preorder `P` and a simplicial set `B`, an edge of `nerve P ⊗ B` is coCartesian for the
projection to `B` exactly when its component in `P` goes back.

## Main results

* `InfinityCat.ProductWithOrder.isCoCartesianEdge_snd_of_le` and
  `InfinityCat.ProductWithOrder.le_of_isCoCartesianEdge`: the coCartesian edges.
* `InfinityCat.ProductWithOrder.isCoCartesianEdge_whiskerRight`: maps of nerves preserve them.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat.ProductWithOrder

variable {P : Type u} [Preorder P] {B : SSet.{u}}

/-- The values of an edge of the nerve of a preorder are in order. -/
theorem le_of_edge (s : (nerve P) _⦋1⦌) :
    nerveEquiv ((nerve P).δ 1 s) ≤ nerveEquiv ((nerve P).δ 0 s) :=
  leOfHom (nerve.homEquiv (Edge.mk' s))

/-- An edge of the nerve of a preorder that goes back is invertible. -/
theorem isInvertibleEdge_of_le (s : (nerve P) _⦋1⦌)
    (h : nerveEquiv ((nerve P).δ 0 s) ≤ nerveEquiv ((nerve P).δ 1 s)) :
    (nerve P).IsInvertibleEdge s := by
  obtain ⟨x, y, f, rfl⟩ := ComposableArrows.mk₁_surjective s
  have : IsIso f :=
    ⟨⟨homOfLE (show y ≤ x from h), Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩
  exact isInvertibleEdge_nerve_mk₁ f

/-- A product is the fibre product over the point. -/
theorem isPullback_fst_snd (X B : SSet.{u}) :
    IsPullback (fst X B) (snd X B) (stdSimplex.isTerminalObj₀.from X)
      (stdSimplex.isTerminalObj₀.from B) :=
  IsPullback.of_isLimit (PullbackCone.IsLimit.mk
    (show fst X B ≫ stdSimplex.isTerminalObj₀.from X = snd X B ≫ stdSimplex.isTerminalObj₀.from B
      from stdSimplex.isTerminalObj₀.hom_ext _ _)
    (fun s => lift s.fst s.snd) (fun s => lift_fst _ _) (fun s => lift_snd _ _)
    fun s m h₁ h₂ => CartesianMonoidalCategory.hom_ext _ _ (by rw [h₁, lift_fst])
      (by rw [h₂, lift_snd]))

/-- An edge whose component in the preorder goes back is coCartesian for the projection. -/
theorem isCoCartesianEdge_snd_of_le (e : (nerve P ⊗ B : SSet.{u}) _⦋1⦌)
    (h : nerveEquiv ((nerve P).δ 0 e.1) ≤ nerveEquiv ((nerve P).δ 1 e.1)) :
    IsCoCartesianEdge (snd (nerve P) B) e :=
  IsCoCartesianEdge.of_isPullback (isPullback_fst_snd _ B)
    (isCoCartesianEdge_of_invertible (isInvertibleEdge_of_le e.1 h))

/-- Along a coCartesian edge a map to the nerve of a preorder goes back, as soon as an edge with
the same source and the same image in the base has a degenerate value. -/
theorem le_of_isCoCartesianEdge {X : SSet.{u}} {π : X ⟶ B} (F : X ⟶ nerve P) {e h : X _⦋1⦌}
    (he : IsCoCartesianEdge π e) (hs : X.δ 1 h = X.δ 1 e) (hπ : π.app _ h = π.app _ e)
    (hF : F.app _ h = (nerve P).σ 0 ((nerve P).δ 1 (F.app _ e))) :
    nerveEquiv ((nerve P).δ 0 (F.app _ e)) ≤ nerveEquiv ((nerve P).δ 1 (F.app _ e)) := by
  obtain ⟨σ, hσ₂, hσ₁, -⟩ := he.exists_two_simplex h hs (B.σ 1 (π.app _ e))
    (δ_comp_σ_succ_apply 1 _) ((δ_comp_σ_self_apply 1 _).trans hπ.symm)
  have h0 := le_of_edge ((nerve P).δ 0 (F.app _ σ))
  have h1 : (nerve P).δ 1 ((nerve P).δ 0 (F.app _ σ)) = (nerve P).δ 0 (F.app _ e) := by
    refine (δ_comp_δ_apply (S := nerve P) (i := (0 : Fin 2)) (j := (1 : Fin 2))
      (Fin.zero_le _) (F.app _ σ)).symm.trans ?_
    exact congrArg ((nerve P).δ 0)
      ((δ_naturality_apply F 2 σ).symm.trans (congrArg (F.app _) hσ₂))
  have h2 : (nerve P).δ 0 ((nerve P).δ 0 (F.app _ σ)) = (nerve P).δ 1 (F.app _ e) := by
    refine (δ_comp_δ_apply (S := nerve P) (i := (0 : Fin 2)) (j := (0 : Fin 2)) le_rfl
      (F.app _ σ)).symm.trans ?_
    refine (congrArg ((nerve P).δ 0) ((δ_naturality_apply F 1 σ).symm.trans
      ((congrArg (F.app _) hσ₁).trans hF))).trans ?_
    exact δ_comp_σ_self_apply 0 _
  rwa [h1, h2] at h0

/-- A map between nerves of preorders carries the coCartesian edges of the products with a base to
such edges. -/
theorem isCoCartesianEdge_whiskerRight {Q : Type u} [Preorder Q] (g : nerve P ⟶ nerve Q)
    {e : (nerve P ⊗ B : SSet.{u}) _⦋1⦌} (he : IsCoCartesianEdge (snd (nerve P) B) e) :
    IsCoCartesianEdge (snd (nerve Q) B) ((g ▷ B).app _ e) := by
  have h := le_of_isCoCartesianEdge (fst (nerve P) B) he
    (h := ((nerve P).σ 0 ((nerve P).δ 1 e.1), e.2))
    (Prod.ext (by exact δ_comp_σ_succ_apply 0 ((nerve P).δ 1 e.1)) rfl) rfl rfl
  obtain ⟨J⟩ := isInvertibleEdge_of_le e.1 h
  exact IsCoCartesianEdge.of_isPullback (isPullback_fst_snd _ _)
    (isCoCartesianEdge_of_invertible ⟨(J.map g).ofEq rfl⟩)

end InfinityCat.ProductWithOrder
