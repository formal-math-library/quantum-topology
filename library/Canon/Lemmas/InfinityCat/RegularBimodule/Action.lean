import Canon.Lemmas.ComplementaryLemmas.UnitObject.CoCartesian
import Canon.Lemmas.FoundationalLemmas.RegularBimodule.Invariance

/-!
# The action on an algebra as a bimodule over itself

The algebra `A` is a left module over `A ⊗ A^op` by left and right multiplication: the first factor
multiplies from the left and the second one from the right.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {V : SSet.{u}} {q : V ⟶ NFin.{u}} [hq : IsSymmetricMonoidal q]
  {A : {A : NDelta.{u} 1 ⟶ pullback q (NDelta.cut.{u} 1) //
    IsDeltaAlg (𝟙 _) (pullback.snd q (NDelta.cut.{u} 1)) A}} {M}

/-- **Left and right multiplication.** Let `M` be the algebra `A` as a bimodule over itself, let `a`
be the inclusion of `[0]` at the first vertex of `[1]`, whose value is the action of `A ⊗ A^op`, and
`m` the map from `[1]` onto the end points of `[3]`, whose value is the product `x y z` of three
elements of `A`. The coCartesian edge `(x, y, z) ↦ (x ⊗ z, y)`, followed by the action of `M`, is
the product `x y z`, followed by an equivalence of `A` with the underlying object of `M`. -/
theorem IsRegularBimodule.exists_action_eq_mul (h : IsRegularBimodule q A M)
    (a : DeltaN.of.{u} (fun _ : Fin 1 => ⦋0⦌) ⟶ DeltaN.of fun _ => ⦋1⦌)
    (m : DeltaN.of.{u} (fun _ : Fin 1 => ⦋1⦌) ⟶ DeltaN.of fun _ => ⦋3⦌)
    (ha : (a 0).toOrderHom 0 = 0) (hm₀ : (m 0).toOrderHom 0 = 0) (hm₁ : (m 0).toOrderHom 1 = 3) :
    ∃ σ τ : V _⦋2⦌, V.δ 1 σ = V.δ 1 τ ∧ IsCoCartesianEdge q (V.δ 2 σ) ∧
      q.app _ (V.δ 2 σ) =
        ComposableArrows.mk₁ (DeltaN.pairing.{u}.app (op (DeltaN.of fun _ => ⦋1⦌))) ∧
      V.δ 0 σ = (M.1 ≫ selfTensored.source _ ≫ pullback.fst q (NDelta.cut.{u} 1)).app (op ⦋1⦌)
        (ComposableArrows.mk₁ a.op) ∧
      V.δ 2 τ = (A.1 ≫ pullback.fst q (NDelta.cut.{u} 1)).app (op ⦋1⦌)
        (ComposableArrows.mk₁ m.op) ∧
      V.IsInvertibleEdge (V.δ 0 τ) := by
  obtain ⟨k, hkq, h₀, h₁, hk⟩ := h
  let q' : V ⟶ nerve FinPtd.{u} := q
  have hm : m = DeltaN.double.map a := by
    funext k
    obtain rfl : k = 0 := Subsingleton.elim _ _
    ext i : 3
    fin_cases i
    · have h := DeltaN.doubleMap_val_of_le (a 0) (i := (0 : Fin 2)) (Nat.zero_le _)
      exact hm₀.trans (Fin.ext (h.trans (congrArg Fin.val ha)).symm)
    · refine hm₁.trans (Fin.ext (Eq.symm ((DeltaN.doubleMap_val_of_lt (a 0) Nat.one_pos).trans ?_)))
      exact congrArg (fun j : Fin 2 => 3 - (j : ℕ)) ha
  have hbase : ∀ z : (DeltaN.{u} 1)ᵒᵖ, q.app _ (natTransComponent k (ComposableArrows.mk₀ z)) =
      ComposableArrows.mk₁ (DeltaN.pairing.{u}.app z) := fun z =>
    (SSet.yonedaEquiv_comp _ _).symm.trans ((congrArg SSet.yonedaEquiv ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) hkq))).trans (component_nerveHomotopy _ z))
  obtain ⟨τ, σ, hτ₂, hτ₀, hσ₂, hσ₀, hστ⟩ :=
    ComplementaryLemmas.UnitObject.exists_square k (ComposableArrows.mk₁ a.op : (NDelta.{u} 1) _⦋1⦌)
  refine ⟨σ, τ, hστ.symm, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hσ₂]
    exact hk _
  · rw [hσ₂]
    exact hbase _
  · rw [hσ₀, h₁]
    rfl
  · rw [hτ₂, h₀, hm]
    exact congrArg ((A.1 ≫ pullback.fst q (NDelta.cut.{u} 1)).app (op ⦋1⦌))
      (nerveMap_app_mk₁ DeltaN.double.{u}.op a.op)
  · have : IsIso (DeltaN.pairing.{u}.app (op (DeltaN.of fun _ => ⦋0⦌))) :=
      ⟨fun _ => some (0 : Fin 1),
        funext fun (i : Fin 1) => congrArg some (Subsingleton.elim (α := Fin 1) _ i),
        funext fun (i : Fin 1) => congrArg some (Subsingleton.elim (α := Fin 1) _ i)⟩
    rw [hτ₀]
    refine IsCoCartesianEdge.isInvertibleEdge_of_base (p := q') hq.isCoCartesianFibration.1
      (Edge.mk' _) (hk _) ?_
    exact (hbase _).symm ▸ isInvertibleEdge_nerve_mk₁ (DeltaN.pairing.{u}.app _)

end InfinityCat
