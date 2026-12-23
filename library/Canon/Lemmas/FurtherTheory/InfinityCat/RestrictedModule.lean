import Canon.Lemmas.FurtherTheory.InfinityCat.ScalarRestriction

/-!
# Recognising a restricted module

For a symmetric monoidal `q` and an edge `f : A ⟶ B` of algebras, a module over `A` is the
restriction of a module over `B` as soon as some edge over `f` between them is invertible on
underlying objects.

## Main results

* `InfinityCat.FurtherTheory.exists_invertible_restriction`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat.FurtherTheory

variable {C : SSet.{u}} {q : C ⟶ NFin.{u}}
  {A B : (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) _⦋0⦌}

/-- A module over `A` with an edge over `f` to a module `M` over `B` that is invertible in `C` is
equivalent to the restriction of `M`. -/
theorem exists_invertible_restriction [IsSymmetricMonoidal q] {f : Edge A B}
    {R : (underlying (commutativeModulesOver.proj q B) : SSet.{u}) ⟶
      underlying (commutativeModulesOver.proj q A)} (hR : IsModuleRestriction q f R)
    {N : (underlying (commutativeModulesOver.proj q A) : SSet.{u}) _⦋0⦌}
    {M : (underlying (commutativeModulesOver.proj q B) : SSet.{u}) _⦋0⦌}
    (y : Edge (X := commutativeModules q) N.1.1 M.1.1)
    (hf : (commutativeModules.toAlgebras q).app _ y.edge = f.edge)
    (hp : (commutativeModules.toFinPointed q).app _ y.edge = NFin.{u}.σ 0 (NFin.pt 1))
    (hi : IsInvertibleEdge (y.map (commutativeModules.forget q))) :
    ∃ e : Edge (R.app _ M) N, IsInvertibleEdge e := by
  have : InnerFibration q := IsSymmetricMonoidal.isCoCartesianFibration.1
  have := _root_.FurtherTheory.innerFibration_fibre_toAlgebras (q := q)
  have : Quasicategory (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) :=
    quasicategory_inf_fullSubcomplex _ _
  let S : SSet.{u} := (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u})
  let E : SSet.{u} := (fibre (commutativeModules.toFinPointed q) (NFin.pt 1) : SSet.{u})
  let p : E ⟶ S := commutativeModules.pointToAlgebras q
  obtain ⟨ν, hνf, hνp, hνi⟩ := IsModuleRestriction.exists_edge hR M
  let y' : E _⦋1⦌ := ⟨y.edge, mem_fibre_of_app_eq (SimplexCategory.σ 0) hp⟩
  let ν' : E _⦋1⦌ := ⟨ν.edge, mem_fibre_of_app_eq (SimplexCategory.σ 0) hνp⟩
  have hy : SSet.IsCartesianEdge p y' :=
    commutativeModules.isCartesianEdge_of_isInvertibleEdge_forget q y'
      (isInvertibleEdge_of_edge_eq (f := y.map (commutativeModules.forget q)) rfl hi)
  have hν : SSet.IsCartesianEdge p ν' :=
    commutativeModules.isCartesianEdge_of_isInvertibleEdge_forget q ν'
      (isInvertibleEdge_of_edge_eq (f := ν.map (commutativeModules.forget q)) rfl hνi)
  have hbase : p.app _ y' = p.app _ ν' := hf.trans hνf.symm
  obtain ⟨σ, hσ₀, hσ₁, hσp⟩ := IsCartesianEdge.exists_two_simplex hy ν'
    (Subtype.ext (ν.tgt_eq.trans y.tgt_eq.symm)) (S.σ 0 (p.app _ y'))
    (δ_comp_σ_self_apply 0 _) ((δ_comp_σ_succ_apply 0 _).trans hbase)
  have hσA : p.app _ (E.δ 2 σ) = S.σ 0 A := by
    rw [δ_naturality_apply, hσp]
    refine (δ_comp_σ_of_gt_apply (n := 0) (i := 1) (j := 0) (by decide) _).trans
      (congrArg (S.σ 0) ((congrArg (S.δ 1) hf).trans f.src_eq))
  let a : Edge (X := E) (E.δ 1 (E.δ 2 σ)) (E.δ 0 (E.δ 2 σ)) := Edge.mk' (E.δ 2 σ)
  have ha : IsInvertibleEdge a := IsCartesianEdge.isInvertibleEdge_of_degenerate inferInstance a
    (IsCartesianEdge.first_of_triangle inferInstance σ (hσ₀.symm ▸ hy) (hσ₁.symm ▸ hν)) hσA
  obtain ⟨b, hb, hbi⟩ := exists_invertible_fibre_edge ha hσA
  obtain ⟨i, hi₁, hiA, hi'⟩ := exists_inclusion_modulesOver q A
  obtain ⟨j, hj⟩ := hi' (fibre p A).ι (fibre_ι_comp p A)
  have key : ∀ {x : (fibre p A : SSet.{u}) _⦋0⦌}
      {N : (underlying (commutativeModulesOver.proj q A) : SSet.{u}) _⦋0⦌},
      x.1.1 = N.1.1 → j.app _ x = N := fun {x} {N} h => Subtype.ext (Subtype.ext
    (((congrArg (fun g => g.app _ (j.app _ x)) hi₁).symm.trans
      (congrArg (fun g : (fibre p A : SSet.{u}) ⟶ E => (g.app _ x).1) hj)).trans h))
  refine ⟨((Edge.mk' b).map j).ofEq (key ?_) (key ?_),
    isInvertibleEdge_of_edge_eq (f := (Edge.mk' b).map j) rfl (hbi.map j)⟩
  · have h : E.δ 1 b.1 = E.δ 1 ν' := (congrArg (E.δ 1) hb).trans
      ((δ_comp_δ_apply (S := E) (i := (1 : Fin 2)) (j := 1) le_rfl σ).trans
        (congrArg (E.δ 1) hσ₁))
    exact (congrArg Subtype.val h).trans ν.src_eq
  · have h : E.δ 0 b.1 = E.δ 1 y' := (congrArg (E.δ 0) hb).trans
      ((δ_comp_δ_apply (S := E) (i := (0 : Fin 2)) (j := 1) (Fin.zero_le _) σ).trans
        (congrArg (E.δ 1) hσ₀))
    exact (congrArg Subtype.val h).trans y.src_eq

end InfinityCat.FurtherTheory
