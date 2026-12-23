import Canon.Lemmas.InfinityCat.JoinFamiliesModulesMembers

/-!
# The fold of a pair of modules in a join-semilattice

For a partial order with finite joins an object over `⟨2⟩` and an algebra has edges over the
active map to every module above both of its members, and the one to their join is coCartesian.

## Main results

* `InfinityCat.ModFam.foldEdge`, `InfinityCat.ModFam.isCoCartesianEdge_foldEdge`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open ChainFactorization.JoinFam

namespace InfinityCat

namespace ModFam

variable {L : Type u} [SemilatticeSup L] [OrderBot L]
  {A : (operadAlgebras (𝟙 NFin.{u}) (JoinFam.proj L) : SSet.{u}) _⦋0⦌}
  (X : (fibre (commutativeModulesOver.proj (JoinFam.proj L) A) (NFin.pt 2) : SSet.{u}) _⦋0⦌)
  (y : L) (h₀ : objectValue X 0 ≤ y) (h₁ : objectValue X 1 ≤ y)

include h₀ in
/-- An element above both members is above the element of the algebra. -/
theorem algebraValue_le_of_objectValue_le :
    algebraValue A ≤ y :=
  (le_objectValue X 0).trans h₀

/-- The morphism of pairs that sends both members of an object to an element above them. -/
noncomputable def foldPairHom :
    pairVertex X.1.1 ⟶
      ⟨algebraValue A, ⟨1, fun _ => y⟩, fun _ => algebraValue_le_of_objectValue_le X y h₀⟩ :=
  ⟨⟨fun _ => some (0 : Fin 1), fun a _ _ => by
      have e : memOr (pairVertex X.1.1).fam ⊥ a = (pairVertex X.1.1).fam.mem a := dif_pos a.2
      have ha : (a : ℕ) < 2 := lt_of_lt_of_eq a.2 (card_pairVertex X)
      rcases (by omega : (a : ℕ) = 0 ∨ (a : ℕ) = 1) with hz | hz
      · exact le_of_eq_of_le
          (e.symm.trans (congrArg (memOr (pairVertex X.1.1).fam ⊥) hz)) h₀
      · exact le_of_eq_of_le
          (e.symm.trans (congrArg (memOr (pairVertex X.1.1).fam ⊥) hz)) h₁⟩,
    (base_pairVertex_over X.1).le⟩

/-- The morphism to an element above both members lies over the fold of two points. -/
theorem index_foldPairHom :
    ComposableArrows.mk₁ ((index L).map (foldPairHom X y h₀ h₁)) = (NFin.fold.{u} 2).edge := by
  have h : (index L).obj (pairVertex X.1.1) = FinPtd.of 2 :=
    congrArg ULift.up (card_pairVertex X)
  refine ((mk₁_eq_mk₁_iff _ _).2 ⟨h, rfl, ?_⟩).trans rfl
  have gen : ∀ (n : ℕ) (e : FinPtd.of.{u} n = FinPtd.of 2),
      (fun _ : Fin n => some (0 : Fin 1)) =
        (eqToHom e ≫ (show FinPtd.of.{u} 2 ⟶ FinPtd.of 1 from fun _ => some (0 : Fin 1)) :
          FinPtd.of n ⟶ FinPtd.of 1) := by
    intro n e
    obtain rfl : n = 2 := congrArg ULift.down e
    simp only [eqToHom_refl, Category.id_comp]
  exact (gen _ h).trans (congrArg (eqToHom h ≫ ·) (Category.comp_id _).symm)

/-- The edge from an object over `⟨2⟩` to a module above both of its members. -/
noncomputable def foldEdge :
    Edge X.1 (moduleAt A y (algebraValue_le_of_objectValue_le X y h₀)).1 :=
  Edge.mk ⟨(toModules L).app (op ⦋1⦌) (ComposableArrows.mk₁ (foldPairHom X y h₀ h₁)), by
      let e : (nerve (ModFam L)) _⦋1⦌ := ComposableArrows.mk₁ (foldPairHom X y h₀ h₁)
      have h : SSet.yonedaEquiv.symm e ≫ toAlgebras L = SSet.const A := hom_ext_algebras fun t => by
        obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
        rw [const_app_vertex]
        refine (algebraValue_toAlgebras _).trans ?_
        fin_cases j
        · exact (congrArg vertexBase (yonedaEquiv_symm_app_zero e)).trans
            (base_pairVertex_over X.1)
        · exact congrArg vertexBase (yonedaEquiv_symm_app_one e)
      change (commutativeModules.toAlgebras (JoinFam.proj L)).app (op ⦋1⦌)
        ((toModules L).app (op ⦋1⦌) e) ∈ (Subcomplex.ofSimplex A).obj _
      refine Set.mem_of_eq_of_mem
        (congrArg (fun φ => φ.app (op ⦋1⦌) e) (toModules_toAlgebras (L := L))) ?_
      have h'' : (toAlgebras L).app (op ⦋1⦌) e = SSet.yonedaEquiv (SSet.const A) := by
        rw [← h, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      rw [h'']
      exact (Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨_, rfl⟩⟩
    (Subtype.ext ((δ_naturality_apply (toModules L) 1 _).symm.trans
      ((congrArg ((toModules L).app _) (ComposableArrows.ext₀ rfl :
        (nerve (ModFam L)).δ 1 (ComposableArrows.mk₁ (foldPairHom X y h₀ h₁)) =
          nerveEquiv.symm (pairVertex X.1.1))).trans (toModules_pairVertex X.1.1))))
    (Subtype.ext ((δ_naturality_apply (toModules L) 0 _).symm.trans
      (congrArg ((toModules L).app _) (ComposableArrows.ext₀ rfl :
        (nerve (ModFam L)).δ 0 (ComposableArrows.mk₁ (foldPairHom X y h₀ h₁)) =
          pairAt A y (algebraValue_le_of_objectValue_le X y h₀)))))

/-- The edge lies over the fold of two points. -/
theorem proj_foldEdge :
    (commutativeModulesOver.proj (JoinFam.proj L) A).app _ (foldEdge X y h₀ h₁).edge =
      (NFin.fold 2).edge := by
  have h := congrArg (fun φ => φ.app (op ⦋1⦌) (ComposableArrows.mk₁ (foldPairHom X y h₀ h₁)))
    (toModules_toFinPointed (L := L))
  exact h.trans ((nerveMap_app_mk₁ _ _).trans (index_foldPairHom X y h₀ h₁))

/-- The edge to the join of the two members is coCartesian. -/
theorem isCoCartesianEdge_foldEdge :
    IsCoCartesianEdge (commutativeModulesOver.proj (JoinFam.proj L) A)
      (foldEdge X (objectValue X 0 ⊔ objectValue X 1) le_sup_left le_sup_right).edge :=
  isCoCartesianEdge_commutativeModulesOver (isCoCartesianEdge_proj _ fun b => by
    refine le_sup_of_le_right (sup_le ?_ ?_)
    all_goals
      obtain rfl : b = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    · have h : 0 < (pairVertex X.1.1).fam.card :=
        lt_of_lt_of_eq Nat.two_pos (card_pairVertex X).symm
      have e : objectValue X 0 = (pairVertex X.1.1).fam.mem ⟨0, h⟩ := dif_pos h
      exact le_of_eq_of_le e (JoinFam.le_push _ _ rfl)
    · have h : 1 < (pairVertex X.1.1).fam.card :=
        lt_of_lt_of_eq Nat.one_lt_two (card_pairVertex X).symm
      have e : objectValue X 1 = (pairVertex X.1.1).fam.mem ⟨1, h⟩ := dif_pos h
      exact le_of_eq_of_le e (JoinFam.le_push _ _ rfl))

end ModFam

end InfinityCat
