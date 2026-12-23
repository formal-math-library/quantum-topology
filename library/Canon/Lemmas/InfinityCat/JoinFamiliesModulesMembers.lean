import Canon.Lemmas.InfinityCat.JoinFamiliesModulesFibre

/-!
# The members of a pair of modules in a join-semilattice

For a partial order with finite joins an object over `⟨2⟩` and an algebra is a pair of elements
above the element of the algebra, and its coCartesian edges over `ρ^1` and `ρ^2` end at them.

## Main results

* `InfinityCat.ModFam.memberEdge`, `InfinityCat.ModFam.moduleValue_eq_objectValue`.
* `InfinityCat.ModFam.exists_objectValue_eq`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open ChainFactorization.JoinFam

namespace InfinityCat

namespace ModFam

variable {L : Type u} [SemilatticeSup L] [OrderBot L]
  {A : (operadAlgebras (𝟙 NFin.{u}) (JoinFam.proj L) : SSet.{u}) _⦋0⦌}
  (X : (fibre (commutativeModulesOver.proj (JoinFam.proj L) A) (NFin.pt 2) : SSet.{u}) _⦋0⦌)

/-- The member at `i` of an object is above the element of the algebra. -/
theorem le_objectValue (i : Fin 2) : algebraValue A ≤ objectValue X i := by
  have h : (i : ℕ) < (pairVertex X.1.1).fam.card := lt_of_lt_of_eq i.2 (card_pairVertex X).symm
  have e : objectValue X i = (pairVertex X.1.1).fam.mem ⟨i, h⟩ := dif_pos h
  exact le_of_eq_of_le (base_pairVertex_over X.1).symm
    (le_of_le_of_eq ((pairVertex X.1.1).base_le ⟨i, h⟩) e.symm)

/-- The morphism of pairs from an object over `⟨2⟩` to its member at `i`. -/
noncomputable def memberHom (i : Fin 2) :
    pairVertex X.1.1 ⟶
      ⟨algebraValue A, ⟨1, fun _ => objectValue X i⟩, fun _ => le_objectValue X i⟩ :=
  ⟨⟨fun a => if (a : ℕ) = i then some (0 : Fin 1) else none, fun a _ h => by
      have e : memOr (pairVertex X.1.1).fam ⊥ a = (pairVertex X.1.1).fam.mem a := dif_pos a.2
      by_cases ha : (a : ℕ) = i
      · exact le_of_eq (e.symm.trans (congrArg (memOr (pairVertex X.1.1).fam ⊥) ha))
      · exact nomatch ((if_neg ha).symm.trans h)⟩,
    (base_pairVertex_over X.1).le⟩

/-- The morphism to a member lies over `ρ^i`. -/
theorem index_memberHom (i : Fin 2) :
    ComposableArrows.mk₁ ((index L).map (memberHom X i)) =
      ComposableArrows.mk₁ (FinPtd.rho.{u} 2 i) := by
  have h : (index L).obj (pairVertex X.1.1) = FinPtd.of 2 :=
    congrArg ULift.up (card_pairVertex X)
  refine (mk₁_eq_mk₁_iff _ _).2 ⟨h, rfl, ?_⟩
  have gen : ∀ (n : ℕ) (e : FinPtd.of.{u} n = FinPtd.of 2),
      (fun a : Fin n => if (a : ℕ) = i then some (0 : Fin 1) else none) =
        (eqToHom e ≫ FinPtd.rho.{u} 2 i : FinPtd.of n ⟶ FinPtd.of 1) := by
    intro n e
    obtain rfl : n = 2 := congrArg ULift.down e
    funext a
    simp only [eqToHom_refl, Category.id_comp, FinPtd.rho]
    by_cases ha : a = i
    · rw [if_pos ha, if_pos (congrArg Fin.val ha)]
    · rw [if_neg ha, if_neg fun h' => ha (Fin.ext h')]
  exact (gen _ h).trans (congrArg (eqToHom h ≫ ·) (Category.comp_id _).symm)

/-- The edge from an object over `⟨2⟩` to its member at `i`. -/
noncomputable def memberEdge (i : Fin 2) :
    Edge X.1 (moduleAt A (objectValue X i) (le_objectValue X i)).1 :=
  Edge.mk ⟨(toModules L).app (op ⦋1⦌) (ComposableArrows.mk₁ (memberHom X i)), by
      let e : (nerve (ModFam L)) _⦋1⦌ := ComposableArrows.mk₁ (memberHom X i)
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
      have h' := congrArg (fun φ => φ.app (op ⦋1⦌) e) (toModules_toAlgebras (L := L))
      refine (Set.mem_of_eq_of_mem h' ?_)
      have h'' : (toAlgebras L).app (op ⦋1⦌) e = SSet.yonedaEquiv (SSet.const A) := by
        rw [← h, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      rw [h'']
      exact (Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨_, rfl⟩⟩
    (Subtype.ext ((δ_naturality_apply (toModules L) 1 _).symm.trans
      ((congrArg ((toModules L).app _) (ComposableArrows.ext₀ rfl :
        (nerve (ModFam L)).δ 1 (ComposableArrows.mk₁ (memberHom X i)) =
          nerveEquiv.symm (pairVertex X.1.1))).trans (toModules_pairVertex X.1.1))))
    (Subtype.ext ((δ_naturality_apply (toModules L) 0 _).symm.trans
      (congrArg ((toModules L).app _) (ComposableArrows.ext₀ rfl :
        (nerve (ModFam L)).δ 0 (ComposableArrows.mk₁ (memberHom X i)) =
          pairAt A (objectValue X i) (le_objectValue X i)))))

/-- The edge to a member lies over `ρ^i`. -/
theorem proj_memberEdge (i : Fin 2) :
    (commutativeModulesOver.proj (JoinFam.proj L) A).app _ (memberEdge X i).edge =
      (NFin.rho 2 i).edge := by
  have h := congrArg (fun φ => φ.app (op ⦋1⦌) (ComposableArrows.mk₁ (memberHom X i)))
    (toModules_toFinPointed (L := L))
  exact h.trans ((nerveMap_app_mk₁ _ _).trans (index_memberHom X i))

/-- The edge to a member is coCartesian. -/
theorem isCoCartesianEdge_memberEdge (i : Fin 2) :
    IsCoCartesianEdge (commutativeModulesOver.proj (JoinFam.proj L) A) (memberEdge X i).edge :=
  isCoCartesianEdge_commutativeModulesOver (isCoCartesianEdge_proj _ fun b => by
    have h : (i : ℕ) < (pairVertex X.1.1).fam.card := lt_of_lt_of_eq i.2 (card_pairVertex X).symm
    have e : objectValue X i = (pairVertex X.1.1).fam.mem ⟨i, h⟩ := dif_pos h
    exact le_sup_of_le_right (le_of_eq_of_le e (JoinFam.le_push _ _
      ((if_pos rfl).trans (congrArg some (Subsingleton.elim (α := Fin 1) _ _))))))

/-- A module at the end of a coCartesian edge over `ρ^i` from an object over `⟨2⟩` is its
member at `i`. -/
theorem moduleValue_eq_objectValue (i : Fin 2)
    {M : (underlying (commutativeModulesOver.proj (JoinFam.proj L) A) : SSet.{u}) _⦋0⦌}
    (e : Edge X.1 M.1)
    (he : (commutativeModulesOver.proj (JoinFam.proj L) A).app _ e.edge = (NFin.rho 2 i).edge)
    (hc : IsCoCartesianEdge (commutativeModulesOver.proj (JoinFam.proj L) A) e.edge) :
    moduleValue M = objectValue X i := by
  let O : SSet.{u} := (commutativeModulesOver (JoinFam.proj L) A : SSet.{u})
  let N := moduleAt A (objectValue X i) (le_objectValue X i)
  let ρe := (NFin.rho.{u} 2 i).edge
  obtain ⟨σ, h₂, h₁, hσ⟩ := hc.exists_two_simplex (memberEdge X i).edge
    ((memberEdge X i).src_eq.trans e.src_eq.symm) (NFin.{u}.σ 1 ρe)
    ((δ_comp_σ_succ_apply (i := 1) _).trans he.symm)
    ((δ_comp_σ_self_apply (i := 1) _).trans (proj_memberEdge X i).symm)
  let t' : (nerve (ModFam L)) _⦋2⦌ := (modulesIso L).inv.app _ σ.1
  let t : ComposableArrows (ModFam L) 2 := t'
  have hv : ∀ (k : Fin 3) (Y : O _⦋0⦌),
      O.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ k).op σ = Y → t.obj k = pairVertex Y.1 := by
    rintro k Y rfl
    exact (congrArg nerveEquiv
      (NatTrans.naturality_apply (modulesIso L).inv (SimplexCategory.const ⦋0⦌ ⦋2⦌ k).op σ.1)).symm
  have hcomp : ∀ (a : Fin 2) (j : Fin 3) (k : Fin 3),
      (SimplexCategory.δ j).toOrderHom a = k →
      O.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ k).op σ =
        O.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ a).op (O.δ j σ) := by
    rintro a j k rfl
    rw [SimplicialObject.δ, ← Functor.map_comp_apply, ← op_comp]
    rfl
  have o0 : t.obj 0 = pairVertex X.1.1 := hv 0 X.1 (by
    refine (hcomp 0 2 0 rfl).trans ((congrArg _ h₂).trans ?_)
    rw [← SimplexCategory.δ_one_eq_const]
    exact e.src_eq)
  have o1 : t.obj 1 = pairVertex M.1.1 := hv 1 M.1 (by
    refine (hcomp 1 2 1 rfl).trans ((congrArg _ h₂).trans ?_)
    rw [← SimplexCategory.δ_zero_eq_const]
    exact e.tgt_eq)
  have o2 : t.obj 2 = pairVertex N.1.1 := hv 2 N.1 (by
    refine (hcomp 1 1 2 rfl).trans ((congrArg _ h₁).trans ?_)
    rw [← SimplexCategory.δ_zero_eq_const]
    exact (memberEdge X i).tgt_eq)
  have hz : t ⋙ index L = NFin.{u}.σ 1 ρe := by
    have h' : (toModules L).app (op ⦋2⦌) t' = σ.1 := by
      have hh : ((modulesIso L).inv ≫ (modulesIso L).hom).app (op ⦋2⦌) σ.1 = σ.1 := by
        rw [(modulesIso L).inv_hom_id]
        rfl
      exact hh
    refine (congrArg (fun φ => φ.app (op ⦋2⦌) t') toModules_toFinPointed).symm.trans ?_
    exact (congrArg ((commutativeModules.toFinPointed _).app _) h').trans hσ
  let φ₀₁ : (0 : Fin 3) ⟶ 1 := homOfLE (by decide)
  let φ₁₂ : (1 : Fin 3) ⟶ 2 := homOfLE (by decide)
  have k01 : (NFin.{u}.σ 1 ρe : ComposableArrows FinPtd.{u} 2).map φ₀₁ i = some (0 : Fin 1) :=
    if_pos rfl
  have k12 : (NFin.{u}.σ 1 ρe : ComposableArrows FinPtd.{u} 2).map φ₁₂ (0 : Fin 1) =
      some (0 : Fin 1) :=
    congrFun ((ρe : ComposableArrows FinPtd.{u} 1).map_id 1) _
  have e01 := memOr_le_of_index (t ⋙ family L) _ hz ⊥ φ₀₁ i (0 : Fin 1) k01
  have e12 := memOr_le_of_index (t ⋙ family L) _ hz ⊥ φ₁₂ (0 : Fin 1) (0 : Fin 1) k12
  have hN : moduleValue N = objectValue X i := moduleValue_moduleAt _ _
  refine le_antisymm ?_ ?_
  · refine le_of_le_of_eq ?_ hN
    exact le_of_eq_of_le (congrArg (fun P : ModFam L => memOr P.fam ⊥ 0) o1).symm
      (le_of_le_of_eq e12 (congrArg (fun P : ModFam L => memOr P.fam ⊥ 0) o2))
  · exact le_of_eq_of_le (congrArg (fun P : ModFam L => memOr P.fam ⊥ (i : ℕ)) o0).symm
      (le_of_le_of_eq e01 (congrArg (fun P : ModFam L => memOr P.fam ⊥ 0) o1))

omit X in
/-- Two elements above the element of an algebra are the members of an object over `⟨2⟩`. -/
theorem exists_objectValue_eq (m n : L) (hm : algebraValue A ≤ m) (hn : algebraValue A ≤ n) :
    ∃ X : (fibre (commutativeModulesOver.proj (JoinFam.proj L) A) (NFin.pt 2) : SSet.{u}) _⦋0⦌,
      objectValue X 0 = m ∧ objectValue X 1 = n := by
  let P : ModFam L := ⟨algebraValue A, ⟨2, ![m, n]⟩, Fin.forall_fin_two.2 ⟨hm, hn⟩⟩
  let w : (nerve (ModFam L)) _⦋0⦌ := nerveEquiv.symm P
  have h : (commutativeModulesOver.proj (JoinFam.proj L) A).app (op ⦋0⦌)
      ⟨(toModules L).app (op ⦋0⦌) w, toModules_mem_over w rfl⟩ = NFin.pt 2 := by
    have h' := congrArg (fun φ => φ.app (op ⦋0⦌) w) (toModules_toFinPointed (L := L))
    exact h'.trans (ComposableArrows.ext₀ rfl)
  refine ⟨⟨⟨(toModules L).app (op ⦋0⦌) w, toModules_mem_over w rfl⟩,
    (vertex_mem_fibre_iff _ _ _).2 h⟩, ?_, ?_⟩
  · exact (congrArg (fun Q : ModFam L => memOr Q.fam ⊥ 0) (pairVertex_toModules w)).trans
      (dif_pos (show 0 < P.fam.card from Nat.two_pos))
  · exact (congrArg (fun Q : ModFam L => memOr Q.fam ⊥ 1) (pairVertex_toModules w)).trans
      (dif_pos (show 1 < P.fam.card from Nat.one_lt_two))

end ModFam

end InfinityCat
