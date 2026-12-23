import Canon.Lemmas.HigherCat.ContractibleBase
import Canon.Lemmas.HigherCat.FirstDirection
import Canon.Lemmas.HigherCat.UnderlyingSegalNUple
import Canon.Lemmas.HigherFusion.GappedBoundary.ChainCategory
import Canon.Lemmas.HigherFusion.Ribbon.HoCatProduct
import Mathlib.AlgebraicTopology.SimplexCategory.Rev

/-!
# Segal objects with a trivial level of points as chain diagrams

A simplicial object of Segal spaces whose level of points is weakly contractible and whose levels
are Segal spaces in the simplicial direction has pairs, triples and quadruples of edges as
homotopy categories of chains.  Read along the reversed simplices it is therefore a chain diagram,
whose product of two objects takes the edge from the vertex `0` to the vertex `1` on the left.

## Main definitions and results

* `HigherFusion.IsSegalObject`: the hypotheses.
* `HigherFusion.IsSegalObject.isEquivalence_split`: chains are pairs of chains.
* `HigherFusion.IsSegalObject.chains`: the chain diagram on the reversed simplices.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat

noncomputable section

namespace HigherFusion

/-- A simplicial object of Segal spaces with a weakly contractible level of points that is a
Segal space at each level. -/
structure IsSegalObject (X : SimplicialObject (NUpleSimplicialSpace.{u} (0 + 1))) : Prop where
  /-- The levels are Segal spaces. -/
  segal_obj : ∀ a, IsNUpleSegal (X.obj a)
  /-- The level of points is weakly contractible. -/
  contractible_zero : ∀ K, IsWeakEquivalence (toUnit ((X.obj (op ⦋0⦌)).obj K))
  /-- The levels are Segal spaces in the simplicial direction. -/
  segal : ∀ K, IsSegalSpace (X ⋙ (evaluation _ _).obj K)

variable {X : SimplicialObject (NUpleSimplicialSpace.{u} (0 + 1))} (hX : IsSegalObject X)

/-- The functor of homotopy categories of an operator. -/
abbrev chainOperator (X : SimplicialObject (NUpleSimplicialSpace.{u} (0 + 1)))
    {a b : SimplexCategory} (f : b ⟶ a) : hoCat (X.obj (op a)) ⥤ hoCat (X.obj (op b)) :=
  hoCat.map (X.map f.op)

/-- Operators compose. -/
theorem chainOperator_comp {a b c : SimplexCategory} (f : b ⟶ a) (g : c ⟶ b) :
    chainOperator X (g ≫ f) = chainOperator X f ⋙ chainOperator X g := by
  rw [chainOperator, op_comp, X.map_comp, hoCat.map_comp]

namespace IsSegalObject

include hX

/-- The levels are Kan complexes. -/
theorem kanComplex_obj (a : SimplexCategoryᵒᵖ) (K : (Fin 1 → SimplexCategory)ᵒᵖ) :
    SSet.KanComplex ((X.obj a).obj K) :=
  (hX.segal_obj a).kanComplex_obj 0 K.unop

/-- The levels have Segal spaces of arrows. -/
theorem isSegalSpace_zeroSlice (a : SimplexCategoryᵒᵖ) : IsSegalSpace (X.obj a).zeroSlice := by
  rw [← slice_first_eq_zeroSlice]
  exact hX.segal_obj a 0 _

/-- **A chain is the pair of its first and last parts.** -/
theorem isEquivalence_split (m n : ℕ) :
    ((chainOperator X (SimplexCategory.subinterval (n := m + n) 0 m (by omega))).prod'
      (chainOperator X (SimplexCategory.subinterval (n := m + n) m n le_rfl))).IsEquivalence :=
  isEquivalence_prod'_hoCat_map (hX.kanComplex_obj _) (hX.kanComplex_obj _) (hX.kanComplex_obj _)
    _ _ (fun K => by
      have := hX.kanComplex_obj (op ⦋m⦌) K
      have := hX.kanComplex_obj (op ⦋n⦌) K
      have := hX.kanComplex_obj (op ⦋0⦌) K
      exact isWeakEquivalence_lift_of_isHomotopyPullback_of_isWeakEquivalence_toUnit
        (A := (X.obj (op ⦋m⦌)).obj K) (B := (X.obj (op ⦋n⦌)).obj K)
        (hX.contractible_zero K) ((hX.segal K).2 m n))
    (hX.isSegalSpace_zeroSlice _) (hX.isSegalSpace_zeroSlice _) (hX.isSegalSpace_zeroSlice _)

/-- The parts of a chain, named by any equal operators. -/
theorem isEquivalence_split_of_eq {m n N : ℕ} (h : N = m + n) {f : ⦋m⦌ ⟶ ⦋N⦌} {g : ⦋n⦌ ⟶ ⦋N⦌}
    (hf : ∀ i, ((f.toOrderHom i : Fin (N + 1)) : ℕ) = (i : ℕ))
    (hg : ∀ i, ((g.toOrderHom i : Fin (N + 1)) : ℕ) = m + (i : ℕ)) :
    ((chainOperator X f).prod' (chainOperator X g)).IsEquivalence := by
  subst h
  obtain rfl : f = SimplexCategory.subinterval (n := m + n) 0 m (by omega) :=
    SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => Fin.ext (hf i)))
  obtain rfl : g = SimplexCategory.subinterval (n := m + n) m n le_rfl :=
    SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => Fin.ext (by
      rw [hg]; exact add_comm _ _)))
  exact hX.isEquivalence_split m n

/-- The level of points has exactly one morphism between any two objects. -/
theorem nonempty_unique_hom_zero (p q : hoCat (X.obj (op ⦋0⦌))) :
    Nonempty (Unique (p ⟶ q)) := by
  have h := hX.isEquivalence_split 0 0
  have e : ∀ (f : (⦋0⦌ : SimplexCategory) ⟶ ⦋0 + 0⦌), chainOperator X f = 𝟭 _ := fun f => by
    rw [show f = 𝟙 _ from SimplexCategory.isTerminalZero.hom_ext _ _, chainOperator, op_id,
      X.map_id, hoCat.map_id]
  simp only [e] at h
  let t := ((𝟭 _).prod' (𝟭 (hoCat (X.obj (op ⦋0⦌))))).objObjPreimageIso (p, q)
  let w : p ≅ q :=
    ((CategoryTheory.Prod.fst _ _).mapIso t).symm ≪≫ (CategoryTheory.Prod.snd _ _).mapIso t
  refine ⟨{ default := w.hom, uniq := fun f => ?_ }⟩
  exact (congrArg Prod.fst (((𝟭 _).prod' (𝟭 _)).map_preimage (Prod.mkHom f w.hom))).symm.trans
    (congrArg Prod.snd (((𝟭 _).prod' (𝟭 _)).map_preimage (Prod.mkHom f w.hom)))

/-- There is a point. -/
theorem nonempty_zero : Nonempty (hoCat (X.obj (op ⦋0⦌))) := by
  obtain ⟨c, -⟩ := (hX.contractible_zero (op (zeroIndex 1))).bijective_mapπ₀.2
    (SSet.π₀.mk (X := 𝟙_ SSet.{u}) PUnit.unit)
  obtain ⟨x, -⟩ := SSet.π₀.mk_surjective c
  exact ⟨hoCat.mk x⟩

/-- A chain of three is the triple of its edges, the first first. -/
theorem isEquivalence_triple :
    ((chainOperator X (SimplexCategory.subinterval (n := 3) 0 1 (by omega))).prod'
      ((chainOperator X (SimplexCategory.subinterval (n := 3) 1 1 (by omega))).prod'
        (chainOperator X (SimplexCategory.subinterval (n := 3) 2 1
          (by omega))))).IsEquivalence := by
  let r : (⦋2⦌ : SimplexCategory) ⟶ ⦋3⦌ := SimplexCategory.subinterval (n := 3) 1 2 le_rfl
  let l : (⦋1⦌ : SimplexCategory) ⟶ ⦋2⦌ := SimplexCategory.subinterval (n := 2) 0 1 (by omega)
  let l' : (⦋1⦌ : SimplexCategory) ⟶ ⦋2⦌ := SimplexCategory.subinterval (n := 2) 1 1 le_rfl
  have h₁ := hX.isEquivalence_split 1 2
  have h₂ : ((chainOperator X l).prod' (chainOperator X l')).IsEquivalence :=
    hX.isEquivalence_split 1 1
  have e₁ : l ≫ r = SimplexCategory.subinterval (n := 3) 1 1 (by omega) :=
    SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => Fin.ext rfl))
  have e₂ : l' ≫ r = SimplexCategory.subinterval (n := 3) 2 1 (by omega) :=
    SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => Fin.ext rfl))
  rw [← e₁, ← e₂, chainOperator_comp, chainOperator_comp]
  have := ((CategoryTheory.Equivalence.refl (C := hoCat (X.obj (op ⦋1⦌)))).prod
    ((chainOperator X l).prod' (chainOperator X l')).asEquivalence).isEquivalence_functor
  exact Functor.isEquivalence_of_iso (NatIso.ofComponents (fun _ => Iso.refl _) :
    (chainOperator X (SimplexCategory.subinterval (n := 3) 0 1 (by omega))).prod'
        (chainOperator X r) ⋙
      ((CategoryTheory.Equivalence.refl (C := hoCat (X.obj (op ⦋1⦌)))).prod
        ((chainOperator X l).prod' (chainOperator X l')).asEquivalence).functor ≅ _)

/-- Any four edges are, up to isomorphism, those of a chain of four. -/
theorem exists_quadruple (p q r s : hoCat (X.obj (op ⦋1⦌))) :
    ∃ W : hoCat (X.obj (op ⦋4⦌)),
      Nonempty ((chainOperator X (SimplexCategory.subinterval (n := 4) 0 1 (by omega))).obj W ≅ p) ∧
      Nonempty ((chainOperator X (SimplexCategory.subinterval (n := 4) 1 1 (by omega))).obj W ≅ q) ∧
      Nonempty ((chainOperator X (SimplexCategory.subinterval (n := 4) 2 1 (by omega))).obj W ≅ r) ∧
      Nonempty ((chainOperator X (SimplexCategory.subinterval (n := 4) 3 1 le_rfl)).obj W ≅ s) := by
  obtain ⟨V, ⟨eV⟩⟩ := hX.isEquivalence_triple.essSurj.mem_essImage (q, r, s)
  obtain ⟨W, ⟨eW⟩⟩ := (hX.isEquivalence_split 1 3).essSurj.mem_essImage (p, V)
  have key : ∀ j (hj : 1 + j + 1 ≤ 4),
      (chainOperator X (SimplexCategory.subinterval (n := 4) (1 + j) 1 hj)).obj W ≅
        (chainOperator X (SimplexCategory.subinterval (n := 3) j 1 (by omega))).obj V := fun j hj =>
    eqToIso (by
      rw [show SimplexCategory.subinterval (n := 4) (1 + j) 1 hj =
        SimplexCategory.subinterval (n := 3) j 1 (by omega) ≫
          SimplexCategory.subinterval (n := 4) 1 3 le_rfl from SimplexCategory.Hom.ext _ _
            (OrderHom.ext _ _ (funext fun i => Fin.ext (show (i : ℕ) + (1 + j) = (i + j) + 1 by
              omega))), chainOperator_comp]
      rfl) ≪≫ (chainOperator X (SimplexCategory.subinterval (n := 3) j 1 _)).mapIso
        ((CategoryTheory.Prod.snd _ _).mapIso eW)
  exact ⟨W, ⟨(CategoryTheory.Prod.fst _ _).mapIso eW⟩,
    ⟨key 0 (by omega) ≪≫ (CategoryTheory.Prod.fst _ _).mapIso eV⟩,
    ⟨key 1 (by omega) ≪≫ (CategoryTheory.Prod.fst _ _).mapIso
      ((CategoryTheory.Prod.snd _ _).mapIso eV)⟩,
    ⟨key 2 (by omega) ≪≫ (CategoryTheory.Prod.snd _ _).mapIso
      ((CategoryTheory.Prod.snd _ _).mapIso eV)⟩⟩

end IsSegalObject

/-- The homotopy categories of chains, read along the reversed simplices. -/
def reversedChains (X : SimplicialObject (NUpleSimplicialSpace.{u} (0 + 1))) :
    SimplexCategoryᵒᵖ ⥤ Cat.{u, u} where
  obj a := Cat.of (hoCat (X.obj (op (SimplexCategory.rev.obj a.unop))))
  map φ := (chainOperator X (SimplexCategory.rev.map φ.unop)).toCatHom
  map_id a := Cat.Hom.ext (by
    change chainOperator X (SimplexCategory.rev.map (𝟙 a.unop)) = 𝟭 _
    rw [SimplexCategory.rev.map_id, chainOperator, op_id, X.map_id, hoCat.map_id])
  map_comp φ ψ := Cat.Hom.ext (by
    change chainOperator X (SimplexCategory.rev.map (ψ.unop ≫ φ.unop)) = _
    rw [SimplexCategory.rev.map_comp, chainOperator_comp]
    rfl)

/-- The first reversed edges, in the original simplices. -/
theorem rev_map_edge {n : ℕ} (f : (⦋1⦌ : SimplexCategory) ⟶ ⦋n⦌) (j : ℕ) (hj : j + 1 ≤ n)
    (h : ∀ i : Fin 2, ((SimplexCategory.rev.map f).toOrderHom i : ℕ) = i + j) :
    SimplexCategory.rev.map f = SimplexCategory.subinterval j 1 hj :=
  SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => Fin.ext (h i)))

/-- **The chain diagram of a Segal object with a trivial level of points**, on the reversed
simplices. -/
def IsSegalObject.chains : ChainDiagram.{u, u} where
  diagram := reversedChains X
  nonempty_zero := hX.nonempty_zero
  unique_zero := hX.nonempty_unique_hom_zero
  segal_two := hX.isEquivalence_split_of_eq (m := 1) (n := 1) rfl
    (f := SimplexCategory.rev.map (SimplexCategory.δ (0 : Fin 3)))
    (g := SimplexCategory.rev.map (SimplexCategory.δ (2 : Fin 3))) (by decide) (by decide)
  essSurj_three := by
    have h := hX.isEquivalence_triple
    rw [← rev_map_edge (SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.δ (0 : Fin 4)) 0 _
        (by decide),
      ← rev_map_edge (SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.δ (0 : Fin 4)) 1 _
        (by decide),
      ← rev_map_edge (SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.δ (3 : Fin 4)) 2 _
        (by decide)] at h
    exact h.essSurj
  full_three := by
    have h := hX.isEquivalence_triple
    rw [← rev_map_edge (SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.δ (0 : Fin 4)) 0 _
        (by decide),
      ← rev_map_edge (SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.δ (0 : Fin 4)) 1 _
        (by decide),
      ← rev_map_edge (SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.δ (3 : Fin 4)) 2 _
        (by decide)] at h
    exact h.full
  exists_four w x y z := by
    have h := hX.exists_quadruple w x y z
    rw [← rev_map_edge ((SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.δ (0 : Fin 4)) ≫
          SimplexCategory.δ (0 : Fin 5)) 0 _ (by decide),
      ← rev_map_edge ((SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.δ (0 : Fin 4)) ≫
          SimplexCategory.δ (0 : Fin 5)) 1 _ (by decide),
      ← rev_map_edge ((SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.δ (0 : Fin 4)) ≫
          SimplexCategory.δ (4 : Fin 5)) 2 _ (by decide),
      ← rev_map_edge ((SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.δ (3 : Fin 4)) ≫
          SimplexCategory.δ (4 : Fin 5)) 3 _ (by decide)] at h
    exact h

end HigherFusion

end
