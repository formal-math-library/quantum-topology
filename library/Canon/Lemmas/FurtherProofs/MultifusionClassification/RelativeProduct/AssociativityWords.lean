import Canon.Lemmas.FurtherProofs.MultifusionClassification.RelativeProduct.AssociativityMaps

/-!
# Associativity of relative tensor products in words

A 2-morphism of a relative tensor product of three factors is given by two coefficients and three
elements. The associativity keeps them, up to the exchange of the actions of the second and of the
third factor. It takes the passage of an object from the first factor to the second and on to the
third to its passage from the first factor to the last two.

## Main definitions

* `actFirst T e`: the action of an object on the first of three factors.

## Main results

* `IsTensorWord.secondAssoc`: the associativity on words.
* `mapFun_secondAssoc_balance`: the associativity and the exchange of the actions.
-/

universe w u v

open CategoryTheory Bicategory HigherFusion TensorCat

namespace FurtherProofs.RelativeProduct

open Cells LinearTwoCat

variable {k : Type w} [Field k] [IsAlgClosed k] {ι : Type} {E : Type v} [Category.{u} E]
  [Preadditive E] [Linear k E] [MonoidalCategory E] [BraidedCategory E] [IsMultifusion k E]
  {X D D' D'' : CentralCat.{w, u} k ι E} {i j : ι}

theorem cell_inv_eq_one {B : Type*} [Bicategory B] {a b : B} {f g : a ⟶ b} {φ : f ≅ g}
    (h : cell φ.hom = 1) : cell φ.inv = 1 :=
  left_inv_eq_right_inv (cell_inv_hom φ) ((mul_one _).trans h)

section

variable {P Q : (leftProduct X D D').hom i j} {p q : P ⟶ Q} {u : p ⟶ q} {e e' : E}
  {w : Cells ((leftProduct X D D').hom i j)} {w' : Cells ((relativeProduct X D).hom i j)}
  {x : Cells (X.toGrayCat.hom i j)} {y : Cells (D.toGrayCat.hom i j)}
  {z : Cells (D'.toGrayCat.hom i j)}

/-- The associativity keeps the coefficients and the elements of a 2-morphism. -/
theorem IsLeft.secondAssoc (h : IsLeft u e e' x y z) :
    ∃ v, IsTensorWord (X := D) (D := D') (act (firstProduct D D') (obj₂₃ P) e ≫ hom₂₃ p)
        (hom₂₃ q) v e' y z ∧
      IsTensor (X := X) (D := secondProduct D D')
        (p := (((RelativeProduct.secondAssoc X D D').functor.fn i j).map P Q).obj p)
        (q := (((RelativeProduct.secondAssoc X D D').functor.fn i j).map P Q).obj q)
        ((((RelativeProduct.secondAssoc X D D').functor.fn i j).map P Q).map u) e x
        (right (hom₂₃ p) (cell ((EquivariantFun.balance D D' i j).iso (obj₂₃ P) e).inv) * v) := by
  obtain ⟨v, hv, hu⟩ := h.assocMap
  refine ⟨v, hv, (hu.map (EquivariantFun.ofHom (overIdentity (𝟙 X)) i j)
    (EquivariantFun.balance D D' i j)).congr ?_ ?_⟩
  · rw [EquivariantFun.cell_ofHom_id_iso, map_one, mul_one]
    exact mapFun_id _
  · exact congrArg (_ * ·) (mapFun_id _)

/-- The associativity keeps the coefficients and the elements of a word. -/
theorem IsTensorWord.secondAssoc
    (h : IsTensorWord (X := RelativeProduct.secondProduct X D) (D := D') p q w e' w' z)
    (h' : IsTensorWord (X := X) (D := D) (PairHom.fst p)
      (PairHom.fst q ≫ act (secondProduct X D) (Pair.fst Q) e') w' e x y) :
    ∃ v, IsTensorWord (X := D) (D := D') (act (firstProduct D D') (obj₂₃ P) e ≫ hom₂₃ p)
        (hom₂₃ q) v e' y z ∧
      IsTensorWord (X := X) (D := secondProduct D D')
        ((((RelativeProduct.secondAssoc X D D').functor.fn i j).map P Q).obj p)
        ((((RelativeProduct.secondAssoc X D D').functor.fn i j).map P Q).obj q)
        (mapFun ((RelativeProduct.secondAssoc X D D').functor.fn i j) w) e x
        (right (hom₂₃ p) (cell ((EquivariantFun.balance D D' i j).iso (obj₂₃ P) e).inv) * v) := by
  obtain ⟨u, rfl, hu⟩ := h
  obtain ⟨v, hv, hv'⟩ := IsLeft.secondAssoc ⟨w', h', hu⟩
  exact ⟨v, hv, _, mapFun_cell _ _, hv'⟩

end

section

variable (T : (leftProduct D D' D'').hom i j) (e : E)

/-- The first two objects of three. -/
abbrev obj₁₂ : (relativeProduct D D').hom i j := Pair.fst (X := secondProduct D D') (D := D'') T

/-- The action of an object on the first of three factors. -/
noncomputable def actFirst : T ⟶ T :=
  PairHom.mk (X := secondProduct D D') (D := D'') (P := T) (Q := T)
    (act (firstProduct D D') (obj₁₂ T) e) (𝟙 _)

/-- The exchange of the actions on the first and on the second of three factors. -/
theorem exists_balance_first :
    ∃ π : actFirst T e ⟶ act (firstProduct (secondProduct D D') D'') T e,
      IsPair (X := secondProduct D D') (D := D'') π
        (cell ((EquivariantFun.balance D D' i j).iso (obj₁₂ T) e).hom) 1 :=
  ⟨_, ⟨castHom rfl ((EquivariantFun.balance D D' i j).iso (obj₁₂ T) e).hom
    (fst_act_first (X := secondProduct D D') (D := D'') T e).symm,
    eqToHom (snd_act_first (X := secondProduct D D') (D := D'') T e).symm, rfl,
    cell_castHom _ _ _, cell_eqToHom _⟩⟩

theorem hom₂₃_actFirst : hom₂₃ (actFirst T e) = 𝟙 (obj₂₃ T) :=
  PairHom.eq_of (snd_act_first (X := D) (D := D') (obj₁₂ T) e) rfl

theorem hom₂₃_act_second : hom₂₃ (act (secondProduct (secondProduct D D') D'') T e) =
    act (secondProduct D' D'') (obj₂₃ T) e :=
  PairHom.eq_of
    ((congrArg (PairHom.snd (X := D) (D := D'))
      (fst_act_second (X := secondProduct D D') (D := D'') T e)).trans
        (fst_act_second (X := D') (D := D'') (obj₂₃ T) e).symm)
    ((snd_act_second (X := secondProduct D D') (D := D'') T e).trans
      (snd_act_second (X := D') (D := D'') (obj₂₃ T) e).symm)

theorem secondAssoc_act_second :
    (((secondAssoc D D' D'').functor.fn i j).map T T).obj
        (act (secondProduct (secondProduct D D') D'') T e) =
      act (secondProduct D (secondProduct D' D'')) ((secondAssoc D D' D'').functor.obj i j T) e :=
  PairHom.eq_of ((congrArg (PairHom.fst (X := D) (D := D'))
    (fst_act_second (X := secondProduct D D') (D := D'') T e)).trans
      (fst_act_second (X := D) (D := secondProduct D' D'')
        ((secondAssoc D D' D'').functor.obj i j T) e).symm) ((hom₂₃_act_second T e).trans
          (snd_act_second (X := D) (D := secondProduct D' D'')
            ((secondAssoc D D' D'').functor.obj i j T) e).symm)

theorem secondAssoc_actFirst :
    (((secondAssoc D D' D'').functor.fn i j).map T T).obj (actFirst T e) =
      act (firstProduct D (secondProduct D' D'')) ((secondAssoc D D' D'').functor.obj i j T) e :=
  PairHom.eq_of ((fst_act_first (X := D) (D := D') (obj₁₂ T) e).trans
    (fst_act_first (X := D) (D := secondProduct D' D'')
      ((secondAssoc D D' D'').functor.obj i j T) e).symm) ((hom₂₃_actFirst T e).trans
        (snd_act_first (X := D) (D := secondProduct D' D'')
          ((secondAssoc D D' D'').functor.obj i j T) e).symm)

/-- The associativity takes the passage of an object from the first factor to the second and on to
the third to its passage from the first factor to the product of the others. -/
theorem mapFun_secondAssoc_balance {w : Cells ((leftProduct D D' D'').hom i j)}
    (hw : IsPairWord (X := secondProduct D D') (D := D'') (actFirst T e)
      (act (firstProduct (secondProduct D D') D'') T e) w
        (cell ((EquivariantFun.balance D D' i j).iso (obj₁₂ T) e).hom) 1) :
    mapFun ((secondAssoc D D' D'').functor.fn i j)
        (w * cell ((EquivariantFun.balance (secondProduct D D') D'' i j).iso T e).hom) =
      cell ((EquivariantFun.balance D (secondProduct D' D'') i j).iso
        ((secondAssoc D D' D'').functor.obj i j T) e).hom := by
  have h := hw.comp_tensor (EquivariantFun.word_balance (X := secondProduct D D') (D := D'') T e)
  obtain ⟨v, hv, hv'⟩ := (h.congr rfl (mul_one _) ((mul_one _).trans (map_one _))).secondAssoc
    ((EquivariantFun.word_balance (X := D) (D := D') (obj₁₂ T) e).cast rfl
      (id_comp_of_eq_id (fst_act_second (X := secondProduct D D') (D := D'') T e)).symm)
  have hv₁ : v = cell ((EquivariantFun.balance D' D'' i j).iso (obj₂₃ T) e).hom :=
    (hv.cast (comp_id_of_eq_id (hom₂₃_actFirst T e)) (hom₂₃_act_second T e)).eq
      (EquivariantFun.word_balance (X := D') (D := D'') (obj₂₃ T) e) rfl rfl
  subst hv₁
  refine (hv'.cast ?_ ?_).eq (EquivariantFun.word_balance (X := D) (D := secondProduct D' D'')
    ((secondAssoc D D' D'').functor.obj i j T) e) rfl ?_
  · exact secondAssoc_actFirst T e
  · exact secondAssoc_act_second T e
  · exact ((congrArg (fun f => right f _ * _) (hom₂₃_actFirst T e)).trans
      (congrArg (· * _) (right_id_cell _))).trans (cell_inv_hom _)

end

theorem cell_secondAssoc_iso (T : (leftProduct D D' D'').hom i j) (e : E) :
    cell ((EquivariantFun.ofHom (overIdentity (secondAssoc D D' D'')) i j).iso T e).hom = 1 :=
  (value_eq (overIdentity (secondAssoc D D' D'')) T e).trans
    ((congrArg _ (cell_compatIso_secondAssoc i e)).trans (map_one _))

theorem word_secondAssoc_iso (T : (leftProduct D D' D'').hom i j) (e : E) :
    IsPairWord (X := D) (D := secondProduct D' D'')
      ((((secondAssoc D D' D'').functor.fn i j).map T T).obj
        (act (secondProduct (secondProduct D D') D'') T e))
      (act (secondProduct D (secondProduct D' D'')) ((secondAssoc D D' D'').functor.obj i j T) e)
      (cell ((EquivariantFun.ofHom (overIdentity (secondAssoc D D' D'')) i j).iso T e).hom) 1 1 :=
  (IsPairWord.one (secondAssoc_act_second T e)).congr (cell_secondAssoc_iso T e).symm rfl rfl

end FurtherProofs.RelativeProduct
