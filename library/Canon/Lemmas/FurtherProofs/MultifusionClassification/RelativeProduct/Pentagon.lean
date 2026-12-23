import Canon.Lemmas.FurtherProofs.MultifusionClassification.RelativeProduct.AssociativityWords

/-!
# The pentagon of relative tensor products

## Main results

* `secondAssoc_pentagon`: the associativity of relative tensor products satisfies the pentagon.
-/

universe w u v

open CategoryTheory Bicategory HigherFusion TensorCat

namespace FurtherProofs.RelativeProduct

open Cells LinearTwoCat

variable {k : Type w} [Field k] [IsAlgClosed k] {ι : Type} {E : Type v} [Category.{u} E]
  [Preadditive E] [Linear k E] [MonoidalCategory E] [BraidedCategory E] [IsMultifusion k E]
  {X D D' D'' : CentralCat.{w, u} k ι E} {i j : ι}

/-- The pentagon of the strict functors. -/
theorem functor_secondAssoc_pentagon :
    (secondAssoc (secondProduct X D) D' D'').functor ≫
        (secondAssoc X D (secondProduct D' D'')).functor =
      (mapSecond (secondAssoc X D D') (𝟙 D'')).functor ≫
        (secondAssoc X (secondProduct D D') D'').functor ≫
          (mapSecond (𝟙 X) (secondAssoc D D' D'')).functor :=
  GrayCategories.functor_ext fun {i j P Q p q} u => by
    obtain ⟨e', e'', w, z, t, hu⟩ := exists_isLeft (X := secondProduct X D) (D := D') (D' := D'') u
    obtain ⟨v, hv, hu₁⟩ := hu.secondAssoc
    obtain ⟨W, hW, hT⟩ := hu
    obtain ⟨e, x, y, hw⟩ : ∃ e x y, IsTensorWord (X := X) (D := D)
        (PairHom.fst (X := secondProduct X D) (D := D')
          (PairHom.fst (X := secondProduct (secondProduct X D) D') (D := D'') p))
        (PairHom.fst (X := secondProduct X D) (D := D')
          (PairHom.fst (X := secondProduct (secondProduct X D) D') (D := D'') q ≫
            act (secondProduct (secondProduct X D) D') (Pair.fst Q) e'') ≫
              act (secondProduct X D) (Pair.fst (X := secondProduct X D) (D := D') (Pair.fst Q)) e')
              w e x y := by
      obtain ⟨-, -, a, b, -, rfl, -⟩ := hW
      obtain ⟨e, x, y, h⟩ := exists_isTensor (X := X) (D := D) a
      exact ⟨e, x, y, a, rfl, h⟩
    -- the left side
    obtain ⟨s, hs, hL⟩ := IsTensorWord.secondAssoc (X := X) (D := D) (D' := secondProduct D' D'')
      ⟨_, rfl, hu₁⟩ (hw.cast rfl (congrArg (· ≫ _) (fst_innerTarget q e'')))
    -- the right side
    obtain ⟨r, hr, hr'⟩ := hW.secondAssoc hw
    have hr₁ := (hr'.cast rfl (((secondAssoc X D D').functor.fn i j).map_comp _ _)).comp
      ((word_secondAssoc_iso (Pair.fst Q) e'').whiskerLeft
        ((((secondAssoc X D D').functor.fn i j).map _ _).obj (PairHom.fst q)))
    have hu₂ := hT.map (EquivariantFun.ofHom (overIdentity (secondAssoc X D D')) i j)
      (EquivariantFun.ofHom (overIdentity (𝟙 D'')) i j)
    obtain ⟨m, hm, hm'⟩ := IsTensorWord.secondAssoc (X := X) (D := secondProduct D D') (D' := D'')
      ⟨_, rfl, hu₂⟩ hr₁
    have hR := hm'.mapTwo (EquivariantFun.ofHom (overIdentity (𝟙 X)) i j)
      (EquivariantFun.ofHom (overIdentity (secondAssoc D D' D'')) i j)
    -- the last three factors
    let T : (leftProduct D D' D'').hom i j := obj₂₃ (X := X) (D := secondProduct D D') (D' := D'')
      ((mapSecond (secondAssoc X D D') (𝟙 D'')).functor.obj i j P)
    let p₃ := hom₂₃ (X := X) (D := secondProduct D D') (D' := D'')
      ((((mapSecond (secondAssoc X D D') (𝟙 D'')).functor.fn i j).map P Q).obj p)
    obtain ⟨π, hπ⟩ := exists_balance_first T e
    have hB := mapFun_secondAssoc_balance T e hπ.word
    have h₂ := (hπ.word.whiskerRight p₃).comp_tensor hm
    have h₃ : IsTensorWord (X := secondProduct D D') (D := D'') (actFirst T e ≫ p₃)
        (hom₂₃ (X := X) (D := secondProduct D D') (D' := D'')
          ((((mapSecond (secondAssoc X D D') (𝟙 D'')).functor.fn i j).map P Q).obj q))
          (right p₃ (cell π) * m) e'' r t := by
      refine h₂.congr rfl ?_ ?_
      · rw [map_one, mul_one, ← mul_assoc]
        refine (congrArg (· * r) ((map_mul _ _ _).symm.trans ?_)).trans (one_mul r)
        exact (congrArg _ (cell_hom_inv _)).trans (map_one _)
      · rw [map_one, map_one, one_mul]
        refine (congrArg₂ (· * ·) ?_ (mapFun_id t)).trans (one_mul t)
        exact (congrArg _ (cell_inv_eq_one (EquivariantFun.cell_ofHom_id_iso _ _))).trans
          (map_one _)
    obtain ⟨v₁, hv₁, hs₁⟩ := IsTensorWord.secondAssoc (X := D) (D := D') (D' := D'') h₃
      (hr.cast rfl (congrArg (hom₂₃ (PairHom.fst (X := secondProduct (secondProduct X D) D')
        (D := D'') q) ≫ ·) (hom₂₃_act_second (Pair.fst (X := secondProduct (secondProduct X D) D')
          (D := D'') Q) e'')))
    have e₃ : hom₂₃ (X := D) (D := D') (D' := D'') (actFirst T e ≫ p₃) =
        hom₂₃ (X := secondProduct X D) (D := D') (D' := D'') p :=
      id_comp_of_eq_id (f := hom₂₃ (X := D) (D := D') (D' := D'') p₃) (hom₂₃_actFirst T e)
    obtain rfl : v₁ = v := (hv₁.cast (congrArg (_ ≫ ·) e₃) rfl).eq hv rfl rfl
    obtain rfl : mapFun ((secondAssoc D D' D'').functor.fn i j) (right p₃ (cell π) * m) = s :=
      (hs₁.cast ((((secondAssoc D D' D'').functor.fn i j).map_comp (actFirst T e) p₃).trans
        (congrArg (· ≫ (((secondAssoc D D' D'').functor.fn i j).map _ _).obj p₃)
          (secondAssoc_actFirst T e))) rfl).eq hs rfl
        (congrArg (fun f => right f _ * _) e₃)
    refine congrArg GrayCategories.cell (IsTensor.eq_of
      (hL.congr (mapFun_cell _ _) rfl rfl).isTensor (hR.congr ((congrArg _
        (mapFun_cell _ _)).trans (mapFun_cell _ _)) rfl rfl).isTensor ?_ ?_)
    · refine ((congrArg₂ (· * ·) ((mapFun_id _).trans ?_) ((congrArg _
        (EquivariantFun.cell_ofHom_id_iso _ _)).trans (map_one _))).trans (mul_one x)).symm
      rw [map_one, map_one, mul_one]
    · let F := (secondAssoc D D' D'').functor.fn i j
      let c := (EquivariantFun.balance (secondProduct D D') D'' i j).iso T e
      have e₄ := left_inv_eq_right_inv ((mul_assoc _ _ _).trans ((congrArg (_ * ·)
        ((map_mul (mapFun F) (cell π) (cell c.hom)).symm.trans hB)).trans (cell_inv_hom _)))
          ((map_mul (mapFun F) (cell c.hom) (cell c.inv)).symm.trans
            ((congrArg _ (cell_hom_inv c)).trans (map_one _)))
      refine Eq.trans ?_ ((congrArg (· * _) ((congrArg _ (cell_inv_eq_one
        (cell_secondAssoc_iso _ _))).trans (map_one _))).trans (one_mul _)).symm
      have e₅ : mapFun F (right p₃ (cell π) * m) = right ((F.map _ _).obj p₃)
          (cell ((F.map _ _).map π)) * mapFun F m :=
        (map_mul _ _ _).trans (congrArg (· * mapFun F m) (mapFun_right F p₃ π))
      have e₆ : mapFun F (right p₃ (cell c.inv) * m) = right ((F.map _ _).obj p₃)
          (cell ((F.map _ _).map c.inv)) * mapFun F m :=
        (map_mul _ _ _).trans (congrArg (· * mapFun F m) (mapFun_right F p₃ c.inv))
      rw [mapFun_cell, mapFun_cell] at e₄
      refine (congrArg (_ * ·) e₅).trans (Eq.trans ?_ e₆.symm)
      exact (mul_assoc _ _ _).symm.trans (congrArg (· * mapFun F m) ((map_mul _ _ _).symm.trans
        (congrArg (right _) e₄)))

theorem cell_compatIso_mapSecond_secondAssoc (i : ι) (e : E) :
    cell (compatIso (mapSecond (secondAssoc X D D') (𝟙 D'')) i e).hom = 1 :=
  (liesOver_productHom (overIdentity (secondAssoc X D D')) (overIdentity (𝟙 D'')) (𝟙 D'') rfl i
    e).eq (IsPairWord.one rfl) rfl (cell_compatIso_id D'' i e)

theorem cell_compatIso_mapSecond_id_secondAssoc (i : ι) (e : E) :
    cell (compatIso (mapSecond (𝟙 X) (secondAssoc D D' D'')) i e).hom = 1 :=
  (liesOver_productHom (overIdentity (𝟙 X)) (overIdentity (secondAssoc D D' D''))
    (secondAssoc D D' D'') rfl i e).eq (IsPairWord.one rfl) rfl (cell_compatIso_secondAssoc i e)

/-- **The pentagon** of the associativity of relative tensor products. -/
theorem secondAssoc_pentagon (X D D' D'' : CentralCat.{w, u} k ι E) :
    secondAssoc (secondProduct X D) D' D'' ≫ secondAssoc X D (secondProduct D' D'') =
      mapSecond (secondAssoc X D D') (𝟙 D'') ≫ secondAssoc X (secondProduct D D') D'' ≫
        mapSecond (𝟙 X) (secondAssoc D D' D'') :=
  centralHom_ext functor_secondAssoc_pentagon fun i e => (cell_compatIso_comp_eq_one
    (cell_compatIso_secondAssoc i e) (cell_compatIso_secondAssoc i e)).trans
      (cell_compatIso_comp_eq_one (cell_compatIso_mapSecond_secondAssoc i e)
        (cell_compatIso_comp_eq_one (cell_compatIso_secondAssoc i e)
          (cell_compatIso_mapSecond_id_secondAssoc i e))).symm

end FurtherProofs.RelativeProduct
