import Canon.Lemmas.LanglandsSatake.GraphComposition.Morphisms

/-!
# Composites of relations without the sign

Relations recorded by their equations compose with a sign on the middle coordinates.  The pairs
`(α, γ)` with `(α, β)` in the equations of one relation and `(β, γ)` in those of the other, without
this sign, are the equations of the composite through the graph of `-1`, and the values of a
morphism too.

## Main results

* `LanglandsSatake.exists_unsignedCompHom`: the morphism with these values.
-/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry LanglandsStatement Grassmannian

universe u

namespace LanglandsSatake

/-- The equations of the graph of `-1`: the pairs `(β, β)`. -/
def negEquations (κ A : Type u) [CommRing A] : Submodule A (κ ⊕ κ → A) :=
  LinearMap.range (LinearMap.funLeft A A (Sum.elim id id : κ ⊕ κ → κ))

/-- Membership in the equations of the graph of `-1`. -/
theorem mem_negEquations {κ A : Type u} [CommRing A] {α β : κ → A} :
    Sum.elim α β ∈ negEquations κ A ↔ α = β := by
  constructor
  · rintro ⟨v, hv⟩
    exact (funext fun i => (congrFun hv (Sum.inl i)).symm.trans (congrFun hv (Sum.inr i)) :)
  · rintro rfl
    exact ⟨α, funext fun i => by cases i <;> rfl⟩

/-- The equations of the graph of `-1` are stable under base change. -/
theorem extendSubmodule_negEquations (κ : Type u) [Fintype κ] {A : Type u} [CommRing A] (B : Type u)
    [CommRing B] [Algebra A B] :
    extendSubmodule B (negEquations κ A) = negEquations κ B := by
  classical
  refine le_antisymm (Submodule.span_le.2 ?_) ?_
  · rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
    exact ⟨vectorMap B v, rfl⟩
  · rintro _ ⟨v, rfl⟩
    rw [pi_eq_sum_univ' v, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [map_smul]
    refine Submodule.smul_mem _ _ ?_
    convert vectorMap_mem_extendSubmodule (B := B) (N := negEquations κ A)
      ⟨Pi.single i 1, rfl⟩ using 1
    ext j
    simp [Pi.single_apply, LinearMap.funLeft, eq_comm]

variable (K : Type u) [CommRing K] (ι κ ν : Type u) [Fintype ι] [Fintype κ] [Fintype ν]

/-- The graph of `-1` is a point over the base. -/
theorem exists_negPoint : ∃ d : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ graphFactor K κ κ,
    IsPointOf (d ≫ graphFactorι K κ κ).left (negEquations κ K) := by
  classical
  let G : GraphMatrix K κ κ κ (Fin 0) :=
    { source := 1
      target := -1
      leftInv := 1
      rest := 0
      complement := 0
      rightInv := -1
      leftInv_mul_source := one_mul 1
      rest_mul_source := Subsingleton.elim _ _
      leftInv_mul_complement := Matrix.mul_zero _
      rest_mul_complement := Subsingleton.elim _ _
      add_eq_one := by simp
      target_mul_rightInv := by simp }
  have hG : LinearMap.ker G.matrix.mulVecLin = negEquations κ K := by
    ext v
    rw [← Sum.elim_comp_inl_inr v, mem_negEquations, LinearMap.mem_ker, Matrix.mulVecLin_apply,
      GraphMatrix.matrix, Matrix.fromCols_mulVec]
    simp [G, Matrix.neg_mulVec, ← sub_eq_add_neg, sub_eq_zero]
  obtain ⟨z, hz⟩ := exists_isPointOf_ker (k := K) G.matrix_mul_eq_one
  let p : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ latticeFactor K (κ ⊕ κ) :=
    Over.homMk z (hz.comp_hom.trans (Spec.map_id _))
  have hp : ∀ x, p.left.base x ∈ graphOpens K κ κ := fun x => hz.mem_graphOpens _ x
  refine ⟨liftGraphFactor p hp, ?_⟩
  rw [liftGraphFactor_comp p hp, ← hG]
  exact hz

/-- There is a morphism whose value at two composable graphs, in equations, is formed by the pairs
`(α, γ)` with `(α, β)` and `(β, γ)` in their equations for some `β`. -/
theorem exists_unsignedCompHom :
    ∃ f : graphFactor K κ ν ⨯ graphFactor K ι κ ⟶ graphFactor K ι ν,
      ∀ (A : Type u) [CommRing A] [Algebra K A]
        (x : Spec (CommRingCat.of A) ⟶ (graphFactor K κ ν ⨯ graphFactor K ι κ).left)
        (N' : Submodule A (κ ⊕ ν → A)) (N : Submodule A (ι ⊕ κ → A)),
        IsPointOf (x ≫ (prod.fst ≫ graphFactorι K κ ν).left) N' →
        IsPointOf (x ≫ (prod.snd ≫ graphFactorι K ι κ).left) N →
        ∃ L, IsPointOf (x ≫ (f ≫ graphFactorι K ι ν).left) L ∧
          ∀ α γ, Sum.elim α γ ∈ L ↔ ∃ β, Sum.elim α β ∈ N ∧ Sum.elim β γ ∈ N' := by
  obtain ⟨d, hd⟩ := exists_negPoint K κ
  obtain ⟨f₁, hf₁, -⟩ := existsUnique_compHom K κ κ ν
  obtain ⟨f₂, hf₂, -⟩ := existsUnique_compHom K ι κ ν
  let X := graphFactor K κ ν ⨯ graphFactor K ι κ
  let c : X ⟶ graphFactor K κ κ := Over.homMk X.hom ≫ d
  let l : X ⟶ graphFactor K κ ν ⨯ graphFactor K κ κ := prod.lift prod.fst c
  let m : X ⟶ graphFactor K κ ν ⨯ graphFactor K ι κ := prod.lift (l ≫ f₁) prod.snd
  refine ⟨m ≫ f₂, fun A _ _ x N' N hN' hN => ⟨relationComp (relationComp N' (negEquations κ A)) N,
    ?_, fun α γ => ?_⟩⟩
  · have hc : IsPointOf (x ≫ (c ≫ graphFactorι K κ κ).left) (negEquations κ A) := by
      have h := hd.map A
      rw [extendSubmodule_negEquations] at h
      convert h using 1
      have hx : x ≫ X.hom = Spec.map (CommRingCat.ofHom (algebraMap K A)) := by
        rw [← hN.comp_hom]
        exact (comp_left_comp_hom _ x).symm
      rw [← hx, Category.assoc, Over.comp_left, Over.comp_left]
      rfl
    have h₁ := hf₁ A (x ≫ l.left) N' (negEquations κ A)
      (by rwa [Category.assoc, ← Over.comp_left, prod.lift_fst_assoc])
      (by rwa [Category.assoc, ← Over.comp_left, prod.lift_snd_assoc])
    have h₂ := hf₂ A (x ≫ m.left) _ N
      (by rwa [Category.assoc, ← Over.comp_left, prod.lift_fst_assoc, Category.assoc, Over.comp_left,
        ← Category.assoc])
      (by rwa [Category.assoc, ← Over.comp_left, prod.lift_snd_assoc])
    rwa [Category.assoc, Over.comp_left, ← Category.assoc]
  · rw [mem_relationComp]
    constructor
    · rintro ⟨β, hβ, h⟩
      obtain ⟨β', hβ', h⟩ := mem_relationComp.1 h
      rw [← mem_negEquations.1 hβ', neg_neg] at h
      exact ⟨β, hβ, h⟩
    · rintro ⟨β, hβ, h⟩
      exact ⟨β, hβ, -β, mem_negEquations.2 rfl, by rwa [neg_neg]⟩

end LanglandsSatake
