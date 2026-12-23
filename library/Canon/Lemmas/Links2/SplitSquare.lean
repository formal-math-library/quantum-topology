import Canon.Lemmas.SingularHomology.MayerVietoris

/-!
# Short exact sequences of chain complexes from degreewise split squares

A commutative square of chain complexes with maps `a : P ⟶ A`, `b : P ⟶ B`, `c : A ⟶ T` and
`d : B ⟶ T` gives the sequence `P ⟶ A ⊞ B ⟶ T` of the maps `(a, -b)` and `c + d`.  This file shows
that the sequence is short exact if the square is split in each degree.

* `Published2.SplitSquare.Splitting`: a splitting of the square in one degree.
* `Published2.SplitSquare.shortExact`: the sequence of a degreewise split square is short exact.
-/

universe v u

open CategoryTheory Limits HomologicalComplex

namespace Published2.SplitSquare

variable {V : Type u} [Category.{v} V] [Abelian V] {P A B T : ChainComplex V ℕ}

/-- A splitting of a square in one degree: a retraction `ρ` of `b` and a section `(σ, τ)` of
`c + d : A ⊞ B ⟶ T` that agree with the maps of the square. -/
structure Splitting (a : P ⟶ A) (b : P ⟶ B) (c : A ⟶ T) (d : B ⟶ T) (n : ℕ) where
  /-- The retraction of `b`. -/
  ρ : B.X n ⟶ P.X n
  /-- The first component of the section. -/
  σ : T.X n ⟶ A.X n
  /-- The second component of the section. -/
  τ : T.X n ⟶ B.X n
  b_ρ : b.f n ≫ ρ = 𝟙 _
  d_σ : d.f n ≫ σ = ρ ≫ a.f n
  c_σ : c.f n ≫ σ = 𝟙 _
  c_τ : c.f n ≫ τ = 0
  d_τ : d.f n ≫ τ = 𝟙 _ - ρ ≫ b.f n
  total : σ ≫ c.f n + τ ≫ d.f n = 𝟙 _

/-- The sequence `P ⟶ A ⊞ B ⟶ T` of a degreewise split square is short exact. -/
theorem shortExact {a : P ⟶ A} {b : P ⟶ B} {c : A ⟶ T} {d : B ⟶ T}
    (w : biprod.lift a (-b) ≫ biprod.desc c d = 0) (s : ∀ n, Splitting a b c d n) :
    (ShortComplex.mk (biprod.lift a (-b)) (biprod.desc c d) w).ShortExact :=
  shortExact_of_degreewise_shortExact _ fun n => ShortComplex.Splitting.shortExact
    { r := -((biprod.snd : A ⊞ B ⟶ B).f n ≫ (s n).ρ)
      s := (s n).σ ≫ (biprod.inl : A ⟶ A ⊞ B).f n + (s n).τ ≫ (biprod.inr : B ⟶ A ⊞ B).f n
      f_r := by
        change (biprod.lift a (-b)).f n ≫ (-((biprod.snd : A ⊞ B ⟶ B).f n ≫ (s n).ρ)) = 𝟙 _
        rw [Preadditive.comp_neg, ← comp_f_assoc, biprod.lift_snd, neg_f_apply,
          Preadditive.neg_comp, neg_neg, (s n).b_ρ]
      s_g := by
        change ((s n).σ ≫ (biprod.inl : A ⟶ A ⊞ B).f n +
          (s n).τ ≫ (biprod.inr : B ⟶ A ⊞ B).f n) ≫ (biprod.desc c d).f n = 𝟙 _
        rw [Preadditive.add_comp, Category.assoc, Category.assoc, ← comp_f, ← comp_f,
          biprod.inl_desc, biprod.inr_desc, (s n).total]
      id := by
        change (-((biprod.snd : A ⊞ B ⟶ B).f n ≫ (s n).ρ)) ≫ (biprod.lift a (-b)).f n +
          (biprod.desc c d).f n ≫ ((s n).σ ≫ (biprod.inl : A ⟶ A ⊞ B).f n +
            (s n).τ ≫ (biprod.inr : B ⟶ A ⊞ B).f n) = 𝟙 _
        refine SingularHomology.biprod_X_hom_ext n ?_ ?_
        · rw [Preadditive.comp_add, Preadditive.neg_comp, Preadditive.comp_neg, Category.assoc,
            ← comp_f_assoc, biprod.inl_snd, zero_f, zero_comp, neg_zero, zero_add,
            ← comp_f_assoc, biprod.inl_desc, Preadditive.comp_add, reassoc_of% (s n).c_σ,
            reassoc_of% (s n).c_τ, zero_comp, add_zero, Category.comp_id]
        · rw [Preadditive.comp_add, Preadditive.neg_comp, Preadditive.comp_neg, Category.assoc,
            ← comp_f_assoc, biprod.inr_snd, id_f, Category.id_comp, ← comp_f_assoc,
            biprod.inr_desc, Preadditive.comp_add, reassoc_of% (s n).d_σ, reassoc_of% (s n).d_τ,
            biprod.lift_eq, add_f_apply, comp_f, comp_f, neg_f_apply, Preadditive.comp_add,
            Preadditive.sub_comp, Category.id_comp, Category.comp_id, Category.assoc]
          simp only [Preadditive.neg_comp, Preadditive.comp_neg]
          abel }

end Published2.SplitSquare
