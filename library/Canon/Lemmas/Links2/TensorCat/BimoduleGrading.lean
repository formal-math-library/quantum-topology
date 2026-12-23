/-
Homogeneous components of bimodules over an algebra of degree one.
-/
import Canon.Lemmas.Bimod.Idempotents
import Canon.Lemmas.Bimod.MonoidalLinear
import Canon.Lemmas.TensorCat.GradingEpi
import Canon.TensorCat.Graded

/-!
# Homogeneous components of bimodules

Let `A` be an algebra of degree `1` in a graded monoidal category `C`.  The projections of an
`A`-bimodule onto its homogeneous parts are maps of bimodules.  So a bimodule is a direct sum of
bimodules that are homogeneous, and the tensor product over `A` multiplies degrees.

* `Published2.proj_tensor_left`, `Published2.proj_tensor_right`: the projections of `A ⊗ X` and of
  `X ⊗ A`.
* `Published2.exists_bimodule_decomposition`, `Published2.tensorBimodule_mem`.
-/

namespace Published2

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

universe w v u

variable {G : Type w} [Group G] {C : Type u} [Category.{v} C] [Preadditive C]
  [MonoidalCategory C] [MonoidalPreadditive C] (γ : TensorCat.Grading G C)

section Projections

variable [DecidableEq G] {A : C} (hA : γ.component 1 A)

include hA

/-- The projection of `A ⊗ X` onto its part of degree `g`, for `A` of degree `1`. -/
theorem proj_tensor_left (g : G) (X : C) : γ.proj g (A ⊗ X) = A ◁ γ.proj g X := by
  have h (b : G) : A ◁ γ.proj b X ≫ γ.proj g (A ⊗ X) = if b = g then A ◁ γ.proj b X else 0 := by
    have h' := γ.tensorHom_proj_comp_proj 1 b g A X
    rwa [γ.proj_of_mem hA, if_pos rfl, id_tensorHom, one_mul] at h'
  calc γ.proj g (A ⊗ X) = A ◁ (∑ b ∈ γ.degrees X, γ.proj b X) ≫ γ.proj g (A ⊗ X) := by
        rw [γ.sum_degrees_proj, MonoidalCategory.whiskerLeft_id, Category.id_comp]
    _ = ∑ b ∈ γ.degrees X, if b = g then A ◁ γ.proj b X else 0 := by
        rw [whiskerLeft_sum, Preadditive.sum_comp, Finset.sum_congr rfl fun b _ => h b]
    _ = A ◁ γ.proj g X := by
        rw [Finset.sum_ite_eq' (γ.degrees X) g fun b => A ◁ γ.proj b X]
        split_ifs with hg
        · rfl
        · rw [γ.proj_eq_zero_of_notMem_degrees hg, MonoidalPreadditive.whiskerLeft_zero]

/-- The projection of `X ⊗ A` onto its part of degree `g`, for `A` of degree `1`. -/
theorem proj_tensor_right (g : G) (X : C) : γ.proj g (X ⊗ A) = γ.proj g X ▷ A := by
  have h (b : G) : γ.proj b X ▷ A ≫ γ.proj g (X ⊗ A) = if b = g then γ.proj b X ▷ A else 0 := by
    have h' := γ.tensorHom_proj_comp_proj b 1 g X A
    rwa [γ.proj_of_mem hA, if_pos rfl, tensorHom_id, mul_one] at h'
  calc γ.proj g (X ⊗ A) = (∑ b ∈ γ.degrees X, γ.proj b X) ▷ A ≫ γ.proj g (X ⊗ A) := by
        rw [γ.sum_degrees_proj, id_whiskerRight, Category.id_comp]
    _ = ∑ b ∈ γ.degrees X, if b = g then γ.proj b X ▷ A else 0 := by
        rw [sum_whiskerRight, Preadditive.sum_comp, Finset.sum_congr rfl fun b _ => h b]
    _ = γ.proj g X ▷ A := by
        rw [Finset.sum_ite_eq' (γ.degrees X) g fun b => γ.proj b X ▷ A]
        split_ifs with hg
        · rfl
        · rw [γ.proj_eq_zero_of_notMem_degrees hg, MonoidalPreadditive.zero_whiskerRight]

end Projections

attribute [local instance] Bimod.bimodPreadditive

variable {A B : Mon C} (hA : γ.component 1 A.X) (hB : γ.component 1 B.X)

include hA hB

open Classical in
/-- The projection of a bimodule over algebras of degree `1` onto its part of degree `g`, as a map
of bimodules. -/
private noncomputable def bimoduleProj (g : G) (M : Bimod A B) : M ⟶ M where
  hom := γ.proj g M.X
  left_act_hom := by rw [← γ.proj_naturality, proj_tensor_left γ hA]
  right_act_hom := by rw [← γ.proj_naturality, proj_tensor_right γ hB]

/-- A bimodule over algebras of degree `1` is a direct sum of homogeneous bimodules. -/
theorem exists_bimodule_decomposition [IsIdempotentComplete C] (M : Bimod A B) :
    ∃ (n : ℕ) (g : Fin n → G) (Y : Fin n → Bimod A B) (b : Bicone Y),
      (∀ i, γ.component (g i) (Y i).X) ∧ Nonempty b.IsBilimit ∧ Nonempty (M ≅ b.pt) := by
  classical
  have hsplit (g : G) := IsIdempotentComplete.idempotents_split M.X (γ.proj g M.X)
    (by rw [γ.proj_comp_proj, if_pos rfl])
  choose Y i p hip hpi using hsplit
  let s := γ.degrees M.X
  let d : Fin s.card → G := fun j => s.equivFin.symm j
  let N (g : G) : Bimod A B := Bimod.ofSplit (bimoduleProj γ hA hB g M) (i g) (p g) (hip g) (hpi g)
  let b : Bicone fun j => N (d j) :=
    { pt := M
      π j := Bimod.ofSplitπ _ _ _ _ _
      ι j := Bimod.ofSplitι _ _ _ _ _
      ι_π j j' := Bimod.hom_ext _ _ <| by
        by_cases h : j = j'
        · subst h
          rw [dif_pos rfl]
          exact hip _
        · rw [dif_neg h]
          have hd : d j ≠ d j' := fun h' => h (s.equivFin.symm.injective (Subtype.ext h'))
          change i (d j) ≫ p (d j') = 0
          calc i (d j) ≫ p (d j')
              = i (d j) ≫ (γ.proj (d j) M.X ≫ γ.proj (d j') M.X) ≫ p (d j') := by
                rw [← hpi, ← hpi, Category.assoc, Category.assoc, Category.assoc, hip,
                  Category.comp_id, ← Category.assoc, hip, Category.id_comp]
            _ = 0 := by rw [γ.proj_comp_proj, if_neg hd, zero_comp, comp_zero] }
  refine ⟨s.card, d, fun j => N (d j), b, fun j => ?_, ⟨isBilimitOfTotal b ?_⟩, ⟨Iso.refl M⟩⟩
  · exact γ.of_splitting_proj _ _ (hip _) (hpi _)
  · refine Bimod.hom_ext _ _ (((Bimod.forget A (B := B)).map_sum _ _).trans ?_)
    calc ∑ j, p (d j) ≫ i (d j) = ∑ j, γ.proj (d j) M.X := Finset.sum_congr rfl fun j _ => hpi _
      _ = ∑ a : s, γ.proj (a : G) M.X := s.equivFin.symm.sum_comp fun a => γ.proj (a : G) M.X
      _ = 𝟙 M.X := (Finset.sum_coe_sort s fun a => γ.proj a M.X).trans (γ.sum_degrees_proj M.X)

omit hA hB

/-- A direct sum of bimodules of degree `g` has degree `g`. -/
theorem biproductBimodule_mem {g : G} {n : ℕ} {Y : Fin n → Bimod A B} (b : Bicone Y)
    (hb : b.IsBilimit) (h : ∀ i, γ.component g (Y i).X) : γ.component g b.pt.X :=
  γ.biproduct_mem g ((Bimod.forget A).mapBicone b) (isBilimitOfPreserves (Bimod.forget A) hb) h

omit [MonoidalPreadditive C] in
/-- The tensor product of bimodules of degrees `g` and `h` has degree `g * h`. -/
theorem tensorBimodule_mem [HasCoequalizers C] {D : Mon C} {g h : G} {M : Bimod A B} {N : Bimod B D}
    (hM : γ.component g M.X) (hN : γ.component h N.X) :
    γ.component (g * h) (Bimod.TensorBimod.X M N) := by
  unfold Bimod.TensorBimod.X
  exact γ.of_epi (coequalizer.π _ _) (γ.tensor_mem hM hN)

end Published2
