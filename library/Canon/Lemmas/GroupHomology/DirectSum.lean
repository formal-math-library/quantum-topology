import Canon.Lemmas.GroupHomology.Central

/-!
# Group homology of a direct sum of representations

The map induced on group homology by a morphism of representations is additive in the morphism
(`groupHomology.map_id_add`, `groupHomology.map_id_sum`). Hence the homology of a direct sum of
representations is the direct sum of the homologies: `groupHomology.prodEquiv` for two summands
and `groupHomology.piEquiv` for finitely many copies of one representation. The direct sum is
given by its inclusions and projections.
-/

open CategoryTheory

namespace groupHomology

universe u

variable {k G : Type u} [CommRing k] [Group G]

/-- The zero morphism of representations induces the zero map on homology. -/
theorem map_id_zero (A B : Rep.{u} k G) (n : ℕ) : map (MonoidHom.id G) (0 : A ⟶ B) n = 0 := by
  have h := map_id_sub (0 : A ⟶ B) 0 n
  rwa [sub_self, sub_self] at h

/-- The map on homology of a sum of morphisms of representations is the sum of the maps. -/
theorem map_id_add {A B : Rep.{u} k G} (f g : A ⟶ B) (n : ℕ) :
    map (MonoidHom.id G) (f + g) n = map (MonoidHom.id G) f n + map (MonoidHom.id G) g n := by
  have h := map_id_sub f (0 - g) n
  rwa [map_id_sub 0 g, map_id_zero, zero_sub, sub_neg_eq_add, zero_sub, sub_neg_eq_add] at h

/-- The map on homology of a finite sum of morphisms of representations is the sum of the
maps. -/
theorem map_id_sum {ι : Type*} (s : Finset ι) {A B : Rep.{u} k G} (f : ι → (A ⟶ B)) (n : ℕ) :
    map (MonoidHom.id G) (∑ j ∈ s, f j) n = ∑ j ∈ s, map (MonoidHom.id G) (f j) n := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, map_id_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, map_id_add, ih]

/-- The map induced by a composite, on elements. -/
theorem map_id_comp_apply {A B C : Rep.{u} k G} (φ : A ⟶ B) (ψ : B ⟶ C) (n : ℕ)
    (x : groupHomology A n) :
    (map (MonoidHom.id G) ψ n).hom ((map (MonoidHom.id G) φ n).hom x)
      = (map (MonoidHom.id G) (φ ≫ ψ) n).hom x := by
  rw [map_id_comp]
  rfl

/-- **Homology of a direct sum of two representations.** If `P` is the direct sum of `A` and `B`,
with inclusions `i₁`, `i₂` and projections `p₁`, `p₂`, then `Hₙ(G, P)` is the direct sum of
`Hₙ(G, A)` and `Hₙ(G, B)`. -/
noncomputable def prodEquiv {A B P : Rep.{u} k G} (i₁ : A ⟶ P) (i₂ : B ⟶ P) (p₁ : P ⟶ A)
    (p₂ : P ⟶ B) (h₁ : i₁ ≫ p₁ = 𝟙 A) (h₂ : i₂ ≫ p₂ = 𝟙 B) (h₁₂ : i₁ ≫ p₂ = 0)
    (h₂₁ : i₂ ≫ p₁ = 0) (ht : p₁ ≫ i₁ + p₂ ≫ i₂ = 𝟙 P) (n : ℕ) :
    groupHomology P n ≃ₗ[k] groupHomology A n × groupHomology B n :=
  LinearEquiv.ofLinearMap
    ((map (MonoidHom.id G) p₁ n).hom.prod (map (MonoidHom.id G) p₂ n).hom)
    ((map (MonoidHom.id G) i₁ n).hom.coprod (map (MonoidHom.id G) i₂ n).hom)
    (by
      refine LinearMap.ext fun x => ?_
      obtain ⟨a, b⟩ := x
      refine Prod.ext ?_ ?_
      · change (map (MonoidHom.id G) p₁ n).hom
          ((map (MonoidHom.id G) i₁ n).hom a + (map (MonoidHom.id G) i₂ n).hom b) = a
        rw [map_add, map_id_comp_apply, map_id_comp_apply, h₁, h₂₁, map_id, map_id_zero]
        simp
      · change (map (MonoidHom.id G) p₂ n).hom
          ((map (MonoidHom.id G) i₁ n).hom a + (map (MonoidHom.id G) i₂ n).hom b) = b
        rw [map_add, map_id_comp_apply, map_id_comp_apply, h₂, h₁₂, map_id, map_id_zero]
        simp)
    (by
      refine LinearMap.ext fun x => ?_
      change (map (MonoidHom.id G) i₁ n).hom ((map (MonoidHom.id G) p₁ n).hom x)
        + (map (MonoidHom.id G) i₂ n).hom ((map (MonoidHom.id G) p₂ n).hom x) = x
      rw [map_id_comp_apply, map_id_comp_apply, ← LinearMap.add_apply, ← ModuleCat.hom_add,
        ← map_id_add, ht, map_id]
      rfl)

/-- **Homology of a direct sum of copies of a representation.** If `P` is the direct sum of
copies of `A` indexed by a finite type `ι`, with inclusions `i j` and projections `p j`, then
`Hₙ(G, P)` is the direct sum of copies of `Hₙ(G, A)` indexed by `ι`. -/
noncomputable def piEquiv {ι : Type*} [Fintype ι] {A P : Rep.{u} k G} (i : ι → (A ⟶ P))
    (p : ι → (P ⟶ A)) (h₁ : ∀ j, i j ≫ p j = 𝟙 A) (h₀ : ∀ j l, j ≠ l → i j ≫ p l = 0)
    (ht : ∑ j, p j ≫ i j = 𝟙 P) (n : ℕ) :
    groupHomology P n ≃ₗ[k] (ι → groupHomology A n) :=
  LinearEquiv.ofLinearMap
    (LinearMap.pi fun j => (map (MonoidHom.id G) (p j) n).hom)
    (∑ j, (map (MonoidHom.id G) (i j) n).hom ∘ₗ LinearMap.proj j)
    (by
      refine LinearMap.ext fun y => funext fun l => ?_
      change (map (MonoidHom.id G) (p l) n).hom
        ((∑ j, (map (MonoidHom.id G) (i j) n).hom ∘ₗ LinearMap.proj j) y) = y l
      rw [LinearMap.sum_apply, map_sum, Finset.sum_eq_single l]
      · change (map (MonoidHom.id G) (p l) n).hom ((map (MonoidHom.id G) (i l) n).hom (y l)) = y l
        rw [map_id_comp_apply, h₁, map_id]
        rfl
      · intro j _ hj
        change (map (MonoidHom.id G) (p l) n).hom ((map (MonoidHom.id G) (i j) n).hom (y j)) = 0
        rw [map_id_comp_apply, h₀ j l hj, map_id_zero]
        rfl
      · intro h
        exact absurd (Finset.mem_univ l) h)
    (by
      refine LinearMap.ext fun x => ?_
      change (∑ j, (map (MonoidHom.id G) (i j) n).hom ∘ₗ LinearMap.proj j)
        (fun j => (map (MonoidHom.id G) (p j) n).hom x) = x
      rw [LinearMap.sum_apply]
      have h : ∀ j, ((map (MonoidHom.id G) (i j) n).hom ∘ₗ LinearMap.proj j)
          (fun j => (map (MonoidHom.id G) (p j) n).hom x)
          = (map (MonoidHom.id G) (p j ≫ i j) n).hom x := fun j => map_id_comp_apply _ _ _ _
      rw [Finset.sum_congr rfl fun j _ => h j, ← LinearMap.sum_apply, ← ModuleCat.hom_sum,
        ← map_id_sum, ht, map_id]
      rfl)

end groupHomology
