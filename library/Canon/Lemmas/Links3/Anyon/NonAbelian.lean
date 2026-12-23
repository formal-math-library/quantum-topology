import Canon.AlgebraicTopology.TQFT.TopologicalOrder.Anyon.NonAbelianStatistics
import Canon.Lemmas.BraidRep.HomRep
import Canon.Lemmas.Links3.Anyon.Braiding

/-!
# Exchanges of three anyons

In a braided monoidal category the two exchanges of neighbours among three copies of `X` agree
exactly when neighbouring exchanges agree on all tensor powers of `X`.  In a semisimple category
this decides whether the braids act by commuting operators on the spaces `Hom(X^{⊗n}, t)` and
`Hom(t, X^{⊗n})` with `t` simple.
-/

namespace Published3.Anyon

open CategoryTheory MonoidalCategory BraidRep TensorCat

universe v u

section Exchanges

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- If the two exchanges of three copies of `X` agree, so do the first two exchanges of neighbours
on `X ⊗ (X ⊗ (X ⊗ Y))`. -/
theorem braidFirst_eq {X : C}
    (h : (β_ X X).hom ▷ X = (α_ X X X).hom ≫ X ◁ (β_ X X).hom ≫ (α_ X X X).inv) (Y : C) :
    (braidFirst X (X ⊗ Y)).hom = X ◁ (braidFirst X Y).hom := by
  have h1 : (braidFirst X (X ⊗ Y)).hom = (α_ X X (X ⊗ Y)).inv ≫ (α_ (X ⊗ X) X Y).inv ≫
      (β_ X X).hom ▷ X ▷ Y ≫ (α_ (X ⊗ X) X Y).hom ≫ (α_ X X (X ⊗ Y)).hom := by
    rw [braidFirst_hom]
    monoidal
  rw [h1, h, braidFirst_hom]
  monoidal

/-- If the two exchanges of three copies of `X` agree, so do the last two exchanges of neighbours on
`((Y ⊗ X) ⊗ X) ⊗ X`. -/
theorem crossing_eq {X : C}
    (h : (β_ X X).hom ▷ X = (α_ X X X).hom ≫ X ◁ (β_ X X).hom ≫ (α_ X X X).inv) (Y : C) :
    ((α_ Y X X).hom ≫ Y ◁ (β_ X X).hom ≫ (α_ Y X X).inv) ▷ X =
      (α_ (Y ⊗ X) X X).hom ≫ (Y ⊗ X) ◁ (β_ X X).hom ≫ (α_ (Y ⊗ X) X X).inv := by
  have h1 : ((α_ Y X X).hom ≫ Y ◁ (β_ X X).hom ≫ (α_ Y X X).inv) ▷ X =
      (α_ Y X X).hom ▷ X ≫ (α_ Y (X ⊗ X) X).hom ≫ Y ◁ (β_ X X).hom ▷ X ≫
        (α_ Y (X ⊗ X) X).inv ≫ (α_ Y X X).inv ▷ X := by monoidal
  rw [h1, h]
  monoidal

/-- If the last two exchanges of neighbours agree on `((𝟙 ⊗ X) ⊗ X) ⊗ X`, so do the two exchanges of
three copies of `X`. -/
theorem braiding_eq_of_crossing_eq {X : C}
    (h : ((α_ (𝟙_ C) X X).hom ≫ 𝟙_ C ◁ (β_ X X).hom ≫ (α_ (𝟙_ C) X X).inv) ▷ X =
      (α_ (𝟙_ C ⊗ X) X X).hom ≫ (𝟙_ C ⊗ X) ◁ (β_ X X).hom ≫ (α_ (𝟙_ C ⊗ X) X X).inv) :
    (β_ X X).hom ▷ X = (α_ X X X).hom ≫ X ◁ (β_ X X).hom ≫ (α_ X X X).inv := by
  have h1 : (β_ X X).hom ▷ X = ((λ_ X).inv ▷ X ▷ X) ≫
      (((α_ (𝟙_ C) X X).hom ≫ 𝟙_ C ◁ (β_ X X).hom ≫ (α_ (𝟙_ C) X X).inv) ▷ X) ≫
        ((λ_ X).hom ▷ X ▷ X) := by monoidal
  rw [h1, h]
  monoidal

/-- If the two exchanges of three copies of `X` agree, so do all neighbouring exchanges on the
tensor powers of `X`. -/
theorem gen_eq_gen {X : C}
    (h : (β_ X X).hom ▷ X = (α_ X X X).hom ≫ X ◁ (β_ X X).hom ≫ (α_ X X X).inv) :
    ∀ (n : ℕ) (i j : Fin n), (i : ℕ) + 1 = j → gen X n i = gen X n j
  | 0, i, _, _ => i.elim0
  | n + 1, i, j, hij => by
    induction j using Fin.cases with
    | zero => exact absurd hij (Nat.succ_ne_zero _)
    | succ j =>
      induction i using Fin.cases with
      | zero =>
        obtain _ | n := n
        · exact j.elim0
        · obtain rfl : j = 0 := Fin.ext (by simpa using hij.symm)
          exact Iso.ext (braidFirst_eq h (BraidRep.tensorPow X n))
      | succ i =>
        exact congrArg (fun u : Aut (BraidRep.tensorPow X (n + 1)) => whiskerLeftIso X u)
          (gen_eq_gen h n i j (by simpa using hij))

/-- The two exchanges of three copies of `X` agree when they act alike on `X^{⊗3}`. -/
theorem braiding_eq_of_rep_eq {X : C}
    (h : rep X 3 (Braid.BraidGroup.σ (n := 3) (0 : Fin 2)) =
      rep X 3 (Braid.BraidGroup.σ (n := 3) (1 : Fin 2))) :
    (β_ X X).hom ▷ X = (α_ X X X).hom ≫ X ◁ (β_ X X).hom ≫ (α_ X X X).inv := by
  have h0 := tensorPowThreeIso_hom_rep_σ_zero X
  rw [h, tensorPowThreeIso_hom_rep_σ_one] at h0
  exact ((cancel_mono (tensorPowThreeIso X).hom).1 h0).symm

/-- If the two exchanges of three copies of `X` agree, so do the neighbouring crossings of the
tensor powers that are bracketed to the left. -/
theorem braidAt_eq_braidAt {X : C}
    (h : (β_ X X).hom ▷ X = (α_ X X X).hom ≫ X ◁ (β_ X X).hom ≫ (α_ X X X).inv) :
    ∀ n i : ℕ, i + 3 ≤ n → (braidAt (β_ X X) n i).hom = (braidAt (β_ X X) n (i + 1)).hom
  | 0, _, h' => by omega
  | 1, _, h' => by omega
  | n + 2, i, h' => by
    by_cases hin : i + 1 = n
    · subst hin
      rw [braidAt_hom_of_ne _ (i + 1) i (by omega), braidAt_hom_top _ (i + 1), braidAt_hom_top _ i]
      exact crossing_eq h (MonoidalCategory.tensorPow X i)
    · rw [braidAt_hom_of_ne _ n i (by omega), braidAt_hom_of_ne _ n (i + 1) hin,
        braidAt_eq_braidAt h (n + 1) i (by omega)]

end Exchanges

section Semisimple

variable {C : Type u} [Category.{v} C] [Preadditive C] [IsSemisimple C]

/-- In a semisimple category two different morphisms differ after a morphism to a simple object. -/
theorem exists_simple_comp_ne {X Y : C} {f g : X ⟶ Y} (h : f ≠ g) :
    ∃ (t : C) (p : Y ⟶ t), Simple t ∧ f ≫ p ≠ g ≫ p := by
  obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := IsSemisimple.isSemisimpleObject Y
  by_contra! h1
  refine h ((cancel_mono e.hom).1 (hb.isLimit.hom_ext fun j => ?_))
  have h2 := h1 (S j.as) (e.hom ≫ b.π j.as) (hS _)
  simpa using h2

/-- In a semisimple category two different morphisms differ after a morphism from a simple object.
-/
theorem exists_simple_ne_comp {X Y : C} {f g : X ⟶ Y} (h : f ≠ g) :
    ∃ (t : C) (i : t ⟶ X), Simple t ∧ i ≫ f ≠ i ≫ g := by
  obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := IsSemisimple.isSemisimpleObject X
  by_contra! h1
  refine h ((cancel_epi e.inv).1 (hb.isColimit.hom_ext fun j => ?_))
  have h2 := h1 (S j.as) (b.ι j.as ≫ e.inv) (hS _)
  simpa using h2

end Semisimple

section Agreement

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C]

/-- In a semisimple category two braids act on some space `Hom(X^{⊗n}, t)`, with `t` simple, by
operators that do not commute exactly when the two exchanges of three copies of `X` differ. -/
theorem exists_not_commute_iff [IsSemisimple C] (X : C) :
    (∃ (n : ℕ) (t : C) (b b' : Braid.BraidGroup n), Simple t ∧
        ¬ Commute (homTensorPowRep ℂ X t n b) (homTensorPowRep ℂ X t n b')) ↔
      (β_ X X).hom ▷ X ≠ (α_ X X X).hom ≫ X ◁ (β_ X X).hom ≫ (α_ X X X).inv := by
  constructor
  · rintro ⟨n, t, b, b', -, h⟩ h1
    refine h (commute_homTensorPowRep_of_forall_eq (fun i j hij => ?_) b b')
    obtain _ | n := n
    · exact i.elim0
    · have e : rep X (n + 1) (Braid.BraidGroup.σ i) = rep X (n + 1) (Braid.BraidGroup.σ j) := by
        rw [rep_σ, rep_σ, gen_eq_gen h1 n i j hij]
      exact congrArg (fun u : Aut (BraidRep.tensorPow X (n + 1)) => Linear.leftComp ℂ t u.inv) e
  · intro h
    have h1 : (rep X 3 (Braid.BraidGroup.σ (n := 3) (0 : Fin 2))).inv ≠
        (rep X 3 (Braid.BraidGroup.σ (n := 3) (1 : Fin 2))).inv := fun h1 =>
      h (braiding_eq_of_rep_eq (Iso.ext_inv h1))
    obtain ⟨t, p, ht, hp⟩ := exists_simple_comp_ne h1
    exact ⟨3, t, _, _, ht, fun h2 => hp (LinearMap.congr_fun
      (homTensorPowRep_σ_eq_of_commute (n := 3) (i := (0 : Fin 2)) (j := (1 : Fin 2)) rfl h2) p)⟩

/-- The generators of the braid group act on `Hom(t, X^{⊗n})` by composition with the crossings. -/
theorem braidGroupStatistics_sigma_apply (X t : C) (n : ℕ) (i : Fin (n - 1))
    (f : anyonSpace X t n) :
    braidGroupStatistics X t n (BraidGroup.sigma i) f = f ≫ (braidAt (β_ X X) n i).hom := by
  rw [braidGroupStatistics_sigma]
  simp only [braidStatistics, braidRep, FreeGroup.lift_apply_of, Linear.homCongr_apply,
    Iso.refl_inv, Category.id_comp]

/-- In a semisimple category a simple object is a non-abelian anyon exactly when the two exchanges
of three copies of it differ. -/
theorem isNonAbelianAnyon_iff [IsSemisimple C] (X : C) [Simple X] :
    IsNonAbelianAnyon X ↔
      (β_ X X).hom ▷ X ≠ (α_ X X X).hom ≫ X ◁ (β_ X X).hom ≫ (α_ X X X).inv := by
  constructor
  · rintro ⟨n, t, -, g, g', h⟩ h1
    let φ := braidGroupStatistics X t n
    have hs {i j : Fin (n - 1)} (hij : (i : ℕ) < j) :
        φ (BraidGroup.sigma i) * φ (BraidGroup.sigma j) =
          φ (BraidGroup.sigma j) * φ (BraidGroup.sigma i) := by
      ext f
      simp only [φ, LinearEquiv.mul_apply, braidGroupStatistics_sigma_apply, Category.assoc]
      obtain h2 | h2 : (i : ℕ) + 1 = j ∨ (i : ℕ) + 2 ≤ j := by omega
      · rw [braidAt_eq_braidAt h1 n i (by omega), h2]
      · rw [braidAt_far_comm _ n i j h2 (by omega)]
    have h2 (i j : Fin (n - 1)) : φ (BraidGroup.sigma i) * φ (BraidGroup.sigma j) =
        φ (BraidGroup.sigma j) * φ (BraidGroup.sigma i) := by
      obtain hij | hij | hij := lt_trichotomy i j
      · exact hs hij
      · rw [hij]
      · exact (hs hij).symm
    have h3 (i : Fin (n - 1)) : φ g ∈ Subgroup.centralizer {φ (BraidGroup.sigma i)} :=
      braidGroup_map_mem_of_sigma φ _ (fun j => Subgroup.mem_centralizer_singleton_iff.2 (h2 j i)) g
    have h4 : φ g' ∈ Subgroup.centralizer {φ g} :=
      braidGroup_map_mem_of_sigma φ _ (fun i => Subgroup.mem_centralizer_singleton_iff.2
        (Subgroup.mem_centralizer_singleton_iff.1 (h3 i)).symm) g'
    exact h (Subgroup.mem_centralizer_singleton_iff.1 h4).symm
  · intro h
    have h1 : (braidAt (β_ X X) 3 0).hom ≠ (braidAt (β_ X X) 3 1).hom := fun h1 =>
      h (braiding_eq_of_crossing_eq h1)
    obtain ⟨t, f, ht, hf⟩ := exists_simple_ne_comp h1
    refine ⟨3, t, ht, BraidGroup.sigma (n := 3) (0 : Fin 2), BraidGroup.sigma (n := 3) (1 : Fin 2),
      fun h2 => hf ?_⟩
    have h3 : braidGroupStatistics X t 3 (BraidGroup.sigma (n := 3) (0 : Fin 2)) =
        braidGroupStatistics X t 3 (BraidGroup.sigma (n := 3) (1 : Fin 2)) := by
      refine eq_of_commute_of_braid h2 ?_
      ext f
      simp only [LinearEquiv.mul_apply, braidGroupStatistics_sigma_apply, Category.assoc]
      exact congrArg (f ≫ ·)
        (braidAt_braid_of_yangBaxter _ (BraidedCategory.yang_baxter X X X) 3 0 le_rfl)
    have h4 := LinearEquiv.congr_fun h3 f
    rwa [braidGroupStatistics_sigma_apply, braidGroupStatistics_sigma_apply] at h4

end Agreement

end Published3.Anyon
