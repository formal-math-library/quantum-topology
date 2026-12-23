import Canon.Lemmas.DrinfeldCategory.Hexagon
import Canon.Other.Proofs.FiniteType.DrinfeldQuantization.Braided

/-!
# The constraints on topologically free modules

An official topologically free module of a Lie algebra `g` is also a module of the proofs, with the
same tensor products. A series `Φ` in `U(g)^{⊗3}[[ℏ]]` and an invariant tensor `t` act on them in
the same way, so the associativity constraint of `Φ` and the braiding of `t` have the same series,
and the hexagon identities say the same.

## Main definitions

* `Published2.Links.TopologicallyFree.ofOfficial`: an official module as a module of the proofs.
* `Published2.Links.TopologicallyFree.functor`: the same for morphisms.

## Main results

* `Published2.Links.TopologicallyFree.associatorSeries_ofOfficial`,
  `Published2.Links.TopologicallyFree.braidingSeries_ofOfficial`: the constraints.
* `Published2.Links.TopologicallyFree.hexagon_forward_ofOfficial_iff`,
  `Published2.Links.TopologicallyFree.hexagon_reverse_ofOfficial_iff`: the hexagon identities.
-/

universe u

open CategoryTheory TopologicallyFreeLieModule
open Canon.FiniteType (TopologicallyFreeModule EnvelopingPower)
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Published2.Links.TopologicallyFree

variable {k : Type u} [CommRing k] {g : Type u} [LieRing g] [LieAlgebra k g]

/-- An official module as a module of the proofs: the same `V` and the same action. -/
noncomputable abbrev ofOfficial (X : TopologicallyFreeLieModule k g) :
    TopologicallyFreeModule k g :=
  ⟨X.V, X.ρ⟩

/-- The morphisms of official modules as morphisms of the proofs: the same series. -/
noncomputable def functor : TopologicallyFreeLieModule k g ⥤ TopologicallyFreeModule k g where
  obj := ofOfficial
  map f := ⟨f.1, f.2⟩

/-- The tensor products are the same. -/
theorem ofOfficial_tensorObj (X Y : TopologicallyFreeLieModule k g) :
    ofOfficial (tensorObj X Y) = (ofOfficial X).tensor (ofOfficial Y) := by
  change TopologicallyFreeModule.mk (X.V ⊗[k] Y.V) _ = TopologicallyFreeModule.mk (X.V ⊗[k] Y.V) _
  exact congrArg _ (LieHom.ext fun x => tensorObj_ρ_apply X Y x)

/-- The unit objects are the same. -/
theorem ofOfficial_unit : ofOfficial (unit k g) = TopologicallyFreeModule.unit k g := by
  change TopologicallyFreeModule.mk k _ = TopologicallyFreeModule.mk k _
  exact congrArg _ (LieHom.ext fun x => unit_ρ_apply x)

section Action

variable (X Y Z : TopologicallyFreeLieModule k g)

/-- The two actions of `U(g) ⊗ U(g)` on `(V ⊗ W)[[ℏ]]` are equal. -/
theorem pairAction_ofOfficial : (ofOfficial X).pairAction (ofOfficial Y) = act₂ X Y := by
  refine UniversalEnvelopingAlgebra.tensorPower_algHom_ext fun i x => ?_
  refine (EnvelopingPower.lift_leg _ _ i x).trans ?_
  fin_cases i
  · exact (act₂_legι_zero X Y x).symm
  · exact (act₂_legι_one X Y x).symm

/-- The action of `U(g)^{⊗3}` on `((U ⊗ V) ⊗ W)[[ℏ]]` in the proofs is the official action on `(U ⊗
(V ⊗ W))[[ℏ]]`. -/
theorem assoc_comp_tripleAction (a : EnvelopingPower k g 3) :
    FormalHom.comp (FormalHom.const (TensorProduct.assoc k X.V Y.V Z.V).toLinearMap)
        (FormalHom.ofSeries ((ofOfficial X).tripleAction (ofOfficial Y) (ofOfficial Z) a)) =
      FormalHom.comp (FormalHom.ofSeries (act₃ X Y Z a))
        (FormalHom.const (TensorProduct.assoc k X.V Y.V Z.V).toLinearMap) := by
  refine UniversalEnvelopingAlgebra.tensorPower_algHom_mem
    (((ofOfficial X).tripleAction (ofOfficial Y) (ofOfficial Z)).prod (act₃ X Y Z))
    (FormalHom.intertwiner (FormalHom.const (TensorProduct.assoc k X.V Y.V Z.V).toLinearMap))
    (fun i x => ?_) a
  rw [AlgHom.prod_apply, FormalHom.mem_intertwiner]
  have h : (ofOfficial X).tripleAction (ofOfficial Y) (ofOfficial Z)
      (UniversalEnvelopingAlgebra.legι k g 3 i x) =
        (ofOfficial X).tripleLegs (ofOfficial Y) (ofOfficial Z) i x :=
    EnvelopingPower.lift_leg _ _ i x
  rw [h]
  fin_cases i
  · have h := FormalHom.assoc_intertwines (X.ρ x) (0 : PowerSeries (Module.End k Y.V))
      (0 : PowerSeries (Module.End k Z.V))
    simp only [map_zero, add_zero] at h
    exact h.trans (by rw [← act₃_legι_zero]; rfl)
  · have h := FormalHom.assoc_intertwines (0 : PowerSeries (Module.End k X.V)) (Y.ρ x)
      (0 : PowerSeries (Module.End k Z.V))
    simp only [map_zero, add_zero, zero_add] at h
    exact h.trans (by rw [← act₃_legι_one]; rfl)
  · have h := FormalHom.assoc_intertwines (0 : PowerSeries (Module.End k X.V))
      (0 : PowerSeries (Module.End k Y.V)) (Z.ρ x)
    simp only [map_zero, zero_add] at h
    exact h.trans (by rw [← act₃_legι_two]; rfl)

/-- The series `exp (ℏ t / 2)` are equal. -/
theorem expHalf_eq_halfExp [Algebra ℚ k] (t : g ⊗[k] g) :
    UniversalEnvelopingAlgebra.expHalf k g t = Canon.FiniteType.halfExp t := by
  refine PowerSeries.ext fun n => ?_
  rw [UniversalEnvelopingAlgebra.expHalf, Canon.FiniteType.halfExp, PowerSeries.coeff_mk,
    PowerSeries.coeff_mk, one_div, inv_pow, mul_inv, div_eq_mul_inv]
  rfl

/-- The associativity constraint of an invertible invariant series has the same series. -/
theorem associatorSeries_ofOfficial {Φ : PowerSeries (EnvelopingPower k g 3)} (h₁ : IsUnit Φ)
    (h₂ : ∀ n, PowerSeries.coeff n Φ ∈ UniversalEnvelopingAlgebra.invariants k g 3) :
    (ofOfficial X).associatorSeries (ofOfficial Y) (ofOfficial Z) Φ = assocSeries Φ X Y Z := by
  rw [assocSeries_of_isUnit h₁ h₂]
  refine Eq.trans ?_ (FormalHom.comp_ofSeries_extend (assoc_comp_tripleAction X Y Z) Φ)
  rw [FormalHom.const_comp]
  funext N
  exact congrArg (TensorProduct.assoc k X.V Y.V Z.V).toLinearMap.comp
    (PowerSeries.coeff_extend _ Φ N).symm

/-- The braiding of an invariant tensor has the same series. -/
theorem braidingSeries_ofOfficial [Algebra ℚ k] {t : g ⊗[k] g} (ht : ∀ x : g, ⁅x, t⁆ = 0) :
    (ofOfficial X).braidingSeries (ofOfficial Y) (Canon.FiniteType.halfExp t) =
      braidSeries t X Y := by
  rw [braidSeries, braidTensor_of_invariant ht, expHalf_eq_halfExp, FormalHom.const_comp]
  funext N
  refine congrArg (TensorProduct.comm k X.V Y.V).toLinearMap.comp
    (Eq.trans ?_ (PowerSeries.coeff_extend _ _ N).symm)
  rw [TopologicallyFreeModule.actSeries, pairAction_ofOfficial]
  rfl

end Action

section Equal

variable {X Y Z : TopologicallyFreeLieModule k g} {X' Y' Z' : TopologicallyFreeModule k g}

/-- The associativity constraint for modules of the proofs equal to official ones. -/
theorem associatorSeries_heq {Φ : PowerSeries (EnvelopingPower k g 3)} (h₁ : IsUnit Φ)
    (h₂ : ∀ n, PowerSeries.coeff n Φ ∈ UniversalEnvelopingAlgebra.invariants k g 3)
    (hX : ofOfficial X = X') (hY : ofOfficial Y = Y') (hZ : ofOfficial Z = Z') :
    HEq (X'.associatorSeries Y' Z' Φ) (assocSeries Φ X Y Z) := by
  subst hX hY hZ
  exact heq_of_eq (associatorSeries_ofOfficial X Y Z h₁ h₂)

/-- The braiding for modules of the proofs equal to official ones. -/
theorem braidingSeries_heq [Algebra ℚ k] {t : g ⊗[k] g} (ht : ∀ x : g, ⁅x, t⁆ = 0)
    (hX : ofOfficial X = X') (hY : ofOfficial Y = Y') :
    HEq (X'.braidingSeries Y' (Canon.FiniteType.halfExp t)) (braidSeries t X Y) := by
  subst hX hY
  exact heq_of_eq (braidingSeries_ofOfficial X Y ht)

/-- An isomorphism of official modules gives one of the modules of the proofs. -/
theorem exists_iso (hX : ofOfficial X = X') (hY : ofOfficial Y = Y') (e : X ≅ Y) :
    ∃ i : X' ≅ Y', HEq i.hom.series e.hom.1 := by
  subst hX hY
  exact ⟨functor.mapIso e, HEq.rfl⟩

/-- The series of the inverse of an isomorphism. -/
theorem inv_series_eq (i : X' ≅ Y') {s : ℕ → Y'.space →ₗ[k] X'.space}
    (h : FormalHom.comp i.hom.series s = FormalHom.const LinearMap.id) : i.inv.series = s := by
  have h' : FormalHom.comp i.inv.series i.hom.series = FormalHom.const LinearMap.id :=
    congrArg TopologicallyFreeModule.Hom.series i.hom_inv_id
  rw [← FormalHom.comp_const_id i.inv.series, ← h, ← FormalHom.comp_assoc, h',
    FormalHom.const_id_comp]

end Equal

section Hexagon

variable [Algebra ℚ k] {t : g ⊗[k] g} (ht : ∀ x : g, ⁅x, t⁆ = 0)
  {Φ : PowerSeries (EnvelopingPower k g 3)} (h₁ : IsUnit Φ)
  (h₂ : ∀ n, PowerSeries.coeff n Φ ∈ UniversalEnvelopingAlgebra.invariants k g 3)
  {α : ∀ X Y Z : TopologicallyFreeModule k g, (X.tensor Y).tensor Z ≅ X.tensor (Y.tensor Z)}
  (hα : ∀ X Y Z, (α X Y Z).hom.series = X.associatorSeries Y Z Φ)
  {c : ∀ X Y : TopologicallyFreeModule k g, X.tensor Y ≅ Y.tensor X}
  (hc : ∀ X Y, (c X Y).hom.series = X.braidingSeries Y (Canon.FiniteType.halfExp t))
  (X Y Z : TopologicallyFreeLieModule k g)

include ht h₁ h₂ hα hc

/-- The first hexagon identity holds for official modules exactly when it holds for them as modules
of the proofs. -/
theorem hexagon_forward_ofOfficial_iff :
    (α (ofOfficial X) (ofOfficial Y) (ofOfficial Z)).hom ≫
          (c (ofOfficial X) ((ofOfficial Y).tensor (ofOfficial Z))).hom ≫
            (α (ofOfficial Y) (ofOfficial Z) (ofOfficial X)).hom =
        TopologicallyFreeModule.whiskerRight (c (ofOfficial X) (ofOfficial Y)).hom (ofOfficial Z) ≫
          (α (ofOfficial Y) (ofOfficial X) (ofOfficial Z)).hom ≫
            TopologicallyFreeModule.whiskerLeft (ofOfficial Y)
              (c (ofOfficial X) (ofOfficial Z)).hom ↔
      FormalHom.comp (FormalHom.comp (assocSeries Φ Y Z X) (braidSeries t X (tensorObj Y Z)))
          (assocSeries Φ X Y Z) =
        FormalHom.comp
          (FormalHom.comp (FormalHom.lTensor Y.V (braidSeries t X Z)) (assocSeries Φ Y X Z))
          (FormalHom.rTensor Z.V (braidSeries t X Y)) := by
  have h : (c (ofOfficial X) ((ofOfficial Y).tensor (ofOfficial Z))).hom.series =
      braidSeries t X (tensorObj Y Z) :=
    (hc _ _).trans (eq_of_heq (braidingSeries_heq ht rfl (ofOfficial_tensorObj Y Z)))
  rw [← associatorSeries_ofOfficial X Y Z h₁ h₂, ← associatorSeries_ofOfficial Y Z X h₁ h₂,
    ← associatorSeries_ofOfficial Y X Z h₁ h₂, ← braidingSeries_ofOfficial X Y ht,
    ← braidingSeries_ofOfficial X Z ht, ← hα, ← hα, ← hα, ← hc, ← hc, ← h]
  exact ⟨congrArg TopologicallyFreeModule.Hom.series, fun h => TopologicallyFreeModule.hom_ext h⟩

/-- The second hexagon identity holds for official modules exactly when it holds for them as modules
of the proofs. -/
theorem hexagon_reverse_ofOfficial_iff :
    (α (ofOfficial X) (ofOfficial Y) (ofOfficial Z)).inv ≫
          (c ((ofOfficial X).tensor (ofOfficial Y)) (ofOfficial Z)).hom ≫
            (α (ofOfficial Z) (ofOfficial X) (ofOfficial Y)).inv =
        TopologicallyFreeModule.whiskerLeft (ofOfficial X) (c (ofOfficial Y) (ofOfficial Z)).hom ≫
          (α (ofOfficial X) (ofOfficial Z) (ofOfficial Y)).inv ≫
            TopologicallyFreeModule.whiskerRight (c (ofOfficial X) (ofOfficial Z)).hom
              (ofOfficial Y) ↔
      FormalHom.comp (FormalHom.comp (assocInvSeries Φ Z X Y) (braidSeries t (tensorObj X Y) Z))
          (assocInvSeries Φ X Y Z) =
        FormalHom.comp
          (FormalHom.comp (FormalHom.rTensor Y.V (braidSeries t X Z)) (assocInvSeries Φ X Z Y))
          (FormalHom.lTensor X.V (braidSeries t Y Z)) := by
  have h : (c ((ofOfficial X).tensor (ofOfficial Y)) (ofOfficial Z)).hom.series =
      braidSeries t (tensorObj X Y) Z :=
    (hc _ _).trans (eq_of_heq (braidingSeries_heq ht (ofOfficial_tensorObj X Y) rfl))
  have hi : ∀ X Y Z : TopologicallyFreeLieModule k g, assocInvSeries Φ X Y Z =
      (α (ofOfficial X) (ofOfficial Y) (ofOfficial Z)).inv.series := fun X Y Z =>
    (inv_series_eq _ (by
      rw [hα, associatorSeries_ofOfficial X Y Z h₁ h₂]
      exact assocSeries_comp_assocInvSeries Φ X Y Z)).symm
  rw [hi, hi, hi, ← braidingSeries_ofOfficial Y Z ht, ← braidingSeries_ofOfficial X Z ht, ← hc,
    ← hc, ← h]
  exact ⟨congrArg TopologicallyFreeModule.Hom.series, fun h => TopologicallyFreeModule.hom_ext h⟩

end Hexagon

end Published2.Links.TopologicallyFree
