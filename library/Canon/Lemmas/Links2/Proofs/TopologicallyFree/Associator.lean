import Canon.DrinfeldCategory.Associator
import Canon.Lemmas.DrinfeldCategory.Regular
import Canon.Lemmas.DrinfeldCategory.Structures
import Canon.Lemmas.Links2.Proofs.TopologicallyFree.Braiding
import Canon.Lemmas.Links2.Proofs.TopologicallyFree.Constraints
import Canon.Other.Proofs.FiniteType.DrinfeldQuantization

/-!
# Drinfeld associators of a symmetric invariant tensor

Over a field of characteristic zero the proofs and the official library each say when a series `Φ`
in `U(g)^{⊗3}[[ℏ]]` is a Drinfeld associator of a symmetric invariant tensor `t` of a Lie algebra
`g`. The two notions agree. The conditions on the coefficients of `Φ` and the pentagon relation are
the same, and a braided monoidal structure given by `Φ` and `t` on one of the two categories of
topologically free modules gives one on the other.

## Main result

* `Published2.Links.TopologicallyFree.isDrinfeldAssociator_iff`: the Drinfeld associators.
-/

universe u

open CategoryTheory TopologicallyFreeLieModule
open Canon.FiniteType (TopologicallyFreeModule EnvelopingPower)
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Published2.Links.TopologicallyFree

section Leg

variable {k : Type*} [CommRing k] {g : Type*} [LieRing g] [LieAlgebra k g]

/-- The invariants of the diagonal adjoint action are the same. -/
theorem isInvariant_iff {n : ℕ} {u : EnvelopingPower k g n} :
    EnvelopingPower.IsInvariant u ↔ u ∈ UniversalEnvelopingAlgebra.invariants k g n := by
  rw [UniversalEnvelopingAlgebra.invariants, Subalgebra.mem_centralizer_iff, Set.forall_mem_range]
  refine forall_congr' fun x => ?_
  rw [UniversalEnvelopingAlgebra.diag, UniversalEnvelopingAlgebra.legSum_apply]
  rfl

/-- The homomorphisms of a map of legs are the same. -/
theorem legMap_eq_tensorPowerMap {m n : ℕ} (f : Fin n → Option (Fin m)) :
    EnvelopingPower.legMap f = UniversalEnvelopingAlgebra.tensorPowerMap k g f := by
  refine UniversalEnvelopingAlgebra.tensorPower_algHom_ext fun i x => ?_
  rw [UniversalEnvelopingAlgebra.tensorPowerMap_apply_legι]
  exact (EnvelopingPower.lift_leg _ _ i x).trans (EnvelopingPower.legFibre_apply f i x)

/-- The tensors placed in two legs are the same. -/
theorem placeTwo_eq_legPair (n : ℕ) (i j : Fin n) :
    EnvelopingPower.placeTwo i j = UniversalEnvelopingAlgebra.legPair k g n i j :=
  TensorProduct.ext' fun x y => (UniversalEnvelopingAlgebra.legPair_tmul k g n i j x y).symm

/-- The pentagon relations are the same. -/
theorem pentagon_iff {Φ : PowerSeries (EnvelopingPower k g 3)} :
    Canon.FiniteType.legMapSeries ![none, some 0, some 1, some 2] Φ *
          Canon.FiniteType.legMapSeries ![some 0, some 1, some 1, some 2] Φ *
          Canon.FiniteType.legMapSeries ![some 0, some 1, some 2, none] Φ =
        Canon.FiniteType.legMapSeries ![some 0, some 1, some 2, some 2] Φ *
          Canon.FiniteType.legMapSeries ![some 0, some 0, some 1, some 2] Φ ↔
      PowerSeries.map (UniversalEnvelopingAlgebra.legs k g (Fin.succEmb 3)).toRingHom Φ *
          PowerSeries.map (UniversalEnvelopingAlgebra.comulAt k g 1).toRingHom Φ *
          PowerSeries.map (UniversalEnvelopingAlgebra.legs k g Fin.castSuccEmb).toRingHom Φ =
        PowerSeries.map (UniversalEnvelopingAlgebra.comulAt k g 2).toRingHom Φ *
          PowerSeries.map (UniversalEnvelopingAlgebra.comulAt k g 0).toRingHom Φ := by
  have h : ∀ f : Fin 4 → Option (Fin 3), Canon.FiniteType.legMapSeries f Φ =
      PowerSeries.map (UniversalEnvelopingAlgebra.tensorPowerMap k g f).toRingHom Φ := fun f => by
    rw [← legMap_eq_tensorPowerMap]
    rfl
  have h₁ : UniversalEnvelopingAlgebra.legs k g (Fin.succEmb 3) =
      UniversalEnvelopingAlgebra.tensorPowerMap k g ![none, some 0, some 1, some 2] :=
    UniversalEnvelopingAlgebra.legs_eq_pull k g _ _ (by decide)
  have h₂ : UniversalEnvelopingAlgebra.legs k g Fin.castSuccEmb =
      UniversalEnvelopingAlgebra.tensorPowerMap k g ![some 0, some 1, some 2, none] :=
    UniversalEnvelopingAlgebra.legs_eq_pull k g _ _ (by decide)
  have h₃ : (fun a : Fin 4 => some ((0 : Fin 3).predAbove a)) =
      ![some 0, some 0, some 1, some 2] := by decide
  have h₄ : (fun a : Fin 4 => some ((1 : Fin 3).predAbove a)) =
      ![some 0, some 1, some 1, some 2] := by decide
  have h₅ : (fun a : Fin 4 => some ((2 : Fin 3).predAbove a)) =
      ![some 0, some 1, some 2, some 2] := by decide
  rw [h, h, h, h, h, h₁, h₂, UniversalEnvelopingAlgebra.comulAt,
    UniversalEnvelopingAlgebra.comulAt, UniversalEnvelopingAlgebra.comulAt, h₃, h₄, h₅]

end Leg

/-- A series is `1 + X² q` up to terms of order three exactly when its first three coefficients are
`1`, `0` and `q`. -/
theorem expansion_iff {A : Type*} [Ring A] {Φ : PowerSeries A} {q : A} :
    (∃ Ψ, Φ = 1 + PowerSeries.X ^ 2 * PowerSeries.C q + PowerSeries.X ^ 3 * Ψ) ↔
      PowerSeries.coeff 0 Φ = 1 ∧ PowerSeries.coeff 1 Φ = 0 ∧ PowerSeries.coeff 2 Φ = q := by
  constructor
  · rintro ⟨Ψ, rfl⟩
    simp [PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_one]
  · rintro ⟨h0, h1, h2⟩
    refine ⟨PowerSeries.mk fun n => PowerSeries.coeff (n + 3) Φ, PowerSeries.ext fun n => ?_⟩
    obtain _ | _ | _ | n := n <;>
      simp_all [PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_one]

variable {k : Type u} [Field k] {g : Type u} [LieRing g] [LieAlgebra k g]

/-- Over a field every module of the proofs is an official module. -/
theorem exists_ofOfficial (X : TopologicallyFreeModule k g) :
    ∃ Y : TopologicallyFreeLieModule k g, ofOfficial Y = X :=
  ⟨equiv ⟨X, inferInstance⟩, congrArg Subtype.val (equiv.symm_apply_apply ⟨X, inferInstance⟩)⟩

variable [CharZero k] {t : g ⊗[k] g} {Φ : PowerSeries (EnvelopingPower k g 3)}

/-- A braided monoidal structure of `Φ` and `t` on the category of the proofs gives one on the
official category. -/
theorem exists_braidedCategory_of_isBraidedMonoidalPair (ht : ∀ x : g, ⁅x, t⁆ = 0) (h₁ : IsUnit Φ)
    (h₂ : ∀ n, PowerSeries.coeff n Φ ∈ UniversalEnvelopingAlgebra.invariants k g 3)
    (hp : PowerSeries.map (UniversalEnvelopingAlgebra.legs k g (Fin.succEmb 3)).toRingHom Φ *
        PowerSeries.map (UniversalEnvelopingAlgebra.comulAt k g 1).toRingHom Φ *
        PowerSeries.map (UniversalEnvelopingAlgebra.legs k g Fin.castSuccEmb).toRingHom Φ =
      PowerSeries.map (UniversalEnvelopingAlgebra.comulAt k g 2).toRingHom Φ *
        PowerSeries.map (UniversalEnvelopingAlgebra.comulAt k g 0).toRingHom Φ)
    (h : Canon.FiniteType.IsBraidedMonoidalPair Φ (Canon.FiniteType.halfExp t)) :
    ∃ (M : MonoidalCategory (TopologicallyFreeLieModule k g))
      (B : @BraidedCategory (TopologicallyFreeLieModule k g) _ M),
      IsDrinfeldMonoidal k g Φ M ∧ ∀ X Y : TopologicallyFreeLieModule k g,
        HEq (@BraidedCategory.braiding (TopologicallyFreeLieModule k g) _ M B X Y).hom
          (braidHom k g t X Y) := by
  obtain ⟨α, c, M, B, hα, hc, hM, hB⟩ := h
  have htri := M.triangle
  obtain ⟨_, _⟩ := M
  subst hM
  have hβ : ∀ X Y, B.braiding X Y = c X Y := fun X Y => eq_of_heq (hB X Y)
  have hcounit : PowerSeries.map (UniversalEnvelopingAlgebra.counitAt k g 1).toRingHom Φ = 1 := by
    refine actSeries₂_regular_injective k g (Eq.trans ?_ (map_one _).symm)
    refine (triangle_assocSeries_iff h₁ h₂ _ _).1 ?_
    have h := (hα (ofOfficial (regular k g)) (TopologicallyFreeModule.unit k g)
      (ofOfficial (regular k g))).trans
        (eq_of_heq (associatorSeries_heq h₁ h₂ rfl ofOfficial_unit rfl))
    exact (congrArg (FormalHom.comp (FormalHom.lTensor (regular k g).V
      (FormalHom.const (TensorProduct.lid k (regular k g).V).toLinearMap))) h).symm.trans
        (congrArg TopologicallyFreeModule.Hom.series
          (htri (ofOfficial (regular k g)) (ofOfficial (regular k g))))
  let M := monoidalOfPentagon h₁ h₂ hp hcounit
  refine ⟨M, ?_, ⟨h₂, hp, hcounit, h₁, rfl⟩, ?_⟩
  · exact
    { braiding := fun X Y => braidIso t X Y
      braiding_naturality_right := fun X {_ _} f =>
        Subtype.ext (braidSeries_comp_lTensor t X f.2)
      braiding_naturality_left := fun f Z => Subtype.ext (braidSeries_comp_rTensor t f.2 Z)
      hexagon_forward := fun X Y Z => Subtype.ext <|
        (hexagon_forward_ofOfficial_iff ht h₁ h₂ hα hc X Y Z).1 <| by
          have h := B.hexagon_forward (ofOfficial X) (ofOfficial Y) (ofOfficial Z)
          simp only [hβ] at h
          exact h
      hexagon_reverse := fun X Y Z => Subtype.ext <|
        (hexagon_reverse_ofOfficial_iff ht h₁ h₂ hα hc X Y Z).1 <| by
          have h := B.hexagon_reverse (ofOfficial X) (ofOfficial Y) (ofOfficial Z)
          simp only [hβ] at h
          exact h }
  · exact fun _ _ => HEq.rfl

/-- A braided monoidal structure of `Φ` and `t` on the official category gives one on the category
of the proofs. -/
theorem isBraidedMonoidalPair_of_braidedCategory (ht : ∀ x : g, ⁅x, t⁆ = 0)
    (h : ∃ (M : MonoidalCategory (TopologicallyFreeLieModule k g))
      (B : @BraidedCategory (TopologicallyFreeLieModule k g) _ M),
      IsDrinfeldMonoidal k g Φ M ∧ ∀ X Y : TopologicallyFreeLieModule k g,
        HEq (@BraidedCategory.braiding (TopologicallyFreeLieModule k g) _ M B X Y).hom
          (braidHom k g t X Y)) :
    Canon.FiniteType.IsBraidedMonoidalPair Φ (Canon.FiniteType.halfExp t) := by
  obtain ⟨M, B, hM, hB⟩ := h
  have h₁ := hM.isUnit
  have h₂ := hM.invariant
  have hs := hM.struct
  have hp := hM.pentagon
  have hcounit := hM.map_counitAt
  obtain ⟨_, _⟩ := M
  subst hs
  have hβ : ∀ X Y : TopologicallyFreeLieModule k g,
      (@BraidedCategory.braiding (TopologicallyFreeLieModule k g) _ _ B X Y).hom =
        braidHom k g t X Y := fun X Y => eq_of_heq (hB X Y)
  have hα : ∀ X Y Z : TopologicallyFreeModule k g,
      ∃ i : (X.tensor Y).tensor Z ≅ X.tensor (Y.tensor Z),
        i.hom.series = X.associatorSeries Y Z Φ := fun X Y Z => by
    obtain ⟨X, rfl⟩ := exists_ofOfficial X
    obtain ⟨Y, rfl⟩ := exists_ofOfficial Y
    obtain ⟨Z, rfl⟩ := exists_ofOfficial Z
    obtain ⟨i, hi⟩ := exists_iso (by rw [ofOfficial_tensorObj, ofOfficial_tensorObj])
      (by rw [ofOfficial_tensorObj, ofOfficial_tensorObj]) (associator Φ X Y Z)
    exact ⟨i, (eq_of_heq hi).trans (associatorSeries_ofOfficial X Y Z h₁ h₂).symm⟩
  have hc : ∀ X Y : TopologicallyFreeModule k g, ∃ i : X.tensor Y ≅ Y.tensor X,
      i.hom.series = X.braidingSeries Y (Canon.FiniteType.halfExp t) := fun X Y => by
    obtain ⟨X, rfl⟩ := exists_ofOfficial X
    obtain ⟨Y, rfl⟩ := exists_ofOfficial Y
    obtain ⟨i, hi⟩ := exists_iso (ofOfficial_tensorObj X Y) (ofOfficial_tensorObj Y X)
      (braidIso t X Y)
    exact ⟨i, (eq_of_heq hi).trans (braidingSeries_ofOfficial X Y ht).symm⟩
  choose α hα using hα
  choose c hc using hc
  have hα₁ : ∀ X Y Z : TopologicallyFreeLieModule k g,
      (α (ofOfficial X) (ofOfficial Y) (ofOfficial Z)).hom.series = assocSeries Φ X Y Z :=
    fun X Y Z => (hα _ _ _).trans (associatorSeries_ofOfficial X Y Z h₁ h₂)
  have hc₁ : ∀ X Y : TopologicallyFreeLieModule k g,
      (c (ofOfficial X) (ofOfficial Y)).hom.series = braidSeries t X Y :=
    fun X Y => (hc _ _).trans (braidingSeries_ofOfficial X Y ht)
  let M : MonoidalCategory (TopologicallyFreeModule k g) :=
    { TopologicallyFreeModule.tensorStruct α with
      tensorHom_def := fun _ _ => rfl
      id_tensorHom_id := fun X Y => TopologicallyFreeModule.hom_ext <| by
        change FormalHom.comp (FormalHom.lTensor X.space (FormalHom.const LinearMap.id))
          (FormalHom.rTensor Y.space (FormalHom.const LinearMap.id)) = FormalHom.const LinearMap.id
        rw [FormalHom.rTensor_const_id, FormalHom.lTensor_const_id, FormalHom.const_id_comp]
      tensorHom_comp_tensorHom := fun {X₁ Y₁ Z₁ X₂ Y₂ Z₂} f₁ f₂ g₁ g₂ =>
        TopologicallyFreeModule.hom_ext <| by
        change FormalHom.comp (FormalHom.comp (FormalHom.lTensor Z₁.space g₂.series)
            (FormalHom.rTensor Y₂.space g₁.series))
          (FormalHom.comp (FormalHom.lTensor Y₁.space f₂.series)
            (FormalHom.rTensor X₂.space f₁.series)) =
          FormalHom.comp (FormalHom.lTensor Z₁.space (FormalHom.comp g₂.series f₂.series))
            (FormalHom.rTensor X₂.space (FormalHom.comp g₁.series f₁.series))
        rw [FormalHom.lTensor_comp, FormalHom.rTensor_comp, FormalHom.comp_assoc,
          ← FormalHom.comp_assoc (FormalHom.rTensor Y₂.space g₁.series),
          FormalHom.rTensor_comp_lTensor, FormalHom.comp_assoc, FormalHom.comp_assoc]
      whiskerLeft_id := fun _ _ => TopologicallyFreeModule.hom_ext FormalHom.lTensor_const_id
      id_whiskerRight := fun _ _ => TopologicallyFreeModule.hom_ext FormalHom.rTensor_const_id
      associator_naturality := fun {X₁ X₂ X₃ Y₁ Y₂ Y₃} f₁ f₂ f₃ =>
        TopologicallyFreeModule.hom_ext <| by
        obtain ⟨X₁, rfl⟩ := exists_ofOfficial X₁
        obtain ⟨X₂, rfl⟩ := exists_ofOfficial X₂
        obtain ⟨X₃, rfl⟩ := exists_ofOfficial X₃
        obtain ⟨Y₁, rfl⟩ := exists_ofOfficial Y₁
        obtain ⟨Y₂, rfl⟩ := exists_ofOfficial Y₂
        obtain ⟨Y₃, rfl⟩ := exists_ofOfficial Y₃
        change FormalHom.comp (α (ofOfficial Y₁) (ofOfficial Y₂) (ofOfficial Y₃)).hom.series
            (FormalHom.comp (FormalHom.lTensor (Y₁.V ⊗[k] Y₂.V) f₃.series)
              (FormalHom.rTensor X₃.V (FormalHom.comp (FormalHom.lTensor Y₁.V f₂.series)
                (FormalHom.rTensor X₂.V f₁.series)))) =
          FormalHom.comp (FormalHom.comp (FormalHom.lTensor Y₁.V
              (FormalHom.comp (FormalHom.lTensor Y₂.V f₃.series)
                (FormalHom.rTensor X₃.V f₂.series)))
              (FormalHom.rTensor (X₂.V ⊗[k] X₃.V) f₁.series))
            (α (ofOfficial X₁) (ofOfficial X₂) (ofOfficial X₃)).hom.series
        rw [hα₁, hα₁]
        exact assocSeries_naturality Φ f₁.comm f₂.comm f₃.comm
      leftUnitor_naturality := fun f =>
        TopologicallyFreeModule.hom_ext (FormalHom.lid_lTensor f.series)
      rightUnitor_naturality := fun f =>
        TopologicallyFreeModule.hom_ext (FormalHom.rid_rTensor f.series)
      pentagon := fun W X Y Z => TopologicallyFreeModule.hom_ext <| by
        obtain ⟨W, rfl⟩ := exists_ofOfficial W
        obtain ⟨X, rfl⟩ := exists_ofOfficial X
        obtain ⟨Y, rfl⟩ := exists_ofOfficial Y
        obtain ⟨Z, rfl⟩ := exists_ofOfficial Z
        have e₁ := (hα ((ofOfficial W).tensor (ofOfficial X)) (ofOfficial Y) (ofOfficial Z)).trans
          (eq_of_heq (associatorSeries_heq h₁ h₂ (ofOfficial_tensorObj W X) rfl rfl))
        have e₂ := (hα (ofOfficial W) ((ofOfficial X).tensor (ofOfficial Y)) (ofOfficial Z)).trans
          (eq_of_heq (associatorSeries_heq h₁ h₂ rfl (ofOfficial_tensorObj X Y) rfl))
        have e₃ := (hα (ofOfficial W) (ofOfficial X) ((ofOfficial Y).tensor (ofOfficial Z))).trans
          (eq_of_heq (associatorSeries_heq h₁ h₂ rfl rfl (ofOfficial_tensorObj Y Z)))
        change FormalHom.comp (FormalHom.comp
            (FormalHom.lTensor W.V (α (ofOfficial X) (ofOfficial Y) (ofOfficial Z)).hom.series)
            (α (ofOfficial W) ((ofOfficial X).tensor (ofOfficial Y)) (ofOfficial Z)).hom.series)
            (FormalHom.rTensor Z.V (α (ofOfficial W) (ofOfficial X) (ofOfficial Y)).hom.series) =
          FormalHom.comp
            (α (ofOfficial W) (ofOfficial X) ((ofOfficial Y).tensor (ofOfficial Z))).hom.series
            (α ((ofOfficial W).tensor (ofOfficial X)) (ofOfficial Y) (ofOfficial Z)).hom.series
        rw [hα₁, hα₁, e₁, e₂, e₃]
        exact pentagon_assocSeries h₁ h₂ hp W X Y Z
      triangle := fun X Y => TopologicallyFreeModule.hom_ext <| by
        obtain ⟨X, rfl⟩ := exists_ofOfficial X
        obtain ⟨Y, rfl⟩ := exists_ofOfficial Y
        have e := (hα (ofOfficial X) (TopologicallyFreeModule.unit k g) (ofOfficial Y)).trans
          (eq_of_heq (associatorSeries_heq h₁ h₂ rfl ofOfficial_unit rfl))
        refine (congrArg (FormalHom.comp (FormalHom.lTensor X.V
          (FormalHom.const (TensorProduct.lid k Y.V).toLinearMap))) e).trans ?_
        exact (triangle_assocSeries_iff h₁ h₂ X Y).2 (by rw [hcounit, map_one]) }
  let B' : @BraidedCategory (TopologicallyFreeModule k g) _ M :=
    { braiding := c
      braiding_naturality_right := fun X {Y Z} f => TopologicallyFreeModule.hom_ext <| by
        obtain ⟨X, rfl⟩ := exists_ofOfficial X
        obtain ⟨Y, rfl⟩ := exists_ofOfficial Y
        obtain ⟨Z, rfl⟩ := exists_ofOfficial Z
        change FormalHom.comp (c (ofOfficial X) (ofOfficial Z)).hom.series
            (FormalHom.lTensor X.V f.series) =
          FormalHom.comp (FormalHom.rTensor X.V f.series)
            (c (ofOfficial X) (ofOfficial Y)).hom.series
        rw [hc₁, hc₁]
        exact braidSeries_comp_lTensor t X f.comm
      braiding_naturality_left := fun {X Y} f Z => TopologicallyFreeModule.hom_ext <| by
        obtain ⟨X, rfl⟩ := exists_ofOfficial X
        obtain ⟨Y, rfl⟩ := exists_ofOfficial Y
        obtain ⟨Z, rfl⟩ := exists_ofOfficial Z
        change FormalHom.comp (c (ofOfficial Y) (ofOfficial Z)).hom.series
            (FormalHom.rTensor Z.V f.series) =
          FormalHom.comp (FormalHom.lTensor Z.V f.series)
            (c (ofOfficial X) (ofOfficial Z)).hom.series
        rw [hc₁, hc₁]
        exact braidSeries_comp_rTensor t f.comm Z
      hexagon_forward := fun X Y Z => by
        obtain ⟨X, rfl⟩ := exists_ofOfficial X
        obtain ⟨Y, rfl⟩ := exists_ofOfficial Y
        obtain ⟨Z, rfl⟩ := exists_ofOfficial Z
        have h := B.hexagon_forward X Y Z
        simp only [hβ] at h
        exact (hexagon_forward_ofOfficial_iff ht h₁ h₂ hα hc X Y Z).2 (congrArg Subtype.val h)
      hexagon_reverse := fun X Y Z => by
        obtain ⟨X, rfl⟩ := exists_ofOfficial X
        obtain ⟨Y, rfl⟩ := exists_ofOfficial Y
        obtain ⟨Z, rfl⟩ := exists_ofOfficial Z
        have h := B.hexagon_reverse X Y Z
        simp only [hβ] at h
        exact (hexagon_reverse_ofOfficial_iff ht h₁ h₂ hα hc X Y Z).2 (congrArg Subtype.val h) }
  exact ⟨α, c, M, B', hα, hc, rfl, fun _ _ => HEq.rfl⟩

/-- Over a field of characteristic zero the Drinfeld associators of a symmetric invariant tensor are
those of the proofs. -/
theorem isDrinfeldAssociator_iff :
    LieAlgebra.IsDrinfeldAssociator k g t Φ ↔ Canon.FiniteType.IsQuantizationAssociator t Φ := by
  have hq : Canon.FiniteType.quadraticTerm t = algebraMap ℚ k (1 / 24) •
      (UniversalEnvelopingAlgebra.legPair k g 3 0 1 t *
          UniversalEnvelopingAlgebra.legPair k g 3 1 2 t -
        UniversalEnvelopingAlgebra.legPair k g 3 1 2 t *
          UniversalEnvelopingAlgebra.legPair k g 3 0 1 t) := by
    rw [Canon.FiniteType.quadraticTerm, placeTwo_eq_legPair, placeTwo_eq_legPair]
  constructor
  · intro h
    exact ⟨⟨h.symmInvariant.1, h.symmInvariant.2⟩, fun n => isInvariant_iff.2 (h.invariant n),
      expansion_iff.2 ⟨h.coeff_zero, h.coeff_one, h.coeff_two.trans hq.symm⟩,
      pentagon_iff.2 h.pentagon,
      isBraidedMonoidalPair_of_braidedCategory h.symmInvariant.2 h.braided⟩
  · intro h
    obtain ⟨h0, h1, h2⟩ := expansion_iff.1 h.expansion
    have hi := fun n => isInvariant_iff.1 (h.invariant n)
    have hp := pentagon_iff.1 h.pentagon
    have hu : IsUnit Φ := by
      rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, h0]
      exact isUnit_one
    exact ⟨⟨h.quasitriangular.symm, h.quasitriangular.invariant⟩, hi, h0, h1, h2.trans hq, hp,
      exists_braidedCategory_of_isBraidedMonoidalPair h.quasitriangular.invariant hu hi hp
        h.braided⟩

end Published2.Links.TopologicallyFree
