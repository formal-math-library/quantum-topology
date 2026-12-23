import Canon.Lemmas.KazhdanWenzl.BCD.BMWHom
import Canon.Lemmas.KazhdanWenzl.BCD.TowerEquivalence
import Canon.Lemmas.KazhdanWenzl.PartialTraceNondeg

/-!
# The tower of the tensor powers of a self-dual object

Let the braiding of the self-dual object `X` have the data `KazhdanWenzl.SelfDual.CrossingData`
with scalars `a`, `b`, `μ`, `δ ≠ 0`, and let `γ ^ 2 = -(a b)`.

* `KazhdanWenzl.SelfDual.CrossingData.param`: the parameters `q = a / γ`, `r = γ / μ`,
  `d = γ ^ 2 δ`.
* `KazhdanWenzl.SelfDual.CrossingData.tower`: the endomorphism algebras of the tensor powers of
  `X` with these parameters form a tower, the expectation being `γ ^ 2` times the partial trace;
  `isPowerTower_tower`: it is a power tower.
* `KazhdanWenzl.SelfDual.CrossingData.trace_tower_nondegenerate`: in a semisimple tensor category
  its trace kills no nonzero right ideal.
* `TubaWenzl.Tower.trace_comm_of_surjective`: the trace of a tower reached by its generators is
  tracial when that of some tower with the same parameters is.
-/

namespace TubaWenzl.Tower

universe u v v'

variable {k : Type u} [Field k] {P : Param k} {A : ℕ → Type v} [∀ n, Ring (A n)]
  [∀ n, Algebra k (A n)] (T : Tower P A) {A' : ℕ → Type v'} [∀ n, Ring (A' n)]
  [∀ n, Algebra k (A' n)]

/-- The trace of a tower reached by its generators is tracial when that of some tower with the
same parameters is. -/
theorem trace_comm_of_surjective (S : Tower P A') (hS : S.IsNondegenerate)
    (hgen : ∀ n, Function.Surjective (T.genHom n)) (n : ℕ) (a b : A n) :
    T.trace n (a * b) = T.trace n (b * a) := by
  obtain ⟨x, rfl⟩ := hgen n a
  obtain ⟨y, rfl⟩ := hgen n b
  obtain ⟨c, hc, hc'⟩ := T.exists_trace_genHom S n (x * y)
  obtain ⟨e, he, he'⟩ := T.exists_trace_genHom S n (y * x)
  rw [map_mul (S.genHom n), hS.2.1, ← map_mul, he'] at hc'
  rw [← map_mul, ← map_mul, hc, he, hS.1.injective hc']

end TubaWenzl.Tower

namespace KazhdanWenzl

open CategoryTheory MonoidalCategory
open TubaWenzl (cupcap Param)

universe w v u

namespace SelfDual

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] {X : C} [ExactPairing X X]

/-- The cup–cap on the last two factors, around an endomorphism of the first two. -/
theorem lastTwo_cupcap_comp (Y : C) (x : Y ⊗ X ⟶ Y ⊗ X) :
    lastTwo (cupcap X) Y ≫ x ▷ X ≫ lastTwo (cupcap X) Y =
      lastTwo (cupcap X) Y ≫ (partialTrace k (η_ X X) (ε_ X X) Y x ▷ X) ▷ X := by
  have hsplit : lastTwo (cupcap X) Y =
      ((α_ Y X X).hom ≫ Y ◁ ε_ X X ≫ (ρ_ Y).hom) ≫
        (ρ_ Y).inv ≫ Y ◁ η_ X X ≫ (α_ Y X X).inv := by
    simp [lastTwo, cupcap]
  have hnat : ∀ f : Y ⟶ Y, f ≫ (ρ_ Y).inv ≫ Y ◁ η_ X X ≫ (α_ Y X X).inv =
      ((ρ_ Y).inv ≫ Y ◁ η_ X X ≫ (α_ Y X X).inv) ≫ (f ▷ X) ▷ X := fun f => by
    calc f ≫ (ρ_ Y).inv ≫ Y ◁ η_ X X ≫ (α_ Y X X).inv
        = 𝟙 _ ⊗≫ (f ▷ 𝟙_ C ≫ Y ◁ η_ X X) ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ (Y ◁ η_ X X ≫ f ▷ (X ⊗ X)) ⊗≫ 𝟙 _ := by rw [whisker_exchange]
      _ = _ := by monoidal
  rw [hsplit]
  simp only [Category.assoc]
  rw [show (ρ_ Y).inv ≫ Y ◁ η_ X X ≫ (α_ Y X X).inv ≫ x ▷ X ≫ (α_ Y X X).hom ≫ Y ◁ ε_ X X ≫
      (ρ_ Y).hom ≫ (ρ_ Y).inv ≫ Y ◁ η_ X X ≫ (α_ Y X X).inv =
      partialTrace k (η_ X X) (ε_ X X) Y x ≫ (ρ_ Y).inv ≫ Y ◁ η_ X X ≫ (α_ Y X X).inv by
    simp only [partialTrace_apply, Category.assoc], hnat]
  simp only [Category.assoc]

variable [BraidedCategory C]

/-- Closing the last strand of an endomorphism conjugated by the last crossing gives the closed
endomorphism next to a free strand. -/
theorem partialTrace_conj (Y : C) (x : Y ⊗ X ⟶ Y ⊗ X) :
    partialTrace k (η_ X X) (ε_ X X) (Y ⊗ X)
        (lastTwo (β_ X X).inv Y ≫ x ▷ X ≫ lastTwo (β_ X X).hom Y) =
      partialTrace k (η_ X X) (ε_ X X) Y x ▷ X := by
  set L := lastThreeIso X Y with hL
  have hc : ∀ f g : (X ⊗ X) ⊗ X ⟶ (X ⊗ X) ⊗ X,
      lastThree (f ≫ g) Y = lastThree f Y ≫ lastThree g Y := fun f g => by simp [lastThree]
  have hstart : (ρ_ (Y ⊗ X)).inv ≫ (Y ⊗ X) ◁ η_ X X ≫ (α_ (Y ⊗ X) X X).inv =
      (Y ◁ capLast X) ≫ L.inv := by
    simp only [capLast, hL, lastThreeIso, Iso.trans_inv, whiskerRightIso_inv]
    monoidal
  have hend : (α_ (Y ⊗ X) X X).hom ≫ (Y ⊗ X) ◁ ε_ X X ≫ (ρ_ (Y ⊗ X)).hom =
      L.hom ≫ Y ◁ cupLast X := by
    simp only [cupLast, hL, lastThreeIso, Iso.trans_hom, whiskerRightIso_hom]
    monoidal
  have hcap : capLast X ≫ onFirst (β_ X X).inv = capFirst X ≫ onLast (β_ X X).hom := by
    rw [onFirst, ← cancel_mono ((β_ X X).hom ▷ X), Category.assoc, Category.assoc,
      inv_hom_whiskerRight, Category.comp_id]
    exact (capFirst_braiding X).symm
  have hleft : Y ◁ capLast X ≫ L.inv ≫ lastTwo (β_ X X).inv Y ▷ X =
      Y ◁ capFirst X ≫ L.inv ≫ lastTwo (β_ X X).hom (Y ⊗ X) := by
    rw [← lastThree_whiskerRight, ← lastThree_lastTwo, lastThree, lastThree, ← hL,
      Iso.inv_hom_id_assoc, Iso.inv_hom_id_assoc, ← whiskerLeft_comp_assoc,
      ← whiskerLeft_comp_assoc]
    exact congrArg (fun f => Y ◁ f ≫ L.inv) hcap
  have hright : lastTwo (β_ X X).hom (Y ⊗ X) ≫ lastTwo (β_ X X).hom Y ▷ X ≫ L.hom ≫
      Y ◁ cupLast X = L.hom ≫ Y ◁ cupFirst X := by
    rw [← lastThree_whiskerRight, ← lastThree_lastTwo, ← Category.assoc (lastThree _ Y), ← hc,
      lastThree, ← hL]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [← whiskerLeft_comp, Category.assoc]
    refine congrArg (fun f => L.hom ≫ Y ◁ f) ?_
    simpa only [onFirst, onLast, Category.assoc] using braiding_cupLast X
  rw [partialTrace_apply, reassoc_of% hstart, hend, comp_whiskerRight, comp_whiskerRight]
  simp only [Category.assoc]
  rw [reassoc_of% hleft, ← reassoc_of% lastTwo_comm (β_ X X).hom x, hright, partialTrace_apply]
  simp only [capFirst, cupFirst, hL, lastThreeIso, Iso.trans_hom, Iso.trans_inv,
    whiskerRightIso_hom, whiskerRightIso_inv]
  monoidal

namespace CrossingData

variable {a b μ δ : k}

/-- The parameters of the tower: `q = a / γ`, `r = γ / μ`, `d = γ ^ 2 δ`. -/
def param (h : CrossingData X a b μ δ) (hδ : δ ≠ 0) {γ : kˣ}
    (hγ : (γ : k) ^ 2 = -(a * b)) : Param k where
  q := Units.mk0 a (left_ne_zero_of_mul h.mul_ne_zero) * γ⁻¹
  r := h.rParam γ
  d := (γ : k) ^ 2 * δ
  d_ne := _root_.mul_ne_zero (pow_ne_zero 2 γ.ne_zero) hδ
  skein := by
    have e := h.loop_value hγ
    rw [Units.val_inv_eq_inv_val] at e
    simp only [Units.val_mul, Units.val_mk0, Units.val_inv_eq_inv_val, mul_inv, inv_inv]
    linear_combination -e

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The value of `q - q⁻¹` at these parameters. -/
theorem param_eta (h : CrossingData X a b μ δ) (hδ : δ ≠ 0) {γ : kˣ}
    (hγ : (γ : k) ^ 2 = -(a * b)) :
    (h.param hδ hγ).eta = -((γ : k) / a - a / (γ : k)) := by
  simp only [Param.eta, param, Units.val_mul, Units.val_mk0, Units.val_inv_eq_inv_val, mul_inv,
    inv_inv]
  ring

/-- **The tower of the tensor powers.** The endomorphism algebras of the tensor powers of `X`
with the crossings `γ⁻¹ c`, the cups over caps `γ ^ 2 ε ≫ η` and the expectations `γ ^ 2` times
the partial trace. -/
noncomputable def tower (h : CrossingData X a b μ δ) (hδ : δ ≠ 0) {γ : kˣ}
    (hγ : (γ : k) ^ 2 = -(a * b)) :
    TubaWenzl.Tower (h.param hδ hγ) (fun n => End (lpow X n)) where
  incl n := whiskerRightAlgHom k (lpow X n) X
  g n := placedBraiding X γ (n + 2) ⟨n, by omega⟩
  e n := ePlace ((γ : k) ^ 2 • cupcap X) (n + 2) n
  cond n := (γ : k) ^ 2 • partialTrace k (η_ X X) (ε_ X X) (lpow X n)
  skein n := by
    rw [param_eta, neg_smul, ← smul_neg, neg_sub]
    exact (h.bmwRelations hγ (n + 2)).skein ⟨n, by omega⟩
  e_mul_e n := (h.bmwRelations hγ (n + 2)).e_mul_e ⟨n, by omega⟩
  g_mul_e n := by
    have e := (h.bmwRelations hγ (n + 2)).g_mul_e ⟨n, by omega⟩
    rwa [Units.val_inv_eq_inv_val] at e
  e_mul_g n := by
    have e := (h.bmwRelations hγ (n + 2)).e_mul_g ⟨n, by omega⟩
    rwa [Units.val_inv_eq_inv_val] at e
  commute_g n a := by
    change (a ▷ X) ▷ X ≫ _ = _ ≫ (a ▷ X) ▷ X
    rw [coe_placedBraiding, ePlace_last, lastTwo_comm]
  commute_e n a := by
    change (a ▷ X) ▷ X ≫ _ = _ ≫ (a ▷ X) ▷ X
    rw [ePlace_last, lastTwo_comm]
  braid n := by
    have e := (h.bmwRelations hγ (n + 3)).braid ⟨n, by omega⟩ ⟨n + 1, by omega⟩ rfl
    simp only [coe_placedBraiding, ePlace_succ _ (Nat.le_refl (n + 2)),
      whiskerRightAlgHom_apply] at e ⊢
    exact e
  e_g_e n := by
    have e := (h.bmwRelations hγ (n + 3)).e_g_e ⟨n + 1, by omega⟩ ⟨n, by omega⟩ (by simp [Nat.dist])
    simp only [coe_placedBraiding, ePlace_succ _ (Nat.le_refl (n + 2)),
      whiskerRightAlgHom_apply] at e ⊢
    exact e
  e_g_e' n := by
    have e := (h.bmwRelations hγ (n + 3)).e_g_e ⟨n, by omega⟩ ⟨n + 1, by omega⟩ (by simp [Nat.dist])
    simp only [coe_placedBraiding, ePlace_succ _ (Nat.le_refl (n + 2)),
      whiskerRightAlgHom_apply] at e ⊢
    exact e
  e_e_e n := by
    have e := (h.bmwRelations hγ (n + 3)).e_e_e ⟨n + 1, by omega⟩ ⟨n, by omega⟩ (by simp [Nat.dist])
    simp only [ePlace_succ _ (Nat.le_refl (n + 2)), whiskerRightAlgHom_apply] at e ⊢
    exact e
  e_e_e' n := by
    have e := (h.bmwRelations hγ (n + 3)).e_e_e ⟨n, by omega⟩ ⟨n + 1, by omega⟩ (by simp [Nat.dist])
    simp only [ePlace_succ _ (Nat.le_refl (n + 2)), whiskerRightAlgHom_apply] at e ⊢
    exact e
  g_g_e n := by
    have e := (h.bmwRelations hγ (n + 3)).g_g_e ⟨n, by omega⟩ ⟨n + 1, by omega⟩ (by simp [Nat.dist])
    simp only [coe_placedBraiding, ePlace_succ _ (Nat.le_refl (n + 2)),
      whiskerRightAlgHom_apply] at e ⊢
    exact e
  g_g_e' n := by
    have e := (h.bmwRelations hγ (n + 3)).g_g_e ⟨n + 1, by omega⟩ ⟨n, by omega⟩ (by simp [Nat.dist])
    simp only [coe_placedBraiding, ePlace_succ _ (Nat.le_refl (n + 2)),
      whiskerRightAlgHom_apply] at e ⊢
    exact e
  e_g_g n := by
    have e := (h.bmwRelations hγ (n + 3)).e_g_g ⟨n, by omega⟩ ⟨n + 1, by omega⟩ (by simp [Nat.dist])
    simp only [coe_placedBraiding, ePlace_succ _ (Nat.le_refl (n + 2)),
      whiskerRightAlgHom_apply] at e ⊢
    exact e
  e_g_g' n := by
    have e := (h.bmwRelations hγ (n + 3)).e_g_g ⟨n + 1, by omega⟩ ⟨n, by omega⟩ (by simp [Nat.dist])
    simp only [coe_placedBraiding, ePlace_succ _ (Nat.le_refl (n + 2)),
      whiskerRightAlgHom_apply] at e ⊢
    exact e
  cond_incl n a := by
    change (γ : k) ^ 2 • partialTrace k (η_ X X) (ε_ X X) (lpow X n) (a ▷ X) = _
    rw [← Category.id_comp (a ▷ X), partialTrace_comp_whiskerRight,
      partialTrace_id k _ _ _ h.loop]
    simp [param, smul_smul]
  cond_mul_left n a x := by
    change (γ : k) ^ 2 • partialTrace k (η_ X X) (ε_ X X) (lpow X n) (x ≫ a ▷ X) =
      ((γ : k) ^ 2 • partialTrace k (η_ X X) (ε_ X X) (lpow X n) x) ≫ a
    rw [partialTrace_comp_whiskerRight, Linear.smul_comp]
  cond_mul_right n x a := by
    change (γ : k) ^ 2 • partialTrace k (η_ X X) (ε_ X X) (lpow X n) (a ▷ X ≫ x) =
      a ≫ ((γ : k) ^ 2 • partialTrace k (η_ X X) (ε_ X X) (lpow X n) x)
    rw [partialTrace_whiskerRight_comp, Linear.comp_smul]
  cond_g n := by
    have e : partialTrace k (η_ X X) (ε_ X X) X (((γ⁻¹ : kˣ) : k) • (β_ X X).hom) =
        (((γ⁻¹ : kˣ) : k) * μ⁻¹) • 𝟙 X := by
      have := h.capLast_cFirst_cupLast
      simp only [capLast, onFirst, cupLast, Category.assoc] at this
      rw [map_smul, partialTrace_apply, this, smul_smul]
    rw [coe_placedBraiding, ePlace_last, LinearMap.smul_apply,
      partialTrace_lastTwo_of_eq_smul k _ _ _ _ e, smul_smul]
    congr 1
    simp only [param, coe_rParam, Units.val_inv_eq_inv_val]
    field_simp
  cond_e n := by
    have e : partialTrace k (η_ X X) (ε_ X X) X ((γ : k) ^ 2 • cupcap X) =
        (γ : k) ^ 2 • 𝟙 X := by
      have := congrArg (capLast X ≫ · ≫ cupLast X) (onFirst_cupCap X)
      simp only [Category.assoc, capLast_cupFirst_assoc, capFirst_cupLast] at this
      simp only [capLast, onFirst, cupLast, Category.assoc] at this
      rw [map_smul, partialTrace_apply, this]
    have h4 : (γ : k) ^ 2 * (γ : k) ^ 2 = 1 := by
      linear_combination ((γ : k) ^ 2 - a * b) * hγ + h.mul_sq_eq_one
    rw [ePlace_last, LinearMap.smul_apply, partialTrace_lastTwo_of_eq_smul k _ _ _ _ e, smul_smul,
      h4, one_smul]
  e_mul_mul_e n x := by
    simp only [ePlace_last, whiskerRightAlgHom_apply, LinearMap.smul_apply]
    change lastTwo ((γ : k) ^ 2 • cupcap X) (lpow X n) ≫ x ▷ X ≫
        lastTwo ((γ : k) ^ 2 • cupcap X) (lpow X n) =
      lastTwo ((γ : k) ^ 2 • cupcap X) (lpow X n) ≫
        ((γ : k) ^ 2 • partialTrace k (η_ X X) (ε_ X X) (lpow X n) x) ▷ X ▷ X
    rw [show lastTwo ((γ : k) ^ 2 • cupcap X) (lpow X n) =
        (γ : k) ^ 2 • lastTwo (cupcap X) (lpow X n) from
      map_smul (lastTwoAlgHom k X (lpow X n)) _ (cupcap X : End (X ⊗ X))]
    have hsm : ∀ f : End (lpow X n),
        ((γ : k) ^ 2 • f : End (lpow X n)) ▷ X ▷ X = (γ : k) ^ 2 • (f ▷ X ▷ X) := fun f => by
      rw [MonoidalLinear.smul_whiskerRight, MonoidalLinear.smul_whiskerRight]
    simp only [hsm, Linear.smul_comp, Linear.comp_smul,
      lastTwo_cupcap_comp (k := k), smul_smul]
  cond_conj n x := by
    have hinv : (((placedBraiding X γ (n + 2) ⟨n, by omega⟩)⁻¹ : (End (lpow X (n + 2)))ˣ) :
        End (lpow X (n + 2))) = (γ : k) • lastTwo (β_ X X).inv (lpow X n) :=
      (ePlaceAlgHom_apply k X _ _).trans ((ePlace_last _ n).trans
        (map_smul (lastTwoAlgHom k X (lpow X n)) _ ((β_ X X).inv : End (X ⊗ X))))
    have hval : (placedBraiding X γ (n + 2) ⟨n, by omega⟩ : End (lpow X (n + 2))) =
        ((γ⁻¹ : kˣ) : k) • lastTwo (β_ X X).hom (lpow X n) :=
      (coe_placedBraiding X γ _ _).trans ((ePlace_last _ n).trans
        (map_smul (lastTwoAlgHom k X (lpow X n)) _ ((β_ X X).hom : End (X ⊗ X))))
    rw [hinv, hval]
    change (γ : k) ^ 2 • partialTrace k (η_ X X) (ε_ X X) (lpow X n ⊗ X)
        (((γ : k) • lastTwo (β_ X X).inv (lpow X n)) ≫ x ▷ X ≫
          (((γ⁻¹ : kˣ) : k) • lastTwo (β_ X X).hom (lpow X n))) =
      ((γ : k) ^ 2 • partialTrace k (η_ X X) (ε_ X X) (lpow X n) x) ▷ X
    simp only [Linear.smul_comp, Linear.comp_smul, smul_smul, Units.inv_mul,
      one_smul, partialTrace_conj]
    exact (MonoidalLinear.smul_whiskerRight _ _ _).symm

/-- The tower of the tensor powers is a power tower. -/
theorem isPowerTower_tower (h : CrossingData X a b μ δ) (hδ : δ ≠ 0) {γ : kˣ}
    (hγ : (γ : k) ^ 2 = -(a * b)) :
    (h.tower hδ hγ).IsPowerTower ‹ExactPairing X X› (γ : k) where
  incl_eq _ _ := rfl
  g_eq n := by
    rw [← Units.val_inv_eq_inv_val]
    exact (coe_placedBraiding X γ _ _).trans ((ePlace_last _ n).trans
      (map_smul (lastTwoAlgHom k X (lpow X n)) _ ((β_ X X).hom : End (X ⊗ X))))
  e_eq n := (ePlace_last _ n).trans
    (map_smul (lastTwoAlgHom k X (lpow X n)) _ (cupcap X : End (X ⊗ X)))
  loop := by
    simp only [param]
    rw [mul_div_cancel_left₀ _ (pow_ne_zero 2 γ.ne_zero)]
    exact h.loop

/-- In a semisimple tensor category the trace of the tower kills no nonzero right ideal, and its
bottom level is the field. -/
theorem trace_tower_nondegenerate [IsAlgClosed k] [TensorCat.IsTensor k C]
    [TensorCat.IsSemisimple C] (h : CrossingData X a b μ δ) (hδ : δ ≠ 0) {γ : kˣ}
    (hγ : (γ : k) ^ 2 = -(a * b)) :
    Function.Bijective (algebraMap k (End (lpow X 0))) ∧
      ∀ n (x : End (lpow X n)), (∀ y, (h.tower hδ hγ).trace n (x * y) = 0) → x = 0 := by
  refine ⟨TensorCat.IsTensor.unit_end, fun n => ?_⟩
  induction n with
  | zero => exact fun x hx => by simpa using (show x * 1 = 0 from hx 1)
  | succ n ih =>
    intro x hx
    by_contra hne
    obtain ⟨w, hw⟩ := exists_partialTrace_comp_ne_zero k X X (lpow X n) hne
    refine hw ((smul_eq_zero_iff_right (pow_ne_zero 2 γ.ne_zero)).1
      (ih ((h.tower hδ hγ).cond n (x * End.of w)) fun y => ?_))
    rw [← (h.tower hδ hγ).cond_mul_right, mul_assoc]
    exact hx _

end CrossingData

end SelfDual

end KazhdanWenzl
