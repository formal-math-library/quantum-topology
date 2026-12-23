import Mathlib.Algebra.Group.Hom.End
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.Data.Nat.Choose.Sum

/-!
# A nilpotent primitive class is zero

A class is a morphism `β : 𝟙 ⟶ T`, its powers are the morphisms `𝟙 ⟶ T^{⊗n}`.  Let three monoidal
functors carry `T` to an evenly braided object `T'`, and let the image of `β` under the third be
the sum of its images under the first two.  If the first two detect products, as pullbacks along
the projections of a product do by the Künneth formula, and the groups of classes have no torsion,
then a nilpotent `β` is zero: in the expansion of `(a + b)ⁿ` times a power of `b` only
`n aⁿ⁻¹ bⁿ⁻¹` survives.

## Main results

* `LanglandsSpectral.classPower_tensor_eq_zero`: the consequence of the binomial formula.
* `LanglandsSpectral.eq_zero_of_primitive_of_nilpotent`: the vanishing.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

universe v v' u u'

noncomputable section

namespace LanglandsSpectral

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {T : C}

/-- The powers of an object, bracketed from the left. -/
def rightPower (T : C) : ℕ → C
  | 0 => 𝟙_ C
  | n + 1 => rightPower T n ⊗ T

/-- The product of two powers is a power. -/
def powerAdd (T : C) (n : ℕ) : ∀ m, rightPower T n ⊗ rightPower T m ≅ rightPower T (n + m)
  | 0 => ρ_ _
  | m + 1 => (α_ _ _ _).symm ≪≫ whiskerRightIso (powerAdd T n m) T

/-- The map between consecutive powers that multiplies by a class. -/
def classStep (a : 𝟙_ C ⟶ T) (n : ℕ) : rightPower T n ⟶ rightPower T (n + 1) :=
  (ρ_ _).inv ≫ rightPower T n ◁ a

/-- The powers of a class. -/
def classPower (a : 𝟙_ C ⟶ T) : ∀ n, 𝟙_ C ⟶ rightPower T n
  | 0 => 𝟙 _
  | n + 1 => classPower a n ≫ classStep a n

/-- The first power of a class is the class. -/
theorem classPower_one (a : 𝟙_ C ⟶ T) : classPower a 1 = a ≫ (λ_ T).inv := by
  simp [classPower, classStep, rightPower, unitors_equal]

section Operators

variable [Preadditive C]

/-- The unit as a family of classes, in degree zero. -/
def classUnit (T : C) : ∀ n, 𝟙_ C ⟶ rightPower T n
  | 0 => 𝟙 _
  | _ + 1 => 0

/-- Multiplication by a class on families of classes. -/
def classOperator (a : 𝟙_ C ⟶ T) : AddMonoid.End (∀ n, 𝟙_ C ⟶ rightPower T n) where
  toFun f
    | 0 => 0
    | n + 1 => f n ≫ classStep a n
  map_zero' := funext fun n => by cases n <;> simp
  map_add' f g := funext fun n => by cases n <;> simp

/-- The powers of the operator raise the degree. -/
theorem classOperator_pow_apply_of_lt (a : 𝟙_ C ⟶ T) (f : ∀ n, 𝟙_ C ⟶ rightPower T n) :
    ∀ m n, n < m → (classOperator a ^ m) f n = 0
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | m + 1, 0, _ => by rw [pow_succ']; rfl
  | m + 1, n + 1, h => by
    rw [pow_succ']
    exact (congrArg (· ≫ classStep a n)
      (classOperator_pow_apply_of_lt a f m n (Nat.lt_of_succ_lt_succ h))).trans Limits.zero_comp

/-- The powers of the operator multiply by the powers of the class. -/
theorem classOperator_pow_apply (a : 𝟙_ C ⟶ T) (f : ∀ n, 𝟙_ C ⟶ rightPower T n) (n : ℕ) :
    ∀ m, (classOperator a ^ m) f (n + m) =
      f n ≫ (ρ_ _).inv ≫ rightPower T n ◁ classPower a m ≫ (powerAdd T n m).hom
  | 0 => by
    simp only [classPower, powerAdd, rightPower, MonoidalCategory.whiskerLeft_id, Category.id_comp,
      Iso.inv_hom_id, Category.comp_id, pow_zero]
    rfl
  | m + 1 => by
    rw [pow_succ']
    refine (congrArg (· ≫ classStep a (n + m)) (classOperator_pow_apply a f n m)).trans ?_
    simp only [classStep, classPower, powerAdd, rightPower, Category.assoc, Iso.trans_hom,
      Iso.symm_hom, whiskerRightIso_hom, MonoidalCategory.whiskerLeft_comp]
    rw [rightUnitor_inv_naturality_assoc (powerAdd T n m).hom, ← whisker_exchange]
    simp

/-- The powers of the operator take the unit to the powers of the class. -/
theorem classOperator_pow_classUnit_self (a : 𝟙_ C ⟶ T) :
    ∀ m, (classOperator a ^ m) (classUnit T) m = classPower a m
  | 0 => rfl
  | m + 1 => by
    rw [pow_succ']
    exact congrArg (· ≫ classStep a m) (classOperator_pow_classUnit_self a m)

/-- A vanishing power of a class kills the unit under the power of its operator. -/
theorem classOperator_pow_classUnit {a : 𝟙_ C ⟶ T} {N : ℕ} (h : classPower a N = 0) :
    (classOperator a ^ N) (classUnit T) = 0 := by
  funext n
  rcases lt_trichotomy n N with hn | rfl | hn
  · exact classOperator_pow_apply_of_lt a _ N n hn
  · exact (classOperator_pow_classUnit_self a n).trans h
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [show N + 1 + j = j + 1 + N by omega, classOperator_pow_apply a _ (j + 1) N]
    exact Limits.zero_comp

variable [MonoidalPreadditive C]

/-- The operator is additive in the class. -/
theorem classOperator_add (a b : 𝟙_ C ⟶ T) :
    classOperator (a + b) = classOperator a + classOperator b := by
  refine AddMonoidHom.ext fun f => funext fun n => ?_
  cases n with
  | zero => exact (add_zero _).symm
  | succ n =>
    change f n ≫ classStep (a + b) n = f n ≫ classStep a n + f n ≫ classStep b n
    rw [classStep, classStep, classStep, MonoidalPreadditive.whiskerLeft_add]
    erw [Preadditive.comp_add, Preadditive.comp_add]

omit [MonoidalPreadditive C] in
/-- Operators of commuting classes commute. -/
theorem commute_classOperator {a b : 𝟙_ C ⟶ T}
    (h : a ≫ (ρ_ T).inv ≫ T ◁ b = b ≫ (ρ_ T).inv ≫ T ◁ a) :
    Commute (classOperator a) (classOperator b) := by
  refine AddMonoidHom.ext fun f => funext fun n => ?_
  rcases n with _ | _ | n
  · rfl
  · change (0 : _ ⟶ _) ≫ classStep a 0 = (0 : _ ⟶ _) ≫ classStep b 0
    simp
  · change (f n ≫ classStep b n) ≫ classStep a (n + 1) =
      (f n ≫ classStep a n) ≫ classStep b (n + 1)
    have key : ∀ c d : 𝟙_ C ⟶ T, classStep c n ≫ classStep d (n + 1) =
        (ρ_ (rightPower T n)).inv ≫ rightPower T n ◁ (c ≫ (ρ_ T).inv ≫ T ◁ d) ≫
          (α_ (rightPower T n) T T).inv := fun c d => by
      simp [classStep, rightPower]
    simp only [Category.assoc, key, h]

/-- **The binomial formula for two nilpotent commuting classes with nilpotent sum.** -/
theorem classPower_tensor_eq_zero {a b : 𝟙_ C ⟶ T}
    (hcomm : a ≫ (ρ_ T).inv ≫ T ◁ b = b ≫ (ρ_ T).inv ≫ T ◁ a)
    (htors : ∀ (n N : ℕ) (x : 𝟙_ C ⟶ rightPower T n), N ≠ 0 → N • x = 0 → x = 0) {n : ℕ}
    (hab : classPower (a + b) (n + 2) = 0) (ha : classPower a (n + 2) = 0)
    (hb : classPower b (n + 2) = 0) :
    classPower a (n + 1) ≫ (ρ_ _).inv ≫ rightPower T (n + 1) ◁ classPower b (n + 1) = 0 := by
  set A := classOperator a
  set B := classOperator b
  set e := classUnit T
  have hAB : Commute A B := commute_classOperator hcomm
  have hA : (A ^ (n + 2)) e = 0 := classOperator_pow_classUnit ha
  have hB : (B ^ (n + 2)) e = 0 := classOperator_pow_classUnit hb
  have hS : (B ^ n * (A + B) ^ (n + 2)) e = 0 := by
    rw [← classOperator_add a b]
    exact (congrArg (B ^ n) (classOperator_pow_classUnit hab)).trans (map_zero _)
  have hterm : ∀ m, B ^ n * (A ^ m * B ^ (n + 2 - m) * ((n + 2).choose m : ℕ)) =
      (n + 2).choose m • (A ^ m * B ^ (n + (n + 2 - m))) := fun m => by
    rw [nsmul_eq_mul', ← mul_assoc, ← mul_assoc, (hAB.pow_pow m n).symm.eq, mul_assoc (A ^ m),
      ← pow_add]
  rw [hAB.add_pow, Finset.mul_sum, Finset.sum_congr rfl fun m _ => hterm m] at hS
  let ev : AddMonoid.End (∀ m, 𝟙_ C ⟶ rightPower T m) →+ (∀ m, 𝟙_ C ⟶ rightPower T m) :=
    AddMonoidHom.mk' (fun f => f e) fun _ _ => rfl
  have hS' : ev (∑ m ∈ Finset.range (n + 2 + 1),
      (n + 2).choose m • (A ^ m * B ^ (n + (n + 2 - m)))) = 0 := hS
  rw [map_sum, Finset.sum_eq_single (n + 1)] at hS'
  · rw [map_nsmul, Nat.choose_succ_self_right (n + 1),
      show n + (n + 2 - (n + 1)) = n + 1 by omega, (hAB.pow_pow (n + 1) (n + 1)).eq] at hS'
    have hzero := htors _ (n + 2) _ (Nat.succ_ne_zero _) (congrFun hS' (n + 1 + (n + 1)))
    change (B ^ (n + 1)) ((A ^ (n + 1)) e) (n + 1 + (n + 1)) = 0 at hzero
    rw [classOperator_pow_apply b _ (n + 1) (n + 1),
      classOperator_pow_classUnit_self a (n + 1)] at hzero
    simp only [← Category.assoc] at hzero ⊢
    exact (cancel_mono _).1 (hzero.trans Limits.zero_comp.symm)
  · intro m hm hne
    rw [map_nsmul]
    refine (congrArg ((n + 2).choose m • ·) (?_ : (A ^ m * B ^ _) e = 0)).trans (nsmul_zero _)
    rcases Nat.lt_or_ge m (n + 1) with h | h
    · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (show n + 2 ≤ n + (n + 2 - m) by omega)
      rw [hj, add_comm, pow_add]
      change (A ^ m) ((B ^ j) ((B ^ (n + 2)) e)) = 0
      rw [hB, map_zero, map_zero]
    · obtain rfl : m = n + 2 := by
        have := Finset.mem_range.1 hm
        omega
      rw [(hAB.pow_pow (n + 2) _).eq]
      exact (congrArg (B ^ (n + (n + 2 - (n + 2)))) hA).trans (map_zero _)
  · exact fun h => absurd (Finset.mem_range.2 (by omega)) h

end Operators

section Functors

variable {D : Type u'} [Category.{v'} D] [MonoidalCategory D] {T' : D} (F : C ⥤ D) [F.Monoidal]

/-- A monoidal functor commutes with powers. -/
def mapRightPower (σ : F.obj T ≅ T') : ∀ n, F.obj (rightPower T n) ≅ rightPower T' n
  | 0 => (Functor.Monoidal.εIso F).symm
  | n + 1 => (Functor.Monoidal.μIso F (rightPower T n) T).symm ≪≫ (mapRightPower σ n ⊗ᵢ σ)

/-- A monoidal functor carries multiplication by a class to multiplication by its image. -/
theorem map_comp_classMul {X Y : C} {X' Y' W : D} (p : F.obj X ≅ X') (q : F.obj Y ≅ Y')
    (c : 𝟙_ C ⟶ Y) (z : W ⟶ F.obj X) :
    (z ≫ p.hom) ≫ (ρ_ X').inv ≫ X' ◁ (ε F ≫ F.map c ≫ q.hom) =
      z ≫ F.map ((ρ_ X).inv ≫ X ◁ c) ≫ δ F X Y ≫ (p.hom ⊗ₘ q.hom) := by
  have hF : F.map ((ρ_ X).inv ≫ X ◁ c) ≫ δ F X Y =
      (ρ_ (F.obj X)).inv ≫ F.obj X ◁ (ε F ≫ F.map c) := by
    rw [F.map_comp, Functor.Monoidal.map_rightUnitor_inv]
    simp only [Category.assoc, ← Functor.LaxMonoidal.μ_natural_right_assoc, Functor.Monoidal.μ_δ,
      Category.comp_id, MonoidalCategory.whiskerLeft_comp]
  rw [reassoc_of% hF, MonoidalCategory.tensorHom_def']
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, rightUnitor_inv_naturality_assoc,
    ← whisker_exchange_assoc, ← whisker_exchange, comp_whiskerRight]

/-- A monoidal functor carries the powers of a class to those of its image. -/
theorem classPower_map (β : 𝟙_ C ⟶ T) (σ : F.obj T ≅ T') :
    ∀ n, classPower (ε F ≫ F.map β ≫ σ.hom) n =
      ε F ≫ F.map (classPower β n) ≫ (mapRightPower F σ n).hom
  | 0 => by simp [classPower, mapRightPower, rightPower]
  | n + 1 => by
    simp only [classPower, classStep, classPower_map β σ n]
    refine ((congrArg (· ≫ (ρ_ _).inv ≫ rightPower T' n ◁ (ε F ≫ F.map β ≫ σ.hom))
      (Category.assoc (ε F) _ _).symm).trans (map_comp_classMul F (mapRightPower F σ n) σ β
          _)).trans ?_
    simp [mapRightPower, rightPower]

/-- Commuting of classes with values in an evenly braided object. -/
theorem comp_whiskerLeft_comm [BraidedCategory C] (hT : (β_ T T).hom = 𝟙 _) (a b : 𝟙_ C ⟶ T) :
    a ≫ (ρ_ T).inv ≫ T ◁ b = b ≫ (ρ_ T).inv ≫ T ◁ a := by
  have h : ∀ c d : 𝟙_ C ⟶ T, c ≫ (ρ_ T).inv ≫ T ◁ d = (λ_ (𝟙_ C)).inv ≫ (c ⊗ₘ d) := fun c d => by
    simp [MonoidalCategory.tensorHom_def, unitors_inv_equal]
  rw [h, h]
  have n := BraidedCategory.braiding_naturality a b
  rw [hT, Category.comp_id, braiding_tensorUnit_left] at n
  simp [n, unitors_equal]

/-- Tensoring on the left with a power of an object is faithful if tensoring with the object
is. -/
theorem faithful_tensorLeft_rightPower [(tensorLeft T).Faithful] :
    ∀ n, (tensorLeft (rightPower T n)).Faithful
  | 0 => Functor.Faithful.of_iso (leftUnitorNatIso C).symm
  | n + 1 => by
    have := faithful_tensorLeft_rightPower n
    exact Functor.Faithful.of_iso (tensorLeftTensor (rightPower T n) T).symm

variable [Preadditive C] [MonoidalPreadditive C] [Preadditive D] [MonoidalPreadditive D]
  [BraidedCategory D] {F} (M F₁ F₂ : C ⥤ D) [M.Monoidal] [F₁.Monoidal] [F₂.Monoidal]
  [M.Additive] [F₁.Additive] [F₂.Additive]

omit [MonoidalPreadditive C] in
/-- The powers of a class vanish beyond a vanishing one. -/
theorem classPower_eq_zero_succ {β : 𝟙_ C ⟶ T} {n : ℕ} (h : classPower β n = 0) :
    classPower β (n + 1) = 0 := by
  simp [classPower, h]

/-- **A nilpotent primitive class is zero.** -/
theorem eq_zero_of_primitive_of_nilpotent [(tensorLeft T).Faithful] (β : 𝟙_ C ⟶ T)
    (σ : M.obj T ≅ T') (σ₁ : F₁.obj T ≅ T') (σ₂ : F₂.obj T ≅ T')
    (hprim : ε M ≫ M.map β ≫ σ.hom =
      ε F₁ ≫ F₁.map β ≫ σ₁.hom + ε F₂ ≫ F₂.map β ≫ σ₂.hom)
    (hbr : (β_ T' T').hom = 𝟙 _)
    (htors : ∀ (n N : ℕ) (x : 𝟙_ D ⟶ rightPower T' n), N ≠ 0 → N • x = 0 → x = 0)
    (hnil : ∃ n, classPower β n = 0)
    (hdet : ∀ (m : ℕ) (τ : F₁.obj (rightPower T m) ≅ F₂.obj (rightPower T m)) (Y : C)
      (g : rightPower T m ⟶ Y), classPower β m ≠ 0 →
        F₁.map (classPower β m) ≫ τ.hom ≫ F₂.map g = 0 → g = 0) : β = 0 := by
  obtain ⟨n, hn⟩ := hnil
  induction n with
  | zero =>
    exact (Category.id_comp β).symm.trans
      ((congrArg (· ≫ β) (hn : 𝟙 (𝟙_ C) = 0)).trans Limits.zero_comp)
  | succ n ih =>
    cases n with
    | zero =>
      rw [classPower_one] at hn
      exact (cancel_mono (λ_ T).inv).1 (hn.trans Limits.zero_comp.symm)
    | succ n =>
      refine ih ?_
      by_contra hne
      have hzero : ∀ (G : C ⥤ D) [G.Monoidal] [G.Additive] (τ : G.obj T ≅ T'),
          classPower (ε G ≫ G.map β ≫ τ.hom) (n + 2) = 0 := fun G _ _ τ => by
        rw [classPower_map, hn]; simp
      have h := classPower_tensor_eq_zero (comp_whiskerLeft_comm hbr _ _) htors
        (hprim ▸ hzero M σ) (hzero F₁ σ₁) (hzero F₂ σ₂)
      let τ : F₁.obj (rightPower T (n + 1)) ≅ F₂.obj (rightPower T (n + 1)) :=
        mapRightPower F₁ σ₁ (n + 1) ≪≫ (mapRightPower F₂ σ₂ (n + 1)).symm
      let g := (ρ_ (rightPower T (n + 1))).inv ≫ rightPower T (n + 1) ◁ classPower β (n + 1)
      have hg : g = 0 := hdet (n + 1) τ _ g hne (by
        let p := mapRightPower F₂ σ₂ (n + 1)
        have hp : ε F₁ ≫ F₁.map (classPower β (n + 1)) ≫ (mapRightPower F₁ σ₁ (n + 1)).hom =
            (ε F₁ ≫ F₁.map (classPower β (n + 1)) ≫ τ.hom) ≫ p.hom := by simp [τ, p]
        rw [classPower_map, classPower_map, hp,
          map_comp_classMul F₂ p p (classPower β (n + 1))] at h
        rw [← cancel_epi (ε F₁), ← cancel_mono (δ F₂ _ _ ≫ (p.hom ⊗ₘ p.hom))]
        simpa [g] using h)
      have := faithful_tensorLeft_rightPower (T := T) (n + 1)
      exact hne ((tensorLeft (rightPower T (n + 1))).map_injective
        (show rightPower T (n + 1) ◁ classPower β (n + 1) = rightPower T (n + 1) ◁ 0 by
          rw [MonoidalPreadditive.whiskerLeft_zero]
          exact (cancel_epi (ρ_ _).inv).1 (hg.trans Limits.comp_zero.symm)))

end Functors

end LanglandsSpectral
