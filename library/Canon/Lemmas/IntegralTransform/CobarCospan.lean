import Mathlib.AlgebraicTopology.SimplicialObject.Basic
import Mathlib.CategoryTheory.Limits.Shapes.FiniteProducts
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic
import Mathlib.Order.Interval.Finset.Fin

/-!
# The cosimplicial object of a cospan

For maps `p₁ : X₁ ⟶ Y` and `p₂ : X₂ ⟶ Y` the products `(X₁ × X₂) × Yⁿ` form a cosimplicial
object: the copies of `Y` sit in the gaps of `[n]`, with the two ends filled by `p₁` and `p₂`.
It is augmented by the fibre product, the augmentation square at level zero is cartesian, and so
is, for every map `α`, the square of the coface `δ 0` against `α` and its shift. These squares
are the ones at which base change compares the two monads on sheaves on `X₁ × X₂`.
-/

universe v u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial

noncomputable section

namespace IntegralTransform.CobarCospan

/-- The number of indices sent below `i` by a monotone map: the map it induces on gaps. -/
def gap {m n : SimplexCategory} (α : m ⟶ n) (i : ℕ) : ℕ :=
  (Finset.univ.filter fun j : Fin (m.len + 1) => (α.toOrderHom j : ℕ) < i).card

/-- An index precedes the gap over `i` exactly when its image is below `i`. -/
theorem lt_gap_iff {m n : SimplexCategory} (α : m ⟶ n) (i : ℕ) (j : Fin (m.len + 1)) :
    (j : ℕ) < gap α i ↔ (α.toOrderHom j : ℕ) < i := by
  constructor
  · intro h
    by_contra hj
    refine Nat.lt_irrefl _ (h.trans_le ((Finset.card_le_card fun k hk => ?_).trans
      (Fin.card_Iio j).le))
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    simp only [Finset.mem_Iio]
    exact lt_of_not_ge fun hkj => hj (lt_of_le_of_lt (α.toOrderHom.monotone hkj) hk)
  · intro h
    refine Nat.lt_of_succ_le ((Fin.card_Iic j).ge.trans (Finset.card_le_card fun k hk => ?_))
    simp only [Finset.mem_Iic] at hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact lt_of_le_of_lt (α.toOrderHom.monotone hk) h

/-- The gap over `0` is `0`. -/
theorem gap_zero {m n : SimplexCategory} (α : m ⟶ n) : gap α 0 = 0 := by simp [gap]

/-- The gaps beyond the last index are beyond the last index. -/
theorem gap_of_gt {m n : SimplexCategory} (α : m ⟶ n) {i : ℕ} (h : n.len < i) :
    gap α i = m.len + 1 := by
  rw [gap, Finset.filter_true_of_mem fun j _ => by have := (α.toOrderHom j).isLt; omega]
  simp

/-- Gaps are contravariant. -/
theorem gap_comp {l m n : SimplexCategory} (α : l ⟶ m) (β : m ⟶ n) (i : ℕ) :
    gap (α ≫ β) i = gap α (gap β i) := by
  refine congrArg Finset.card (Finset.filter_congr fun j _ => ?_)
  exact (lt_gap_iff β i _).symm

/-- Two maps that agree on which indices lie below `i` have the same gap over `i`. -/
theorem gap_congr {m n n' : SimplexCategory} (α : m ⟶ n) (β : m ⟶ n') {i i' : ℕ}
    (h : ∀ j, (α.toOrderHom j : ℕ) < i ↔ (β.toOrderHom j : ℕ) < i') : gap α i = gap β i' :=
  congrArg Finset.card (Finset.filter_congr fun j _ => h j)

/-- The identity fixes the gaps. -/
theorem gap_id (n : SimplexCategory) {i : ℕ} (h : i ≤ n.len + 1) : gap (𝟙 n) i = i := by
  simp only [gap, SimplexCategory.id_toOrderHom, OrderHom.id_coe, id_eq]
  obtain hi | rfl := h.lt_or_eq
  · refine (congrArg Finset.card ?_).trans (Fin.card_Iio (⟨i, hi⟩ : Fin (n.len + 1)))
    ext j
    simp [Fin.lt_def]
  · rw [Finset.filter_true_of_mem fun j _ => j.isLt]
    simp

/-- The shift of a map, fixing the new first index. -/
def shift {m n : ℕ} (α : ⦋m⦌ ⟶ ⦋n⦌) : ⦋m + 1⦌ ⟶ ⦋n + 1⦌ :=
  SimplexCategory.Hom.mk ⟨Fin.cases 0 fun j => (α.toOrderHom j).succ,
    fun a b h => by
      induction a using Fin.cases with
      | zero => simp
      | succ a =>
        induction b using Fin.cases with
        | zero => simp at h
        | succ b => simpa using α.toOrderHom.monotone (by simpa using h)⟩

/-- The first coface commutes with the shift. -/
theorem comp_shift {m n : ℕ} (α : ⦋m⦌ ⟶ ⦋n⦌) :
    SimplexCategory.δ (0 : Fin (m + 2)) ≫ shift α =
      α ≫ SimplexCategory.δ (0 : Fin (n + 2)) := by
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun j => ?_))
  rfl

/-- The gap of the shift over `1` is `1`. -/
theorem gap_shift_one {m n : ℕ} (α : ⦋m⦌ ⟶ ⦋n⦌) : gap (shift α) 1 = 1 := by
  refine (gap_congr (shift α) (𝟙 ⦋m + 1⦌) (i' := 1) ?_).trans (gap_id _ (by simp))
  refine Fin.cases ?_ fun j => ?_
  · exact iff_of_true Nat.one_pos Nat.one_pos
  · exact iff_of_false (Nat.not_lt.2 (Nat.succ_pos _)) (Nat.not_lt.2 (Nat.succ_pos _))

/-- The first coface pulls the gap over `1` back to the front. -/
theorem gap_δ_zero_one (m : ℕ) : gap (SimplexCategory.δ (0 : Fin (m + 2))) 1 = 0 :=
  Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun _ _ => Nat.not_lt.2 (Nat.succ_pos _))

variable {S : Type u} [Category.{v} S] [CartesianMonoidalCategory S] [HasFiniteProducts S]
  {X₁ X₂ Y : S} (p₁ : X₁ ⟶ Y) (p₂ : X₂ ⟶ Y)

variable (X₁ X₂ Y) in
/-- The level `[n]`: the two ends and a copy of `Y` for each inner gap. -/
abbrev level (n : SimplexCategory) : S := (X₁ ⊗ X₂) ⊗ ∏ᶜ fun _ : Fin n.len => Y

variable (X₁ X₂ Y) in
/-- The projection of a level to the two ends. -/
abbrev ends (n : SimplexCategory) : level X₁ X₂ Y n ⟶ X₁ ⊗ X₂ := fst _ _

/-- The point of `Y` in the `i`-th gap, given by `p₁` in front and by `p₂` at the back. -/
def point (n : SimplexCategory) : ℕ → (level X₁ X₂ Y n ⟶ Y)
  | 0 => ends X₁ X₂ Y n ≫ fst _ _ ≫ p₁
  | i + 1 => if h : i < n.len then snd _ _ ≫ Pi.π _ (⟨i, h⟩ : Fin n.len)
      else ends X₁ X₂ Y n ≫ snd _ _ ≫ p₂

/-- The front gap carries `p₁`. -/
theorem point_zero (n : SimplexCategory) :
    point p₁ p₂ n 0 = ends X₁ X₂ Y n ≫ fst _ _ ≫ p₁ := rfl

/-- The inner gaps carry the copies of `Y`. -/
theorem point_inner (n : SimplexCategory) (i : Fin n.len) :
    point p₁ p₂ n ((i : ℕ) + 1) = snd _ _ ≫ Pi.π _ i := by simp [point]

/-- The back gap carries `p₂`. -/
theorem point_back (n : SimplexCategory) {i : ℕ} (h : n.len ≤ i) :
    point p₁ p₂ n (i + 1) = ends X₁ X₂ Y n ≫ snd _ _ ≫ p₂ := by
  simp [point, Nat.not_lt.2 h]

/-- The map of levels induced by `α`. -/
def levelMap {m n : SimplexCategory} (α : m ⟶ n) : level X₁ X₂ Y m ⟶ level X₁ X₂ Y n :=
  lift (ends X₁ X₂ Y m) (Pi.lift fun i => point p₁ p₂ m (gap α ((i : ℕ) + 1)))

/-- The maps of levels keep the ends. -/
@[reassoc (attr := simp)]
theorem levelMap_ends {m n : SimplexCategory} (α : m ⟶ n) :
    levelMap p₁ p₂ α ≫ ends X₁ X₂ Y n = ends X₁ X₂ Y m :=
  lift_fst _ _

/-- The maps of levels pull points back along gaps. -/
@[reassoc]
theorem levelMap_point {m n : SimplexCategory} (α : m ⟶ n) (i : ℕ) :
    levelMap p₁ p₂ α ≫ point p₁ p₂ n i = point p₁ p₂ m (gap α i) := by
  cases i with
  | zero => rw [gap_zero, point_zero, point_zero, levelMap_ends_assoc]
  | succ i =>
    by_cases h : i < n.len
    · rw [point_inner p₁ p₂ n ⟨i, h⟩, levelMap, lift_snd_assoc, Pi.lift_π]
    · rw [gap_of_gt α (by omega), point_back p₁ p₂ n (by omega),
        point_back p₁ p₂ m le_rfl, levelMap_ends_assoc]

/-- Maps into a level are determined by the ends and the points. -/
theorem level_ext {T : S} {n : SimplexCategory} {f g : T ⟶ level X₁ X₂ Y n}
    (he : f ≫ ends X₁ X₂ Y n = g ≫ ends X₁ X₂ Y n)
    (hp : ∀ i < n.len, f ≫ point p₁ p₂ n (i + 1) = g ≫ point p₁ p₂ n (i + 1)) : f = g := by
  refine CartesianMonoidalCategory.hom_ext _ _ he (Pi.hom_ext _ _ fun i => ?_)
  simpa [point_inner] using hp i i.isLt

/-- The identity induces the identity of levels. -/
theorem levelMap_id (n : SimplexCategory) : levelMap p₁ p₂ (𝟙 n) = 𝟙 (level X₁ X₂ Y n) :=
  level_ext p₁ p₂ (by simp) fun i hi => by
    rw [levelMap_point, gap_id n (by omega), Category.id_comp]

/-- The maps of levels compose. -/
@[reassoc]
theorem levelMap_comp {l m n : SimplexCategory} (α : l ⟶ m) (β : m ⟶ n) :
    levelMap p₁ p₂ (α ≫ β) = levelMap p₁ p₂ α ≫ levelMap p₁ p₂ β :=
  level_ext p₁ p₂ (by simp) fun i _ => by
    rw [levelMap_point, Category.assoc, levelMap_point, levelMap_point, gap_comp]

/-- The cosimplicial object of a cospan. -/
def cosimplicial : CosimplicialObject S where
  obj n := level X₁ X₂ Y n
  map α := levelMap p₁ p₂ α
  map_id n := levelMap_id p₁ p₂ n
  map_comp α β := levelMap_comp p₁ p₂ α β

/-- The square of the first coface against a map and its shift is cartesian: this is the
Beck–Chevalley condition of the cosimplicial object. -/
theorem isPullback_shift {m n : ℕ} (α : ⦋m⦌ ⟶ ⦋n⦌) :
    IsPullback (levelMap p₁ p₂ α) (levelMap p₁ p₂ (SimplexCategory.δ (0 : Fin (m + 2))))
      (levelMap p₁ p₂ (SimplexCategory.δ (0 : Fin (n + 2)))) (levelMap p₁ p₂ (shift α)) := by
  have hds : ∀ k : ℕ, levelMap p₁ p₂ (SimplexCategory.δ (0 : Fin (k + 2))) ≫
      levelMap p₁ p₂ (SimplexCategory.σ (0 : Fin (k + 1))) = 𝟙 _ := fun k => by
    rw [← levelMap_comp, ← levelMap_id]
    exact congrArg _ SimplexCategory.δ_comp_σ_self
  have w := congrArg (levelMap p₁ p₂) (comp_shift α)
  rw [levelMap_comp, levelMap_comp] at w
  have key : ∀ c : PullbackCone (levelMap p₁ p₂ (SimplexCategory.δ (0 : Fin (n + 2))))
      (levelMap p₁ p₂ (shift α)),
      c.snd ≫ levelMap p₁ p₂ (SimplexCategory.σ (0 : Fin (m + 1))) ≫
        levelMap p₁ p₂ (SimplexCategory.δ (0 : Fin (m + 2))) = c.snd := by
    intro c
    have hc : c.snd ≫ point p₁ p₂ ⦋m + 1⦌ 1 = c.snd ≫ point p₁ p₂ ⦋m + 1⦌ 0 := by
      have h1 := congrArg (· ≫ point p₁ p₂ ⦋n + 1⦌ 1) c.condition
      have h0 := congrArg (· ≫ point p₁ p₂ ⦋n + 1⦌ 0) c.condition
      simp only [Category.assoc, levelMap_point, gap_δ_zero_one, gap_shift_one, gap_zero] at h0 h1
      exact h1.symm.trans h0
    rw [← levelMap_comp]
    refine level_ext p₁ p₂ (by simp) fun i hi => ?_
    rw [Category.assoc, levelMap_point]
    have hi' : i < m + 1 := hi
    rcases i with _ | i
    · rw [gap_comp, gap_δ_zero_one, gap_zero]
      exact hc.symm
    · refine congrArg (c.snd ≫ point p₁ p₂ _ ·) ?_
      refine (gap_congr _ (𝟙 ⦋m + 1⦌) (i' := i + 2) ?_).trans
        (gap_id _ (show i + 2 ≤ m + 1 + 1 by omega))
      refine Fin.cases ?_ fun j => ?_ <;> simp [SimplexCategory.σ, SimplexCategory.δ]
  refine ⟨⟨w.symm⟩, ⟨PullbackCone.IsLimit.mk _
    (fun c => c.snd ≫ levelMap p₁ p₂ (SimplexCategory.σ (0 : Fin (m + 1)))) (fun c => ?_)
    (fun c => (Category.assoc _ _ _).trans (key c))
    fun c l _ hl => by rw [← hl, Category.assoc, hds, Category.comp_id]⟩⟩
  let hs : SplitMono (levelMap p₁ p₂ (SimplexCategory.δ (0 : Fin (n + 2)))) := ⟨_, hds n⟩
  have := hs.mono
  rw [← cancel_mono (levelMap p₁ p₂ (SimplexCategory.δ (0 : Fin (n + 2)))), Category.assoc,
    ← w, Category.assoc, reassoc_of% key c]
  exact c.condition.symm

variable {P : S} {a : P ⟶ X₁} {b : P ⟶ X₂}

/-- The component of the augmentation at a level. -/
def augmentationApp (a : P ⟶ X₁) (b : P ⟶ X₂) (n : SimplexCategory) : P ⟶ level X₁ X₂ Y n :=
  lift (lift a b) (Pi.lift fun _ => a ≫ p₁)

/-- The augmentation has every point equal. -/
theorem augmentationApp_point (w : a ≫ p₁ = b ≫ p₂) (n : SimplexCategory) (i : ℕ) :
    augmentationApp p₁ a b n ≫ point p₁ p₂ n i = a ≫ p₁ := by
  cases i with
  | zero => rw [point_zero, augmentationApp, lift_fst_assoc, lift_fst_assoc]
  | succ i =>
    by_cases h : i < n.len
    · rw [point_inner p₁ p₂ n ⟨i, h⟩, augmentationApp, lift_snd_assoc, Pi.lift_π]
    · rw [point_back p₁ p₂ n (by omega), augmentationApp, lift_fst_assoc, lift_snd_assoc, w]

/-- The augmentation is compatible with the maps of levels. -/
theorem augmentationApp_levelMap (w : a ≫ p₁ = b ≫ p₂) {m n : SimplexCategory} (α : m ⟶ n) :
    augmentationApp p₁ a b m ≫ levelMap p₁ p₂ α = augmentationApp p₁ a b n :=
  level_ext p₁ p₂ (by simp [augmentationApp]) fun i _ => by
    rw [Category.assoc, levelMap_point, augmentationApp_point p₁ p₂ w,
      augmentationApp_point p₁ p₂ w]

/-- The augmentation by a commutative square over the cospan. -/
def augmentation (w : a ≫ p₁ = b ≫ p₂) :
    (Functor.const SimplexCategory).obj P ⟶ cosimplicial p₁ p₂ where
  app n := augmentationApp p₁ a b n
  naturality _ _ α := (Category.id_comp _).trans (augmentationApp_levelMap p₁ p₂ w α).symm

/-- The augmentation square of a fibre product is cartesian at level zero. -/
theorem isPullback_augmentation (h : IsPullback a b p₁ p₂) :
    IsPullback (augmentationApp p₁ a b ⦋0⦌) (augmentationApp p₁ a b ⦋0⦌)
      (levelMap p₁ p₂ (SimplexCategory.δ (0 : Fin 2)))
      (levelMap p₁ p₂ (SimplexCategory.δ (1 : Fin 2))) := by
  have ext₀ : ∀ {T : S} {f g : T ⟶ level X₁ X₂ Y ⦋0⦌},
      f ≫ ends X₁ X₂ Y _ = g ≫ ends X₁ X₂ Y _ → f = g := fun he =>
    level_ext p₁ p₂ he fun i hi => absurd hi (Nat.not_lt_zero i)
  have key : ∀ c : PullbackCone (levelMap p₁ p₂ (SimplexCategory.δ (0 : Fin 2)))
      (levelMap p₁ p₂ (SimplexCategory.δ (1 : Fin 2))), c.fst = c.snd ∧
      (c.fst ≫ ends X₁ X₂ Y _ ≫ fst _ _) ≫ p₁ = (c.fst ≫ ends X₁ X₂ Y _ ≫ snd _ _) ≫ p₂ := by
    intro c
    have he : c.fst = c.snd := ext₀ (by simpa using congrArg (· ≫ ends X₁ X₂ Y _) c.condition)
    have h1 := congrArg (· ≫ point p₁ p₂ ⦋1⦌ 1) c.condition
    have g₁ : gap (SimplexCategory.δ (1 : Fin 2)) 1 = 0 + 1 := by decide
    simp only [Category.assoc, levelMap_point, gap_δ_zero_one, g₁, point_zero,
      point_back p₁ p₂ ⦋0⦌ (Nat.le_refl 0), ← he] at h1
    exact ⟨he, by simpa using h1⟩
  refine ⟨⟨(augmentationApp_levelMap p₁ p₂ h.w _).trans
      (augmentationApp_levelMap p₁ p₂ h.w _).symm⟩,
    ⟨PullbackCone.IsLimit.mk _ (fun c => h.lift _ _ (key c).2) (fun c => ?_) (fun c => ?_)
      fun c l hl _ => ?_⟩⟩
  · exact ext₀ (by ext <;> simp [augmentationApp])
  · exact ((ext₀ (by ext <;> simp [augmentationApp])) : _ = c.fst).trans (key c).1
  · apply h.hom_ext <;> simp [← hl, augmentationApp]

end IntegralTransform.CobarCospan
