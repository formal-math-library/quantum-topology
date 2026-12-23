import Canon.Lemmas.FurtherProofs.MultifusionClassification.Corners.Monomial
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Corners.UnionAdjoints

/-!
# Weak equivalences of monomial matrices

A weak equivalence of linear Gray categories with finitely many objects gives a weak equivalence of
the linear Gray monoids of monomial matrices.

## Main results

* `FurtherProofs.GrayCategories.isCondensate_families`: families of condensates are condensates.
* `FurtherProofs.GrayCategories.isWeakEquivalence_monomialMap`: the weak equivalence.
-/

universe w u

open CategoryTheory HigherFusion Limits

namespace FurtherProofs.GrayCategories

variable {k : Type w} [Field k]

section

variable {B : LinearTwoCat.{w, u} k} {α : Type*} {p : α → B} {y : B}

/-- A condensate of sums is a condensate of arbitrarily many members of a sequence. -/
theorem exists_sequence (h : B.IsCondensate p y) {a₀ : α} (f₀ : y ⟶ p a₀) (g₀ : p a₀ ⟶ y) :
    ∃ (n : ℕ) (a : ℕ → α) (f : ∀ t, y ⟶ p (a t)) (g : ∀ t, p (a t) ⟶ y)
      (s : ∀ t, 𝟙 y ⟶ f t ≫ g t) (r : ∀ t, f t ≫ g t ⟶ 𝟙 y),
      ∀ m, n ≤ m → ∑ t ∈ Finset.range m, s t ≫ r t = 𝟙 (𝟙 y) := by
  obtain ⟨n, a, f, g, s, r, h⟩ := h
  let T := Σ (a : α) (f : y ⟶ p a) (g : p a ⟶ y), (𝟙 y ⟶ f ≫ g) × (f ≫ g ⟶ 𝟙 y)
  let t (m : ℕ) : T := if h : m < n then ⟨a ⟨m, h⟩, f _, g _, s _, r _⟩ else ⟨a₀, f₀, g₀, 0, 0⟩
  refine ⟨n, fun m => (t m).1, fun m => (t m).2.1, fun m => (t m).2.2.1, fun m => (t m).2.2.2.1,
    fun m => (t m).2.2.2.2, fun m hm => ?_⟩
  let v (x : T) : 𝟙 y ⟶ 𝟙 y := x.2.2.2.1 ≫ x.2.2.2.2
  have h₁ (i : Fin n) : v (t i) = s i ≫ r i := congrArg v (dif_pos i.2)
  have h₂ {i : ℕ} (hi : ¬ i < n) : v (t i) = 0 := (congrArg v (dif_neg hi)).trans zero_comp
  change ∑ i ∈ Finset.range m, v (t i) = _
  rw [← Finset.sum_subset (Finset.range_subset_range.2 hm) fun i _ hi =>
    h₂ fun hi' => hi (Finset.mem_range.2 hi'), Finset.sum_range]
  exact (Finset.sum_congr rfl fun i _ => h₁ i).trans h

end

section

variable {ι : Type} [Finite ι] {B : ι → LinearTwoCat.{w, u} k} {α : ι → Type*} {p : ∀ i, α i → B i}
  {y : ∀ i, B i}

/-- A family of condensates of sums is a condensate of sums of families. -/
theorem isCondensate_families (h : ∀ i, (B i).IsCondensate (p i) (y i))
    (h₀ : ∀ i, ∃ a, Nonempty (y i ⟶ p i a) ∧ Nonempty (p i a ⟶ y i)) :
    (families B).IsCondensate (fun (a : ∀ i, α i) i => p i (a i)) y := by
  choose a₀ f₀ g₀ using h₀
  choose n a f g s r h using fun i => exists_sequence (h i) (f₀ i).some (g₀ i).some
  obtain ⟨m, hm⟩ := (Set.finite_range n).bddAbove
  refine ⟨m, fun t i => a i t, fun t i => f i t, fun t i => g i t, fun t i => s i t,
    fun t i => r i t, funext fun i => ?_⟩
  exact (Finset.sum_apply i Finset.univ fun (t : Fin m) i => s i t ≫ r i t).trans
    ((Finset.sum_range fun t => s i t ≫ r i t).symm.trans (h i m (hm ⟨i, rfl⟩)))

variable {C : ι → LinearTwoCat.{w, u} k} {φ : ∀ i, B i → C i}
  {Φ : ∀ i, LinearTwoFun (B i) (C i) (φ i)}

/-- Strict 2-functors that are equivalences on categories of 1-morphisms give one on families. -/
theorem isEquivalence_familiesMap (h : ∀ i (x y : B i), ((Φ i).map x y).IsEquivalence)
    (X Y : families B) : ((familiesMap (fun i => i) Φ).map X Y).IsEquivalence where
  full := ⟨fun θ => ⟨fun i => ((Φ i).map _ _).preimage (θ i),
    funext fun i => ((Φ i).map _ _).map_preimage (θ i)⟩⟩
  faithful := ⟨fun h => funext fun i => ((Φ i).map _ _).map_injective (congrFun h i)⟩
  essSurj := ⟨fun F => ⟨fun i => ((Φ i).map _ _).objPreimage (F i),
    ⟨familiesIso fun i => ((Φ i).map _ _).objObjPreimageIso (F i)⟩⟩⟩

end

section

variable {J : Type} {B C : J → LinearTwoCat.{w, u} k} {φ : ∀ j, B j → C j}
  {Φ : ∀ j, LinearTwoFun (B j) (C j) (φ j)}

/-- Strict 2-functors that are equivalences on categories of 1-morphisms give one on disjoint
unions. -/
theorem isEquivalence_unionMap (h : ∀ j (x y : B j), ((Φ j).map x y).IsEquivalence) :
    ∀ a b : union B, ((unionMap (p := fun j => j) Φ).map a b).IsEquivalence := fun a b =>
  { full := ⟨fun {F G} θ => by
      cases F with
      | zero => exact ⟨PUnit.unit, rfl⟩
      | of f =>
        cases G with
        | zero => exact ⟨PUnit.unit, rfl⟩
        | of g => exact ⟨((Φ _).map _ _).preimage θ, ((Φ _).map _ _).map_preimage θ⟩⟩
    faithful := ⟨fun {F G θ η} h => by
      cases F with
      | zero => rfl
      | of f =>
        cases G with
        | zero => rfl
        | of g => exact ((Φ _).map _ _).map_injective h⟩
    essSurj := ⟨fun G => by
      obtain ⟨i, x⟩ := a
      obtain ⟨j, y⟩ := b
      cases G with
      | zero => exact ⟨zeroHom _ _, ⟨Iso.refl _⟩⟩
      | of g => exact ⟨.of (((Φ _).map _ _).objPreimage g),
          ⟨(inclusion C _ _ _).mapIso (((Φ _).map _ _).objObjPreimageIso g)⟩⟩⟩ }

end

open Monomial in
/-- **A weak equivalence of linear Gray categories gives one of monomial matrices.** -/
theorem isWeakEquivalence_monomialMap {ι : Type} [Finite ι] {S : Submonoid (Function.End ι)}
    {D D' : LinearGrayCat.{w, u} k ι} {Φ : D ⟶ D'}
    (hΦ : LinearGrayCat.Functor.IsWeakEquivalence Φ) (hD : ∀ i j, Nonempty (D.hom i j))
    (hD' : ∀ i j (x y : D'.hom i j), HasZeroObject (x ⟶ y)) :
    LinearGrayCat.Functor.IsWeakEquivalence (monomialMap (S := S) Φ) where
  isEquivalence _ _ := isEquivalence_unionMap fun σ =>
    isEquivalence_familiesMap fun i => hΦ.isEquivalence i (σ.1 i)
  generates _ _ := by
    rintro ⟨σ, y⟩
    have h₀ (i : ι) : ∃ x : D.hom i (σ.1 i), Nonempty (y i ⟶ Φ.obj i (σ.1 i) x) ∧
        Nonempty (Φ.obj i (σ.1 i) x ⟶ y i) :=
      ⟨(hD i (σ.1 i)).some, (hD' _ _ _ _).zero.nonempty, (hD' _ _ _ _).zero.nonempty⟩
    obtain ⟨n, a, h⟩ := (isCondensate_families (fun i => hΦ.generates i (σ.1 i) (y i)) h₀).map
      (inclusionFun (shape S D') σ)
    exact ⟨n, fun t => ⟨σ, a t⟩, h⟩

end FurtherProofs.GrayCategories
