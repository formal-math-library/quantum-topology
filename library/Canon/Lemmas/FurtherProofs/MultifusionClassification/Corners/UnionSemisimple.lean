import Canon.Lemmas.FurtherProofs.MultifusionClassification.BaseChange.Multifusion
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.Families
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.Unions

/-!
# Products and disjoint unions of finite semisimple 2-categories

## Main results

* `FurtherProofs.GrayCategories.isFiniteSemisimple_families`: the categories of 1-morphisms of a
  product.
* `FurtherProofs.GrayCategories.isFiniteSemisimple_union`: those of a disjoint union.
-/

universe w u

open CategoryTheory HigherFusion Limits ZeroObject

namespace FurtherProofs.GrayCategories

variable {k : Type w} [Field k]

attribute [local instance] PiAbelian.preadditive

section

variable {ι : Type} [Finite ι] {B : ι → LinearTwoCat.{w, u} k}

/-- Families of 1-morphisms of finite semisimple 2-categories form a finite semisimple category. -/
theorem isFiniteSemisimple_pi (h : ∀ i (x y : B i), Linear.IsFiniteSemisimple k (x ⟶ y))
    (X Y : ∀ i, B i) : Linear.IsFiniteSemisimple k (∀ i, (X i ⟶ Y i)) := by
  have hfin (F G : ∀ i, (X i ⟶ Y i)) : Module.Finite k (F ⟶ G) :=
    ((families B).locallyLinear.homFinite X Y).1 F G
  have (i : ι) := (h i (X i) (Y i)).1
  have : HasFiniteBiproducts (∀ i, (X i ⟶ Y i)) := HasFiniteBiproducts.of_hasFiniteProducts
  have : IsIdempotentComplete (∀ i, (X i ⟶ Y i)) := ⟨fun F p hp => by
    choose Z a b h₁ h₂ using fun i =>
      IsIdempotentComplete.idempotents_split (F i) (p i) (congrFun hp i)
    exact ⟨Z, a, b, funext h₁, funext h₂⟩⟩
  have hreg {F G : ∀ i, (X i ⟶ Y i)} (θ : F ⟶ G) : ∃ η : G ⟶ F, θ ≫ η ≫ θ = θ := by
    choose η hη using fun i => Linear.IsFiniteSemisimple.exists_regular (h i (X i) (Y i)) (θ i)
    exact ⟨η, funext hη⟩
  choose s hs using fun i => (h i (X i) (Y i)).2.2
  let g (i : ι) (t : Option (s i)) : X i ⟶ Y i := t.elim 0 (·.1)
  have hG (F : ∀ i, (X i ⟶ Y i)) (hF : 𝟙 F ≠ 0) :
      ∃ (j : ∀ i, Option (s i)) (θ : (fun i => g i (j i)) ⟶ F), θ ≠ 0 := by
    have hi (i : ι) : ∃ (t : Option (s i)) (θ : g i t ⟶ F i), θ = 0 → 𝟙 (F i) = 0 := by
      by_cases h₀ : 𝟙 (F i) = 0
      · exact ⟨none, 0, fun _ => h₀⟩
      obtain ⟨n, S, a, b, hS, hsum⟩ := Linear.IsFiniteSemisimple.exists_cover (h i _ _) (F i)
      obtain ⟨m, hm⟩ : ∃ m, a m ≠ 0 := by
        by_contra! hcon
        exact h₀ (hsum.symm.trans (Finset.sum_eq_zero fun m _ => by rw [hcon m, comp_zero]))
      obtain ⟨T, hT, ⟨e⟩⟩ := hs i (S m) (hS m)
      exact ⟨some ⟨T, hT⟩, e.inv ≫ a m, fun h₁ => (hm ((cancel_epi e.inv).1
        (h₁.trans comp_zero.symm))).elim⟩
    choose j θ hθ using hi
    exact ⟨j, θ, fun h₀ => hF (funext fun i => hθ i (congrFun h₀ i))⟩
  have := SemisimpleAbelian.isFiniteAbelian_of_regular k hreg hfin _ hG
  have := SemisimpleAbelian.isSemisimple_of_regular k hreg fun F : ∀ i, (X i ⟶ Y i) => hfin F F
  exact TensorCat.linearIsFiniteSemisimple_of_isFiniteAbelian k _

/-- The categories of 1-morphisms of a product of linear 2-categories are finite semisimple if those
of the factors are. -/
theorem isFiniteSemisimple_families (h : ∀ i (x y : B i), Linear.IsFiniteSemisimple k (x ⟶ y))
    (X Y : families B) : Linear.IsFiniteSemisimple k (X ⟶ Y) :=
  isFiniteSemisimple_pi h X Y

end

/-- The categories of 1-morphisms of a disjoint union of linear 2-categories are finite semisimple
if those of its members are. -/
theorem isFiniteSemisimple_union {J : Type} {B : J → LinearTwoCat.{w, u} k}
    (h : ∀ j (x y : B j), Linear.IsFiniteSemisimple k (x ⟶ y)) :
    ∀ a b : union B, Linear.IsFiniteSemisimple k (a ⟶ b) := by
  rintro ⟨i, x⟩ ⟨j, y⟩
  by_cases hij : i = j
  · subst hij
    have := (h i x y).1
    let F := inclusion B i x y
    have : F.Full := ⟨fun θ => ⟨θ, rfl⟩⟩
    have : F.Faithful := ⟨fun h => h⟩
    have : F.EssSurj := ⟨fun G => by
      cases G with
      | zero => exact ⟨0, ⟨{
          hom := PUnit.unit
          inv := PUnit.unit
          hom_inv_id := ((isZero_zero _).eq_of_src _ _ : (0 : (0 : x ⟶ y) ⟶ 0) = 𝟙 0)
          inv_hom_id := rfl }⟩⟩
      | of g => exact ⟨g, ⟨Iso.refl _⟩⟩⟩
    have : F.IsEquivalence := { }
    have : F.Additive := { }
    have : F.Linear k := { }
    exact MultifusionClassification.isFiniteSemisimple_of_isEquivalence
      (B := inObj B i x ⟶ inObj B i y) F (h i x y)
  · have hz (G : inObj B i x ⟶ inObj B j y) : G = zeroHom _ _ := by
      cases G with
      | zero => rfl
      | of => exact (hij rfl).elim
    have hs (G G' : inObj B i x ⟶ inObj B j y) : Subsingleton (G ⟶ G') := by
      rw [hz G]
      exact inferInstanceAs (Subsingleton PUnit)
    let X : ∀ e : Empty, (e.elim : LinearTwoCat.{w, u} k) := fun e => e.elim
    let F : (∀ e : Empty, (X e ⟶ X e)) ⥤ (inObj B i x ⟶ inObj B j y) :=
      (Functor.const _).obj (zeroHom _ _)
    have : F.Full := ⟨fun θ => ⟨fun e => e.elim, (hs _ _).elim _ _⟩⟩
    have : F.Faithful := ⟨fun _ => funext fun e => e.elim⟩
    have : F.EssSurj := ⟨fun G => ⟨fun e => e.elim, ⟨eqToIso (hz G).symm⟩⟩⟩
    have : F.IsEquivalence := { }
    have : F.Additive := ⟨(hs _ _).elim _ _⟩
    have : F.Linear k := ⟨fun _ _ => (hs _ _).elim _ _⟩
    exact MultifusionClassification.isFiniteSemisimple_of_isEquivalence
      (B := inObj B i x ⟶ inObj B j y) F (isFiniteSemisimple_pi (fun e => e.elim) X X)

end FurtherProofs.GrayCategories
