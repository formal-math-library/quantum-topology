import Mathlib.CategoryTheory.Idempotents.Basic
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# The minus part of an involution of a double cover

Let an idempotent complete additive category in which `2` is invertible have an involution `t` of
the identity, and let `S` be a conservative additive functor out of it.  Suppose each object `M`
of the target has a terminal arrow `ε : S R ⟶ M` such that `(ε, S t ≫ ε)` exhibits `S R` as a
product of two copies of `M`.  Then `S` is an equivalence on the objects on which `t` is minus
one, as for pullback of sheaves along a double cover and the sheaves of sign representation.

## Main results

* `CategoryTheory.Functor.isEquivalence_ι_comp_of_involution`: the statement.
-/

namespace CategoryTheory.Functor

open Category Idempotents

variable {A C : Type*} [Category* A] [Category* C] [Preadditive A] [Preadditive C]
  [IsIdempotentComplete A] {S : A ⥤ C} [S.Additive] [S.ReflectsIsomorphisms]

/-- The functor is an equivalence on the minus part of the involution. -/
theorem isEquivalence_ι_comp_of_involution (t : ∀ X : A, X ⟶ X)
    (hnat : ∀ {X Y : A} (f : X ⟶ Y), f ≫ t Y = t X ≫ f) (htt : ∀ X, t X ≫ t X = 𝟙 X)
    (h2 : ∀ X : A, IsIso (𝟙 X + 𝟙 X))
    (hR : ∀ M : C, ∃ (R : A) (ε : S.obj R ⟶ M),
      (∀ X : A, Function.Bijective fun f : X ⟶ R => S.map f ≫ ε) ∧
      ∀ N : C, Function.Bijective fun g : N ⟶ S.obj R => (g ≫ ε, g ≫ S.map (t R) ≫ ε))
    (P : ObjectProperty A) (hP : ∀ X, P X ↔ t X = -𝟙 X) :
    (P.ι ⋙ S).IsEquivalence := by
  -- the terminal arrow out of an object of the minus part
  have key : ∀ M : C, ∃ (G : A) (η : S.obj G ⟶ M), P G ∧ IsIso η ∧
      ∀ X, P X → Function.Bijective fun f : X ⟶ G => S.map f ≫ η := by
    intro M
    obtain ⟨R, ε, hu, hs⟩ := hR M
    have := h2 R
    let c : R ⟶ R := CategoryTheory.inv (𝟙 R + 𝟙 R)
    let d : R ⟶ R := 𝟙 R - t R
    have htd : t R ≫ d = -d := by simp [d, Preadditive.comp_sub, htt]
    have hd : d ≫ d = (𝟙 R + 𝟙 R) ≫ d := by
      rw [show d ≫ d = d - t R ≫ d by simp [d, Preadditive.sub_comp], htd]
      simp [Preadditive.add_comp]
    have hcd : d ≫ c = c ≫ d := by
      rw [IsIso.eq_inv_comp, ← assoc, IsIso.comp_inv_eq]
      simp
    have he : (c ≫ d) ≫ c ≫ d = c ≫ d := by
      rw [assoc, ← assoc d c d, hcd, assoc, hd, IsIso.inv_hom_id_assoc]
    obtain ⟨G, i, r, hir, hri⟩ := IsIdempotentComplete.idempotents_split R (c ≫ d) he
    have hit : i ≫ t R = -i := by
      have hdt : d ≫ t R = -d := by rw [hnat, htd]
      calc i ≫ t R = i ≫ (r ≫ i) ≫ t R := by rw [assoc, reassoc_of% hir]
        _ = -(i ≫ (r ≫ i)) := by rw [hri, assoc, hdt, Preadditive.comp_neg, Preadditive.comp_neg]
        _ = -i := by rw [reassoc_of% hir]
    have hG : P G := by
      rw [hP]
      calc t G = (t G ≫ i) ≫ r := by rw [assoc, hir, comp_id]
        _ = -𝟙 G := by rw [← hnat, hit, Preadditive.neg_comp, hir]
    have fix : ∀ {X : A} (f : X ⟶ R), f ≫ t R = -f → f ≫ r ≫ i = f := by
      intro X f hf
      rw [hri, ← hcd, ← assoc]
      have : f ≫ d = f ≫ (𝟙 R + 𝟙 R) := by
        simp [d, Preadditive.comp_sub, Preadditive.comp_add, hf]
      rw [this, assoc, IsIso.hom_inv_id, comp_id]
    obtain ⟨g, hg⟩ := (hs M).2 (𝟙 M, -𝟙 M)
    rw [Prod.mk.injEq] at hg
    have hg₁ : g ≫ ε = 𝟙 M := hg.1
    have hg₂ : g ≫ S.map (t R) ≫ ε = -𝟙 M := hg.2
    have hgt : g ≫ S.map (t R) = -g := (hs M).1 (Prod.ext
      (by simp [hg₁, hg₂])
      (by
        simp only [Preadditive.neg_comp, hg₂, neg_neg, assoc, ← S.map_comp_assoc, htt]
        simp [hg₁]))
    have hge : g ≫ S.map (r ≫ i) = g := by
      rw [hri, ← hcd, S.map_comp, ← assoc,
        show g ≫ S.map d = g ≫ S.map (𝟙 R + 𝟙 R) by
          simp [d, S.map_sub, S.map_add, Preadditive.comp_sub, Preadditive.comp_add, hgt],
        assoc, ← S.map_comp, IsIso.hom_inv_id, S.map_id, comp_id]
    refine ⟨G, S.map i ≫ ε, hG, ?_, fun X hX => ?_⟩
    · have hinj : ∀ h h' : S.obj G ⟶ S.obj G,
          h ≫ S.map i ≫ ε = h' ≫ S.map i ≫ ε → h = h' := by
        intro h h' e
        have : h ≫ S.map i = h' ≫ S.map i := (hs _).1 (Prod.ext (by simpa using e) (by
          simp only [assoc, ← S.map_comp_assoc, hit, S.map_neg, Preadditive.neg_comp,
            Preadditive.comp_neg]
          rw [e]))
        simpa [← S.map_comp, hir] using congrArg (· ≫ S.map r) this
      have hs' : (g ≫ S.map r) ≫ S.map i ≫ ε = 𝟙 M := by
        rw [assoc, ← S.map_comp_assoc, reassoc_of% hge, hg₁]
      exact ⟨g ≫ S.map r, hinj _ _ (by rw [assoc, hs', comp_id, id_comp]), hs'⟩
    · refine ⟨fun f f' e => ?_, fun φ => ?_⟩
      · have : f ≫ i = f' ≫ i := (hu X).1 (by simpa using e)
        simpa [hir] using congrArg (· ≫ r) this
      · obtain ⟨f, hf⟩ := (hu X).2 φ
        have : f ≫ t R = -f := by
          rw [hnat, (hP X).1 hX, Preadditive.neg_comp, id_comp]
        refine ⟨f ≫ r, ?_⟩
        dsimp only
        rw [← S.map_comp_assoc, assoc, fix f this]
        exact hf
  have hff : ∀ X Y : P.FullSubcategory, Function.Bijective (S.map : (X.obj ⟶ Y.obj) → _) := by
    intro X Y
    obtain ⟨G, η, hG, hη, hu⟩ := key (S.obj Y.obj)
    obtain ⟨φ, hφ⟩ := (hu Y.obj Y.property).2 (𝟙 _)
    dsimp only at hφ
    have : IsIso (S.map φ) := by
      have : IsIso (S.map φ ≫ η) := by rw [hφ]; infer_instance
      exact IsIso.of_isIso_comp_right (S.map φ) η
    have : IsIso φ := isIso_of_reflects_iso φ S
    refine ⟨fun f f' e => (cancel_mono φ).1 ((hu X.obj X.property).1 ?_), fun ψ => ?_⟩
    · dsimp only
      rw [S.map_comp, S.map_comp, e]
    · obtain ⟨f, hf⟩ := (hu X.obj X.property).2 ψ
      refine ⟨f ≫ CategoryTheory.inv φ, ?_⟩
      dsimp only at hf
      rw [← cancel_mono (S.map φ), ← S.map_comp, assoc, IsIso.inv_hom_id, comp_id, ← hf,
        ← cancel_mono η, assoc, assoc, hφ, comp_id]
  exact
    { faithful := ⟨fun {X Y} f f' e => P.hom_ext ((hff X Y).1 e)⟩
      full := ⟨fun {X Y} ψ => by
        obtain ⟨f, hf⟩ := (hff X Y).2 ψ
        exact ⟨P.homMk f, hf⟩⟩
      essSurj := ⟨fun M => by
        obtain ⟨G, η, hG, hη, -⟩ := key M
        exact ⟨⟨G, hG⟩, ⟨@asIso _ _ _ _ η hη⟩⟩⟩ }

end CategoryTheory.Functor
