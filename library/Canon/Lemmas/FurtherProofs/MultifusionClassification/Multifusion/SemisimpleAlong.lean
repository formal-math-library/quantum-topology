/-
Finite semisimple linear categories from functors whose evaluations have a linear section.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.NaturalRetract
import Mathlib.CategoryTheory.Retract

/-!
# Semisimplicity along a functor

Let `H : A ⥤ B` be a linear functor from a finite semisimple linear category, such that the objects
of `B` are retracts of values, and suppose that the morphisms `H.obj a ⟶ H.obj a'` come from the
morphisms `a ⟶ P.obj a'` for a functor `P` that acts on `H`.  If the action has a natural section
that is linear over `P`, then `B` is finite semisimple.

* `FurtherProofs.MultifusionClassification.isFiniteSemisimple_of_section`: the criterion.
-/

universe w v₁ v₂ u₁ u₂

open CategoryTheory Limits

namespace FurtherProofs.MultifusionClassification

variable {k : Type w} [Field k] {A : Type u₁} [Category.{v₁} A] [Preadditive A] [Linear k A]
  {B : Type u₂} [Category.{v₂} B] [Preadditive B] [Linear k B] {H : A ⥤ B} {P : A ⥤ A}

section

omit [Preadditive A] [Preadditive B] in
/-- Generalised inverses along a functor whose evaluations have a linear section. -/
theorem exists_regular_of_section (q : ∀ a, P.obj (P.obj a) ⟶ P.obj a) (e : P ⋙ H ⟶ H)
    (s : H ⟶ P ⋙ H) (hse : s ≫ e = 𝟙 H)
    (hq : ∀ a, H.map (q a) ≫ e.app a = e.app (P.obj a) ≫ e.app a)
    (hs : ∀ a, e.app a ≫ s.app a = s.app (P.obj a) ≫ H.map (q a))
    (hA : ∀ {a a' : A} (f : a ⟶ a'), ∃ g : a' ⟶ a, f ≫ g ≫ f = f) {a a' : A}
    (f : a ⟶ P.obj a') :
    ∃ g : H.obj a' ⟶ H.obj a, (H.map f ≫ e.app a') ≫ g ≫ H.map f ≫ e.app a' =
      H.map f ≫ e.app a' := by
  obtain ⟨g, hg⟩ := hA (P.map f ≫ q a')
  have h₁ : e.app a ≫ H.map f ≫ e.app a' = H.map (P.map f ≫ q a') ≫ e.app a' := by
    have h := e.naturality f
    simp only [Functor.comp_map] at h
    rw [H.map_comp, Category.assoc, hq, ← reassoc_of% h]
  have h₂ : (H.map f ≫ e.app a') ≫ s.app a' = s.app a ≫ H.map (P.map f ≫ q a') := by
    have h := s.naturality f
    simp only [Functor.comp_map] at h
    rw [H.map_comp, Category.assoc, hs, ← reassoc_of% h]
  have h₃ (c : A) : s.app c ≫ e.app c = 𝟙 (H.obj c) := congr_app hse c
  refine ⟨s.app a' ≫ H.map g ≫ e.app a, ?_⟩
  calc _ = ((H.map f ≫ e.app a') ≫ s.app a') ≫ H.map g ≫ e.app a ≫ H.map f ≫ e.app a' := by
        simp only [Category.assoc]
    _ = s.app a ≫ H.map ((P.map f ≫ q a') ≫ g ≫ P.map f ≫ q a') ≫ e.app a' := by
        rw [h₂, h₁]
        simp only [H.map_comp, Category.assoc]
    _ = _ := by rw [hg, ← h₁, reassoc_of% h₃ a]

end

/-- A linear category is finite semisimple if it has a functor from a finite semisimple one such
that the morphisms between values are given by an action with a linear section. -/
theorem isFiniteSemisimple_of_section (h : Linear.IsFiniteSemisimple k A) [H.Additive]
    [H.Linear k] (q : ∀ a, P.obj (P.obj a) ⟶ P.obj a) (e : P ⋙ H ⟶ H)
    (s : H ⟶ P ⋙ H) (hse : s ≫ e = 𝟙 H)
    (hq : ∀ a, H.map (q a) ≫ e.app a = e.app (P.obj a) ≫ e.app a)
    (hs : ∀ a, e.app a ≫ s.app a = s.app (P.obj a) ≫ H.map (q a))
    (he : ∀ {a a' : A} (t : H.obj a ⟶ H.obj a'), ∃ f : a ⟶ P.obj a', H.map f ≫ e.app a' = t)
    (hr : ∀ b : B, ∃ a : A, Nonempty (Retract b (H.obj a))) [HasFiniteBiproducts B]
    [IsIdempotentComplete B] : Linear.IsFiniteSemisimple k B := by
  have hreg {b b' : B} (t : b ⟶ b') : ∃ t' : b' ⟶ b, t ≫ t' ≫ t = t := by
    obtain ⟨a, ⟨r⟩⟩ := hr b
    obtain ⟨a', ⟨r'⟩⟩ := hr b'
    obtain ⟨f, hf⟩ := he (r.r ≫ t ≫ r'.i)
    obtain ⟨g, hg⟩ := exists_regular_of_section q e s hse hq hs
      (fun f => Linear.IsFiniteSemisimple.exists_regular h f) f
    rw [hf] at hg
    refine ⟨r'.i ≫ g ≫ r.r, ?_⟩
    have h' := congrArg (fun x => r.i ≫ x ≫ r'.r) hg
    simpa using h'
  have hfin (b b' : B) : Module.Finite k (b ⟶ b') := by
    obtain ⟨a, ⟨r⟩⟩ := hr b
    obtain ⟨a', ⟨r'⟩⟩ := hr b'
    have := h.2.1 a (P.obj a')
    refine Module.Finite.of_surjective ((Linear.leftComp k b' r.i) ∘ₗ
      (Linear.rightComp k (H.obj a) (e.app a' ≫ r'.r)) ∘ₗ
        (H.mapLinearMap k : (a ⟶ P.obj a') →ₗ[k] _)) fun t => ?_
    obtain ⟨f, hf⟩ := he (r.r ≫ t ≫ r'.i)
    refine ⟨f, ?_⟩
    change r.i ≫ H.map f ≫ e.app a' ≫ r'.r = t
    rw [reassoc_of% hf]
    simp
  obtain ⟨S, hS⟩ := h.2.2
  have hG (b : B) (hb : 𝟙 b ≠ 0) : ∃ (j : S) (f : H.obj j.1 ⟶ b), f ≠ 0 := by
    obtain ⟨a, ⟨r⟩⟩ := hr b
    obtain ⟨n, T, i, p, hT, hsum⟩ := Linear.IsFiniteSemisimple.exists_cover h a
    by_contra! hcon
    refine hb ?_
    rw [← r.retract, ← Category.id_comp r.r, ← H.map_id, ← hsum, H.map_sum, Preadditive.sum_comp,
      Preadditive.comp_sum]
    refine Finset.sum_eq_zero fun c _ => ?_
    obtain ⟨U, hU, ⟨φ⟩⟩ := hS (T c) (hT c)
    have h₀ := hcon ⟨U, hU⟩ (H.map (φ.inv ≫ i c) ≫ r.r)
    have : H.map (p c ≫ i c) = H.map (p c ≫ φ.hom) ≫ H.map (φ.inv ≫ i c) := by
      rw [← H.map_comp]; simp
    rw [this, Category.assoc, h₀, comp_zero, comp_zero]
  have := SemisimpleAbelian.isFiniteAbelian_of_regular k hreg hfin (fun j : S => H.obj j.1) hG
  have := SemisimpleAbelian.isSemisimple_of_regular k hreg fun b : B => hfin b b
  exact TensorCat.linearIsFiniteSemisimple_of_isFiniteAbelian k B

end FurtherProofs.MultifusionClassification
