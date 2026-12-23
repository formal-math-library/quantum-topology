/-
Morphisms to a product with two copies of an object whose square has three summands.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.Eigenvalues
import Canon.Lemmas.KazhdanWenzl.BCD.TensorSquare
import Canon.Lemmas.KazhdanWenzl.BCD.TwoGenerators.Monodromy

/-!
# The crossing over an object

Let `X ⊗ X` be the sum of `A`, `B` and the unit object, on which the braiding of `X` with itself
acts by `a`, `b` and `c`.

* `TubaWenzl.HasThreeSummandSquare.exists_eigenRetracts`: the summands with these scalars.
* `TubaWenzl.HasThreeSummandSquare.exists_eq_comp`: the morphisms from `U` to `(V ⊗ X) ⊗ X` come
  from `V ⊗ A` if `U` occurs neither in `V ⊗ B` nor in `V`.
* `TubaWenzl.HasThreeSummandSquare.eq_zero_of_comp_lastTwo_eq`: the crossing does not have the
  eigenvalue `b` there if `U` does not occur in `V ⊗ B`.
-/

namespace TubaWenzl

open CategoryTheory MonoidalCategory BraidedCategory TensorCat KazhdanWenzl

universe w v u

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [IsTensor k C] [IsSemisimple C]
  {X A B : C} {a b c : k}

namespace HasThreeSummandSquare

/-- The three summands of `X ⊗ X` with the scalars of the braiding. -/
theorem exists_eigenRetracts (h : HasThreeSummandSquare X A B) (he : HasEigenvalues X A B a b c) :
    ∃ (p : Retract A (X ⊗ X)) (q : Retract B (X ⊗ X)) (n : Retract (𝟙_ C) (X ⊗ X)),
      p.r ≫ p.i + q.r ≫ q.i + n.r ≫ n.i = 𝟙 (X ⊗ X) ∧
      p.i ≫ (β_ X X).hom = a • p.i ∧ (β_ X X).hom ≫ p.r = a • p.r ∧
      (β_ X X).hom ≫ q.r = b • q.r ∧ (β_ X X).hom ≫ n.r = c • n.r := by
  obtain ⟨sA, rA, sB, rB, s, r, hA, hB, hU, hAB, hAU, hBA, hBU, hUA, hUB, hsum⟩ :=
    h.exists_retracts k
  have eA : sA ≫ (β_ X X).hom = a • sA := LinearMap.congr_fun he.1.2 sA
  have eB : sB ≫ (β_ X X).hom = b • sB := LinearMap.congr_fun he.2.1.2 sB
  have eU : s ≫ (β_ X X).hom = c • s := LinearMap.congr_fun he.2.2.2 s
  have hβ : (β_ X X).hom = a • (rA ≫ sA) + b • (rB ≫ sB) + c • (r ≫ s) := by
    rw [← Category.id_comp (β_ X X).hom, ← hsum]
    simp [eA, eB, eU]
  refine ⟨⟨sA, rA, hA⟩, ⟨sB, rB, hB⟩, ⟨s, r, hU⟩, hsum, eA, ?_, ?_, ?_⟩ <;>
    simp [hβ, hA, hB, hU, hAB, hAU, hBA, hBU, hUA, hUB]

variable [MonoidalPreadditive C] {U V : C}

/-- The morphisms from `U` to `(V ⊗ X) ⊗ X` come from `V ⊗ A` if `U` occurs neither in `V ⊗ B` nor
in `V`. -/
theorem exists_eq_comp (h : HasThreeSummandSquare X A B) (he : HasEigenvalues X A B a b c)
    (hB : ∀ g : U ⟶ V ⊗ B, g = 0) (hV : ∀ g : U ⟶ V, g = 0) (f : U ⟶ (V ⊗ X) ⊗ X) :
    ∃ (s : A ⟶ X ⊗ X) (g : U ⟶ V ⊗ A), s ≫ (β_ X X).hom = a • s ∧
      f = g ≫ V ◁ s ≫ (α_ V X X).inv := by
  obtain ⟨p, q, n, hsum, hp, -⟩ := h.exists_eigenRetracts he
  have hn : f ≫ (α_ V X X).hom ≫ V ◁ n.r = 0 := by
    rw [← cancel_mono (ρ_ V).hom, Limits.zero_comp]
    exact hV _
  have hq := hB (f ≫ (α_ V X X).hom ≫ V ◁ q.r)
  refine ⟨p.i, f ≫ (α_ V X X).hom ≫ V ◁ p.r, hp, ?_⟩
  rw [← cancel_mono (α_ V X X).hom]
  calc f ≫ (α_ V X X).hom
      = f ≫ (α_ V X X).hom ≫ V ◁ (p.r ≫ p.i + q.r ≫ q.i + n.r ≫ n.i) := by simp [hsum]
    _ = (f ≫ (α_ V X X).hom ≫ V ◁ p.r) ≫ V ◁ p.i + (f ≫ (α_ V X X).hom ≫ V ◁ q.r) ≫ V ◁ q.i +
          (f ≫ (α_ V X X).hom ≫ V ◁ n.r) ≫ V ◁ n.i := by simp
    _ = _ := by simp [hn, hq]

/-- The crossing over `V` does not have the eigenvalue `b` if `U` does not occur in `V ⊗ B`. -/
theorem eq_zero_of_comp_lastTwo_eq [MonoidalLinear k C] (h : HasThreeSummandSquare X A B)
    (he : HasEigenvalues X A B a b c) (hab : a ≠ b) (hcb : c ≠ b) (hB : ∀ g : U ⟶ V ⊗ B, g = 0)
    {f : U ⟶ (V ⊗ X) ⊗ X} (hf : f ≫ lastTwo (β_ X X).hom V = b • f) : f = 0 := by
  obtain ⟨p, q, n, hsum, -, hp, -, hn⟩ := h.exists_eigenRetracts he
  have key : ∀ {Z : C} {r : X ⊗ X ⟶ Z} {z : k}, (β_ X X).hom ≫ r = z • r → z ≠ b →
      f ≫ (α_ V X X).hom ≫ V ◁ r = 0 := fun {Z r z} hr hz => by
    have e : f ≫ lastTwo (β_ X X).hom V ≫ (α_ V X X).hom ≫ V ◁ r =
        z • (f ≫ (α_ V X X).hom ≫ V ◁ r) := by
      simp [lastTwo, ← whiskerLeft_comp, hr]
    rw [← Category.assoc, hf, Linear.smul_comp, eq_comm, ← sub_eq_zero, ← sub_smul,
      smul_eq_zero] at e
    exact e.resolve_left (sub_ne_zero.2 hz)
  rw [← cancel_mono (α_ V X X).hom, Limits.zero_comp]
  calc f ≫ (α_ V X X).hom
      = f ≫ (α_ V X X).hom ≫ V ◁ (p.r ≫ p.i + q.r ≫ q.i + n.r ≫ n.i) := by simp [hsum]
    _ = (f ≫ (α_ V X X).hom ≫ V ◁ p.r) ≫ V ◁ p.i + (f ≫ (α_ V X X).hom ≫ V ◁ q.r) ≫ V ◁ q.i +
          (f ≫ (α_ V X X).hom ≫ V ◁ n.r) ≫ V ◁ n.i := by simp
    _ = 0 := by simp [key hp hab, key hn hcb, hB (f ≫ (α_ V X X).hom ≫ V ◁ q.r)]

end HasThreeSummandSquare

end TubaWenzl
