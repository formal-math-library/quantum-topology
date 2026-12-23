import Canon.Lemmas.InfinityCat.SiftedDirected
import Canon.Lemmas.FurtherNotions.InfinityTests.CoconeLegs
import Mathlib.CategoryTheory.SingleObj
import Mathlib.Data.ZMod.Basic

/-!
# Sifted diagrams in the monoid of an identity and an idempotent

In the category with one object, its identity and one further arrow `e` with `e ≫ e = e`, every
sifted diagram has a cocone that maps to all cocones.  It need not be a colimit: the one cocone on
the sequence of copies of `e` has two endomorphisms.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

/-- The category with one object, its identity `1` and an idempotent `0`. -/
abbrev IdempotentArrow : Type := SingleObj (ZMod 2)

namespace IdempotentArrow

variable {K : SSet.{0}} (p : K ⟶ nerve IdempotentArrow)

/-- A family of arrows from the vertices of a diagram to the object that is compatible with the
edges. -/
def IsCompatible (α : K _⦋0⦌ → ZMod 2) : Prop :=
  ∀ {k k' : K _⦋0⦌} (e : Edge k k'), α k' * (show ZMod 2 from nerve.homEquiv (e.map p)) = α k

variable {p}

/-- If one member of a compatible family of a sifted diagram is the identity, every compatible
family is a multiple of it. -/
theorem IsCompatible.eq_mul (hK : IsSifted K) {α β : K _⦋0⦌ → ZMod 2} (hα : IsCompatible p α)
    (hβ : IsCompatible p β) {k₀ : K _⦋0⦌} (h : α k₀ = 1) (k : K _⦋0⦌) : β k = β k₀ * α k := by
  let P : Preorder (K _⦋0⦌) :=
    { le := fun a b => ∃ m : ZMod 2, ∀ γ, IsCompatible p γ → γ b * m = γ a
      le_refl := fun a => ⟨1, fun γ _ => mul_one _⟩
      le_trans := fun a b c ⟨m, hm⟩ ⟨n, hn⟩ =>
        ⟨n * m, fun γ hγ => by rw [← mul_assoc, hn γ hγ, hm γ hγ]⟩ }
  obtain ⟨j, ⟨m, hm⟩, n, hn⟩ := hK.exists_le_le (P := K _⦋0⦌) id
    (fun e => show ∃ m : ZMod 2, ∀ γ, IsCompatible p γ → γ (K.δ 0 e) * m = γ (K.δ 1 e) from
      ⟨_, fun γ hγ => hγ (Edge.mk e rfl rfl)⟩) k₀ k
  have h1 := hm α hα
  rw [id, id, h] at h1
  have key : ∀ a b : ZMod 2, a * b = 1 → a = 1 ∧ b = 1 := by decide
  obtain ⟨ha, rfl⟩ := key _ _ h1
  have h2 := hm β hβ
  have h3 := hn α hα
  have h4 := hn β hβ
  rw [id, id] at *
  rw [ha, one_mul] at h3
  rw [mul_one] at h2
  rw [← h4, h2, h3]

end IdempotentArrow

/-- Every sifted diagram has a cocone with an arrow to every cocone. -/
theorem weaklyInitial_cocone_idempotentArrow {K : SSet.{0}} (hK : IsSifted K)
    (p : K ⟶ nerve IdempotentArrow) :
    ∃ c : (coconeSpace p) _⦋0⦌, ∀ c' : (coconeSpace p) _⦋0⦌, Nonempty (Edge c c') := by
  obtain ⟨a, l, hl, hex, he, -⟩ := exists_coconeLegs p
  let l' (c) (k) : ZMod 2 := l c k
  have hl' (c) : IdempotentArrow.IsCompatible p (l' c) := fun e => hl c e
  by_cases h : ∃ c k₀, l' c k₀ = 1
  · obtain ⟨c, k₀, h⟩ := h
    exact ⟨c, fun c' => (he c c').2 ⟨l' c' k₀, fun k =>
      (IdempotentArrow.IsCompatible.eq_mul hK (hl' c) (hl' c') h k).symm⟩⟩
  · have h0 (c) (k) : l' c k = 0 := by
      have key : ∀ a : ZMod 2, a ≠ 1 → a = 0 := by decide
      exact key _ fun h' => h ⟨c, k, h'⟩
    obtain ⟨c, -⟩ := hex (SingleObj.star (ZMod 2)) (fun _ => (0 : ZMod 2)) fun _ =>
      zero_mul (M₀ := ZMod 2) _
    exact ⟨c, fun c' => (he c c').2 ⟨(0 : ZMod 2), fun k =>
      (zero_mul (l' c k)).trans (h0 c' k).symm⟩⟩

end InfinityCat
