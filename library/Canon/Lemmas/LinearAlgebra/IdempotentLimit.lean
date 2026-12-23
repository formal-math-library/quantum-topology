/-
Direct limits of systems of modules in which every index is below every other one.
-/
import Mathlib.Algebra.Colimit.Module

/-!
# Direct limits of systems of idempotents

The maps of a system of modules compose.  Then its maps from a module to itself are idempotents, and
they need not be the identity.  If there are maps between any two modules of the system and all of
them factor through one map of another module, then the direct limit is the image of this map.

## Main results

* `Module.DirectLimit.exists_bijOn_range`: the direct limit is the image of a map.
-/

namespace Module.DirectLimit

variable {R ι M : Type*} [Semiring R] [Preorder ι] [DecidableEq ι] {G : ι → Type*}
  [∀ i, AddCommMonoid (G i)] [∀ i, Module R (G i)] {f : ∀ i j, i ≤ j → G i →ₗ[R] G j}
  [AddCommMonoid M] [Module R M] {φ : M →ₗ[R] M} {a : ∀ i, G i →ₗ[R] M} {b : ∀ i, M →ₗ[R] G i}

/-- **The direct limit is the image of `φ`**, if all maps of the system are `b j ∘ φ ∘ a i` and
`φ ∘ a i ∘ b i ∘ φ` is `φ`. -/
theorem exists_bijOn_range [Nonempty ι] (h : ∀ i j : ι, i ≤ j)
    (hφ : ∀ i x, φ (a i (b i (φ x))) = φ x) (hf : ∀ i j hij x, f i j hij x = b j (φ (a i x))) :
    ∃ g : M → DirectLimit G f, Set.BijOn g (LinearMap.range φ) Set.univ ∧
      ∀ i, Set.EqOn g (fun x => of R ι G f i (b i x)) (LinearMap.range φ) := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  have : IsDirectedOrder ι := ⟨fun j l => ⟨i, h j i, h l i⟩⟩
  have key (x) (hx : x ∈ LinearMap.range φ) (j) : of R ι G f i (b i x) = of R ι G f j (b j x) := by
    obtain ⟨x, rfl⟩ := hx
    rw [← of_f (hij := h i j), hf, hφ]
  refine ⟨fun x => of R ι G f i (b i x), ⟨fun _ _ => trivial, ?_, fun z _ => ?_⟩, fun j x hx =>
    key x hx j⟩
  · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ e
    have key := congrArg (lift R ι G f (fun j => φ ∘ₗ a j) fun j l hjl x => by simp [hf, hφ]) e
    simpa only [lift_of, LinearMap.comp_apply, hφ] using key
  · obtain ⟨j, x, rfl⟩ := exists_of z
    exact ⟨φ (a j x), ⟨_, rfl⟩, (key _ ⟨_, rfl⟩ j).trans (by rw [← hf j j le_rfl, of_f])⟩

end Module.DirectLimit
