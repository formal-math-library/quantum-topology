/-
Homomorphisms from a fundamental group that are trivial on a free loop.
-/
import Canon.FundamentalGroup.FreeLoop
import Canon.Lemmas.FundamentalGroup.FreeLoop
import Canon.Lemmas.FundamentalGroup.FreeLoopHomotopy
import Canon.Lemmas.FundamentalGroup.BasePoint

/-!
# Homomorphisms that kill a free loop

A homomorphism `φ` from the fundamental group `π₁(X, x₀)` to a group *kills* a free loop
`γ : C(Circle, X)` when it is trivial on every element that represents `γ`
(`FundamentalGroup.RepresentsLoop`).  The elements representing a free loop form a conjugacy
class, so it is enough that `φ` is trivial on one of them; the condition depends only on the free
homotopy class of the loop, and it is compatible with induced maps.  It is the form in which
"the meridian dies" and "the parallel bounds a disc" are used for links with several components,
where no base point can lie on all the curves.

## Main statements

* `FundamentalGroup.KillsLoop`: the relation.
* `FundamentalGroup.KillsLoop.of_representsLoop`: one trivial representative suffices.
* `FundamentalGroup.KillsLoop.of_homotopic`: invariance under free homotopy.
* `FundamentalGroup.KillsLoop.comp_map`, `FundamentalGroup.KillsLoop.of_comp_map`: a homomorphism
  `ψ` of `π₁(Y)` kills `f ∘ γ` exactly when `ψ ∘ f_*` kills `γ`, for path-connected `X`.
* `FundamentalGroup.killsLoop_of_nullhomotopic`: null-homotopic loops are killed by every
  homomorphism.
-/

open CategoryTheory Topology unitInterval

namespace FundamentalGroup

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {G : Type*} [Group G]

/-- The homomorphism `φ` from the fundamental group of `X` at `x₀` *kills* the free loop `γ`:
it is trivial on every element of the fundamental group that represents `γ`. -/
def KillsLoop {x₀ : X} (φ : FundamentalGroup X x₀ →* G) (γ : C(Circle, X)) : Prop :=
  ∀ g : FundamentalGroup X x₀, RepresentsLoop g γ → φ g = 1

/-- A homomorphism that is trivial on one representative of a free loop kills the loop: the
representatives are conjugate. -/
theorem KillsLoop.of_representsLoop {x₀ : X} {φ : FundamentalGroup X x₀ →* G} {γ : C(Circle, X)}
    {g₀ : FundamentalGroup X x₀} (h₀ : RepresentsLoop g₀ γ) (h : φ g₀ = 1) : KillsLoop φ γ := by
  intro g hg
  obtain ⟨a, ha⟩ := isConj_iff.1 (h₀.isConj hg)
  rw [← ha, map_mul, map_mul, h, mul_one, ← map_mul, mul_inv_cancel, map_one]

/-- Killing a free loop depends only on its free homotopy class. -/
theorem KillsLoop.of_homotopic {x₀ : X} {φ : FundamentalGroup X x₀ →* G} {γ γ' : C(Circle, X)}
    (h : KillsLoop φ γ) (hγ : γ.Homotopic γ') : KillsLoop φ γ' :=
  fun g hg => h g (hg.of_homotopic hγ.symm)

/-- If `ψ` kills the image `f ∘ γ` of a free loop, then `ψ ∘ f_*` kills `γ`. -/
theorem KillsLoop.comp_map {x₀ : X} {γ : C(Circle, X)} (f : C(X, Y))
    {ψ : FundamentalGroup Y (f x₀) →* G} (h : KillsLoop ψ (f.comp γ)) :
    KillsLoop (ψ.comp (FundamentalGroup.map f x₀)) γ :=
  fun _ hg => h _ (hg.map f)

/-- If `ψ ∘ f_*` kills a free loop `γ` of a path-connected space, then `ψ` kills `f ∘ γ`. -/
theorem KillsLoop.of_comp_map [PathConnectedSpace X] {x₀ : X} {γ : C(Circle, X)} (f : C(X, Y))
    {ψ : FundamentalGroup Y (f x₀) →* G}
    (h : KillsLoop (ψ.comp (FundamentalGroup.map f x₀)) γ) : KillsLoop ψ (f.comp γ) := by
  obtain ⟨g₀, hg₀⟩ := exists_representsLoop x₀ γ
  exact KillsLoop.of_representsLoop (hg₀.map f) (h g₀ hg₀)

/-- Every homomorphism kills a null-homotopic free loop. -/
theorem killsLoop_of_nullhomotopic {x₀ : X} (φ : FundamentalGroup X x₀ →* G) {γ : C(Circle, X)}
    (hγ : γ.Nullhomotopic) : KillsLoop φ γ := by
  intro g hg
  rw [hg.eq_one_iff_nullhomotopic.2 hγ, map_one]

/-- A homomorphism that kills a free loop kills the loop run backwards. -/
theorem KillsLoop.inv {x₀ : X} {φ : FundamentalGroup X x₀ →* G} {γ γ' : C(Circle, X)}
    (h : KillsLoop φ γ) (hγ' : ∀ z, γ' z = γ z⁻¹) : KillsLoop φ γ' := by
  intro g hg
  have hγ : ∀ z, γ z = γ' z⁻¹ := fun z => by rw [hγ', inv_inv]
  have h1 := h g⁻¹ (hg.inv hγ)
  rwa [map_inv, inv_eq_one] at h1

end FundamentalGroup
