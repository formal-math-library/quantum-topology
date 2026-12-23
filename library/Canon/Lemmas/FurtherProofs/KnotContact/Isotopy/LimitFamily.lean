/-
Cobordisms near the trivial one as targets on the cone of the limit.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.TwoEnds
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.NearTrivial

/-!
# Cobordisms near the trivial one on one cone

The lower data of the cobordisms `C n` change with `n`.  Diffeomorphisms that tend to the identity
carry the limit to them, and the cobordisms pulled back by these have their boundary conditions on
the cone of the limit.  With suitable weights they are targets of one family.

## Main definitions

* `KnotContact.limitTarget C φ f`: the targets.
* `KnotContact.IsLimitFamily`: the diffeomorphisms, the weights and the family.
-/

open Set Filter Topology
open scoped ContDiff Manifold

noncomputable section

namespace KnotContact

open Compactness

variable {K K' : ℕ → SpaceKnot} {p p' : ℕ → Space} {J J' : ℕ → Phase → Phase →L[ℝ] Phase}

/-- The cobordism `C n` with the weight `f n`, pulled back by `φ n`. -/
def limitTarget (C : ∀ n, Cobordism (K n) (p n) (J n) (K' n) (p' n) (J' n))
    (φ : ℕ → Space ≃ₘ⟮𝓘(ℝ, Space), 𝓘(ℝ, Space)⟯ Space) (f : ℕ → Phase → ℝ) (n : ℕ) : Target :=
  Target.pullBack ⟨(C n).acs, f n⟩ (φ n) 1

/-- The diffeomorphisms `φ n` tend to the identity and carry `K₀`, `p₀` to the lower data of the
cobordisms `C n`.  These have the weights `f n`, with factors `κ n` that tend to one between their
ends; pulled back by `φ n` they belong to the family `𝒯` and tend at all scales to the target of the
cylindrical structure `J₀`. -/
structure IsLimitFamily (C : ∀ n, Cobordism (K n) (p n) (J n) (K' n) (p' n) (J' n))
    (K₀ : SpaceKnot) (p₀ : Space) (J₀ : Phase → Phase →L[ℝ] Phase)
    (φ : ℕ → Space ≃ₘ⟮𝓘(ℝ, Space), 𝓘(ℝ, Space)⟯ Space) (f : ℕ → Phase → ℝ) (κ : ℕ → ℝ)
    (𝒯 : Set Target) : Prop where
  /-- The diffeomorphisms carry `K₀` to the lower knots. -/
  map_knot : ∀ n s, φ n (K₀ 0 s) = K n 0 s
  /-- They carry `p₀` to the lower points. -/
  map_point : ∀ n, φ n p₀ = p n
  /-- They tend to the identity. -/
  tendsto_map : TendstoSmoothlyOn univ univ (fun n => ⇑(φ n)) id
  /-- Far away they are the identity. -/
  far : ∃ R : ℝ, ∀ n q, R ≤ ‖q‖ → φ n q = q
  /-- The weights are those of the two ends, with the factor `κ n`. -/
  isTwoEnded : ∀ n, ∃ A₀ A₁, Target.IsTwoEnded ⟨(C n).acs, f n⟩ ⟨J n, fun x => ‖x.2‖⁻¹⟩
    (Target.pullBack ⟨J' n, fun x => ‖x.2‖⁻¹⟩ (C n).map (κ n)) A₀ A₁
  /-- The factors tend to one. -/
  tendsto_factor : Tendsto κ atTop (𝓝 1)
  /-- The targets are a family. -/
  isFamily : IsFamily 𝒯
  /-- The cobordisms belong to it. -/
  mem : ∀ n, limitTarget C φ f n ∈ 𝒯
  /-- The limit belongs to it. -/
  mem_limit : ⟨J₀, fun x => ‖x.2‖⁻¹⟩ ∈ 𝒯
  /-- The cobordisms tend to the limit at all scales. -/
  tendsto : ∀ s : ℕ → ℝ, (∀ n, 0 < s n) →
    TendstoTarget (fun n => (limitTarget C φ f n).scale (s n)) ⟨J₀, fun x => ‖x.2‖⁻¹⟩

end KnotContact

end
