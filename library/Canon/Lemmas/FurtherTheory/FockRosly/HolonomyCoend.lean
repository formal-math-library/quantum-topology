/-
The entries of a holonomy are the canonical maps to a coend.
-/
import Canon.Lemmas.FurtherTheory.FockRosly.HolonomyEntry
import Canon.Lemmas.FurtherTheory.FockRosly.TensorPower

/-!
# The coend of the entries of a holonomy

The coend `F_A` of the spaces `W* ⊗ W` comes with canonical maps `ι_W` from these spaces, through
which every natural family of maps from them factors in exactly one way.  In the graph algebra of
a ciliated graph the entries of the holonomy of an edge are such maps, so that they span a copy of
`F_A`.

## Main result

* `Combinatorics.CiliatedGraph.existsUnique_holonomyEntry`: the universal property.
-/

open PowerSeries TensorProduct QuantumGroup QuantumGroup.HadicWeightRep DefectTQFT.FockRosly
  FurtherTheory.FockRosly FurtherNotions

namespace Combinatorics.CiliatedGraph

attribute [local instance] rMatrixBraided

variable {V H : Type} [Finite V] [Finite H] {Γ : CiliatedGraph V H} {S : Set H}
  {𝔥 : Type} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type} [DecidableEq ι]
  {Λ : AddSubgroup (Module.Dual ℂ 𝔥)} {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)}
  {α : ι → Module.Dual ℂ 𝔥} [IsCartanForm B α] [Fact (∀ i, α i ∈ Λ)]

/-- **The entries of a holonomy are the canonical maps to the coend** of the spaces `W* ⊗ W`: every
family of bilinear maps on `W*` and `W` that is natural in the representation `W` factors through
them, by exactly one linear map on their span. -/
theorem existsUnique_holonomyEntry (hS : Γ.IsOrientation S) (e : S) {N : Type*} [AddCommGroup N]
    [Module ℂ⟦X⟧ N]
    (b : ∀ W : HadicWeightRep Λ B α, Module.Dual ℂ⟦X⟧ W.M →ₗ[ℂ⟦X⟧] W.M →ₗ[ℂ⟦X⟧] N)
    (hb : ∀ (W W' : HadicWeightRep Λ B α) (g : W ⟶ W') (φ : Module.Dual ℂ⟦X⟧ W'.M) (v : W.M),
      b W (φ ∘ₗ g.hom) v = b W' φ (g.hom v)) :
    ∃! T : Submodule.span ℂ⟦X⟧ {a : graphAlgebra Γ hS Λ B α | ∃ W φ v,
        Γ.holonomyEntry hS e W φ v = a} →ₗ[ℂ⟦X⟧] N,
      ∀ W φ v, T ⟨Γ.holonomyEntry hS e W φ v, Submodule.subset_span ⟨W, φ, v, rfl⟩⟩ = b W φ v := by
  let C : EntryCoend Λ B α →ₗ[ℂ⟦X⟧] graphAlgebra Γ hS Λ B α := coendEntry Γ S e
  have hC : Function.Injective C := coendEntry_injective Γ hS (isRMatrixBraiding_braiding Λ B α) e
  have hval (W : HadicWeightRep Λ B α) (φ : Module.Dual ℂ⟦X⟧ W.M) (v : W.M) :
      C (EntryCoend.incl W (φ ⊗ₜ v)) = Γ.holonomyEntry hS e W φ v := coendEntry_incl Γ S e _
  have hr : ∀ a ∈ Submodule.span ℂ⟦X⟧ {a : graphAlgebra Γ hS Λ B α | ∃ W φ v,
      Γ.holonomyEntry hS e W φ v = a}, a ∈ LinearMap.range C :=
    Submodule.span_le.2 fun a ⟨W, φ, v, h⟩ => ⟨_, (hval W φ v).trans h⟩
  let D : EntryCoend Λ B α →ₗ[ℂ⟦X⟧] N := EntryCoend.desc fun W => TensorProduct.lift (b W)
  have hD (W : HadicWeightRep Λ B α) (φ : Module.Dual ℂ⟦X⟧ W.M) (v : W.M) :
      D (EntryCoend.incl W (φ ⊗ₜ v)) = b W φ v :=
    (EntryCoend.desc_incl (fun W W' g φ v => hb W W' g φ v) _).trans (TensorProduct.lift.tmul φ v)
  have hT (W : HadicWeightRep Λ B α) (φ : Module.Dual ℂ⟦X⟧ W.M) (v : W.M) :
      (D ∘ₗ (LinearEquiv.ofInjective C hC).symm.toLinearMap ∘ₗ Submodule.inclusion hr)
        ⟨Γ.holonomyEntry hS e W φ v, Submodule.subset_span ⟨W, φ, v, rfl⟩⟩ = b W φ v :=
    (congrArg D ((LinearEquiv.symm_apply_eq _).2 (Subtype.ext (hval W φ v).symm))).trans (hD W φ v)
  refine ⟨_, hT, fun T' hT' => LinearMap.ext fun ⟨a, ha⟩ => ?_⟩
  induction ha using Submodule.span_induction with
  | mem a h =>
    obtain ⟨W, φ, v, rfl⟩ := h
    exact (hT' W φ v).trans (hT W φ v).symm
  | zero => exact (map_zero T').trans (map_zero _).symm
  | add x y hx hy h h' =>
    exact (map_add T' ⟨x, hx⟩ ⟨y, hy⟩).trans ((congrArg₂ (· + ·) h h').trans (map_add _ _ _).symm)
  | smul r x hx h =>
    exact (map_smul T' r ⟨x, hx⟩).trans ((congrArg (r • ·) h).trans (map_smul _ _ _).symm)

end Combinatorics.CiliatedGraph
