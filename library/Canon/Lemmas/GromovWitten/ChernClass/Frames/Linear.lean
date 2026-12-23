/-
Unordered linear forms on the fibres of complex vector bundles over orbifolds.
-/
import Canon.FurtherNotions.ChernClass

/-!
# Unordered linear forms

A fibre of a complex vector bundle over an orbifold is the quotient of a vector space by a finite
group.  It has no linear forms in general, but it has families of linear forms without order: maps
to the quotient of `ℂ^κ` by the permutations of the finite set `κ`.

## Main definitions

* `GromovWitten.IsOrbibundleAtlas`: the charts of a complex vector bundle.
* `GromovWitten.Unordered κ`: families of numbers without order.
* `GromovWitten.IsFibrewiseLinear`: unordered families of linear forms on the fibres, without a
  common zero.

## Main results

* `GromovWitten.isComplexOrbibundle_iff_exists_atlas`.
-/

open Set Function Topology

noncomputable section

namespace GromovWitten

section Unordered

variable {κ κ' : Type}

/-- Families of numbers that agree up to their order. -/
def unorderedSetoid (κ : Type) : Setoid (κ → ℂ) where
  r a b := ∃ σ : Equiv.Perm κ, a ∘ σ = b
  iseqv := ⟨fun _ => ⟨1, rfl⟩, fun ⟨σ, h⟩ => ⟨σ⁻¹, by rw [← h]; ext; simp⟩,
    fun ⟨σ, h⟩ ⟨τ, h'⟩ => ⟨σ * τ, by rw [← h', ← h]; rfl⟩⟩

/-- The families of numbers indexed by `κ`, **without order**. -/
def Unordered (κ : Type) : Type :=
  Quotient (unorderedSetoid κ)

namespace Unordered

instance : TopologicalSpace (Unordered κ) :=
  inferInstanceAs (TopologicalSpace (Quotient _))

/-- A family without its order. -/
def mk : C(κ → ℂ, Unordered κ) :=
  ⟨Quotient.mk _, continuous_quot_mk⟩

theorem mk_eq_mk_iff {a b : κ → ℂ} : mk a = mk b ↔ ∃ σ : Equiv.Perm κ, a ∘ σ = b :=
  Quotient.eq

/-- Forgetting the order is an open map. -/
theorem isOpenQuotientMap_mk : IsOpenQuotientMap (mk : C(κ → ℂ, Unordered κ)) := by
  refine ⟨Quotient.mk_surjective, mk.continuous, fun O hO => ?_⟩
  have h : mk ⁻¹' (mk '' O) = ⋃ σ : Equiv.Perm κ, (fun a => a ∘ σ) ⁻¹' O := by
    ext a
    simp only [mem_preimage, mem_image, mem_iUnion]
    refine ⟨?_, fun ⟨σ, hσ⟩ => ⟨_, hσ, (mk_eq_mk_iff.2 ⟨σ, rfl⟩).symm⟩⟩
    rintro ⟨b, hb, h⟩
    obtain ⟨σ, rfl⟩ := mk_eq_mk_iff.1 h.symm
    exact ⟨σ, hb⟩
  refine (isQuotientMap_quot_mk (r := (unorderedSetoid κ).r)).isOpen_preimage.1 ?_
  exact (congrArg IsOpen h).mpr (isOpen_iUnion fun σ =>
    hO.preimage (continuous_pi fun i => continuous_apply (σ i)))

end Unordered

end Unordered

variable {V B : Type} [TopologicalSpace V] [TopologicalSpace B] [MulAction ℂ V] {r : ℕ}
  {ι : Type} {U : ι → Type} [∀ i, TopologicalSpace (U i)]

/-- The maps `φ i` and `ψ i` are an **atlas** of the complex vector bundle `p` over an orbifold:
charts over Hausdorff spaces that cover, where the coordinates of a fibre in two charts differ by a
linear map. -/
structure IsOrbibundleAtlas (p : C(V, B)) (φ : ∀ i, C(U i, B))
    (ψ : ∀ i, C(U i × (Fin r → ℂ), V)) : Prop where
  t2Space : ∀ i, T2Space (U i)
  isOrbibundleChart : ∀ i, IsOrbibundleChart p (φ i) (ψ i)
  exists_mem_range : ∀ b, ∃ i, b ∈ range (φ i)
  exists_linearEquiv : ∀ i j u v, φ i u = φ j v →
    ∃ A : (Fin r → ℂ) ≃ₗ[ℂ] (Fin r → ℂ), ∀ y, ψ i (u, y) = ψ j (v, A y)

/-- A map is a complex vector bundle when it has an atlas. -/
theorem isComplexOrbibundle_iff_exists_atlas {p : C(V, B)} : IsComplexOrbibundle p r ↔
    ∃ (ι : Type) (U : ι → Type) (_ : ∀ i, TopologicalSpace (U i)) (φ : ∀ i, C(U i, B))
      (ψ : ∀ i, C(U i × (Fin r → ℂ), V)), IsOrbibundleAtlas p φ ψ := by
  constructor
  · rintro ⟨U, _, φ, ψ, h, hA⟩
    exact ⟨B, U, _, φ, ψ, fun b => (h b).1, fun b => (h b).2.2, fun b => ⟨b, (h b).2.1⟩, hA⟩
  · rintro ⟨ι, U, _, φ, ψ, h⟩
    choose i hi using h.exists_mem_range
    exact ⟨fun b => U (i b), fun _ => inferInstance, fun b => φ (i b), fun b => ψ (i b),
      fun b => ⟨h.t2Space _, hi b, h.isOrbibundleChart _⟩, fun b b' => h.exists_linearEquiv _ _⟩

/-- The map `f` is an **unordered family of linear forms** on the fibres, without a common zero
other than the zero vectors. -/
def IsFibrewiseLinear {κ : Type} (ψ : ∀ i, C(U i × (Fin r → ℂ), V)) (f : V → Unordered κ) : Prop :=
  ∀ i u, ∃ A : (Fin r → ℂ) →ₗ[ℂ] (κ → ℂ), Injective A ∧ ∀ y, f (ψ i (u, y)) = .mk (A y)

end GromovWitten
