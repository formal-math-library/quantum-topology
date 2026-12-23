/-
Extensions of complexes with a variable that split up to homotopy.
-/
import Canon.Lemmas.FloerAnalysis.Naturality.EquivariantHomotopy

/-!
# Extensions of complexes that split

An extension of complexes of `R[U]`-modules that splits as a sequence of modules is determined, up
to chain homotopy, by its quotient and by a map which restricts to a homotopy equivalence of the
subcomplex.  So when an endomorphism takes the subcomplex to the quotient isomorphically, the
identity is a sum of a map through the subcomplex and one through this endomorphism.

## Main definitions

* `FurtherProofs.FloerNaturality.IsSplitExtension`: the extensions.

## Main results

* `FurtherProofs.FloerNaturality.IsSplitExtension.areEquivariantlyHomotopic`: maps to an extension
  are compared in the quotient and under a retraction.
* `FurtherProofs.FloerNaturality.IsSplitExtension.id_areEquivariantlyHomotopic`: the identity.
-/

open FloerAnalysis

namespace FloerAnalysis

variable {R M M' : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup M']
  [Module R M'] {U δ : Module.End R M} {U' δ' : Module.End R M'} {φ φ' ψ ψ' : M →ₗ[R] M'}

/-- The zero map is an equivariant chain map. -/
protected theorem IsEquivariantChainMap.zero :
    IsEquivariantChainMap U δ U' δ' (0 : M →ₗ[R] M') := by
  simp [IsEquivariantChainMap]

/-- Sums of equivariant chain maps. -/
protected theorem IsEquivariantChainMap.add (h : IsEquivariantChainMap U δ U' δ' φ)
    (h' : IsEquivariantChainMap U δ U' δ' φ') : IsEquivariantChainMap U δ U' δ' (φ + φ') :=
  ⟨by rw [LinearMap.add_comp, LinearMap.comp_add, h.1, h'.1],
    by rw [LinearMap.add_comp, LinearMap.comp_add, h.2, h'.2]⟩

/-- Sums of homotopic maps. -/
protected theorem AreEquivariantlyHomotopic.add (h : AreEquivariantlyHomotopic U δ U' δ' φ ψ)
    (h' : AreEquivariantlyHomotopic U δ U' δ' φ' ψ') :
    AreEquivariantlyHomotopic U δ U' δ' (φ + φ') (ψ + ψ') := by
  obtain ⟨hφ, hψ, H, hU, hH⟩ := h
  obtain ⟨hφ', hψ', H', hU', hH'⟩ := h'
  refine ⟨hφ.add hφ', hψ.add hψ', H + H', by rw [LinearMap.add_comp, LinearMap.comp_add, hU, hU'],
    ?_⟩
  rw [add_sub_add_comm, hH, hH', LinearMap.comp_add, LinearMap.add_comp]
  abel

end FloerAnalysis

namespace FurtherProofs.FloerNaturality

variable {R C M Q N : Type*} [CommRing R] [AddCommGroup C] [Module R C] [AddCommGroup M]
  [Module R M] [AddCommGroup Q] [Module R Q] [AddCommGroup N] [Module R N]

/-- The complex `(M, δ, U)` is an extension of `(Q, δ'', U'')` by `(C, δ', U')`, and splits as a
module with variable. -/
structure IsSplitExtension (U' δ' : Module.End R C) (U δ : Module.End R M)
    (U'' δ'' : Module.End R Q)
    (ι : C →ₗ[R] M) (π : M →ₗ[R] Q) : Prop where
  /-- The inclusion is a chain map. -/
  inclusion : IsEquivariantChainMap U' δ' U δ ι
  /-- The projection is a chain map. -/
  projection : IsEquivariantChainMap U δ U'' δ'' π
  /-- The splitting. -/
  exists_splitting : ∃ (r : M →ₗ[R] C) (j : Q →ₗ[R] M), r ∘ₗ U = U' ∘ₗ r ∧ j ∘ₗ U'' = U ∘ₗ j ∧
    r ∘ₗ ι = LinearMap.id ∧ π ∘ₗ j = LinearMap.id ∧ ι ∘ₗ r + j ∘ₗ π = LinearMap.id

namespace IsSplitExtension

variable {U' δ' : Module.End R C} {U δ : Module.End R M} {U'' δ'' : Module.End R Q}
  {ι : C →ₗ[R] M} {π : M →ₗ[R] Q} (h : IsSplitExtension U' δ' U δ U'' δ'' ι π)
include h

/-- The composite of the inclusion and the projection is zero. -/
theorem projection_comp_inclusion : π ∘ₗ ι = 0 := by
  obtain ⟨r, j, -, -, hr, hj, hs⟩ := h.exists_splitting
  have h1 : j ∘ₗ (π ∘ₗ ι) = 0 := by
    have := congrArg (fun φ => φ ∘ₗ ι) hs
    simp only [LinearMap.add_comp, LinearMap.comp_assoc, hr, LinearMap.comp_id,
      LinearMap.id_comp] at this
    exact add_eq_left.1 this
  have := congrArg (fun φ => π ∘ₗ φ) h1
  simpa only [← LinearMap.comp_assoc, hj, LinearMap.id_comp, LinearMap.comp_zero] using this

variable {UN δN : Module.End R N} {f : M →ₗ[R] N} (hf : IsEquivariantChainMap U δ UN δN f)
  {g : N →ₗ[R] C} (hg : IsEquivariantChainMap UN δN U' δ' g)
  (hgf : AreEquivariantlyHomotopic U' δ' U' δ' (g ∘ₗ (f ∘ₗ ι)) LinearMap.id)
  (hδ : δ ∘ₗ δ = 0) (hU : δ ∘ₗ U = U ∘ₗ δ)

include hf hg hgf hδ hU

/-- **Endomorphisms of an extension** are homotopic when they are so in the quotient and under a map
that has a homotopy inverse on the subcomplex. -/
theorem areEquivariantlyHomotopic {φ ψ : M →ₗ[R] M} (hφ : IsEquivariantChainMap U δ U δ φ)
    (hψ : IsEquivariantChainMap U δ U δ ψ)
    (hπ : AreEquivariantlyHomotopic U δ U'' δ'' (π ∘ₗ φ) (π ∘ₗ ψ))
    (hfφ : AreEquivariantlyHomotopic U δ UN δN (f ∘ₗ φ) (f ∘ₗ ψ)) :
    AreEquivariantlyHomotopic U δ U δ φ ψ := by
  obtain ⟨r, j, hrU, hjU, hr, hj, hs⟩ := h.exists_splitting
  obtain ⟨-, -, P, hPU, hP⟩ := hπ
  obtain ⟨-, -, F, hFU, hF⟩ := hfφ
  obtain ⟨-, -, G, hGU, hG⟩ := hgf
  refine ⟨hφ, hψ, ?_⟩
  have hι := h.inclusion
  have hpi := h.projection
  simp only [IsEquivariantChainMap, LinearMap.ext_iff, LinearMap.comp_apply, LinearMap.add_apply,
    LinearMap.sub_apply, LinearMap.id_apply, LinearMap.zero_apply] at *
  -- the part of the difference in the subcomplex
  set D : M →ₗ[R] M := φ - ψ - (δ ∘ₗ j ∘ₗ P + j ∘ₗ P ∘ₗ δ)
  have hD : ∀ x, D x = φ x - ψ x - (δ (j (P x)) + j (P (δ x))) := fun x => rfl
  have hπD : ∀ x, π (D x) = 0 := fun x => by
    rw [hD, map_sub, map_sub, map_add, hP, hpi.2, hj, hj, sub_self]
  have hιr : ∀ x, ι (r (D x)) = D x := fun x => by
    simpa only [hπD, map_zero, add_zero] using hs (D x)
  have hinj : Function.Injective ι := fun x y hxy => by rw [← hr x, hxy, hr]
  have hDδ : ∀ x, D (δ x) = δ (D x) := fun x => by
    simp only [hD, map_sub, map_add, hφ.2, hψ.2, hδ, map_zero, zero_add, add_zero]
  have hDU : ∀ x, D (U x) = U (D x) := fun x => by
    simp only [hD, map_sub, map_add, hφ.1, hψ.1, hPU, hjU, hU]
  have hfD : ∀ x, f (D x) = δN (F x - f (j (P x))) + (F (δ x) - f (j (P (δ x)))) := fun x => by
    rw [hD, map_sub, map_sub, hF, map_add, hf.2, map_sub]
    abel
  have hrδ : ∀ x, r (D (δ x)) = δ' (r (D x)) := fun x => hinj <| by
    rw [hιr, hDδ, hι.2, hιr]
  refine ⟨j ∘ₗ P + ι ∘ₗ (g ∘ₗ (F - f ∘ₗ j ∘ₗ P) - G ∘ₗ r ∘ₗ D), fun x => ?_, fun x => ?_⟩
  · simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply, map_add, map_sub,
      hPU, hjU, hFU, hf.1, hg.1, hDU, hrU, hGU, hι.1]
  · have h1 := hG (r (D x))
    rw [hιr, hfD, map_add, hg.2] at h1
    have h2 := congrArg ι h1
    have h3 := hD x
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply, map_add, map_sub,
      hι.2, hιr, hrδ] at h2 ⊢
    rw [sub_eq_iff_eq_add] at h2
    rw [eq_sub_iff_add_eq] at h3
    exact h3.symm.trans ((congrArg (· + _) (eq_sub_of_add_eq' h2.symm)).trans (by abel))

/-- **The identity of an extension** is the sum of a map through the subcomplex and one through an
endomorphism that takes the subcomplex to the quotient isomorphically. -/
theorem id_areEquivariantlyHomotopic
    (hfg : AreEquivariantlyHomotopic UN δN UN δN (f ∘ₗ (ι ∘ₗ g)) LinearMap.id)
    {a : M →ₗ[R] M} (ha : IsEquivariantChainMap U δ U δ a) {b : Q →ₗ[R] C}
    (hb : IsEquivariantChainMap U'' δ'' U' δ' b)
    (hab : AreEquivariantlyHomotopic U'' δ'' U'' δ'' (π ∘ₗ (a ∘ₗ (ι ∘ₗ b))) LinearMap.id)
    (hfa : AreEquivariantlyHomotopic U' δ' UN δN (f ∘ₗ (a ∘ₗ ι)) 0) :
    AreEquivariantlyHomotopic U δ U δ LinearMap.id
      ((ι ∘ₗ g) ∘ₗ f + a ∘ₗ (ι ∘ₗ b ∘ₗ π)) := by
  have hι := h.inclusion
  have hpi := h.projection
  have hs := hι.comp (hb.comp hpi)
  refine h.areEquivariantlyHomotopic hf hg hgf hδ hU .id (((hι.comp hg).comp hf).add (ha.comp hs))
    ?_ ?_
  · have h1 := hab.comp_right hpi
    have h2 : π ∘ₗ ((ι ∘ₗ g) ∘ₗ f + a ∘ₗ (ι ∘ₗ b ∘ₗ π)) = (π ∘ₗ (a ∘ₗ (ι ∘ₗ b))) ∘ₗ π := by
      rw [LinearMap.comp_add, ← LinearMap.comp_assoc, ← LinearMap.comp_assoc,
        h.projection_comp_inclusion]
      simp only [LinearMap.zero_comp, zero_add, LinearMap.comp_assoc]
    rw [h2]
    exact h1.symm
  · have h1 := (hfg.comp_right hf).add ((hfa.comp_right (hb.comp hpi)))
    simp only [LinearMap.zero_comp, add_zero, LinearMap.comp_assoc, LinearMap.id_comp] at h1
    rw [LinearMap.comp_add]
    simp only [LinearMap.comp_assoc, LinearMap.comp_id]
    exact h1.symm

end IsSplitExtension

end FurtherProofs.FloerNaturality
