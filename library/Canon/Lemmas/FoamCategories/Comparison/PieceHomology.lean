/-
Transport of the homology of a complex of factorizations.
-/
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Homology of the homology, transported

A module carries an endomorphism `d`, a second one `δ` and submodules of elements of given
degrees `j` and `i`; its homology in degree `i` is that of the `d`-cycles of degree `i` that `δ`
takes to boundaries modulo the boundaries and the images under `δ` of the cycles of degree `i'`.
A map that commutes with both, lifts cycles and reflects boundaries keeps it.

* `FoamCat.cycleHomology`: the homology.
* `FoamCat.nonempty_cycleHomologyEquiv`: the transport.
-/

namespace FoamCat

variable {k M M' : Type*} [Ring k] [AddCommGroup M] [Module k M] [AddCommGroup M'] [Module k M']

/-- The cycles in `p` that `δ` takes to boundaries, modulo the boundaries and the images under `δ`
of the cycles in `p₀`. -/
abbrev cycleHomology (d δ : M →ₗ[k] M) (p₀ p : Submodule k M) : Type _ :=
  ↥((p ⊓ LinearMap.ker d ⊓ (LinearMap.range d).comap δ).map
    (LinearMap.range d ⊔ (p₀ ⊓ LinearMap.ker d).map δ).mkQ)

variable {d δ : M →ₗ[k] M} {d' δ' : M' →ₗ[k] M'} {p₀ p : Submodule k M} {q₀ q : Submodule k M'}

/-- **A map that commutes with both endomorphisms, lifts cycles and reflects boundaries keeps the
homology.** -/
theorem nonempty_cycleHomologyEquiv (π : M →ₗ[k] M') (hd : ∀ x, π (d x) = d' (π x))
    (hδ : ∀ x, π (δ x) = δ' (π x)) (hp : ∀ x ∈ p, π x ∈ q) (hp₀ : ∀ x ∈ p₀, π x ∈ q₀)
    (hcycle : ∀ x, d x = 0 → d (δ x) = 0)
    (hlift : ∀ y ∈ q, d' y = 0 → ∃ x ∈ p, d x = 0 ∧ π x = y)
    (hlift₀ : ∀ y ∈ q₀, d' y = 0 → ∃ x ∈ p₀, d x = 0 ∧ π x = y)
    (hreflect : ∀ x, d x = 0 → π x ∈ LinearMap.range d' → x ∈ LinearMap.range d) :
    Nonempty (cycleHomology d δ p₀ p ≃ₗ[k] cycleHomology d' δ' q₀ q) := by
  set B := LinearMap.range d ⊔ (p₀ ⊓ LinearMap.ker d).map δ
  set B' := LinearMap.range d' ⊔ (q₀ ⊓ LinearMap.ker d').map δ'
  have hrange : ∀ x ∈ LinearMap.range d, π x ∈ LinearMap.range d' := by
    rintro _ ⟨z, rfl⟩
    exact ⟨π z, (hd z).symm⟩
  have hker : ∀ x ∈ LinearMap.ker d, π x ∈ LinearMap.ker d' := fun x hx => by
    rw [LinearMap.mem_ker] at hx ⊢
    rw [← hd, hx, map_zero]
  have hB : B ≤ B'.comap π := by
    refine sup_le (fun x hx => Submodule.mem_sup_left (hrange x hx)) ?_
    rintro _ ⟨z, ⟨hz, hzk⟩, rfl⟩
    exact Submodule.mem_sup_right ⟨π z, ⟨hp₀ z hz, hker z hzk⟩, (hδ z).symm⟩
  have hZ : ∀ x ∈ p ⊓ LinearMap.ker d ⊓ (LinearMap.range d).comap δ,
      π x ∈ q ⊓ LinearMap.ker d' ⊓ (LinearMap.range d').comap δ' := fun x hx => by
    refine ⟨⟨hp x hx.1.1, hker x hx.1.2⟩, ?_⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, ← hδ]
    exact hrange _ hx.2
  let φ := (B.mapQ B' π hB).restrict
    (p := (p ⊓ LinearMap.ker d ⊓ (LinearMap.range d).comap δ).map B.mkQ)
    (q := (q ⊓ LinearMap.ker d' ⊓ (LinearMap.range d').comap δ').map B'.mkQ) (by
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨π x, hZ x hx, rfl⟩)
  refine ⟨LinearEquiv.ofBijective φ
    ⟨(injective_iff_map_eq_zero φ).2 ?_, ?_⟩⟩
  · rintro ⟨_, x, hx, rfl⟩ hzero
    refine Subtype.ext ((Submodule.Quotient.mk_eq_zero _).2 ?_)
    have hπ : π x ∈ B' := (Submodule.Quotient.mk_eq_zero _).1 (congrArg Subtype.val hzero)
    obtain ⟨u, hu, v, ⟨y', ⟨hy', hy'k⟩, rfl⟩, huv⟩ := Submodule.mem_sup.1 hπ
    obtain ⟨y, hy, hyk, rfl⟩ := hlift₀ y' hy' hy'k
    have hr : x - δ y ∈ LinearMap.range d := by
      refine hreflect _ ?_ ?_
      · rw [map_sub, hcycle y hyk, LinearMap.mem_ker.1 hx.1.2, sub_zero]
      · rw [map_sub, hδ, ← huv, add_sub_cancel_right]
        exact hu
    rw [← sub_add_cancel x (δ y)]
    exact add_mem (Submodule.mem_sup_left hr) (Submodule.mem_sup_right ⟨y, ⟨hy, hyk⟩, rfl⟩)
  · rintro ⟨_, y, hy, rfl⟩
    obtain ⟨x, hx, hxk, rfl⟩ := hlift y hy.1.1 hy.1.2
    have hxδ : δ x ∈ LinearMap.range d := by
      refine hreflect _ (hcycle x hxk) ?_
      rw [hδ]
      exact hy.2
    exact ⟨⟨_, x, ⟨⟨hx, hxk⟩, hxδ⟩, rfl⟩, rfl⟩

end FoamCat
