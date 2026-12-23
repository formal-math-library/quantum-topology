/-
Fubini's theorem for sums over the orbits of a group action, weighted by stabiliser orders.
-/
import Canon.Lemmas.GroupTheory.OrbitSumFibre
import Canon.Lemmas.GroupTheory.OrbitSumNormal

/-!
# Fubini's theorem for orbit sums

Let a group `Γ` act on a set `A`.  The sum over the orbits of an invariant function divided by
the order of the stabiliser is the integral of the function for the measure of the action
groupoid, in which an orbit has the mass `1 / #stabilizer`.  This file proves the Fubini theorem
for an equivariant map to a second action: the integral over `A` is the integral over the base
of the integrals over the fibres, each fibre being acted on by the kernel of the homomorphism of
the groups.  The groups may be infinite; only the stabilisers and the number of orbits are
finite.

## Main results

* `MulAction.finsum_orbit_fubini`: Fubini's theorem.  It combines
  `MulAction.finsum_orbit_eq_finsum_finsum_fibre`, integration along the fibres of an equivariant
  map, with `MulAction.finsum_orbit_eq_finsum_orbit_div_card`, the passage to a normal subgroup
  with finite quotient.
-/

open Function

namespace MulAction

variable {Γ Γ₁ Γ₂ A A₂ : Type*} [Group Γ] [Group Γ₁] [Group Γ₂]

/-- **Fubini's theorem for orbit sums.**  Let `Γ` act on `A` and `Γ₂` on `A₂`, let
`φ : Γ →* Γ₂` be a surjective homomorphism and `π : A → A₂` a map with `π (g • a) = φ g • π a`.
Let the kernel of `φ` be given as the image of an injective homomorphism `ι : Γ₁ →* Γ`, and
the fibre of `π` over each `b` as a set `A₁ b` on which `Γ₁` acts, by a bijection `glue b`
which carries the action of `Γ₁` to the action of its image in `Γ`.  Suppose that `Γ` has
finitely many orbits on `A` and that all stabilisers in `Γ` and in `Γ₂` are finite.  Then for
every `Γ`-invariant function `F` on `A` with values in a field `K` of characteristic `0`, the
sum of `F / #stabilizer` over the orbits of `Γ` on `A` equals the sum, over the orbits of `Γ₂`
on `A₂`, of `1 / #stabilizer` times the sum of `F / #stabilizer` over the orbits of `Γ₁` on the
fibre.  The functions `r`, `r₂`, `r₁` choose a point in each orbit. -/
theorem finsum_orbit_fubini (K : Type*) [Field K] [CharZero K] {A₁ : A₂ → Type*}
    [MulAction Γ A] [MulAction Γ₂ A₂] [∀ b, MulAction Γ₁ (A₁ b)]
    (ι : Γ₁ →* Γ) (φ : Γ →* Γ₂) (hι : Injective ι) (hφ : Surjective φ)
    (hιφ : ι.range = φ.ker) (π : A → A₂) (hπ : ∀ (g : Γ) (a : A), π (g • a) = φ g • π a)
    (glue : ∀ b, A₁ b ≃ {a : A // π a = b})
    (hglue : ∀ (b : A₂) (g₁ : Γ₁) (a₁ : A₁ b), (glue b (g₁ • a₁)).1 = ι g₁ • (glue b a₁).1)
    [Finite (orbitRel.Quotient Γ A)] (hstab : ∀ a : A, Finite (stabilizer Γ a))
    (hstab₂ : ∀ b : A₂, Finite (stabilizer Γ₂ b))
    (F : A → K) (hF : ∀ (g : Γ) (a : A), F (g • a) = F a)
    (r : orbitRel.Quotient Γ A → A) (hr : LeftInverse Quotient.mk'' r)
    (r₂ : orbitRel.Quotient Γ₂ A₂ → A₂) (hr₂ : LeftInverse Quotient.mk'' r₂)
    (r₁ : ∀ b, orbitRel.Quotient Γ₁ (A₁ b) → A₁ b)
    (hr₁ : ∀ b, LeftInverse Quotient.mk'' (r₁ b)) :
    ∑ᶠ c, F (r c) / (Nat.card (stabilizer Γ (r c)) : K) =
      ∑ᶠ d, (∑ᶠ e, F (glue (r₂ d) (r₁ (r₂ d) e)).1 /
        (Nat.card (stabilizer Γ₁ (r₁ (r₂ d) e)) : K)) /
          (Nat.card (stabilizer Γ₂ (r₂ d)) : K) := by
  let _ : ∀ b : A₂, MulAction ((stabilizer Γ₂ b).comap φ) {a : A // π a = b} :=
    fibreMulAction φ π hπ
  have hfib : ∀ (b : A₂) (g : (stabilizer Γ₂ b).comap φ) (a : {a : A // π a = b}),
      ((g • a : {a : A // π a = b}) : A) = (g : Γ) • (a : A) := fun _ _ _ => rfl
  rw [finsum_orbit_eq_finsum_finsum_fibre φ π hπ hfib K hφ F hF r hr r₂ hr₂
    (fun b c => c.out) (fun b c => Quotient.out_eq' c)]
  refine finsum_congr fun d => ?_
  set b := r₂ d with hb
  have hker : ∀ g₁ : Γ₁, ι g₁ ∈ (stabilizer Γ₂ b).comap φ := fun g₁ => by
    have h : ι g₁ ∈ φ.ker := hιφ ▸ ⟨g₁, rfl⟩
    rw [Subgroup.mem_comap, MonoidHom.mem_ker.1 h]
    exact one_mem _
  have : Finite (stabilizer Γ₂ b) := hstab₂ b
  have := finite_orbitRel_quotient_fibre φ π hπ hfib b
  refine finsum_orbit_eq_finsum_orbit_div_card K (ι.codRestrict _ hker)
    (φ.subgroupComap (stabilizer Γ₂ b)) ?_ ?_ ?_ (glue b) ?_ ?_ (fun a => F a.1) ?_ _
    (fun c => Quotient.out_eq' c) (r₁ b) (hr₁ b)
  · intro x y hxy
    exact hι (congrArg (fun g : (stabilizer Γ₂ b).comap φ => (g : Γ)) hxy)
  · exact φ.subgroupComap_surjective_of_surjective _ hφ
  · ext g
    constructor
    · rintro ⟨g₁, rfl⟩
      have h : ι g₁ ∈ φ.ker := hιφ ▸ ⟨g₁, rfl⟩
      exact Subtype.ext (MonoidHom.mem_ker.1 h)
    · intro hg
      have h : (g : Γ) ∈ φ.ker := congrArg Subtype.val hg
      rw [← hιφ] at h
      obtain ⟨g₁, hg₁⟩ := h
      exact ⟨g₁, Subtype.ext hg₁⟩
  · intro g₁ a₁
    exact Subtype.ext (hglue b g₁ a₁)
  · intro a
    exact finite_stabilizer_fibre φ π hfib b a (hstab a.1)
  · intro g a
    exact hF g a.1

end MulAction
