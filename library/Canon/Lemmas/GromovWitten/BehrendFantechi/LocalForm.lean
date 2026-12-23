/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.RingTheory.Extension.Cotangent.Basic
import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.LocalRing.RingHom.Basic
import Mathlib.RingTheory.Nakayama

/-!
# The local form of a perfect obstruction theory

Let `Z = Spec S` be closed in a smooth space `V = Spec P`, with the ideal `I`.  The cotangent
complex of `Z` is `I / I² → Ω_V|Z` in the degrees `-1` and `0`.  An obstruction theory of Behrend
and Fantechi is a complex `E` with a map to it that is an isomorphism on `H⁰` and onto on `H⁻¹`.  It
is perfect if `E` consists of two vector bundles `E₁ → E₀`.

If `Z` consists of the zeros of a section `s` of a bundle `O` over `V`, then the derivative
`ds : O^∨ → Ω_V` on `Z` is a perfect obstruction theory.  Near a point there are no others.

## Main definitions

* `GromovWitten.IsObstructionTheory`: the obstruction theories.
* `GromovWitten.conormalMap`: the map `O^∨ → I / I²` of a section.

## Main results

* `GromovWitten.isObstructionTheory_conormalMap`: the zeros of a section have an obstruction theory.
* `GromovWitten.IsObstructionTheory.exists_surjective`: the normal cone lies in the bundle of
  obstructions.
* `GromovWitten.isObstructionTheory_iff`: near a point, the perfect obstruction theories are those
  of the sections.
-/

open LinearMap Algebra.Extension

noncomputable section

namespace GromovWitten

variable {R S F₁ F₀ E₁ E₀ : Type*} [CommRing R] [CommRing S] [Algebra R S] [AddCommGroup F₁]
  [Module S F₁] [AddCommGroup F₀] [Module S F₀] [AddCommGroup E₁] [Module S E₁] [AddCommGroup E₀]
  [Module S E₀]

/-- The map `(β₁, β₀)` of the complex `F₁ → F₀` to the complex `E₁ → E₀` **is a quasi-isomorphism**:
its cone `F₁ → E₁ × F₀ → E₀` is exact. -/
structure IsTwoTermQuasiIso (d' : F₁ →ₗ[S] F₀) (d : E₁ →ₗ[S] E₀) (β₁ : F₁ →ₗ[S] E₁)
    (β₀ : F₀ →ₗ[S] E₀) : Prop where
  injective : Function.Injective (β₁.prod d')
  exact : Function.Exact (β₁.prod d') (d.coprod (-β₀))
  surjective : Function.Surjective (d.coprod (-β₀))

variable (P : Algebra.Extension R S)

/-- The complex `d : E₁ → E₀`, in the degrees `-1` and `0`, with the map `(φ₁, φ₀)` to the cotangent
complex `I / I² → Ω_P` of `Spec S` **is an obstruction theory** of Behrend and Fantechi: the map is
an isomorphism on `H⁰` and onto on `H⁻¹`.  Here `P` is smooth over `R`, and `S = P / I`. -/
structure IsObstructionTheory (d : E₁ →ₗ[S] E₀) (φ₁ : E₁ →ₗ[S] P.Cotangent)
    (φ₀ : E₀ →ₗ[S] P.CotangentSpace) : Prop where
  comm : P.cotangentComplex ∘ₗ φ₁ = φ₀ ∘ₗ d
  exact : Function.Exact d (P.toKaehler ∘ₗ φ₀)
  surjective : Function.Surjective (P.toKaehler ∘ₗ φ₀)
  exists_of_eq_zero : ∀ x, P.cotangentComplex x = 0 → ∃ e, d e = 0 ∧ φ₁ e = x

variable {P}

/-- A complex over the cotangent complex is an obstruction theory if an obstruction theory has a
quasi-isomorphism to it that commutes with the maps to the cotangent complex up to homotopy. -/
theorem IsObstructionTheory.of_quasiIso {d' : F₁ →ₗ[S] F₀} {φ₁' : F₁ →ₗ[S] P.Cotangent}
    {φ₀' : F₀ →ₗ[S] P.CotangentSpace} (F : IsObstructionTheory P d' φ₁' φ₀') {d : E₁ →ₗ[S] E₀}
    {φ₁ : E₁ →ₗ[S] P.Cotangent} {φ₀ : E₀ →ₗ[S] P.CotangentSpace}
    (comm : P.cotangentComplex ∘ₗ φ₁ = φ₀ ∘ₗ d) {β₁ : F₁ →ₗ[S] E₁} {β₀ : F₀ →ₗ[S] E₀}
    (hβ : IsTwoTermQuasiIso d' d β₁ β₀) {h : F₀ →ₗ[S] P.Cotangent}
    (h₁ : φ₁ ∘ₗ β₁ + h ∘ₗ d' = φ₁') (h₀ : φ₀ ∘ₗ β₀ + P.cotangentComplex ∘ₗ h = φ₀') :
    IsObstructionTheory P d φ₁ φ₀ := by
  subst h₁ h₀
  have hK := P.exact_cotangentComplex_toKaehler.apply_apply_eq_zero
  have hc x : P.toKaehler (φ₀ (d x)) = 0 := (congr(P.toKaehler ($comm x))).symm.trans (hK _)
  have hb y : d (β₁ y) = β₀ (d' y) := by
    simpa [← sub_eq_add_neg, sub_eq_zero] using (hβ.exact _).2 ⟨y, rfl⟩
  refine ⟨comm, fun e => ⟨fun he => ?_, fun ⟨x, hx⟩ => hx ▸ hc x⟩, fun y => ?_, fun x hx => ?_⟩
  · obtain ⟨⟨x, y⟩, rfl⟩ := hβ.surjective e
    obtain ⟨z, rfl⟩ := (F.exact y).1 (by simpa [hc, hK] using he)
    exact ⟨x - β₁ z, by simp [hb, sub_eq_add_neg]⟩
  · exact (F.surjective y).imp' β₀ fun x hx => by simpa [hK] using hx
  · obtain ⟨y, hy, rfl⟩ := F.exists_of_eq_zero x hx
    exact ⟨β₁ y, by rw [hb, hy, map_zero], by simp [hy]⟩

variable {m : ℕ} {s : Fin m → P.ker}

variable (s) in
/-- The section with the coordinates `s` of a trivial bundle `O` over `Spec P` that vanishes on
`Spec S` gives the map `O^∨ → I / I²` on `Spec S`. -/
def conormalMap : (Fin m → S) →ₗ[S] P.Cotangent :=
  Fintype.linearCombination S fun i => Cotangent.mk (s i)

theorem surjective_conormalMap (hs : Ideal.span (Set.range fun i => (s i : P.Ring)) = P.ker) :
    Function.Surjective (conormalMap s) := by
  rw [← range_eq_top, conormalMap, Fintype.range_linearCombination]
  exact Cotangent.span_eq_top_of_span_eq_ker _ hs

/-- **The zeros of a section `s` have an obstruction theory**, the derivative `ds : O^∨ → Ω_P`. -/
theorem isObstructionTheory_conormalMap
    (hs : Ideal.span (Set.range fun i => (s i : P.Ring)) = P.ker) :
    IsObstructionTheory P (P.cotangentComplex ∘ₗ conormalMap s) (conormalMap s) .id where
  comm := rfl
  exact y := (P.exact_cotangentComplex_toKaehler y).trans
    ⟨fun ⟨x, hx⟩ => (surjective_conormalMap hs x).imp fun e he => by simp [he, hx],
      fun ⟨_, hx⟩ => ⟨_, hx⟩⟩
  surjective := P.toKaehler_surjective
  exists_of_eq_zero x hx := (surjective_conormalMap hs x).imp fun e he => ⟨by simp [he, hx], he⟩

/-- Every map of a trivial bundle to the conormal module comes from a section. -/
theorem exists_conormalMap_eq (χ : (Fin m → S) →ₗ[S] P.Cotangent) :
    ∃ s : Fin m → P.ker, conormalMap s = χ := by
  choose s hs using fun i => Cotangent.mk_surjective (χ (Pi.single i 1))
  exact ⟨s, LinearMap.pi_ext' fun i => LinearMap.ext_ring <| by
    simp [conormalMap, hs]⟩

/-- A function with a class in the image of a section `s` is a combination of the coordinates of
`s`, up to the square of the ideal. -/
theorem mem_span_sup {c : Fin m → S} {x : P.ker} (h : conormalMap s c = Cotangent.mk x) :
    x ∈ Submodule.span P.Ring (Set.range s) ⊔ P.ker • ⊤ := by
  rw [← add_sub_cancel (∑ i, P.σ (c i) • s i) x]
  refine add_mem (Submodule.mem_sup_left (sum_mem fun i _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))) (Submodule.mem_sup_right ?_)
  rw [← Cotangent.ker_mk, mem_ker, map_sub, ← h, sub_eq_zero, map_sum]
  refine (Fintype.linearCombination_apply ..).trans (Finset.sum_congr rfl fun i _ => ?_)
  rw [map_smul, ← algebraMap_smul S (P.σ (c i)), P.algebraMap_σ]

/-- The first module of a quasi-isomorphism may be replaced by an isomorphic one. -/
theorem IsTwoTermQuasiIso.comp {G : Type*} [AddCommGroup G] [Module S G] {d' : F₁ →ₗ[S] F₀}
    {d : E₁ →ₗ[S] E₀} {β₁ : F₁ →ₗ[S] E₁} {β₀ : F₀ →ₗ[S] E₀} (hβ : IsTwoTermQuasiIso d' d β₁ β₀)
    {φ : G →ₗ[S] F₁} (hφ : Function.Bijective φ) :
    IsTwoTermQuasiIso (d' ∘ₗ φ) d (β₁ ∘ₗ φ) β₀ where
  injective := hβ.injective.comp hφ.1
  exact x := (hβ.exact x).trans (hφ.2.range_comp (β₁.prod d') ▸ Iff.rfl)
  surjective := hβ.surjective

variable [Module.Finite S P.CotangentSpace] [Module.Projective S P.CotangentSpace]
  [Module.Finite S E₁] [Module.Projective S E₁] [Module.Projective S E₀] {d : E₁ →ₗ[S] E₀}
  {φ₁ : E₁ →ₗ[S] P.Cotangent} {φ₀ : E₀ →ₗ[S] P.CotangentSpace}

/-- **The normal cone lies in the bundle of obstructions.**  A perfect obstruction theory has a
quasi-isomorphism from a complex `F → Ω_P` over the cotangent complex in which the vector bundle `F`
maps onto the conormal module `I / I²`: the normal cone of `Spec S` in `Spec P` lies in the dual
bundle of `F`. -/
theorem IsObstructionTheory.exists_surjective (E : IsObstructionTheory P d φ₁ φ₀) :
    ∃ (F : Submodule S (E₁ × P.CotangentSpace)) (ψ : F →ₗ[S] P.Cotangent) (β₁ : F →ₗ[S] E₁)
      (β₀ : P.CotangentSpace →ₗ[S] E₀) (h : P.CotangentSpace →ₗ[S] P.Cotangent),
      Module.Finite S F ∧ Module.Projective S F ∧ Function.Surjective ψ ∧
      IsTwoTermQuasiIso (F₁ := F) (P.cotangentComplex ∘ₗ ψ) d β₁ β₀ ∧
      φ₁ ∘ₗ β₁ + h ∘ₗ P.cotangentComplex ∘ₗ ψ = ψ ∧ φ₀ ∘ₗ β₀ + P.cotangentComplex ∘ₗ h = .id := by
  have hc x : P.cotangentComplex (φ₁ x) = φ₀ (d x) := congr($E.comm x)
  -- `σ` is the inverse of `φ₀` on the cokernels, and `h` is the homotopy of `φ₀ σ` to the identity
  obtain ⟨σ, hσ⟩ := Module.projective_lifting_property (P.toKaehler ∘ₗ φ₀) P.toKaehler E.surjective
  have hσ' c : P.toKaehler (φ₀ (σ c)) = P.toKaehler c := congr($hσ c)
  obtain ⟨h, hh⟩ := Module.projective_lifting_property P.cotangentComplex.rangeRestrict
    ((LinearMap.id - φ₀ ∘ₗ σ).codRestrict (range P.cotangentComplex) fun c =>
      (P.exact_cotangentComplex_toKaehler _).1 (by simp [hσ'])) (surjective_rangeRestrict _)
  replace hh c : P.cotangentComplex (h c) = c - φ₀ (σ c) := congr(($hh c : P.CotangentSpace))
  -- the pairs with equal values in `E₀` form a bundle
  let g : E₁ × P.CotangentSpace →ₗ[S] E₀ := d.coprod (-σ)
  have hg x : g x = d x.1 - σ x.2 := by simp [g, sub_eq_add_neg]
  have hgs : Function.Surjective g := fun e => by
    obtain ⟨x, hx⟩ := (E.exact (e - σ (φ₀ e))).1 (by simp [hσ'])
    exact ⟨(x, -φ₀ e), by simp [hg, hx]⟩
  obtain ⟨t, ht⟩ := Module.projective_lifting_property g .id hgs
  let ρ : E₁ × P.CotangentSpace →ₗ[S] ker g :=
    (LinearMap.id - t ∘ₗ g).codRestrict (ker g) fun x =>
      (map_sub g _ _).trans (sub_eq_zero.2 congr($ht (g x)).symm)
  have hρ : ρ ∘ₗ (ker g).subtype = .id := LinearMap.ext fun x => Subtype.ext <|
    (congrArg (x.1 - t ·) (mem_ker.1 x.2)).trans (by simp)
  have hb (x : ker g) : d x.1.1 = σ x.1.2 := sub_eq_zero.1 ((hg _).symm.trans x.2)
  -- it maps onto the conormal module
  let ψ : ker g →ₗ[S] P.Cotangent := φ₁.coprod h ∘ₗ (ker g).subtype
  have hψ (x : ker g) : P.cotangentComplex (ψ x) = x.1.2 := by simp [ψ, hc, hb, hh]
  have hψs : Function.Surjective ψ := fun y => by
    obtain ⟨x, hx⟩ := (E.exact (σ (P.cotangentComplex y))).1
      ((hσ' _).trans (P.exact_cotangentComplex_toKaehler.apply_apply_eq_zero y))
    obtain ⟨e, he, he'⟩ := E.exists_of_eq_zero (y - φ₁ x - h (P.cotangentComplex y)) (by
      simp [hc, hx, hh])
    exact ⟨⟨(x + e, P.cotangentComplex y), by simp [hg, hx, he]⟩, by simp [ψ, he', ← add_sub_assoc]⟩
  have hβ : (fst S _ _ ∘ₗ (ker g).subtype).prod (P.cotangentComplex ∘ₗ ψ) = (ker g).subtype :=
    LinearMap.ext fun x => Prod.ext rfl (hψ x)
  refine ⟨ker g, ψ, fst S _ _ ∘ₗ (ker g).subtype, σ, h, .of_surjective ρ fun x => ⟨x, congr($hρ x)⟩,
    .of_split _ ρ hρ, hψs, ⟨?_, ?_, hgs⟩, LinearMap.ext fun x => congrArg (φ₁ _ + h ·) (hψ x),
    LinearMap.ext fun x => by simp [hh]⟩
  · rw [hβ]
    exact Subtype.val_injective
  · rw [hβ]
    exact g.exact_subtype_ker_map

variable [IsLocalRing P.Ring] [Nontrivial S]

/-- Near a point, a perfect obstruction theory comes from a section `s` with the zeros `Spec S`. -/
theorem IsObstructionTheory.exists_conormalMap (hP : P.ker.FG) (E : IsObstructionTheory P d φ₁ φ₀) :
    ∃ (m : ℕ) (s : Fin m → P.ker) (β₁ : (Fin m → S) →ₗ[S] E₁) (β₀ : P.CotangentSpace →ₗ[S] E₀)
      (h : P.CotangentSpace →ₗ[S] P.Cotangent),
      Ideal.span (Set.range fun i => (s i : P.Ring)) = P.ker ∧
      IsTwoTermQuasiIso (P.cotangentComplex ∘ₗ conormalMap s) d β₁ β₀ ∧
      φ₁ ∘ₗ β₁ + h ∘ₗ P.cotangentComplex ∘ₗ conormalMap s = conormalMap s ∧
      φ₀ ∘ₗ β₀ + P.cotangentComplex ∘ₗ h = .id := by
  obtain ⟨F, ψ, β₁, β₀, h, _, _, hψ, hβ, h₁, h₀⟩ := E.exists_surjective
  have : IsLocalRing S := .of_surjective' (algebraMap P.Ring S) P.algebraMap_surjective
  have : Module.Free S F := Module.free_of_flat_of_isLocalRing (R := S) (P := F)
  let b := Module.finBasis S F
  obtain ⟨s, hs⟩ := exists_conormalMap_eq (ψ ∘ₗ b.equivFun.symm.toLinearMap)
  -- the coordinates of the section generate the ideal, by Nakayama's lemma
  have hst : Submodule.span P.Ring (Set.range s) = ⊤ := top_le_iff.1 <|
    Submodule.le_of_le_smul_of_le_jacobson_bot ((Submodule.fg_top _).2 hP) (I := P.ker)
      ((IsLocalRing.le_maximalIdeal (RingHom.ker_ne_top _)).trans
        (IsLocalRing.maximalIdeal_le_jacobson _)) fun x _ => by
      obtain ⟨y, hy⟩ := hψ (Cotangent.mk x)
      exact mem_span_sup (c := b.equivFun y) (by simp [hs, hy])
  refine ⟨_, s, β₁ ∘ₗ b.equivFun.symm, β₀, h, ?_, ?_, ?_, h₀⟩
  · have := congrArg (Submodule.map P.ker.subtype) hst
    rwa [Submodule.map_span, ← Set.range_comp, Submodule.map_subtype_top] at this
  · rw [hs]
    exact hβ.comp b.equivFun.symm.bijective
  · rw [hs]
    exact congrArg (· ∘ₗ b.equivFun.symm.toLinearMap) h₁

/-- **The local form of perfect obstruction theories.**  Let `Z = Spec S` be closed in a smooth
space `V = Spec P`, near a point.  A complex `E₁ → E₀` of vector bundles on `Z` with a map to the
cotangent complex is an obstruction theory exactly if `Z` consists of the zeros of a section `s` of
a bundle `O` over `V` whose derivative `ds : O^∨ → Ω_V` is quasi-isomorphic to `E₁ → E₀` over the
cotangent complex. -/
theorem isObstructionTheory_iff (hP : P.ker.FG) (comm : P.cotangentComplex ∘ₗ φ₁ = φ₀ ∘ₗ d) :
    IsObstructionTheory P d φ₁ φ₀ ↔
      ∃ (m : ℕ) (s : Fin m → P.ker) (β₁ : (Fin m → S) →ₗ[S] E₁) (β₀ : P.CotangentSpace →ₗ[S] E₀)
        (h : P.CotangentSpace →ₗ[S] P.Cotangent),
        Ideal.span (Set.range fun i => (s i : P.Ring)) = P.ker ∧
        IsTwoTermQuasiIso (P.cotangentComplex ∘ₗ conormalMap s) d β₁ β₀ ∧
        φ₁ ∘ₗ β₁ + h ∘ₗ P.cotangentComplex ∘ₗ conormalMap s = conormalMap s ∧
        φ₀ ∘ₗ β₀ + P.cotangentComplex ∘ₗ h = .id :=
  ⟨fun E => E.exists_conormalMap hP, fun ⟨_, _, _, _, _, hs, hβ, h₁, h₀⟩ =>
    (isObstructionTheory_conormalMap hs).of_quasiIso comm hβ h₁ h₀⟩

end GromovWitten
