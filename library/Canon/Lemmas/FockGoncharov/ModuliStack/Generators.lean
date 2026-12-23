/-
Generators of the fundamental group of a punctured surface, and framed representations.
-/
import Canon.FockGoncharov.HigherTeichmuller.FramedLocalSystem
import Canon.FundamentalGroup.FreeLoop
import Canon.Lemmas.FockGoncharov.ModuliStack.ProjectiveLinear
import Canon.Skein.Teichmuller.FockGoncharov.LocalSystem.Algebraic

/-!
# Framed representations of the group of a punctured surface

The moduli stack of framed `PGL_m`-local systems on a punctured surface is the quotient by `PGL_m`
of the scheme of framed representations, which is written with generators of the fundamental group.

## Main definitions

* `FockGoncharov.PunctureGenerators P x₀ g n`: generators `αᵢ, βᵢ, γⱼ` of the fundamental group.
* `FockGoncharov.PunctureGenerators.Represents`: the framed representation of a framed local system.
* `FockGoncharov.framedPoints m g n`: the scheme of framed representations, by its points.
-/

open CategoryTheory Matrix Topology Filter FundamentalGroup
open scoped MatrixGroups commutatorElement

noncomputable section

namespace FockGoncharov

universe u

/-- The word `∏ [αᵢ, βᵢ] ∏ γⱼ` in the letters `αᵢ, βᵢ, γⱼ`. -/
def puncturedRelator (g n : ℕ) : FreeGroup (Fin g ⊕ Fin g ⊕ Fin n) :=
  (List.ofFn fun i : Fin g => ⁅(FreeGroup.of (.inl i) : FreeGroup (Fin g ⊕ Fin g ⊕ Fin n)),
    FreeGroup.of (.inr (.inl i))⁆).prod *
      (List.ofFn fun j : Fin n => FreeGroup.of (.inr (.inr j))).prod

variable {M : Type u} [TopologicalSpace M]

/-- A **system of generators** of the fundamental group of a surface with `n` punctures: loops `αᵢ`
and `βᵢ` and for each puncture a loop `γⱼ`, which runs along an arc to the unit circle of a disc
around the puncture, once round this circle and back.  The only relation is `∏ [αᵢ, βᵢ] ∏ γⱼ = 1`
(Fock and Goncharov, relation (2.4)). -/
structure PunctureGenerators (P : Finset M) (x₀ : ↥((P : Set M)ᶜ)) (g n : ℕ) where
  /-- The loops `αᵢ`. -/
  α : Fin g → FundamentalGroup ↥((P : Set M)ᶜ) x₀
  /-- The loops `βᵢ`. -/
  β : Fin g → FundamentalGroup ↥((P : Set M)ᶜ) x₀
  /-- The loops `γⱼ`. -/
  γ : Fin n → FundamentalGroup ↥((P : Set M)ᶜ) x₀
  /-- A disc around each puncture. -/
  disc : Fin n → ℂ → M
  isOpenEmbedding_disc (j : Fin n) : IsOpenEmbedding (disc j)
  disc_mem_iff (j : Fin n) (z : ℂ) : disc j z ∈ P ↔ z = 0
  /-- Each puncture is the centre of one disc. -/
  bijective_disc_zero : Function.Bijective fun j => (⟨disc j 0, (disc_mem_iff j 0).2 rfl⟩ : P)
  /-- The unit circle of each disc. -/
  circle : Fin n → C(Circle, ↥((P : Set M)ᶜ))
  circle_apply (j : Fin n) (z : Circle) : (circle j z : M) = disc j z
  /-- A path from the base point to each circle. -/
  arc (j : Fin n) : Path x₀ (circle j 1)
  γ_eq (j : Fin n) : fundamentalGroupMulEquivOfPath (arc j) (γ j) =
    fromPath (Path.Homotopic.Quotient.mk (circleLoop (circle j)))
  /-- The loops generate the group. -/
  surjective_lift : Function.Surjective (FreeGroup.lift (Sum.elim α (Sum.elim β γ)))
  /-- The only relation. -/
  ker_lift : (FreeGroup.lift (Sum.elim α (Sum.elim β γ))).ker =
    Subgroup.normalClosure {puncturedRelator g n}

namespace PunctureGenerators

variable {P : Finset M} {x₀ : ↥((P : Set M)ᶜ)} {g n : ℕ} (S : PunctureGenerators P x₀ g n)

/-- The `j`-th puncture. -/
def puncture (j : Fin n) : P :=
  ⟨S.disc j 0, (S.disc_mem_iff j 0).2 rfl⟩

/-- `r` is the **framed representation of** the framed local system `L`: the monodromies along the
generators, as automorphisms of the algebra of matrices, and for each puncture the flag at the base
point which the transport along the arc, and on in the disc, carries to the framing. -/
structure Represents {m : ℕ} {K : Type} [Field K] (L : FramedLocalSystem K m P)
    (r : FramedRepresentation (MatrixAut m K) (MatrixAut.borel m K) g n
      (some : Fin n → Option (Fin n))) : Prop where
  α (i : Fin g) : ∃ u : GL (Fin m) K, L.monodromy x₀ (S.α i) = ProjGenLinGroup.mk u ∧
    r.α i = MatrixAut.conj u
  β (i : Fin g) : ∃ u : GL (Fin m) K, L.monodromy x₀ (S.β i) = ProjGenLinGroup.mk u ∧
    r.β i = MatrixAut.conj u
  γ (j : Fin n) : ∃ u : GL (Fin m) K, L.monodromy x₀ (S.γ j) = ProjGenLinGroup.mk u ∧
    r.γ j = MatrixAut.conj u
  flag (j : Fin n) : ∃ u : GL (Fin m) K, r.flag j = (MatrixAut.conj u : MatrixAut m K) ∧
    ∀ᶠ z in comap Subtype.val (𝓝 (S.disc j 0)), ∀ c : Path (S.circle j 1) z,
      (∀ t, (c t : M) ∈ Set.range (S.disc j)) →
        L.flag (S.puncture j) z = transport L.localSystem ((S.arc j).trans c) • (u : Flag K m)

end PunctureGenerators

/-- The Borel subgroup of `PGL_m` whose points keep the upper triangular matrices. -/
def projectiveBorel (m : ℕ) (R : CommAlgCat.{0} ℚ) : Subgroup ((projectiveLinear m).obj R) :=
  MatrixAut.borel m R

theorem projectiveBorel_le_comap {m : ℕ} {R R' : CommAlgCat.{0} ℚ} (f : R ⟶ R') :
    projectiveBorel m R ≤ (projectiveBorel m R').comap ((projectiveLinear m).map f).hom :=
  fun _ he => MatrixAut.map_mem_borel f.hom.toRingHom he

/-- The scheme `X̃` of **framed representations** into `PGL_m` of the group of a surface of genus
`g` with `n` punctures, through its points over all `ℚ`-algebras. -/
abbrev framedPoints (m g n : ℕ) : CommAlgCat.{0} ℚ ⥤ Type :=
  FramedRepresentation.pointsFunctor (projectiveLinear m) (projectiveBorel m)
    projectiveBorel_le_comap g n (some : Fin n → Option (Fin n))

/-- A framed representation into `PGL_m(R)` as an `R`-point of `X̃`. -/
abbrev framedPoint {m g n : ℕ} {R : Type} [CommRing R] [Algebra ℚ R]
    (r : FramedRepresentation (MatrixAut m R) (MatrixAut.borel m R) g n
      (some : Fin n → Option (Fin n))) : (framedPoints m g n).obj (.of ℚ R) :=
  (FramedRepresentation.toPointsFunctor (projectiveLinear m) (projectiveBorel m)
    projectiveBorel_le_comap g n (some : Fin n → Option (Fin n))).app (.of ℚ R) r

end FockGoncharov
