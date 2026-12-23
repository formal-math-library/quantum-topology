import Canon.Lemmas.ChordDiagram.InfinitesimalBraidLie
import Canon.Published3.ChordDiagram.LastStrand

/-!
# The last strand of infinitesimal braids

The proofs about chord diagrams work in any Lie algebra with elements `τ i j` that satisfy the
relations of the Drinfeld–Kohno Lie algebra `t_{n+1}`, that is with a homomorphism from `t_{n+1}`.
In it they split off the last strand. Their maps and subalgebras are the images of the official
ones.

## Main results

* `Published3.Links.InfinitesimalBraids.exists_lieHom`: elements with the relations give a
  homomorphism.
* `Published3.Links.InfinitesimalBraids.lastStrandLie_eq`: the free part, at the last strand.
* `Published3.Links.InfinitesimalBraids.otherStrandsLie_eq`: the part that avoids the last strand.
-/

open ChordDiagram ChordDiagram.HorizontalAlgebra

namespace Published3.Links.InfinitesimalBraids

variable {R : Type*} [CommRing R] {n : ℕ} {L : Type*} [LieRing L] [LieAlgebra R L]
  {τ : Fin (n + 1) → Fin (n + 1) → L} {f : DrinfeldKohnoLieAlgebra R (n + 1) →ₗ⁅R⁆ L}

/-- Elements that satisfy the relations of infinitesimal braids are the images of the generators
under a homomorphism. -/
theorem exists_lieHom (hsymm : ∀ i j, τ i j = τ j i)
    (hcomm : ∀ i j l m, i ≠ j → l ≠ m → i ≠ l → i ≠ m → j ≠ l → j ≠ m → ⁅τ i j, τ l m⁆ = 0)
    (h4T : ∀ i j l, i ≠ j → i ≠ l → j ≠ l → ⁅τ i j, τ i l + τ j l⁆ = 0) :
    ∃ f : DrinfeldKohnoLieAlgebra R (n + 1) →ₗ⁅R⁆ L,
      ∀ i j h, f (DrinfeldKohnoLieAlgebra.gen R i j h) = τ i j := by
  let g : FreeLieAlgebra R (Chord (n + 1)) →ₗ⁅R⁆ L :=
    FreeLieAlgebra.lift R fun c => Sym2.lift ⟨τ, hsymm⟩ c.1
  have hg : ∀ i j h, g (FreeLieAlgebra.of R (Chord.mk i j h)) = τ i j := fun i j h =>
    FreeLieAlgebra.lift_of_apply _ _
  have hker : DrinfeldKohnoLieAlgebra.relationIdeal R (n + 1) ≤ g.ker := by
    refine LieSubmodule.lieSpan_le.2 ?_
    rintro x (⟨i, j, l, m, hij, hlm, h1, h2, h3, h4, rfl⟩ | ⟨i, j, l, hij, hil, hjl, rfl⟩)
    · show g _ = 0
      rw [LieHom.map_lie, hg, hg, hcomm i j l m hij hlm h1 h2 h3 h4]
    · show g _ = 0
      rw [LieHom.map_lie, map_add, hg, hg, hg, h4T i j l hij hil hjl]
  let f : DrinfeldKohnoLieAlgebra R (n + 1) →ₗ[R] L :=
    Submodule.liftQ (DrinfeldKohnoLieAlgebra.relationIdeal R (n + 1)).toSubmodule g.toLinearMap
      fun x hx => LieHom.mem_ker.1 (hker hx)
  have hf : ∀ x y, f ⁅x, y⁆ = ⁅f x, f y⁆ := fun x y => by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    exact g.map_lie x y
  exact ⟨{ f with map_lie' := hf _ _ }, hg⟩

/-- **The map from the free Lie algebra at the last strand** is the official one, followed by the
homomorphism that sends the generators `t_ij` to `τ i j`. -/
theorem lastStrandLie_eq (hf : ∀ i j h, f (DrinfeldKohnoLieAlgebra.gen R i j h) = τ i j) :
    lastStrandLie τ = f.comp (DrinfeldKohno.lastStrand R n) :=
  FreeLieAlgebra.hom_ext fun i => by
    rw [lastStrandLie_of, LieHom.comp_apply, DrinfeldKohno.lastStrand, FreeLieAlgebra.lift_of_apply,
      hf]

/-- **The Lie subalgebra of the generators that avoid the last strand** is the image of the official
one. -/
theorem otherStrandsLie_eq (hf : ∀ i j h, f (DrinfeldKohnoLieAlgebra.gen R i j h) = τ i j) :
    otherStrandsLie τ = (DrinfeldKohno.otherStrands R n).map f := by
  rw [DrinfeldKohno.otherStrands, LieSubalgebra.map_lieSpan, otherStrandsLie]
  congr 1
  ext x
  constructor
  · rintro ⟨i, j, h, rfl⟩
    exact ⟨_, ⟨i, j, h, rfl⟩, hf _ _ _⟩
  · rintro ⟨_, ⟨i, j, h, rfl⟩, rfl⟩
    exact ⟨i, j, h, hf _ _ _⟩

end Published3.Links.InfinitesimalBraids
