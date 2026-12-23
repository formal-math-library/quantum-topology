import Canon.Lemmas.LatticeConjectures.Coordinates
import Canon.Lemmas.LatticeConjectures.Skein.CenterAlgebra.DualFamily
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Splittings and their dual fusions in a category with coordinates

A braided category with the coordinates of a braided fusion theory has splittings
`S c ⟶ S a ⊗ S b` that realise the F-symbols and the exchanges. With their dual fusions
`S a ⊗ S b ⟶ S c` they resolve the identity of every product of two labels. These are the only
facts about the category that the steps of a string along a curve need.

## Main definitions

* `LatticeConjectures.Skein.Splittings`: splittings and fusions with their laws.

## Main results

* `LatticeConjectures.Skein.exists_splittings`: a premodular category with coordinates has them.
-/

universe w v u

open CategoryTheory MonoidalCategory TensorCat CategoryTheory.Semisimple

noncomputable section

namespace LatticeConjectures.Skein

variable {M : Type w} [Fintype M] [DecidableEq M] {T : FusionTheory M}
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C]

/-- Splittings with the F-symbols and exchanges of `T` and `B` as their matrices, twists of the
labels equal to the topological spins, and dual fusions that resolve the identity. -/
structure Splittings (B : T.Braiding) (θ : 𝟭 C ≅ 𝟭 C) (S : M → C) where
  /-- The splitting of a basis vector. -/
  split : ∀ a b c, Module.Basis (T.V a b c) ℂ (S c ⟶ S a ⊗ S b)
  /-- The fusion dual to a splitting. -/
  fuse : ∀ {a b c}, T.V a b c → (S a ⊗ S b ⟶ S c)
  /-- The splittings have the F-symbols. -/
  assoc : ∀ a b c u (l : Σ p, T.V a b p × T.V p c u),
    split l.1 c u l.2.2 ≫ (split a b l.1 l.2.1 ▷ S c) ≫ (α_ (S a) (S b) (S c)).hom =
      ∑ r : Σ q, T.V a q u × T.V b c q,
        T.F a b c u l r • (split a r.1 u r.2.1 ≫ (S a ◁ split b c r.1 r.2.2))
  /-- The splittings have the exchanges. -/
  braid : ∀ a b c (ψ : T.V a b c),
    split a b c ψ ≫ (β_ (S a) (S b)).hom = ∑ ψ', B.R a b c ψ ψ' • split b a c ψ'
  /-- The twist of a label is its topological spin. -/
  twist : ∀ a, θ.hom.app (S a) = T.topologicalSpin B a • 𝟙 (S a)
  /-- A splitting followed by a fusion of the same labels is the identity or zero. -/
  split_fuse : ∀ a b c (ψ ψ' : T.V a b c),
    split a b c ψ ≫ fuse ψ' = if ψ = ψ' then 𝟙 (S c) else 0
  /-- There are no morphisms between different labels. -/
  hom_eq_zero : ∀ {c c' : M}, c ≠ c' → ∀ f : S c ⟶ S c', f = 0
  /-- The fusions followed by the splittings resolve the identity. -/
  sum_fuse_split : ∀ a b, ∑ c, ∑ ψ : T.V a b c, fuse ψ ≫ split a b c ψ = 𝟙 (S a ⊗ S b)

variable [RightRigidCategory C] {B : T.Braiding} {θ : 𝟭 C ≅ 𝟭 C} {S : M → C}

/-- A premodular category with the coordinates of a braided fusion theory has splittings with
dual fusions. -/
theorem exists_splittings (hC : IsPremodular ℂ θ) (hS : B.IsCoordinatesOf θ S) :
    Nonempty (Splittings B θ S) := by
  classical
  have := hC.1
  obtain ⟨_, rfl⟩ := IsLocallyFinite.abelian (k := ℂ) (C := C)
  obtain ⟨e, hF, hR⟩ := Coordinates.exists_bases hS
  have hsimple := Coordinates.simple hS
  have hinj := Coordinates.eq_of_iso hS
  have hsurj := Coordinates.exists_label_iso hS
  have htwist := Coordinates.twist_app hS
  have hort : ∀ {c c' : M}, c ≠ c' → ∀ f : S c ⟶ S c', f = 0 := fun {c c'} hne f => by
    have := hsimple c
    have := hsimple c'
    by_contra hf
    have := isIso_of_hom_simple hf
    exact hne (hinj c c' ⟨asIso f⟩)
  choose g hg using fun a b c => @exists_dual_family ℂ _ _ C _ _ _ _ _ (S c) (S a ⊗ S b)
    (hsimple c) (T.V a b c) _ (e a b c)
  choose σ hσ using fun k : SimpleClass C => hsurj k.out (SimpleClass.simple_out k)
  refine ⟨⟨e, fun {a b c} ψ => g a b c ψ, hF, hR, htwist, hg, hort, fun a b => ?_⟩⟩
  obtain ⟨dec⟩ := nonempty_decomposition_out ℂ (C := C) (S a ⊗ S b)
  refine (dec.mapIso σ fun k => (hσ k).some).sum_comp_eq_id (k := ℂ)
    (fun c c' hne => ⟨fun f f' => (hort hne f).trans (hort hne f').symm⟩) (fun c ψ => e a b c ψ)
    (fun c ψ => g a b c ψ) (hg a b) fun c f => ?_
  exact ⟨fun ψ => (e a b c).repr f ψ, ((e a b c).sum_repr f).symm⟩

end LatticeConjectures.Skein
