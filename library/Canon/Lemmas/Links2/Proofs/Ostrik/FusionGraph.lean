import Canon.CategoryTheory.Monoidal.Fusion.Bimodule.Dimension
import Canon.Lemmas.Ostrik.FusionGraph
import Canon.Lemmas.Semisimple.FullImage
import Canon.Lemmas.TensorCat.SplitSimple
import Canon.TensorCat.FusionGraph

/-!
# Multiplicities in a module category and fusion graphs

For objects `W c` of a monoidal category that acts on `M` and a list `L` of objects of `M` the
proofs count how often `L b` occurs in `W c ⊙ₗ L a`. This is the official multiplicity, and the
tables of these numbers, for all lists of the simple objects, are exactly the official fusion graphs
of `W c`.

## Main results

* `fusionMult_eq_multiplicity`: the official multiplicity.
* `isFusionGraph_iff`: the official fusion graphs.
-/

universe w v u v₂ u₂ t

namespace Published2.Links.Ostrik

open CategoryTheory CategoryTheory.Semisimple MonoidalCategory MonoidalLeftAction TensorCat
open TensorCat.Ostrik (fusionMult)

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M]
  {K : ℕ} (W : Fin (K + 1) → C) {I : Type t}

/-- If the endomorphisms of `L b` are the scalars, then the number of the proofs is the official
multiplicity of `L b` in `W c ⊙ₗ L a`. -/
theorem fusionMult_eq_multiplicity (L : I → M) (a b : I) (c : Fin (K + 1))
    (h : Module.finrank k (L b ⟶ L b) = 1) :
    fusionMult k W L a b c = Linear.multiplicity k (L b) (W c ⊙ₗ L a) := by
  rw [Linear.multiplicity, h, Nat.div_one]
  rfl

/-- The endomorphisms of an object form a line exactly when they are the scalars and the identity is
not zero. -/
theorem finrank_end_eq_one_iff (X : M) :
    Module.finrank k (X ⟶ X) = 1 ↔ (∀ f : X ⟶ X, ∃ r : k, f = r • 𝟙 X) ∧ 𝟙 X ≠ 0 := by
  constructor
  · intro h
    have h0 : 𝟙 X ≠ 0 := fun h0 => by
      have : Subsingleton (X ⟶ X) := ⟨fun f g => by
        rw [← Category.comp_id f, ← Category.comp_id g, h0, Limits.comp_zero, Limits.comp_zero]⟩
      rw [Module.finrank_zero_of_subsingleton] at h
      exact zero_ne_one h
    exact ⟨fun f => ((finrank_eq_one_iff_of_nonzero' (𝟙 X) h0).1 h f).imp fun _ => Eq.symm, h0⟩
  · rintro ⟨hs, h0⟩
    exact (finrank_eq_one_iff_of_nonzero' (𝟙 X) h0).2 fun f => (hs f).imp fun _ => Eq.symm

variable [Preadditive C] [Linear k C] [ActionLinear k C M]

/-- A table of numbers is an official fusion graph of `W c` exactly when it consists of the
multiplicities of the proofs for a family `L` as the proofs use it: Hom-orthogonal, with nonzero
members and scalar endomorphisms, such that every object is a finite direct sum of members. -/
theorem isFusionGraph_iff (c : Fin (K + 1)) (A : I → I → ℕ) :
    IsFusionGraph k M (W c) A ↔
      ∃ L : I → M, HomOrthogonal L ∧ (∀ i (f : L i ⟶ L i), ∃ r : k, f = r • 𝟙 (L i)) ∧
        (∀ i, 𝟙 (L i) ≠ 0) ∧ (∀ Z : M, Nonempty (Decomposition L Z)) ∧
          ∀ a b, fusionMult k W L a b c = A a b := by
  constructor
  · rintro ⟨hM, -, -, L, hL, -, hs, ⟨o, h1⟩, hA⟩
    have hd : ∀ Z : M, Nonempty (Decomposition L Z) := fun Z => by
      obtain ⟨D⟩ := IsSemisimpleObject.nonempty_decomposition (hM.isSemisimpleObject Z)
      choose σ hσ using fun a : TensorCat.SimpleClass M => hs a.out inferInstance
      exact ⟨D.mapIso σ fun a => (hσ a).some⟩
    have h2 := fun i => (finrank_end_eq_one_iff (L i)).1 (h1 i)
    refine ⟨L, o, fun i => (h2 i).1, fun i => (h2 i).2, hd, fun a b => ?_⟩
    rw [← hA]
    exact ((hd _).some.finrank_hom_comm o (fun i => (h2 i).1) (fun i => (h2 i).2) b).symm
  · rintro ⟨L, o, hs, h0, hd, hA⟩
    obtain ⟨h1, h2, h3, h4⟩ := isSemisimple_of_forall_decomposition o hs h0 hd
    refine ⟨h1, ⟨fun {_ _ f g} => ActionLinear.actionHomRight_add (k := k) (W c) f g⟩,
      ⟨fun {_ _} f r => ActionLinear.actionHomRight_smul r (W c) f⟩, L, h2, h3, h4,
      ⟨o, fun i => (finrank_end_eq_one_iff (L i)).2 ⟨hs i, h0 i⟩⟩, fun a b => ?_⟩
    rw [← hA]
    exact (hd _).some.finrank_hom_comm o hs h0 b

end Published2.Links.Ostrik
