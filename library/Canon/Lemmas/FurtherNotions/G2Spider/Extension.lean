/-
Functors on G2 webs of single strands extend to both kinds of strands.
-/
import Canon.Lemmas.FurtherNotions.G2Spider.BothStrands
import Canon.Lemmas.FurtherNotions.G2Spider.Restriction
import Canon.Lemmas.Skein.Spider.G2.Assembly
import Canon.Lemmas.Skein.Spider.G2.Classification

/-!
# Extension from single strands to both kinds of strands

Over `ℂ(q)` any two interpretations of the webs of single strands are isomorphic, since each agrees
with the state model up to isomorphisms of the values.  So each is isomorphic to the restriction of
an interpretation of the webs of both kinds of strands.

* `FurtherNotions.G2Spider.nonempty_iso`: the interpretations on single strands are isomorphic.
* `FurtherNotions.G2Spider.exists_restrict_iso`: they extend.
-/

open CategoryTheory QuantumGroup

namespace FurtherNotions.G2Spider

open Skein Skein.G2 Skein.PlanarWebSignature

noncomputable section

/-- Over `ℂ(q)` any two interpretations on webs of single strands are isomorphic. -/
theorem nonempty_iso (Φ Ψ : SpiderFunctor (genericParameter ℂ) singleSignature) :
    Nonempty (Φ.functor ≅ Ψ.functor) := by
  obtain ⟨hf, hf', -⟩ := (equivalence_and_basis_of_card_le finite_nonElliptic card_nonElliptic_le
    (interpretation (genericParameter ℂ))).1
  have : (interpretationFunctor (genericParameter ℂ)).Full := hf
  have : (interpretationFunctor (genericParameter ℂ)).Faithful := hf'
  obtain ⟨γ, hγ⟩ := exists_gauge Φ
  obtain ⟨δ, hδ⟩ := exists_gauge Ψ
  have key : ∀ {X Y : Spider (genericParameter ℂ)} (f : X ⟶ Y),
      Φ.functor.map f ≫ (γ Y).hom ≫ (δ Y).inv = ((γ X).hom ≫ (δ X).inv) ≫ Ψ.functor.map f := by
    intro X Y f
    have hmem : f ∈ (⊤ : Submodule (RatFunc ℂ) _) := trivial
    rw [← span_nonElliptic_eq_top (genericParameter ℂ) X.word Y.word] at hmem
    induction hmem using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨c, rfl⟩ := hx
      have h := hδ X Y c.1
      rw [← Category.assoc, hγ X Y c.1, Category.assoc, Category.assoc, ← cancel_mono (δ Y).hom,
        Category.assoc, Category.assoc, Category.assoc, Category.assoc, Iso.inv_hom_id,
        Category.comp_id, h, Iso.inv_hom_id_assoc]
    | zero => simp
    | add x y _ _ hx hy =>
      simp only [Functor.map_add, Preadditive.add_comp, Preadditive.comp_add, hx, hy]
    | smul r x _ hx =>
      simp only [Functor.map_smul, Linear.smul_comp, Linear.comp_smul, hx]
  exact ⟨NatIso.ofComponents (fun X => γ X ≪≫ (δ X).symm) key⟩

/-- Over `ℂ(q)` every interpretation on webs of single strands is isomorphic to the restriction of
one on webs of both kinds of strands. -/
theorem exists_restrict_iso (Ψ : SpiderFunctor (genericParameter ℂ) singleSignature) :
    ∃ Φ : SpiderFunctor (genericParameter ℂ) signature,
      Nonempty ((restrict Φ).functor ≅ Ψ.functor) := by
  obtain ⟨a, b, k, h⟩ := FurtherTheory.G2Spider.exists_inverses (genericParameter ℂ) Fact.out
  exact ⟨bothInterpretation h, nonempty_iso _ Ψ⟩

end

end FurtherNotions.G2Spider
