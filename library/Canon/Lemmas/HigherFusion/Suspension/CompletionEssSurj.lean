import Canon.CategoryTheory.Bicategory.Linear.FiniteSemisimpleTwoCategory
import Canon.Lemmas.Bicategory.Whitehead
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.CompletionSplits

/-!
# The inclusion into the idempotent completion as an equivalence

The inclusion of a locally idempotent complete bicategory into its completion is an equivalence on
the categories of 1-morphisms. So it is an equivalence of bicategories exactly when every
separable monad is equivalent in the completion to an identity monad, and then every separable
monad of the bicategory splits: it is split in the completion through itself, and a quasi-inverse
carries this splitting back.

## Main results

* `HigherFusion.isEquivalence_inclusion_mapFunctor`: full faithfulness on 2-cells, essential
  surjectivity on 1-cells.
* `HigherFusion.isEquivalence_inclusion_iff`: equivalence iff essentially surjective.
* `HigherFusion.separableMonadsSplit_of_isEquivalence_inclusion`: then separable monads split.
-/

universe w v u

open CategoryTheory Bicategory MonadBimod IdempotentCompletion
open CategoryTheory.Bicategory.SeparableMonad
open scoped Pseudofunctor.StrongTrans

namespace HigherFusion

variable {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, IsIdempotentComplete (a ⟶ b)]

/-- Every bimodule between identity monads is a 1-morphism of the bicategory. -/
theorem exists_ofHom_iso {a b : B} (M : SeparableMonad.trivial a ⟶ SeparableMonad.trivial b) :
    ∃ f : a ⟶ b, Nonempty (ofHom f ≅ M) := by
  have hd : M.actDom = (λ_ M.X).hom := by
    have h : (λ_ M.X).inv ≫ 𝟙 (𝟙 a) ▷ M.X ≫ M.actDom = 𝟙 M.X := M.one_actDom
    rw [id_whiskerRight, Category.id_comp, Iso.inv_comp_eq, Category.comp_id] at h
    exact h
  have hc : M.actCod = (ρ_ M.X).hom := by
    have h : (ρ_ M.X).inv ≫ M.X ◁ 𝟙 (𝟙 b) ≫ M.actCod = 𝟙 M.X := M.actCod_one
    rw [Bicategory.whiskerLeft_id, Category.id_comp, Iso.inv_comp_eq, Category.comp_id] at h
    exact h
  exact ⟨M.X, ⟨MonadBimod.isoMk
    { hom := 𝟙 M.X
      commDom := by
        change (λ_ M.X).hom ≫ 𝟙 M.X = 𝟙 a ◁ 𝟙 M.X ≫ M.actDom
        rw [hd, Bicategory.whiskerLeft_id, Category.id_comp, Category.comp_id]
      commCod := by
        change (ρ_ M.X).hom ≫ 𝟙 M.X = 𝟙 M.X ▷ 𝟙 b ≫ M.actCod
        rw [hc, id_whiskerRight, Category.id_comp, Category.comp_id] }
    (𝟙 M.X) (Category.id_comp _) (Category.id_comp _)⟩⟩

/-- The inclusion into the completion is an equivalence on each category of 1-morphisms. -/
theorem isEquivalence_inclusion_mapFunctor (a b : B) :
    ((IdempotentCompletion.inclusion B).mapFunctor a b).IsEquivalence where
  faithful := ⟨fun h => congrArg MonadBimod.Hom.hom h⟩
  full := ⟨fun θ => ⟨θ.hom, MonadBimod.Hom.ext rfl⟩⟩
  essSurj := ⟨fun M => exists_ofHom_iso M⟩

/-- The inclusion into the completion is an equivalence exactly when every separable monad is
equivalent in the completion to an identity monad. -/
theorem isEquivalence_inclusion_iff :
    (IdempotentCompletion.inclusion B).IsEquivalence ↔
      ∀ P : SeparableMonad B, ∃ b : B,
        Nonempty (Bicategory.Equivalence P (SeparableMonad.trivial b)) := by
  refine ⟨?_, fun h => ?_⟩
  · rintro ⟨G, ⟨θ, θ', ⟨u⟩, ⟨c⟩⟩, -⟩ P
    obtain ⟨g, ⟨η⟩, ⟨ε⟩⟩ :=
      (isEquivalence_app (Bicategory.Equivalence.mkOfAdjointifyCounit u c) P).1
    exact ⟨G.obj P, ⟨Bicategory.Equivalence.mkOfAdjointifyCounit η ε⟩⟩
  · refine (IdempotentCompletion.inclusion B).isEquivalence_of_essSurj_of_mapFunctor
      (fun P => ?_) isEquivalence_inclusion_mapFunctor
    obtain ⟨b, ⟨e⟩⟩ := h P
    exact ⟨b, e.inv, e.hom, ⟨e.counit.symm⟩, ⟨e.unit.symm⟩⟩

omit [∀ a b : B, IsIdempotentComplete (a ⟶ b)] in
/-- An adjunction whose monad is isomorphic to a monad, with the multiplications matching, is a
splitting of that monad. -/
theorem exists_monadSplitting_of_splitsThrough {a c : B} (p : a ⟶ a) [MonObj p]
    (h : SplitsThrough p (monadMul p) c) :
    ∃ (l : a ⟶ c) (r : c ⟶ a) (S : MonadSplitting p l r), IsSplitEpi S.adj.counit := by
  obtain ⟨l, r, adj, ⟨s, hs⟩, ψ, hψ⟩ := h
  have hψ' : adj.monadMulHom ≫ ψ.hom = ψ.hom ▷ (l ≫ r) ≫ p ◁ ψ.hom ≫ monadMul p := hψ
  exact ⟨l, r,
    { adj := adj
      ψ := ψ
      unit_ψ := adj.unit_comp_hom_of_monadMulHom_comp_hom ψ hψ'
      mul_ψ := by simpa [Bicategory.Adjunction.monadMulHom] using hψ' }, IsSplitEpi.mk' ⟨s, hs⟩⟩

/-- **When the inclusion into the completion is an equivalence, separable monads split.** -/
theorem separableMonadsSplit_of_isEquivalence_inclusion
    (h : (IdempotentCompletion.inclusion B).IsEquivalence) : SeparableMonadsSplit B := by
  obtain ⟨G, -, θ, θ', ⟨u⟩, ⟨c⟩⟩ := h
  rintro a p _ ⟨sec, hd, hc, hs⟩
  let P : SeparableMonad B := { obj := a, p := p, separable := ⟨⟨sec, hs, hd, hc⟩⟩ }
  have h₁ := (splitsThrough_inclusion P).map G
  rw [← mapMul_comp] at h₁
  have h₂ := SplitsThrough.of_trans (F := Pseudofunctor.id B) θ
    (isEquivalence_app (Bicategory.Equivalence.mkOfAdjointifyCounit u c) a).1 h₁
  have h₃ : SplitsThrough p (monadMul p) (G.obj P) := by
    have : mapMul (Pseudofunctor.id B) (monadMul p) = monadMul p := Category.id_comp _
    rwa [this] at h₂
  obtain ⟨l, r, S, hS⟩ := exists_monadSplitting_of_splitsThrough p h₃
  exact ⟨_, l, r, S, hS⟩

end HigherFusion
