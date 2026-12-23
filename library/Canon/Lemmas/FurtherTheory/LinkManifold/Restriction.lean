/-
Restriction of maps to the link along framed embeddings.
-/
import Canon.FurtherTheory.OverLink

/-!
# Restriction of a map to the link

A framed embedding `e` into a manifold with a map to the link gives its source a map to the link,
and becomes a morphism with the constant homotopy.  Morphisms to the source are the same as
morphisms to the target with a factorisation of their embeddings over `e`.

## Main definitions and results

* `FurtherTheory.LinkManifold.restrict`: the restricted map, and `restrictHom`, its morphism.
* `FurtherTheory.LinkManifold.existsUnique_comp_restrictHom`: unique factorisation.
* `FurtherTheory.LinkManifold.isEmbedding_comp_restrictHom`: the spaces of morphisms are a pullback.
-/

open CategoryTheory Topology FactorizationHomology
open scoped NNReal

noncomputable section

namespace FurtherTheory.LinkManifold

variable {d n : ℕ} {M N : LinkManifold d n} {P : Piece n} (e : Emb1 P N.piece)

/-- A framed manifold embedded in one with a map to the link, with the restriction of this map. -/
def restrict : LinkManifold d n := .of P (N.toLink.comp e.map)

/-- The embedding as a morphism, with the constant homotopy. -/
def restrictHom : restrict e ⟶ N := .ofStrict e fun _ => rfl

/-- A morphism to the target whose embedding factors over `e`, as a morphism to the source. -/
def factor (f : M ⟶ N) (e' : Emb1 M.piece P) (h : Hom.emb f = e.comp e') : M ⟶ restrict e :=
  ⟨(e', Hom.length f, Hom.path f), Hom.path_zero f, fun t p ht => by
    rw [Hom.path_of_le f t p ht, h]
    rfl⟩

/-- After `e` with the constant homotopy a morphism has the same length. -/
theorem length_comp_restrictHom (g : M ⟶ restrict e) :
    Hom.length (g ≫ restrictHom e) = Hom.length g :=
  add_zero _

/-- After `e` with the constant homotopy a morphism has the same homotopy. -/
theorem path_comp_restrictHom (g : M ⟶ restrict e) :
    Hom.path (g ≫ restrictHom e) = Hom.path g := by
  refine ContinuousMap.ext fun ⟨t, p⟩ => ?_
  change Hom.compFun g (restrictHom e) (t, p) = _
  rcases le_total t (Hom.length g p) with h | h
  · exact if_pos h
  · exact (Hom.compFun_of_le _ _ h).trans (Hom.path_of_le g t p h).symm

/-- A factor gives the morphism back. -/
theorem factor_comp_restrictHom (f : M ⟶ N) (e' : Emb1 M.piece P) (h : Hom.emb f = e.comp e') :
    factor e f e' h ≫ restrictHom e = f :=
  Hom.ext h.symm (length_comp_restrictHom e _) (path_comp_restrictHom e _)

/-- **Unique factorisation.**  A morphism whose embedding factors over `e` comes from exactly one
morphism to the source of `e` over the given factorisation. -/
theorem existsUnique_comp_restrictHom (f : M ⟶ N) (e' : Emb1 M.piece P)
    (h : Hom.emb f = e.comp e') :
    ∃! g : M ⟶ restrict e, Hom.emb g = e' ∧ g ≫ restrictHom e = f := by
  refine ⟨factor e f e' h, ⟨rfl, factor_comp_restrictHom e f e' h⟩, fun g hg => ?_⟩
  refine Hom.ext hg.1 ?_ ?_
  · exact (length_comp_restrictHom e g).symm.trans (congrArg Hom.length hg.2)
  · exact (path_comp_restrictHom e g).symm.trans (congrArg Hom.path hg.2)

/-- The space of morphisms to the source of `e` is the pullback of the spaces of morphisms to its
target and of embeddings in its source over the space of embeddings in its target. -/
theorem isEmbedding_comp_restrictHom :
    IsEmbedding (fun g : M ⟶ restrict e => (g ≫ restrictHom e, Hom.emb g)) ∧
      Set.range (fun g : M ⟶ restrict e => (g ≫ restrictHom e, Hom.emb g)) =
        {q | Hom.emb q.1 = e.comp q.2} := by
  have hs : ∀ g : M ⟶ restrict e, Hom.emb (g ≫ restrictHom e) = e.comp (Hom.emb g) := fun _ => rfl
  let F : {q : (M ⟶ N) × Emb1 M.piece P // Hom.emb q.1 = e.comp q.2} → (M ⟶ restrict e) :=
    fun q => factor e q.1.1 q.1.2 q.2
  have hF : Continuous F := by
    have h : Continuous fun q : {q : (M ⟶ N) × Emb1 M.piece P // Hom.emb q.1 = e.comp q.2} =>
        q.1.1.1 := continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
    exact Continuous.subtype_mk ((continuous_snd.comp continuous_subtype_val).prodMk h.snd) _
  have hc : Continuous fun g : M ⟶ restrict e => (g ≫ restrictHom e, Hom.emb g) :=
    ((continuous_comp _ _ _).comp (continuous_id.prodMk continuous_const)).prodMk
      (continuous_fst.comp continuous_subtype_val)
  refine ⟨IsEmbedding.subtypeVal.comp (Function.LeftInverse.isEmbedding (f := F)
    (g := fun g => ⟨(g ≫ restrictHom e, Hom.emb g), hs g⟩) (fun g => ?_) hF (hc.subtype_mk _)), ?_⟩
  · exact Hom.ext rfl (length_comp_restrictHom e g) (path_comp_restrictHom e g)
  · ext ⟨f, e'⟩
    refine ⟨?_, fun h => ⟨factor e f e' h, Prod.ext (factor_comp_restrictHom e f e' h) rfl⟩⟩
    rintro ⟨g, hg⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hg
    rfl

end FurtherTheory.LinkManifold
