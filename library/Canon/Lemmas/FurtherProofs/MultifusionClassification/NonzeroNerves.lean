/-
Strings of Witt equivalences and contexts of invertible bimodules have the same nerves.
-/
import Canon.Lemmas.HigherCat.HomotopyPullback
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Contexts
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Nerve.Zigzag
import Canon.Lemmas.FurtherProofs.MultifusionClassification.NonzeroPart
import Canon.Lemmas.FurtherProofs.SimplicialSpaces.HomotopyGluing

/-!
# Nerves of contexts and of strings of Witt equivalences

Strings of Witt equivalences are the contexts of invertible bimodules without zero objects.  Every
context is weakly equivalent to the one of its nonzero objects, so both have the same nerves.

## Main definitions

* `NumberedBimodules.nonzeroPart`: the nonzero objects of a context on a numbered finite set.

## Main results

* `gluesUpToHomotopy_contextNerve_of`: strings of Witt equivalences glue up to homotopy if contexts
  of invertible bimodules do.
* `NumberedBimodules.isWeakEquivalence_nonzeroPart`: the nonzero objects are a weak equivalence.
-/

universe u

open CategoryTheory HigherCat HigherFusion Opposite

namespace FurtherProofs.MultifusionClassification

variable {k : Type u} [Field k]

namespace BimoduleContext

variable (k) (n : ℕ)

/-- Strings of Witt equivalences are contexts of invertible bimodules. -/
def ofWitt : WittContext.{u, u} k n ⥤ BimoduleContext k n where
  obj X := ⟨X.1, WittContext.invertibleContext X⟩
  map Φ := ⟨Φ.1, WittContext.isWeakEquivalence Φ⟩

/-- The nonzero objects of contexts. -/
noncomputable def toWitt : BimoduleContext k n ⥤ WittContext.{u, u} k n where
  obj := nonzeroPart
  map {X Y} Φ := nonzeroMap (X := X) (Y := Y) (f := id) Φ
  map_id := nonzeroMap_id
  map_comp Φ Ψ := nonzeroMap_comp (f := id) (e := id) Ψ Φ

/-- The nonzero objects in a context. -/
def toWittTrans : toWitt k n ⋙ ofWitt k n ⟶ 𝟭 (BimoduleContext k n) where
  app X := ⟨_, X.isWeakEquivalence_nonzero⟩
  naturality _ _ Φ := Subtype.ext (nonzeroMap_inclusion (f := id) Φ)

theorem isWeakEquivalence_ofWitt : IsWeakEquivalence (nerveMap (ofWitt k n)) :=
  isWeakEquivalence_nerveMap_of_zigzag _ (toWitt k n)
    (.single (.inl ⟨{
      app := fun X =>
        let Φ := (toWittTrans k n).app ((ofWitt k n).obj X)
        ⟨Φ.1, isEquivalence_endMap Φ.2⟩
      naturality := fun _ _ Φ => InducedWideCategory.Hom.ext
        (congrArg Subtype.val ((toWittTrans k n).naturality ((ofWitt k n).map Φ))) }⟩))
    (.single (.inl ⟨toWittTrans k n⟩))

end BimoduleContext

/-- Strings of Witt equivalences glue up to homotopy if contexts of invertible bimodules do. -/
theorem gluesUpToHomotopy_contextNerve_of (h : FiniteSets.GluesUpToHomotopy (bimoduleNerve k)) :
    FiniteSets.GluesUpToHomotopy (contextNerve k) := fun n i => by
  have e {m n : ℕ} (f : Fin (m + 1) → Fin (n + 1)) : WittContext.reindex (k := k) f ⋙
      BimoduleContext.ofWitt k m = BimoduleContext.ofWitt k n ⋙ BimoduleContext.reindex f :=
    CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => HEq.rfl
  exact (isHomotopyPullback_iff_of_isWeakEquivalence
    (BimoduleContext.isWeakEquivalence_ofWitt k (n + 1))
    (BimoduleContext.isWeakEquivalence_ofWitt k n) (BimoduleContext.isWeakEquivalence_ofWitt k 1)
    (BimoduleContext.isWeakEquivalence_ofWitt k 0) (congrArg nerveMap (e _))
    (congrArg nerveMap (e _)) (congrArg nerveMap (e _)) (congrArg nerveMap (e _))
    (FiniteSets.map_castSucc_comp_map_point (contextNerve k) i) (h n i).1).2 (h n i)

/-! ### Numbered finite sets -/

namespace NumberedBimodules

/-- The context of the nonzero objects. -/
noncomputable def nonzeroPart : NumberedBimodules k ⥤ Context k where
  obj X := ⟨X.objects, X.context.nonzeroPart⟩
  map f := ⟨f.1, BimoduleContext.nonzeroMap f.2⟩
  map_id X := Sigma.ext rfl (heq_of_eq (BimoduleContext.nonzeroMap_id X.context))
  map_comp f g := Sigma.ext rfl (heq_of_eq (BimoduleContext.nonzeroMap_comp g.2 f.2))

/-- Contexts without zero objects are contexts. -/
def ofContext : Context k ⥤ NumberedBimodules k where
  obj X := ⟨X.objects, (BimoduleContext.ofWitt k _).obj X.toWittContext⟩
  map f := ⟨f.1, f.2.1, WittContext.isWeakEquivalence f.2⟩

/-- The nonzero objects in a context. -/
noncomputable def nonzeroPartTrans : nonzeroPart ⋙ ofContext ⟶ 𝟭 (NumberedBimodules k) where
  app X := ⟨𝟙 _, _, X.context.isWeakEquivalence_nonzero⟩
  naturality _ _ f := Sigma.ext rfl (heq_of_eq
    (Subtype.ext (BimoduleContext.nonzeroMap_inclusion f.2)))

/-- **The nonzero objects of contexts** are a weak equivalence of nerves. -/
theorem isWeakEquivalence_nonzeroPart : IsWeakEquivalence (nerveMap (nonzeroPart (k := k))) :=
  isWeakEquivalence_nerveMap_of_zigzag _ ofContext (.single (.inl ⟨nonzeroPartTrans⟩))
    (.single (.inl ⟨{
      app := fun X =>
        let f := nonzeroPartTrans.app (ofContext.obj X)
        ⟨f.1, f.2.1, isEquivalence_endMap f.2.2⟩
      naturality := fun _ _ f => Sigma.ext rfl (heq_of_eq (InducedWideCategory.Hom.ext
        (BimoduleContext.nonzeroMap_inclusion (ofContext.map f).2))) }⟩))

/-- The parity acts on the nonzero objects. -/
theorem nonzeroPart_map_parityAction (X : NumberedBimodules k) :
    nonzeroPart.map (parityAction.app X) = Context.parityAction.app (nonzeroPart.obj X) :=
  Sigma.ext rfl (heq_of_eq (InducedWideCategory.Hom.ext (BimoduleContext.nonzero_hom_ext
    (f := id) ((BimoduleContext.nonzeroMap_inclusion (f := id) _).trans
      ((CentralCat.twist (parity k)).naturality X.context.nonzero.fstHom)))))

end NumberedBimodules

end FurtherProofs.MultifusionClassification
