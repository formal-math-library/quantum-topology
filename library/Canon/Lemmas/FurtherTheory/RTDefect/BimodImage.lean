/-
Bimodules and equivalences of monoidal categories.
-/
import Canon.Lemmas.DeligneProduct.Solvable.MapBimod
import Canon.Lemmas.Morita.BimodRestrict
import Canon.Lemmas.TensorCat.Functor

/-!
# Bimodules and equivalences

* `FurtherTheory.RTDefect.exists_bimod_map_iff`: equivalences of monoidal categories keep and
  reflect the objects of bimodules.
-/

open CategoryTheory MonoidalCategory

namespace FurtherTheory.RTDefect

/-- Under an equivalence of monoidal categories the objects of bimodules are those that go to
objects of bimodules over the images of the algebras. -/
theorem exists_bimod_map_iff {C D : Type*} [Category* C] [MonoidalCategory C] [Category* D]
    [MonoidalCategory D] (F : C ⥤ D) [F.Monoidal] [F.IsEquivalence] (A B : Mon C) (X : C) :
    (∃ N : Bimod (F.mapMon.obj A) (F.mapMon.obj B), Nonempty (F.obj X ≅ N.X)) ↔
      ∃ M : Bimod A B, Nonempty (X ≅ M.X) := by
  refine ⟨fun ⟨N, ⟨i⟩⟩ => ?_, fun ⟨M, ⟨i⟩⟩ => ⟨F.mapBimodObj M, ⟨F.mapIso i⟩⟩⟩
  let e := F.asEquivalence
  let _ : e.functor.Monoidal := ‹F.Monoidal›
  let _ := e.inverseMonoidal
  have := TensorCat.isMonoidal_inverseMonoidal e
  exact ⟨.restrict (e.mapMon.unitIso.hom.app A) (e.mapMon.unitIso.hom.app B)
    (e.inverse.mapBimodObj N), ⟨e.unitIso.app X ≪≫ e.inverse.mapIso i⟩⟩

end FurtherTheory.RTDefect
