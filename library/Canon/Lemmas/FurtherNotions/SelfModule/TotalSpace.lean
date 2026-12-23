import Canon.InfinityCat.MarkedFinSet
import Canon.Lemmas.InfinityCat.CoreflectionCoCartesian
import Canon.Lemmas.InfinityCat.Limits.StronglyFinalOp

/-!
# The total space of a module has no final object

A family of infinity-categories over the finite sets with a base and a marked point is not an
infinity-category with a final object: the set with one point has two maps to the empty set.

## Main results

* `FurtherNotions.not_isHomTerminal_of_isCoCartesianFibration`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat

namespace FurtherNotions

/-- The total space of a family over the finite sets with a marked point has no final object. -/
theorem not_isHomTerminal_of_isCoCartesianFibration {M : SSet.{u}} {s : M ⟶ NMarked.{u} Unit}
    (hs : IsCoCartesianFibration s) (t : M _⦋0⦌) : ¬ IsHomTerminal M t := fun ht => by
  have := hs.1
  have : Quasicategory (NMarked.{u} Unit) := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory M := quasicategory_of_innerFibration s
  replace ht := (isStronglyFinal_iff_isHomTerminal t).2 ht
  -- an object over the set with one point
  obtain ⟨T, hT⟩ := nerveEquiv.symm.surjective (s.app _ t)
  let f₀ : T ⟶ MarkedFin.of 1 := fun _ => MarkedPos.base
  obtain ⟨e, -, he, -⟩ := hs.2 t (nerve.edgeMk f₀).edge ((nerve.edgeMk f₀).src_eq.trans hT)
  have hx : s.app _ (M.δ 0 e) = NMarked.pt 1 := by
    rw [δ_naturality_apply, he]
    exact (nerve.edgeMk f₀).tgt_eq
  obtain ⟨h⟩ := ht.nonempty_edge (M.δ 0 e)
  -- its edge to the final object factors through both maps to the empty set
  have key : ∀ v : ∀ n, MarkedPos Unit n,
      (∀ {m n} (f : Fin m → MarkedPos Unit n), (v m).bind f = v n) →
        ∀ i, ComposableArrows.hom (s.app _ h.edge) i = v _ := fun v hv => by
    let g : MarkedFin.of.{u} (ι := Unit) 1 ⟶ MarkedFin.of 0 := fun _ => v 0
    obtain ⟨p, hp, hp', -⟩ := hs.2 (M.δ 0 e) (nerve.edgeMk g).edge
      ((nerve.edgeMk g).src_eq.trans hx.symm)
    obtain ⟨q⟩ := ht.nonempty_edge (M.δ 0 p)
    obtain ⟨c⟩ := ht.nonempty_compStruct (⟨p, hp, rfl⟩ : Edge (M.δ 0 e) (M.δ 0 p)) q h
    obtain ⟨_, _, _, f, f', hc⟩ := ComposableArrows.mk₂_surjective (s.app _ c.simplex)
    have h₂ : ComposableArrows.mk₁ f = ComposableArrows.mk₁ g :=
      (nerve.δ₂_mk₂_eq f f').symm.trans ((congrArg ((NMarked.{u} Unit).δ 2) hc).symm.trans
        ((δ_naturality_apply s 2 _).symm.trans ((congrArg (s.app _) c.d₂).trans hp')))
    have h₁ : s.app _ h.edge = ComposableArrows.mk₁ (f ≫ f') :=
      (congrArg (s.app _) c.d₁).symm.trans ((δ_naturality_apply s 1 _).trans
        ((congrArg ((NMarked.{u} Unit).δ 1) hc).trans (nerve.δ₁_mk₂_eq f f')))
    have hf : ∀ i, f i = v _ := (congrArg (fun E : ComposableArrows (MarkedFin.{u} Unit) 1 =>
      ∀ i, ComposableArrows.hom E i = v _) h₂).mpr fun _ => rfl
    rw [h₁]
    exact fun i => (congrArg (MarkedPos.bind · f') (hf i)).trans (hv f')
  have hc : (ComposableArrows.left (s.app _ h.edge)).card = 1 :=
    congrArg MarkedFin.card ((nerve.left_edge (h.map s)).trans (congrArg nerveEquiv hx))
  let i : Fin (ComposableArrows.left (s.app _ h.edge)).card := ⟨0, by rw [hc]; exact one_pos⟩
  exact nomatch (key (fun _ => MarkedPos.base) (fun _ => rfl) i).symm.trans
    (key (fun _ => MarkedPos.marked ()) (fun _ => rfl) i)

end FurtherNotions
