import Canon.Jacobi.KnotSeries
import Canon.Lemmas.Jacobi.FullOpenOfOpen
import Canon.Lemmas.Jacobi.LinkRelation

/-!
# The open diagrams with a leg on every component

The space of the open diagrams with a leg on every component lies in the space of all open diagrams:
a combination of diagrams of the second kind has a part in which every component has a leg.

## Main definitions

* `Published2.Links.KnotSeries.leggedPart`: the part with a leg on every component.

## Main results

* `Published2.Links.KnotSeries.ofOpen_injective`: the map between the two spaces is injective.
-/

open Jacobi Jacobi.Diagram

noncomputable section

namespace Published2.Links.KnotSeries

/-- Renaming the vertices and the legs of a graph does not change whether every component has a
leg. -/
theorem legLinked_rename_iff {V W L M : Type*} (D : Diagram V L) (f : V ≃ W) (g : L ≃ M) :
    ((D.relabel f).relabelLegs g).LegLinked ↔ D.LegLinked := by
  rw [relabelLegs_relabel_eq_map]
  refine ⟨fun h => ?_, fun h => h.map_equiv f g⟩
  have h' := h.map_equiv f.symm g.symm
  rwa [map_map, show (Equiv.sumCongr (Equiv.prodCongr f (Equiv.refl (Fin 3))) g).trans
    (Equiv.sumCongr (Equiv.prodCongr f.symm (Equiv.refl (Fin 3))) g.symm) = Equiv.refl _ from
      Equiv.ext fun x => by rcases x with ⟨v, i⟩ | l <;> simp, map_refl] at h'

variable (k : Type*) [CommRing k]

/-- Among open diagrams the names of the vertices and of the legs do not matter. -/
theorem of_eq_of_rename {D E : TangleDiagram Unit} (f : D.V ≃ E.V) (g : D.L ≃ E.L)
    (h : E.graph = (D.graph.relabel f).relabelLegs g) :
    TangleSpace.of k (fun _ : Unit => SiteKind.asterisk) E = TangleSpace.of k _ D := by
  refine TangleSpace.of_iso ⟨f, g, h.trans (relabelLegs_relabel_eq_map f g D.graph), fun s => ?_⟩
  change List.Perm _ _
  refine (List.perm_ext_iff_of_nodup (E.legs_nodup s) ((D.legs_nodup s).map g.injective)).mpr
    fun l => ?_
  have hE : ∀ l, l ∈ E.legs s := fun l => (E.legs_cover l).choose_spec
  have hD : ∀ l, l ∈ D.legs s := fun l => (D.legs_cover l).choose_spec
  exact iff_of_true (hE l) (List.mem_map.mpr ⟨g.symm l, hD _, g.apply_symm_apply l⟩)

open Classical in
/-- The map from the space of all open diagrams to the space of those with a leg on every
component: a graph with a component without legs goes to zero. -/
def leggedPart : FullOpenSpace k →ₗ[k] OpenSpace k :=
  FullOpenSpace.lift
    (fun n m D => if h : D.LegLinked then TangleSpace.of k _ (D.toTangleDiagram h) else 0)
    (fun n m D e g => by
      by_cases h : D.LegLinked
      · rw [dif_pos h, dif_pos ((legLinked_rename_iff D e g).mpr h)]
        exact of_eq_of_rename k (D := D.toTangleDiagram h) (E := toTangleDiagram _ _) e g rfl
      · rw [dif_neg h, dif_neg fun h' => h ((legLinked_rename_iff D e g).mp h')])
    (fun n m D v i j hij => by
      by_cases h : D.LegLinked
      · rw [dif_pos h, dif_pos ((legLinked_conj_swap_slots_iff v i j).mpr h)]
        exact TangleSpace.of_swapSlots (D.toTangleDiagram h) v hij
      · rw [dif_neg h, dif_neg fun h' => h ((legLinked_conj_swap_slots_iff v i j).mp h'), neg_zero])
    (fun n m D v w hvw hD => by
      have e : ∀ j : Fin 3, j ≠ 0 →
          ((D.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, j)))).LegLinked ↔ D.LegLinked) :=
        fun j hj => legLinked_conj_swap_ihx_iff hD (by decide) hj
      by_cases h : D.LegLinked
      · rw [dif_pos h, dif_pos ((e 1 (by decide)).mpr h), dif_pos ((e 2 (by decide)).mpr h)]
        exact TangleSpace.of_ihx (D.toTangleDiagram h) hD hvw
      · rw [dif_neg h, dif_neg fun h' => h ((e 1 (by decide)).mp h'),
          dif_neg fun h' => h ((e 2 (by decide)).mp h'), add_zero])

/-- A diagram with a leg on every component, read among all open diagrams, is kept. -/
theorem leggedPart_ofOpen (x : OpenSpace k) : leggedPart k (FullOpenSpace.ofOpen k x) = x := by
  induction x using TangleSpace.induction_on with
  | h0 => rw [map_zero, map_zero]
  | hadd x y hx hy => rw [map_add, map_add, hx, hy]
  | hsmul r x hx => rw [map_smul, map_smul, hx]
  | hof D =>
    have h := (legLinked_rename_iff D.graph (Fintype.equivFin D.V) (Fintype.equivFin D.L)).mpr
      D.linked_leg
    rw [FullOpenSpace.ofOpen_of, FullOpenSpace.cls, leggedPart, FullOpenSpace.lift_of, dif_pos h]
    exact of_eq_of_rename k (E := toTangleDiagram _ h) _ _ rfl

/-- **The open diagrams with a leg on every component lie in the space of all open diagrams.** -/
theorem ofOpen_injective : Function.Injective (FullOpenSpace.ofOpen k) :=
  Function.LeftInverse.injective (leggedPart_ofOpen k)

end Published2.Links.KnotSeries

end
