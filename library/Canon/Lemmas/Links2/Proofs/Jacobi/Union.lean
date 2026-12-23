/-
The disjoint union of uni-trivalent graphs: the operation of the proofs and the official one.
-/
import Canon.Bridge.Proofs.Jacobi.Legged
import Canon.Lemmas.FiniteTypeFoundations.Diagrams.GlueExpStrut
import Canon.Lemmas.Jacobi.Triangle

/-!
# The disjoint union

The proofs take the disjoint union of graphs whose legs have names, in `L` and in `M`; the legs of
the union are named by `L ⊕ M`.  The official product is the disjoint union of graphs whose legs
have colours, several legs of one colour being allowed.  Giving every name a colour carries the
operation of the proofs to the official product, for all names and colours; when different names get
different colours nothing is lost, so that the two operations determine each other.

## Main statements

* `Published2.Links.DiagramUnion.mulHom_colour`: the official product of graphs with coloured names
  is the union of the proofs with coloured names.
* `Published2.Links.DiagramUnion.unionCls_eq_iff`: the union of the proofs is the official product,
  read with the names as colours.
-/

noncomputable section

open Jacobi Canon.FiniteType Canon.FiniteType.LeggedGraph FiniteTypeFoundations

namespace Published2.Links.DiagramUnion

universe u

variable {R : Type u} [CommRing R] {C L M : Type} [DecidableEq L] [Fintype L] [DecidableEq M]
  [Fintype M]

section Uncolour

variable (R) in
/-- Read the colours of the legs as names: a graph whose legs have each colour `col l` exactly once
is a graph with legs `L`; all others go to zero. -/
def uncolour (col : L → C) (hcol : Function.Injective col) : DiagramSpace R C →ₗ[R] Space R L :=
  open Classical in
  DiagramSpace.lift
    (fun N _ _ col' => if h : ∃ e : N ≃ L, col ∘ e = col' then Space.relabelLegs R h.choose else 0)
    (fun N N' _ _ _ _ e col' x => by
      have hiff : (∃ g : N' ≃ L, col ∘ g = col') ↔ ∃ g : N ≃ L, col ∘ g = col' ∘ e :=
        ⟨fun ⟨g, hg⟩ => ⟨e.trans g, by rw [← hg]; rfl⟩, fun ⟨g, hg⟩ => ⟨e.symm.trans g, by
          rw [Equiv.coe_trans, ← Function.comp_assoc, hg, Function.comp_assoc, Equiv.self_comp_symm,
            Function.comp_id]⟩⟩
      by_cases h : ∃ g : N' ≃ L, col ∘ g = col'
      · have h' := hiff.1 h
        rw [dif_pos h, dif_pos h', Space.relabelLegs_relabelLegs]
        refine congrArg (fun g => Space.relabelLegs R g x) (Equiv.ext fun n => hcol ?_)
        exact (congrFun h.choose_spec (e n)).trans (congrFun h'.choose_spec n).symm
      · rw [dif_neg h, dif_neg fun h' => h (hiff.2 h')]
        rfl)

theorem uncolour_ofSpace (col : L → C) (hcol : Function.Injective col) (x : Space R L) :
    uncolour R col hcol (DiagramSpace.ofSpace R col x) = x := by
  refine LinearMap.congr_fun (f := uncolour R col hcol ∘ₗ DiagramSpace.ofSpace R col)
    (g := LinearMap.id) (Space.hom_ext fun n D => ?_) x
  have h : ∃ e : L ≃ L, col ∘ e = col := ⟨Equiv.refl L, rfl⟩
  have he : h.choose = Equiv.refl L := Equiv.ext fun l => hcol (congrFun h.choose_spec l)
  rw [LinearMap.comp_apply, DiagramSpace.ofSpace_of, uncolour, DiagramSpace.lift_of, dif_pos h, he,
    Space.relabelLegs_refl, Diagram.cls_fin]
  rfl

end Uncolour

variable (R) in
/-- The coloured graph of a graph of the proofs, for a colour of each name. -/
def colour (col : L → C) : LeggedSpace R L →ₗ[R] DiagramSpace R C :=
  DiagramSpace.ofSpace R col ∘ₗ (Space.legged R L).symm.toLinearMap

/-- If different names get different colours, nothing is lost. -/
theorem colour_injective {col : L → C} (hcol : Function.Injective col) :
    Function.Injective (colour R col) :=
  (Function.LeftInverse.injective (uncolour_ofSpace (R := R) col hcol)).comp
    (Space.legged R L).symm.injective

/-- **The disjoint union.**  Give every name a colour; then the union of the proofs becomes the
official product. -/
theorem mulHom_colour (col : L → C) (col' : M → C) (x : LeggedSpace R L) (y : LeggedSpace R M) :
    DiagramSpace.mulHom R C (colour R col x) (colour R col' y) =
      colour R (Sum.elim col col') (unionCls R x y) := by
  obtain ⟨x, rfl⟩ := (Space.legged R L).surjective x
  obtain ⟨y, rfl⟩ := (Space.legged R M).surjective y
  rw [← Space.legged_union]
  simp only [colour, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  exact (DiagramSpace.ofSpace_union col col' x y).symm

/-- **The union of the proofs is the official product**, read with the names as colours. -/
theorem unionCls_eq_iff (x : LeggedSpace R L) (y : LeggedSpace R M) (z : LeggedSpace R (L ⊕ M)) :
    unionCls R x y = z ↔
      DiagramSpace.mulHom R (L ⊕ M) (colour R Sum.inl x) (colour R Sum.inr y) = colour R id z := by
  rw [mulHom_colour, show Sum.elim (Sum.inl : L → L ⊕ M) Sum.inr = id from Sum.elim_inl_inr,
    (colour_injective Function.injective_id).eq_iff]

end Published2.Links.DiagramUnion
