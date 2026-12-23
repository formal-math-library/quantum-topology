/-
Continuous families of maps of unordered tuples.
-/
import Canon.Lemmas.SymmetricProduct.Basic
import Canon.Lemmas.SymmetricProduct.Topology

/-!
# Families of maps of tuples

A continuous family of maps of a space acts continuously on its symmetric products.

## Main results

* `SymmetricProductSpace.continuous_map_family`: this action.
-/

/-- A continuous family of maps acts continuously on the symmetric product. -/
theorem SymmetricProductSpace.continuous_map_family {A X Y : Type*} [TopologicalSpace A]
    [TopologicalSpace X] [TopologicalSpace Y] {d : ℕ} {Φ : A × X → Y} (hΦ : Continuous Φ) :
    Continuous fun p : A × SymmetricProductSpace X d =>
      SymmetricProductSpace.map (fun x => Φ (p.1, x)) p.2 := by
  refine (IsOpenQuotientMap.id.prodMap (isOpenQuotientMap_mk (S := X) (d := d))
    ).isQuotientMap.continuous_iff.2 ?_
  have h : Continuous fun p : A × (Fin d → X) =>
      (mk (fun i => Φ (p.1, p.2 i)) : SymmetricProductSpace Y d) :=
    isQuotientMap_mk.continuous.comp (continuous_pi fun i =>
      hΦ.comp (continuous_fst.prodMk ((continuous_apply i).comp continuous_snd)))
  exact h.congr fun p => (map_mk (fun x => Φ (p.1, x)) p.2).symm
