/-
Subcomplexes of a double complex with exact columns.
-/
import Canon.Lemmas.FurtherNotions.WeightFiltration.Algebra.QuasiIso

/-!
# Subcomplexes with exact columns

The total complex of a double complex with exact columns is exact.  This is stated for submodules
of a double complex that the differentials respect.

## Main result

* `FurtherNotions.WeightFiltration.DoubleComplex.exists_totalD_eq_of_mem`
-/

namespace FurtherNotions.WeightFiltration.DoubleComplex

universe u v

variable {k : Type u} [CommRing k]

/-- A family of elements of a subcomplex with exact columns is a coboundary if it is a cocycle. -/
theorem exists_totalD_eq_of_mem {K : DoubleComplex.{u, v} k} (S : ∀ p q, Submodule k (K.X p q))
    (hd : ∀ p q, ∀ x ∈ S p q, K.d p q x ∈ S p (q + 1))
    (hδ : ∀ p q, ∀ x ∈ S p q, K.δ p q x ∈ S (p + 1) q)
    (h0 : ∀ p, ∀ x ∈ S p 0, K.d p 0 x = 0 → x = 0)
    (hS : ∀ p q, ∀ x ∈ S p (q + 1), K.d p (q + 1) x = 0 → ∃ y ∈ S p q, K.d p q y = x)
    {x : K.Total} (hx : ∀ p q, x p q ∈ S p q) (hDx : K.totalD x = 0) : ∃ y, K.totalD y = x := by
  -- the subcomplex, its inclusion, and its map to zero
  let L : DoubleComplex.{u, v} k :=
    { X := fun p q => S p q
      d := fun p q => (K.d p q).restrict (hd p q)
      δ := fun p q => (K.δ p q).restrict (hδ p q)
      d_d := fun p q x => Subtype.ext (K.d_d p q x)
      δ_δ := fun p q x => Subtype.ext (K.δ_δ p q x)
      δ_d := fun p q x => Subtype.ext (K.δ_d p q x) }
  let ι : Hom L K := ⟨fun p q => (S p q).subtype, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  let O : DoubleComplex.{u, v} k :=
    { X := fun _ _ => PUnit
      d := fun _ _ => 0
      δ := fun _ _ => 0
      d_d := fun _ _ _ => rfl
      δ_δ := fun _ _ _ => rfl
      δ_d := fun _ _ _ => rfl }
  let φ : Hom L O := ⟨fun _ _ => 0, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  have hφ : φ.IsQuasiIso := fun p =>
    { mem_coboundaries := fun q x hx _ => by
        cases q with
        | zero => exact Subtype.ext (h0 p x x.2 (congrArg Subtype.val hx))
        | succ q =>
          obtain ⟨y, hy, hyx⟩ := hS p q x x.2 (congrArg Subtype.val hx)
          exact ⟨⟨y, hy⟩, Subtype.ext hyx⟩
      exists_lift := fun q y _ => ⟨0, map_zero _, by
        cases q with
        | zero => exact Subsingleton.elim _ _
        | succ q => exact ⟨0, Subsingleton.elim _ _⟩⟩ }
  let z : L.Total := fun p q => ⟨x p q, hx p q⟩
  have hz : L.totalD z = 0 := funext fun p => funext fun q => Subtype.ext <|
    (congrFun (congrFun (ι.total_totalD z) p) q).trans (congrFun (congrFun hDx p) q)
  obtain ⟨v, -, hv, -⟩ := hφ.exists_total isLowerSet_univ (x := z) (u := 0)
    (fun p _ => congrFun hz p) fun _ _ => Subsingleton.elim _ _
  exact ⟨ι.total v, by
    rw [← ι.total_totalD, funext fun p => hv p trivial]
    rfl⟩

end FurtherNotions.WeightFiltration.DoubleComplex
