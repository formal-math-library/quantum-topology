/-
The two maps of a switch of `O`s and the operators of a level.
-/
import Canon.Lemmas.Grid.Torsion.ArcOp
import Canon.Lemmas.Grid.Torsion.Join
import Canon.Lemmas.Grid.Torsion.JoinArc

/-!
# The maps of a saddle and the operators of a level

At a switch of the `O`s of two components the maps `F` and `E` of a join satisfy, besides the
identities of `Grid.Diagram.exists_joinMaps`, that `E F` is the operator of the cell of the column
`j'` in the row of the `O` of `j`, and that both intertwine the operators of all cell weights.

## Main results

* `Grid.Diagram.IsOSwitch.exists_saddleMaps`: the maps with all these properties.
-/

open MonomialGenerators

namespace Grid

namespace Diagram

variable {n l : ℕ} {S G' : Diagram n} {j j' : Fin n}

/-- The image of a cycle under the map of a switch has a differential that is a multiple of
`U_j + U_j'` up to the relations without the mark of `j'`. -/
theorem IsOSwitch.exists_switchMap_bockstein (h : IsOSwitch S G' j j')
    {m : Fin (l + 1 + 1) → Fin n} {m' : Fin (l + 1) → Fin n}
    (hm : Set.range m = insert j' (Set.range m')) (hj : j ∈ Set.range m') {z : Gens n}
    (hz : S.collapsedBoundary m (Submodule.Quotient.mk z) = 0) :
    ∃ y, G'.countOp (ZMod 2) ∅ 0 (switchMap S j j' z) +
      (mulVar (ZMod 2) (Equiv.Perm (Fin n)) j + mulVar (ZMod 2) (Equiv.Perm (Fin n)) j') y ∈
        collapseRel m' := by
  have hjm : j ∈ Set.range m := hm ▸ Set.mem_insert_of_mem _ hj
  have hjm' : j' ∈ Set.range m := hm ▸ Set.mem_insert _ _
  have hdz : G'.countOp (ZMod 2) ∅ 0 (switchMap S j j' z) ∈ collapseRel m := by
    have hR : switchMap S j j' (S.countOp (ZMod 2) ∅ 0 z) ∈ collapseRel m :=
      Submodule.mem_comap.1 (collapseRel_le_comap (switchMap S j j')
        (fun t => switchMap_comp_mulVar (G := S) (m t)) (collapsedBoundary_mk_eq_zero.1 hz))
    have h1 := sub_mem hR (h.switchMap_countOp_sub_mem hjm hjm' 0 z)
    rwa [sub_sub_cancel] at h1
  obtain ⟨r, hr, y, hy⟩ := exists_add_of_mem_collapseRel_insert hm hj hdz
  refine ⟨y, ?_⟩
  rwa [hy, add_assoc, ZModModule.add_self, add_zero]

/-- Two cycles differing by a boundary up to the relations have one class. -/
theorem collapsedClass_eq_of_mem {G : Diagram n} {m : Fin (l + 1) → Fin n} {z z' : Gens n}
    (hz : G.collapsedBoundary m (Submodule.Quotient.mk z) = 0)
    (hz' : G.collapsedBoundary m (Submodule.Quotient.mk z') = 0) (w : Gens n)
    (h : G.countOp (ZMod 2) ∅ 0 w - (z - z') ∈ collapseRel m) :
    (Submodule.Quotient.mk ⟨Submodule.Quotient.mk z, hz⟩ : G.collapsedHomology m) =
      Submodule.Quotient.mk ⟨Submodule.Quotient.mk z', hz'⟩ :=
  (Submodule.Quotient.eq _).2 ⟨Submodule.Quotient.mk w, (Submodule.Quotient.eq _).2 h⟩

/-- A Bockstein of the map of a switch gives one of the image under a cell weight. -/
theorem IsOSwitch.exists_bockstein_cellOp (h : IsOSwitch S G' j j')
    {m : Fin (l + 1 + 1) → Fin n} {m' : Fin (l + 1) → Fin n}
    (hm : Set.range m = insert j' (Set.range m')) (hj : j ∈ Set.range m')
    (c : Fin n × Fin n → ZMod 2) {z y : Gens n}
    (hy : G'.countOp (ZMod 2) ∅ 0 (switchMap S j j' z) + (mulVar (ZMod 2) (Equiv.Perm (Fin n)) j +
      mulVar (ZMod 2) (Equiv.Perm (Fin n)) j') y ∈ collapseRel m') :
    ∃ s, G'.countOp (ZMod 2) ∅ 0 (switchMap S j j' (S.cellOp ∅ c z)) +
      (mulVar (ZMod 2) (Equiv.Perm (Fin n)) j + mulVar (ZMod 2) (Equiv.Perm (Fin n)) j')
        (G'.cellOp ∅ c y + G'.countOp (ZMod 2) ∅ 0 s) ∈ collapseRel m' := by
  set U := mulVar (ZMod 2) (Equiv.Perm (Fin n)) j + mulVar (ZMod 2) (Equiv.Perm (Fin n)) j'
  set d' := G'.countOp (ZMod 2) ∅ 0
  set N' := G'.cellOp ∅ c
  obtain ⟨r, hr, s, hs⟩ := exists_add_of_mem_collapseRel_insert hm hj
    (h.switchMap_cellOp_sub_mem (hm ▸ Set.mem_insert_of_mem _ hj) (hm ▸ Set.mem_insert _ _) c z)
  have hNU : ∀ t, N' (U t) = U (N' t) := fun t => by
    have h1 := LinearMap.congr_fun (G'.cellOp_comp_mulVar c j) t
    have h2 := LinearMap.congr_fun (G'.cellOp_comp_mulVar c j') t
    simp only [LinearMap.comp_apply] at h1 h2
    simp only [U, N', LinearMap.add_apply, map_add, h1, h2]
  have hdU : ∀ t, d' (U t) = U (d' t) := fun t => by
    have h1 := LinearMap.congr_fun (G'.mulVar_comp_countOp (k := ZMod 2) ∅ 0 j) t
    have h2 := LinearMap.congr_fun (G'.mulVar_comp_countOp (k := ZMod 2) ∅ 0 j') t
    simp only [LinearMap.comp_apply] at h1 h2
    simp only [U, d', LinearMap.add_apply, map_add, h1, h2]
  have h4 : ∀ a b u e : Gens n, a + (b + u) + (e + u) = a + e + b := fun a b u e => by
    rw [show a + (b + u) + (e + u) = a + e + b + (u + u) by abel, ZModModule.add_self, add_zero]
  refine ⟨s, ?_⟩
  have hdN : d' (N' (switchMap S j j' z)) = N' (d' (switchMap S j j' z)) :=
    (G'.cellOp_apply_countOp c _).symm
  have hs' : switchMap S j j' (S.cellOp ∅ c z) = N' (switchMap S j j' z) + (r + U s) := by
    rw [← hs]; exact (add_sub_cancel _ _).symm
  rw [hs', map_add d', map_add d', hdU, map_add U, hdN, ← hNU, h4, ← map_add N']
  exact add_mem (Submodule.mem_comap.1 (G'.collapseRel_le_comap_cellOp m' c hy))
    (Submodule.mem_comap.1 (G'.collapseRel_le_comap_countOp m' 0 hr))

/-- Two values of a square agree if their four steps are known. -/
theorem apply_apply_eq_of_eq {A B : Type*} [AddCommGroup A] [Module (ZMod 2) A] [AddCommGroup B]
    [Module (ZMod 2) B] (f : A →ₗ[ZMod 2] B) (g : Module.End (ZMod 2) B)
    (h : Module.End (ZMod 2) A) {x p : A} {q r q' : B} (h₁ : h x = p) (h₂ : f p = q)
    (h₃ : f x = r) (h₄ : g r = q') (hq : q = q') : f (h x) = g (f x) := by
  rw [h₁, h₂, h₃, h₄, hq]

/-- The Bockstein of the map of a switch intertwines the operators of cell weights. -/
theorem IsOSwitch.comp_cellMap (h : IsOSwitch S G' j j')
    {m : Fin (l + 1 + 1) → Fin n} {m' : Fin (l + 1) → Fin n}
    (hm : Set.range m = insert j' (Set.range m')) (hj : j ∈ Set.range m')
    {F : S.collapsedHomology m →ₗ[ZMod 2] G'.collapsedHomology m'}
    (hF : ∀ (z : Gens n) (hz : S.collapsedBoundary m (Submodule.Quotient.mk z) = 0) (y : Gens n),
      G'.countOp (ZMod 2) ∅ 0 (switchMap S j j' z) + (mulVar (ZMod 2) (Equiv.Perm (Fin n)) j +
          mulVar (ZMod 2) (Equiv.Perm (Fin n)) j') y ∈ collapseRel m' →
        ∃ hy : G'.collapsedBoundary m' (Submodule.Quotient.mk y) = 0,
          F (Submodule.Quotient.mk ⟨Submodule.Quotient.mk z, hz⟩) =
            Submodule.Quotient.mk ⟨Submodule.Quotient.mk y, hy⟩)
    (c : Fin n × Fin n → ZMod 2) : F ∘ₗ S.cellMap m c = G'.cellMap m' c ∘ₗ F := by
  refine LinearMap.ext fun x => ?_
  induction x using Submodule.Quotient.induction_on with
  | _ x =>
    obtain ⟨x, hx⟩ := x
    induction x using Submodule.Quotient.induction_on with
    | _ z =>
      obtain ⟨y, hy⟩ := h.exists_switchMap_bockstein hm hj hx
      obtain ⟨hy', hFz⟩ := hF z hx y hy
      obtain ⟨hNy, hRy⟩ := isInduced_cellMap (G := G') (m := m') c y hy'
      obtain ⟨hNz, hRz⟩ := isInduced_cellMap (G := S) (m := m) c z hx
      obtain ⟨s, hmem⟩ := h.exists_bockstein_cellOp hm hj c hy
      obtain ⟨hy'', hFN⟩ := hF _ hNz _ hmem
      rw [LinearMap.comp_apply, LinearMap.comp_apply]
      refine apply_apply_eq_of_eq F (G'.cellMap m' c) (S.cellMap m c) hRz hFN hFz hRy ?_
      refine collapsedClass_eq_of_mem _ _ s ?_
      show G'.countOp (ZMod 2) ∅ 0 s -
        (G'.cellOp ∅ c y + G'.countOp (ZMod 2) ∅ 0 s - G'.cellOp ∅ c y) ∈ collapseRel m'
      rw [add_sub_cancel_left, sub_self]
      exact zero_mem _

/-- **The maps of a saddle at a switch of `O`s.**  The maps `F` and `E` of a join also satisfy
`E F = R` for the operator `R` of the cell of the column `j'` in the row of the `O` of `j`, and
intertwine the operators of every weight on the cells. -/
theorem IsOSwitch.exists_saddleMaps (h : IsOSwitch S G' j j') {m : Fin (l + 1 + 1) → Fin n}
    {m' : Fin (l + 1) → Fin n} (hm : Set.range m = insert j' (Set.range m'))
    (hj : j ∈ Set.range m') (hj' : j' ∉ Set.range m') :
    ∃ (F : S.collapsedHomology m →ₗ[ZMod 2] G'.collapsedHomology m')
      (E : G'.collapsedHomology m' →ₗ[ZMod 2] S.collapsedHomology m),
      F ∘ₗ S.collapsedVar m = G'.collapsedVar m' ∘ₗ F ∧
      E ∘ₗ G'.collapsedVar m' = S.collapsedVar m ∘ₗ E ∧
      F ∘ₗ E = 0 ∧ E ∘ₗ F = S.cellMap m (Pi.single (j', S.O j) 1) ∧
      (∀ f, IsInduced S m S m (S.oneXOp (S.columns (S.comp j'))) f →
        F ∘ₗ f ∘ₗ E = G'.collapsedVar m' ∧ E ∘ₗ F ∘ₗ f + f ∘ₗ E ∘ₗ F = S.collapsedVar m) ∧
      (∀ D : Finset (Fin n), (∀ c, c ∈ D ↔ G'.next c ∈ D) → ∀ f f',
        IsInduced S m S m (S.oneXOp D) f → IsInduced G' m' G' m' (G'.oneXOp D) f' →
          F ∘ₗ f = f' ∘ₗ F ∧ E ∘ₗ f' = f ∘ₗ E) ∧
      ∀ c, F ∘ₗ S.cellMap m c = G'.cellMap m' c ∘ₗ F ∧
        E ∘ₗ G'.cellMap m' c = S.cellMap m c ∘ₗ E := by
  obtain ⟨F, E, hFv, hEv, hFE, hE, hF, hP, hD⟩ := h.exists_joinMaps hm hj hj'
  have hjm : j ∈ Set.range m := hm ▸ Set.mem_insert_of_mem _ hj
  have hjm' : j' ∈ Set.range m := hm ▸ Set.mem_insert _ _
  refine ⟨F, E, hFv, hEv, hFE, h.comp_eq_of_isInduced_cellOp hm hj hj' hE hF (isInduced_cellMap _), hP, hD,
    fun c => ⟨h.comp_cellMap hm hj hF c, ?_⟩⟩
  refine (hE.comp (isInduced_cellMap c)).eq_of_homotopic ((isInduced_cellMap c).comp hE)
    (H := 0) (by simp) fun z => ?_
  simpa using h.switchMapBack_cellOp_sub_mem hjm hjm' c z

end Diagram

end Grid
